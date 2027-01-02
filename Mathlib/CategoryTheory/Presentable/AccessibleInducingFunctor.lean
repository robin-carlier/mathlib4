/-
Copyright (c) 2026 Robin Carlier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robin Carlier
-/
module

public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.Presentable.PreservesCardinalPresentable

import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.CategoryTheory.Presentable.Uniformization

/-! # Functor that induce accessibility

Let `D` be a `κ`-accessible category and let `C` be a locally small category and let
`F : C ⥤ D` be a functor.

Assume that:
- `F` is conservative,
- `F` reflects κ-presentable objects,
- `F` preserves κ-filtered colimits,
- `F` has essentially small fibers,
- for every object `c` in `C`, the category `Δ₀(c)` of arrows `c' ⟶ c` such that `F(c')` is
  `κ`-presentable is `κ`-filtered,
- for every object `c` in `C`, `F` induces a final functor `U : Δ₀(c) ⥤ Δ(F(c))`,
  where `Δ(F(c))` is the category of arrows `d ⟶ F(c)` in `D` in which `d` is `κ`-presentable.

Then `C` is `κ`-accessible, the κ-presentable objects of C are exactly the
objects `c : C` such that `F.obj c` is κ-presentable.

In this file, we encapsulate the assumptions above on the functor `F` as a class
`Functor.CardinalAccessibleInducing κ`. Instead of introducing the categories `Δ₀(c)` and
`Δ(F(c))` as above, we unbundle the conditions in terms of objects and arrows of `C` and `D`.

We show that this set of condition transports along isomorphisms of functors and
equivalences of categories on the source and targets of the functor.

# TODOs (@robin-carlier)

Prove that a κ-accessible monadic right adjoint satisfies this property.

-/

universe w

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D]
/-- This class is a technical wrapper to encode that a functor
`F : C ⥤ D` induces `κ`-accessibility on the source category from `κ`-accessibility
of the target category

Precisely, we say that `F` induces κ-accessibility when:
- `F` is conservative,
- `F` reflects κ-presentable objects,
- `F` preserves κ-filtered colimits,
- `F` has essentially small fibers,
- for every object `c` in `C`, the category `Δ₀(c)` of arrows `c' ⟶ c` such that `F(c')` is
  `κ`-presentable is `κ`-filtered,
- for every object `c` in `C`, `F` induces a final functor `U : Δ₀(c) ⥤ Δ(F(c))`,
  where `Δ(F(c))` is the category of arrows `d ⟶ F(c)` in `D` in which `d` is `κ`-presentable.

For the last two conditions, instead of introducing the auxiliary objects, we unbundle their
meaning (via `CategoryTheory.isCardinalFiltered_iff'` and
`CategoryTheory.Functor.final_iff_of_isFiltered`) into explicit conditions.
-/
public class Functor.CardinalAccessibleInducing (κ : Cardinal.{w}) [Fact κ.IsRegular] (F : C ⥤ D)
  extends F.ReflectsIsomorphisms, F.IsCardinalAccessible κ where
  reflects_isCardinalPresentable (κ) (c : C) [IsCardinalPresentable (F.obj c) κ] :
    IsCardinalPresentable c κ
  essentiallySmall_essentialFibers (d : D) :
    ObjectProperty.EssentiallySmall.{w} (fun (c : C) ↦ Nonempty (F.obj c ≅ d))
  /- Given `c : C` and a κ-small family of arrows `cᵢ ⟶ c` such that `F(cᵢ)` is
  κ-presentable for all `i`, there exists an arrow `c' ⟶ c` through which they all
  factor where `c'` is again such that `F(c')` κ-presentable. -/
  H1 (c : C) (ι : Type w) (hι : HasCardinalLT ι κ)
    (v : ι → C) (hv : ∀ i, IsCardinalPresentable (F.obj (v i)) κ)
    (π : (i : ι) → (v i ⟶ c)) :
    ∃ (u : C) (h : u ⟶ c) (_ : IsCardinalPresentable (F.obj u) κ)
      (g : (i : ι) → (v i) ⟶ u),
      ∀ i, g i ≫ h = π i
  /- Given `c : C`, arrows `p ⟶ c` and `r ⟶ c` where `p` and `r` are mapped to
  `κ`-presentable objects by `F`, and given a `κ`-small family of arrows `p ⟶ r` over `c`.
  -/
 -- second part of filteredness of Δ₁
  H2 (c : C) (ι : Type w) (hι : HasCardinalLT ι κ) (_ : Nonempty ι)
    (p r : C) (hp: IsCardinalPresentable (F.obj p) κ)
    (hr : IsCardinalPresentable (F.obj r) κ)
    (πp : p ⟶ c) (πr : r ⟶ c) (f : ι → (p ⟶ r)) (hf : ∀ i, f i ≫ πr = πp) :
    ∃ (u : C) (h : u ⟶ c) (_ : IsCardinalPresentable (F.obj u) κ)
      (f1 : r ⟶ u) (f2 : p ⟶ u),
      f1 ≫ h = πr ∧ f2 ≫ h = πp ∧ ∀ i, f i ≫ f1 = f2
  -- First part of finality of Δ₁ ⥤ Δ₀
  H3 (c : C) (d : D) [IsCardinalPresentable d κ] (f : d ⟶ F.obj c) :
    ∃ (c' : C) (_ : IsCardinalPresentable (F.obj c') κ) (g : d ⟶ F.obj c')
      (u : c' ⟶ c), g ≫ F.map u = f
  -- second part of finality of Δ₁ ⥤ Δ₀
  H4 (c : C) (d : D) [IsCardinalPresentable d κ] (f : d ⟶ F.obj c)
    (c' : C) [IsCardinalPresentable (F.obj c') κ] (g : c' ⟶ c)
    (u v : d ⟶ F.obj c') (hu : u ≫ F.map g = f) (hv : v ≫ F.map g = f) :
    ∃ (c'' : C) (_ : IsCardinalPresentable (F.obj c'') κ) (π : c'' ⟶ c) (t : c' ⟶ c''),
      u ≫ F.map t = v ≫ F.map t ∧ t ≫ π = g

section
variable (κ : Cardinal.{w}) [Fact κ.IsRegular]

-- Some shorthands to make writing slightly more compact within the proofs below
abbrev Δ (d : D) := CostructuredArrow (isCardinalPresentable D κ).ι d
abbrev O (F : C ⥤ D) : ObjectProperty C := (isCardinalPresentable D κ).inverseImage F
abbrev Δ₀ (F : C ⥤ D) (c : C) := CostructuredArrow (O κ F).ι c

@[simps!, implicit_reducible]
def U (F : C ⥤ D) (c : C) :
    Δ₀ κ F c ⥤ Δ κ (F.obj c) :=
  CostructuredArrow.map₂
    (F := ObjectProperty.lift _ ((O _ _).ι ⋙ F)
      (by intro x; simpa [O] using x.property))
    (G := F) { app X := 𝟙 _ } (𝟙 _)

open Functor.CardinalAccessibleInducing in
instance (F : C ⥤ D) [F.CardinalAccessibleInducing κ] (c : C) :
    IsCardinalFiltered (Δ₀ κ F c) κ := by
  rw [isCardinalFiltered_iff']
  refine ⟨fun ι v hι ↦ ?_, fun ι r p f hι hι' ↦ ?_⟩
  · obtain ⟨k, πₖ, hk, w, g⟩ :=
      H1 (F := F) c ι hι
        (fun i ↦ (v i).left.obj) (fun i ↦ (v i).left.property) (fun i ↦ (v i).hom)
    let Y : (O κ F).FullSubcategory := ⟨k, hk⟩
    exact ⟨CostructuredArrow.mk (Y := Y) (f := πₖ), (⟨CostructuredArrow.homMk ⟨w ·⟩⟩)⟩
  · obtain ⟨k, πₖ, hk, w, g, h1, h2, h3⟩ :=
     H2 (F := F) c ι hι hι' r.left.obj p.left.obj r.left.property p.left.property r.hom p.hom
        (fun i ↦ (f i).left.hom) (fun i ↦ (f i).w)
    let Y : (O κ F).FullSubcategory := ⟨k, hk⟩
    exact ⟨CostructuredArrow.mk (Y := Y) (f := πₖ),
      CostructuredArrow.homMk ⟨w⟩, CostructuredArrow.homMk ⟨g⟩,
      fun i ↦ by ext; simpa using h3 i⟩

open Functor.CardinalAccessibleInducing in
instance (F : C ⥤ D) [F.CardinalAccessibleInducing κ] (c : C) : (U κ F c).Final := by
  have : IsFiltered (Δ₀ κ F c) := isFiltered_of_isCardinalFiltered _ κ
  rw [Functor.final_iff_of_isFiltered]
  refine ⟨fun k₀ ↦ ?_, fun {k₀ k₁} f f' ↦ ?_⟩
  · obtain ⟨c', hc', g, u, hgu⟩ := H3 (F := F) (κ := κ) c k₀.left.obj k₀.hom
    let Y : (O κ F).FullSubcategory := ⟨c', hc'⟩
    exact ⟨CostructuredArrow.mk (Y := Y) u, ⟨CostructuredArrow.homMk ⟨g⟩⟩⟩
  · have : IsCardinalPresentable (F.obj k₁.left.obj) κ := k₁.left.property
    obtain ⟨c', hc', π, t, h1, h2⟩ :=
      H4 (κ := κ) (F := F) c k₀.left.obj k₀.hom k₁.left.obj k₁.hom
        f.left.hom f'.left.hom (by simpa using f.w) (by simpa using f'.w)
    let Y : (O κ F).FullSubcategory := ⟨c', hc'⟩
    exact ⟨CostructuredArrow.mk (Y := Y) π, CostructuredArrow.homMk ⟨t⟩, by ext; simpa⟩

instance [IsCardinalAccessibleCategory D κ] (F : C ⥤ D) [F.CardinalAccessibleInducing κ] :
    ObjectProperty.EssentiallySmall.{w} (O κ F) := by
  have : ObjectProperty.EssentiallySmall.{w} <|
      ((isCardinalPresentable D κ).inverseImage F).map F :=
    ObjectProperty.EssentiallySmall.of_le (ObjectProperty.map_inverseImage_le _ F)
  apply ObjectProperty.EssentiallySmall.of_functor _ F this
  intro y
  suffices h : ObjectProperty.EssentiallySmall.{w}
      (fun (x : C) ↦ Nonempty (F.obj x ≅ y)) by
    exact ObjectProperty.EssentiallySmall.of_le.{w} (inf_le_right)
  exact Functor.CardinalAccessibleInducing.essentiallySmall_essentialFibers κ ..

variable [LocallySmall.{w} C]

public theorem isCardinalFilteredGenerator_inverseImage_isCardinalPresentable
    (F : C ⥤ D) [F.CardinalAccessibleInducing κ] [IsCardinalAccessibleCategory D κ]
    [HasCardinalFilteredColimits C κ] :
    ((isCardinalPresentable D κ).inverseImage F).IsCardinalFilteredGenerator κ := by
  apply +allowSynthFailures IsCardinalFilteredGenerator.of_isDense_ι
  · constructor
    intro c
    /- Any object of `c` is the colimit of its projection from `Δ₀ κ F c` (which is `κ`-filtered):
    this can be checked after postcomposition with `F` (as it is conservative and hence reflects
    colimits) and extension through `U : Δ₀ κ F c ⥤ Δ κ c` (because `U` is final)
    and the cocone obtained after these operations identifies to the canonical cocone for `F.obj c`,
    which is a colimit diagram as `D` is κ-accessible. -/
    dsimp [Functor.isDenseAt]
    let hcolimT := (isCardinalPresentable D κ).ι.denseAt (F.obj c)
    let t1 := (Functor.Final.isColimitWhiskerEquiv (U κ F c) _).symm hcolimT
    have : Limits.PreservesColimitsOfShape (CostructuredArrow (O κ F).ι c) F :=
      Functor.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall _ κ _
    have : Limits.HasColimitsOfShape (CostructuredArrow (O κ F).ι c) C :=
      HasCardinalFilteredColimits.hasColimitsOfShape (κ := κ) ..
    have : Limits.ReflectsColimitsOfShape (CostructuredArrow (O κ F).ι c) F :=
      Limits.reflectsColimitsOfShape_of_reflectsIsomorphisms ..
    apply Limits.ReflectsColimit.reflects (F := F)
      (K := CostructuredArrow.proj (O κ F).ι c ⋙ (O κ F).ι)
    let e₁ :
      (U κ F c ⋙ CostructuredArrow.proj (isCardinalPresentable D κ).ι (F.obj c) ⋙
        (isCardinalPresentable D κ).ι) ≅
      (CostructuredArrow.proj (O κ F).ι c ⋙ (O κ F).ι) ⋙ F := .refl _
    exact Limits.IsColimit.equivOfNatIsoOfIso e₁
      (Limits.Cocone.whisker (U κ F c) _)
      (F.mapCocone ((Functor.LeftExtension.mk (𝟭 _) (O κ F).ι.rightUnitor.inv).coconeAt c))
      (Limits.Cocone.ext (.refl _) (by intros; simp [e₁])) t1
  · intro x hx
    simp only [ObjectProperty.prop_inverseImage_iff] at hx
    exact Functor.CardinalAccessibleInducing.reflects_isCardinalPresentable _ F x

/-- If `F : C ⥤ D` is induces `κ`-accessibility and if `D` is κ-accessible, then `C` is also
`κ`-accessible.
Furthermore, the `κ`-presentable objects of `C` are exactly
the objects such that `F.obj c` is κ-presentable in `D` (see `isCardinalPresentable_eq` below). -/
public theorem isCardinalAccessibleCategory
    (F : C ⥤ D) [F.CardinalAccessibleInducing κ]
    [HasCardinalFilteredColimits C κ]
    [IsCardinalAccessibleCategory D κ] :
    IsCardinalAccessibleCategory C κ where
  exists_generator := ⟨O κ F, inferInstance,
      isCardinalFilteredGenerator_inverseImage_isCardinalPresentable ..⟩
  hasColimitsOfShape' J _ _ := by -- can we use a "createLimtis" argument?
    have : Limits.HasColimitsOfShape J C :=
      HasCardinalFilteredColimits.hasColimitsOfShape _ κ _
    infer_instance

public lemma isCardinalPresentable_eq
    (F : C ⥤ D) [F.CardinalAccessibleInducing κ]
    [HasCardinalFilteredColimits C κ]
    [IsCardinalAccessibleCategory D κ] :
    isCardinalPresentable C κ =
      (isCardinalPresentable D κ).inverseImage F := by
  have := isCardinalFilteredGenerator_inverseImage_isCardinalPresentable κ F
  rw [this.isPresentable_eq_retractClosure]
  apply ObjectProperty.retractClosure_eq_self

-- Q: can we remove the extra hyps here?
public instance
    (F : C ⥤ D) [F.CardinalAccessibleInducing κ]
    [HasCardinalFilteredColimits C κ]
    [IsCardinalAccessibleCategory D κ] :
    F.PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable := by rw [isCardinalPresentable_eq κ F]

end

section stability

namespace Functor.CardinalAccessibleInducing

/-! In this section, we show that `Functor.CardinalAccessibleInducing` transfers along
isomorphisms of functors, and that it transfers along equivalences of categories in the source and
target. -/

variable {C D : Type*} [Category* C] [Category* D]
  (κ : Cardinal.{w}) [Fact κ.IsRegular]

public theorem of_iso (F F' : C ⥤ D) [F.CardinalAccessibleInducing κ] (e : F ≅ F') :
    F'.CardinalAccessibleInducing κ :=
  letI pres_iff (c : C) :
    IsCardinalPresentable (F.obj c) κ ↔ IsCardinalPresentable (F'.obj c) κ :=
    ⟨fun h ↦ isCardinalPresentable_of_iso (e.app c) κ,
      fun h ↦ isCardinalPresentable_of_iso (e.symm.app c) κ⟩
  { reflects := (reflectsIsomorphisms_of_iso e).reflects
    preservesColimitOfShape := (Functor.isCardinalAccessible_of_natIso e κ).preservesColimitOfShape
    reflects_isCardinalPresentable c hc := by
      have : IsCardinalPresentable (F.obj c) κ := (pres_iff c).mpr ‹_›
      exact Functor.CardinalAccessibleInducing.reflects_isCardinalPresentable _ F _
    essentiallySmall_essentialFibers d := by
      suffices h :
          (fun c : C ↦ Nonempty (F'.obj c ≅ d) : ObjectProperty _ ) =
            fun c : C ↦ Nonempty (F.obj c ≅ d) by
        rw [h]
        exact essentiallySmall_essentialFibers κ ..
      ext c
      rw [(e.symm.app c).isoCongrLeft.nonempty_congr]
    H1 c ι hι v hv π := by
      obtain ⟨u, h, hh, g, hg⟩ := H1 c ι hι v (fun i ↦ (pres_iff (v i)).mpr inferInstance) π
      exact ⟨u, h, (pres_iff _).mp hh, g, hg⟩
    H2 c ι hι hι' p r hp hr πp πr f hf := by
      obtain ⟨u, h, hu, f1, f2, h1, h2, h3⟩ :=
        H2 c ι hι hι' p r ((pres_iff _).mpr hp) ((pres_iff _).mpr hr) πp πr f hf
      exact ⟨u, h, (pres_iff _).mp hu, f1, f2, h1, h2, h3⟩
    H3 c d hd f := by
      obtain ⟨c', hc', u, f0, hf0⟩ :=
        H3 (κ := κ) (F := F) c d (f ≫ e.inv.app _)
      exact ⟨c', (pres_iff c').mp hc', u ≫ e.hom.app _, f0, by grind⟩
    H4 c d hd f c' hc' g u v hu hv := by
      have : IsCardinalPresentable (F.obj c') κ := pres_iff _ |>.mpr ‹_›
      obtain ⟨c'', hc'', π, t, h1, h2⟩ :=
        H4 (κ := κ) (F := F) c d (f ≫ e.inv.app _) c' g
          (u ≫ e.inv.app _) (v ≫ e.inv.app _) (by grind) (by grind)
      exact ⟨c'', (pres_iff _).mp hc'', π, t, by
        simpa [← NatTrans.naturality] using h1, h2⟩ }

theorem of_equivalence_source (F : C ⥤ D) [F.CardinalAccessibleInducing κ]
    {C' : Type*} [Category* C'] (e : C' ≌ C) :
    (e.functor ⋙ F).CardinalAccessibleInducing κ :=
  haveI pres (c : C) [IsCardinalPresentable (F.obj c) κ] :
      IsCardinalPresentable (F.obj (e.functor.obj (e.inverse.obj c))) κ := by
    convert isCardinalPresentable_of_iso (F.mapIso (e.counitIso.symm.app c)) κ
    · simp
    · simpa
  { reflects := (reflectsIsomorphisms_comp e.functor F).reflects
    preservesColimitOfShape J hJ _ := by
      have : Limits.PreservesColimitsOfShape J F :=
        Functor.preservesColimitsOfShape_of_isCardinalAccessible F κ J
      infer_instance
    reflects_isCardinalPresentable c hc := by
      dsimp at hc
      have hc' : IsCardinalPresentable (e.functor.obj c) κ :=
        reflects_isCardinalPresentable _ F _
      have := Functor.PreservesCardinalPresentable.le_inverseImage_isCardinalPresentable e.inverse κ
        (e.functor.obj c) hc'
      simpa
    essentiallySmall_essentialFibers d := by
      obtain ⟨Q, hQ, hle⟩ := essentiallySmall_essentialFibers κ (F := F) d
      suffices h : (Nonempty <| (e.functor ⋙ F).obj · ≅ d) ≤ Q.isoClosure.map e.inverse by
        apply ObjectProperty.EssentiallySmall.of_le h
      rintro c ⟨φ⟩
      exact ⟨e.functor.obj c, hle _ ⟨φ⟩, ⟨e.unitIso.app _ |>.symm⟩⟩
    H1 c ι hι v hv π := by
      obtain ⟨u, h, hh, g, hg⟩ :=
        H1 (e.functor.obj c) ι hι
          (fun i ↦ e.functor.obj (v i)) hv (fun i ↦ e.functor.map (π i))
      refine ⟨e.inverse.obj u, e.inverse.map h ≫ e.unitInv.app _, pres _,
        fun i ↦ e.unit.app _ ≫ e.inverse.map (g i),
        fun i ↦ ?_⟩
      · apply e.functor.map_injective
        simpa using hg i
    H2 c ι hι hι' p r hp hr πp πr f hf := by
      obtain ⟨u, h, hu, f1, f2, h1, h2, h3⟩ :=
        H2 (κ := κ) (F := F) (e.functor.obj c) ι hι hι'
          (e.functor.obj p) (e.functor.obj r) ‹_› ‹_›
          (e.functor.map πp) (e.functor.map πr) (fun i ↦ e.functor.map (f i))
          (fun i ↦ by grind)
      refine ⟨e.inverse.obj u, e.inverse.map h ≫ e.unitInv.app _, pres _,
        e.unit.app _ ≫ e.inverse.map f1,
        e.unit.app _ ≫ e.inverse.map f2,
        e.functor.map_injective (by simpa), e.functor.map_injective (by simpa),
        fun i ↦ e.functor.map_injective (by simpa using h3 i =≫ e.counitInv.app u)⟩
    H3 c d hd f := by
      obtain ⟨c', hc', u, f0, hf0⟩ :=
        H3 (κ := κ) (F := F) (e.functor.obj c) d f
      refine ⟨e.inverse.obj c', pres _, u ≫ (F.map (e.counitInv.app _)),
        e.inverse.map f0 ≫ e.unitInv.app _, by simpa⟩
    H4 c d hd f c' hc' g u v hu hv := by
      dsimp at hc'
      obtain ⟨c'', hc'', π, t, h1, h2⟩ :=
        H4 (κ := κ)
          (e.functor.obj c) d f (e.functor.obj c')
          (e.functor.map g)
          u v hu hv
      refine ⟨e.inverse.obj c'', pres _, e.inverse.map π ≫ e.unitInv.app _,
        e.unit.app _ ≫ e.inverse.map t, by simp [reassoc_of% h1],
        by
          apply e.functor.map_injective
          simpa⟩ }

theorem of_equivalence_target (F : C ⥤ D) [F.CardinalAccessibleInducing κ]
    {C' : Type*} [Category* C'] (e : D ≌ C') :
    (F ⋙ e.functor).CardinalAccessibleInducing κ :=
  { reflects := (reflectsIsomorphisms_comp F e.functor).reflects
    preservesColimitOfShape J hJ _ := by
      have : Limits.PreservesColimitsOfShape J F :=
        Functor.preservesColimitsOfShape_of_isCardinalAccessible F κ J
      infer_instance
    reflects_isCardinalPresentable c hc := by
      simp only [comp_obj, isCardinalPresentable_iff_of_isEquivalence] at hc
      exact reflects_isCardinalPresentable _ F _
    essentiallySmall_essentialFibers d := by
      suffices h :
          (Nonempty <| (F ⋙ e.functor).obj · ≅ d) = (Nonempty <| F.obj · ≅ e.inverse.obj d) by
        rw [h]
        exact essentiallySmall_essentialFibers κ (F := F) (e.inverse.obj d)
      ext c
      have φ : (e.functor.obj (F.obj c) ≅ d) ≃ (F.obj c ≅ e.inverse.obj d) :=
        calc (e.functor.obj (F.obj c) ≅ d)
            _ ≃ (e.inverse.obj (e.functor.obj (F.obj c)) ≅ e.inverse.obj d) :=
              Functor.FullyFaithful.isoEquiv (.ofFullyFaithful _)
            _ ≃ (F.obj c ≅ e.inverse.obj d) := (e.unitIso.symm.app (F.obj c)).isoCongrLeft
      exact φ.nonempty_congr
    H1 c ι hι v hv π := by
      obtain ⟨u, h, hh, g, hg⟩ := H1 c ι hι v (fun i ↦ by simpa using (hv i)) π
      exact ⟨u, h, by simpa using hh, g, hg⟩
    H2 c ι hι hι' p r hp hr πp πr f hf := by
      obtain ⟨u, h, hu, f1, f2, h1, h2, h3⟩ :=
        H2 c ι hι hι' p r (by simpa using hp) (by simpa using hr) πp πr f hf
      exact ⟨u, h, by simpa using hu, f1, f2, h1, h2, h3⟩
    H3 c d hd f := by
      obtain ⟨c', hc', u, f0, hf0⟩ :=
        H3 (κ := κ) (F := F) c (e.inverse.obj d) (e.inverse.map f ≫ e.unitInv.app _)
      exact ⟨c', by simpa using hc', e.counitInv.app _ ≫ e.functor.map u , f0,
        e.inverse.map_injective (by simpa using hf0 =≫ e.unit.app (F.obj c))⟩
    H4 c d hd f c' hc' g u v hu hv := by
      simp only [comp_obj, isCardinalPresentable_iff_of_isEquivalence] at hc'
      obtain ⟨c'', hc'', π, t, h1, h2⟩ :=
        H4 (κ := κ) (F := F) c (e.inverse.obj d) (e.inverse.map f ≫ e.unitInv.app _)
          c' g (e.inverse.map u ≫ e.unitInv.app _) (e.inverse.map v ≫ e.unitInv.app _)
          (e.functor.map_injective <| by simpa) (e.functor.map_injective <| by simpa)
      exact ⟨c'', by simpa using hc'', π, t,
        e.inverse.map_injective <| by simpa using h1 =≫ e.unit.app (F.obj c''), h2⟩ }

/-- If `F' : C' ⥤ D'` is isomorphic to a functor `F : C ⥤ D` that induces `κ`-accessibility
through equivalences of categories `C ≌ C'` and `D ≌ D'`, then `F'` also induces
`κ`-accessibility. -/
public theorem of_equivalence (F : C ⥤ D) [F.CardinalAccessibleInducing κ]
    {C' D' : Type*} [Category* C'] [Category* D'] (e : C' ≌ C) (e' : D ≌ D')
    (F' : C' ⥤ D')
    (α : e.functor ⋙ F ⋙ e'.functor ≅ F') :
    F'.CardinalAccessibleInducing κ := by
  suffices H : Functor.CardinalAccessibleInducing κ (e.functor ⋙ F ⋙ e'.functor) by
    apply of_iso κ _ F' α
  suffices H : Functor.CardinalAccessibleInducing κ (F ⋙ e'.functor) by
    apply of_equivalence_source
  apply of_equivalence_target

end Functor.CardinalAccessibleInducing

end stability

end CategoryTheory
