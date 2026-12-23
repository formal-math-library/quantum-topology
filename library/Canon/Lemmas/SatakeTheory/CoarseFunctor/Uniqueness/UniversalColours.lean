import Canon.Lemmas.InfinityCat.EquivalentOverFibre
import Canon.Lemmas.InfinityCat.FreeSections.Reflection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.FamiliesOfPairs
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.RightAdjointMate

/-!
# Universal colours

Colours over a category take values on an object `y`.  A right adjoint of their values sends an
object to the universal colours with an arrow from their value.  The values are determined up to
equivalence by the colours and `y`, so the universal colours are as well.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.UniversalColours`: colours with a right adjoint of their values.
* `SatakeTheory.CoarseFunctor.UniversalColours.equivalent`: it is unique.
* `SatakeTheory.CoarseFunctor.equivalent_rightAdjoint`: right adjoints of equivalent functors.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsTheory
open InfinityCat.SegalFibration (homotopyHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Adjoints

attribute [local instance] quasicategory_fibre

variable {B : SSet.{u}} {M N : SSet.QCat.{u}} {m : M.obj ⟶ B} {n : N.obj ⟶ B}
  [InnerFibration m] [InnerFibration n] {F F' : M ⟶ N} {G G' : N ⟶ M}
  {adj : InfinityCat.Adjunction F G} {adj' : InfinityCat.Adjunction F' G'}

/-- **Right adjoints over the base of equivalent functors are equivalent.** -/
theorem equivalent_rightAdjoint (hadj : adj.IsOver m n) (hadj' : adj'.IsOver m n)
    (h : AreNaturallyEquivalentOver n F'.hom F.hom) :
    AreNaturallyEquivalentOver m G.hom G'.hom := by
  obtain ⟨-, τ, τ₀, τ₁, hτ, hi⟩ := h
  rw [hadj'.1] at hτ hi
  have key := equivalent_adjoint_of_bijective hadj hadj' (Φ := 𝟙 N.obj) (Category.id_comp n) τ₀
    (τ₁.trans (Category.comp_id _).symm) hτ (𝟙 N.obj) fun k s z _ v u₀ u₁ => ?_
  · simpa using key
  have hv : IsIso ((homotopyHo (fibreTransformation τ hτ s) u₀ u₁).app
      (HomotopyCategory.mk v)) := by
    refine (MapEdge.isInvertibleTransformation_iff_at _ u₀ u₁ v).1 ?_
    have h : ∃ e : (fibre n s : SSet.{u}) _⦋1⦌,
        e.1 = SSet.yonedaEquiv (lift (SSet.const v.1) (𝟙 Δ[1]) ≫ τ) ∧
          InfinityCat.IsInvertibleEdge (Edge.mk' e) := by
      have h := hi v.1
      rwa [(vertex_mem_fibre_iff _ _ _).1 v.2] at h
    obtain ⟨e, he, hei⟩ := h
    have he' := Adjunction.component_edge_of_comp_ι (fibreTransformation_ι τ hτ s) v
    exact isInvertibleEdge_of_edge_eq (f := Edge.mk' e) (Subtype.ext (he.trans he'.symm)) hei
  have hΦ : IsIso (fibreMap (𝟙 N.obj) (Category.id_comp n) s) := by
    have : fibreMap (𝟙 N.obj) (Category.id_comp n) s = 𝟙 _ :=
      (cancel_mono (fibre n s).ι).1 (Subcomplex.lift_ι _ _)
    exact this ▸ inferInstance
  exact (((asIso ((homotopyHo (fibreTransformation τ hτ s) u₀ u₁).app
    (HomotopyCategory.mk v))).homFromEquiv).symm.bijective).comp
      (FreeSections.bijective_mapHo_map (fibreMap (𝟙 N.obj) (Category.id_comp n) s) _ _)

end Adjoints

variable {O C D : Type u} [Category.{0} O] [Category.{0} C] [Category.{0} D] {A : O ⥤ C}
  {E R : SSet.{u}} {q : E ⟶ nerve O} {r : R ⟶ nerve C} {col : E ⟶ R} {ν : D ⥤ C}
  {σ ω : D ⥤ O} {α : σ ⟶ ω} {c : O} {δ : σ ⟶ (Functor.const D).obj c}
  {y : (fibre q (nerveEquiv.symm c) : SSet.{u}) _⦋0⦌}

variable (q r col ν α δ y) in
/-- Colours over a category `D` with a right adjoint of their values on an object `y`. -/
structure UniversalColours where
  /-- Colours beside the object `y`. -/
  beside : pullback r (nerveMap ν) ⟶ E
  beside_colours : AreNaturallyEquivalentOver r (beside ≫ col) (pullback.fst _ _)
  /-- The object that stands beside colours. -/
  module : pullback r (nerveMap ν) ⟶ (fibre q (nerveEquiv.symm c) : SSet.{u})
  isTransportOf_module : IsTransportOf q δ (pullback.snd _ _) beside (module ≫ (fibre q _).ι)
  module_equivalent : AreNaturallyEquivalent module (SSet.const y)
  /-- The values of colours on `y`. -/
  orbit : pullback r (nerveMap ν) ⟶ pullback q (nerveMap ω)
  isTransportOf_orbit : IsTransportOf q α (pullback.snd _ _) beside (orbit ≫ pullback.fst _ _)
  /-- The universal colours with an arrow from their value. -/
  adjoint : pullback q (nerveMap ω) ⟶ pullback r (nerveMap ν)
  quasicategory_colours : Quasicategory (pullback r (nerveMap ν))
  quasicategory_modules : Quasicategory (pullback q (nerveMap ω))
  /-- They are right adjoint to the values. -/
  adjunction : InfinityCat.Adjunction
    (C := (⟨pullback r (nerveMap ν), quasicategory_colours⟩ : SSet.QCat.{u}))
    (D := (⟨pullback q (nerveMap ω), quasicategory_modules⟩ : SSet.QCat.{u}))
    (ObjectProperty.homMk orbit) (ObjectProperty.homMk adjoint)
  isOver : adjunction.IsOver (pullback.snd _ _) (pullback.snd _ _)

/-- **Universal colours are unique**, as are the colours beside an object. -/
theorem UniversalColours.equivalent (U U' : UniversalColours q r col ν α δ y)
    (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration r)
    (hcol : col ≫ r = q ≫ nerveMap A)
    (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e))
    (hid : ∀ X : D, ∃ T : (fibre q (nerveEquiv.symm (σ.obj X)) : SSet.{u}) ⟶
        fibre q (nerveEquiv.symm c), IsAssociatedFunctor q (nerve.edgeMk (δ.app X)) T ∧
      IsEquivalence (lift (colourMap hcol _) T)) :
    AreNaturallyEquivalentOver (pullback.snd _ _) U.adjoint U'.adjoint := by
  have hE : IsCoCartesianFibration (pullback.snd q (nerveMap ω)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hq
  have hR : IsCoCartesianFibration (pullback.snd r (nerveMap ν)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hr
  have := hE.1
  have := hR.1
  have := hq.1
  have h (U U' : UniversalColours q r col ν α δ y) :
      AreNaturallyEquivalentOver (pullback.snd _ _) U.orbit U'.orbit :=
    have := quasicategory_fibre q (nerveEquiv.symm c)
    areNaturallyEquivalentOver_of_isPullback (IsPullback.of_hasPullback _ _) hq
      (U.isOver.1.trans U'.isOver.1.symm)
      (U.isTransportOf_orbit.equivalent hq U'.isTransportOf_orbit
        (areNaturallyEquivalentOver_of_isTransportOf hcol hq hr hcc hid U.isTransportOf_module
          U'.isTransportOf_module
            (CatTransfer.areNaturallyEquivalentOver_trans hr U.beside_colours
              (CatTransfer.areNaturallyEquivalentOver_symm hr U'.beside_colours))
            (U.module_equivalent.trans U'.module_equivalent.symm).comp_fibre_ι))
  exact equivalent_rightAdjoint U.isOver U'.isOver (h U' U)

end SatakeTheory.CoarseFunctor

end
