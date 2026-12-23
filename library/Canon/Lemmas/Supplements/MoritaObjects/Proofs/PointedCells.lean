/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.PointedMorita.Pointings
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialModels
import Canon.Lemmas.Supplements.MoritaObjects.AlgebraCuts
import Canon.Lemmas.Supplements.MoritaObjects.ChainStart
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.ForgetFibration
import Canon.TangleGeneral.Values.Proofs.FibrewiseContractible

/-!
# Degenerate cells of algebras have one pointing

The points of a composite algebra in pointed spaces are determined by the point of its value at the
whole shape.  For a degenerate cell this value lies over the pointed set without other points, where
it has one pointing up to contractible choice.  So forgetting points is a weak equivalence of
degenerate cells.

## Main results

* `Supplements.keepsLifts_shapeValue`: lifts of composites are lifts of their values at the whole
  shape.
* `Supplements.MoritaPair.isWeakEquivalence_forgetCells`: forgetting points is a weak equivalence
  of degenerate cells.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat InfinityCat

namespace InfinityCat

variable {V V' X X' B B' : SSet.{u}} {e : X' ⟶ X} {q' : X' ⟶ B'} {q : X ⟶ B} {b : B' ⟶ B}

/-- In a square that keeps lifts a fibre of the left side is contractible if the fibre of the right
side over its image is. -/
theorem KeepsLifts.isWeakEquivalence_toUnit_pullback (h : KeepsLifts e q' q b) {t : B' _⦋0⦌}
    {y : B _⦋0⦌} (hy : b.app _ t = y)
    (hq : IsWeakEquivalence (toUnit (pullback q (SSet.const y : (Δ[0] : SSet.{u}) ⟶ B)))) :
    IsWeakEquivalence (toUnit (pullback q' (SSet.const t : (Δ[0] : SSet.{u}) ⟶ B'))) := by
  subst hy
  exact (isWeakEquivalence_toUnit_iff
    (isWeakEquivalence_of_isIso (mapOver.pointIso q' t).hom)).1 ((isWeakEquivalence_toUnit_iff
      (h.isWeakEquivalence (SSet.const_comp t b))).2 ((isWeakEquivalence_toUnit_iff
        (isWeakEquivalence_of_isIso (mapOver.pointIso q _).hom)).2 hq))

variable {p : V ⟶ NFin.{u}} {p' : V' ⟶ NFin.{u}} {U : V' ⟶ V}

/-- The pointings of an object over the pointed set without other points are contractible. -/
theorem IsPointedObjects.isWeakEquivalence_toUnit_pullback (hU : IsPointedObjects p p' U)
    (hp : IsSymmetricMonoidal p) {y : V _⦋0⦌} (hy : p.app _ y = NFin.pt 0) :
    IsWeakEquivalence (toUnit (pullback U (SSet.const y : (Δ[0] : SSet.{u}) ⟶ V))) := by
  let y' : (fibre p (NFin.pt 0) : SSet.{u}) _⦋0⦌ := ⟨y, (vertex_mem_fibre_iff _ _ _).2 hy⟩
  have sq : IsPullback (pullback.fst U (SSet.const y : (Δ[0] : SSet.{u}) ⟶ V)) (pullback.snd _ _) U
      (SSet.const y' ≫ (fibre p (NFin.pt 0)).ι) := .of_hasPullback _ _
  have ht := MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
    (sq.of_right' (LeftLocalization.isPullback_fromPreimage U (fibre p (NFin.pt 0))))
    (hU.trivialFibrations_fromPreimage hp)
  exact (isWeakEquivalence_toUnit_iff (isWeakEquivalence_of_rlp_monomorphisms ht)).2
    isWeakEquivalence_toUnit_stdSimplex_zero

/-- If the lifts along a map are pointings over the pointed set without other points, its fibres are
contractible. -/
theorem KeepsLifts.isWeakEquivalence_toUnit_pullback_of_isPointedObjects {e : X' ⟶ V'} {b : B' ⟶ V}
    (h : KeepsLifts e q' U b) (hU : IsPointedObjects p p' U) (hp : IsSymmetricMonoidal p)
    (hb : b ≫ p = SSet.const (NFin.pt 0)) (t : B' _⦋0⦌) :
    IsWeakEquivalence (toUnit (pullback q' (SSet.const t : (Δ[0] : SSet.{u}) ⟶ B'))) :=
  h.isWeakEquivalence_toUnit_pullback rfl (hU.isWeakEquivalence_toUnit_pullback hp
    (ConcreteCategory.congr_hom (NatTrans.congr_app hb _) t))

end InfinityCat

namespace Supplements

variable {n : ℕ}

/-- The value at the whole shape of the first algebra of a chain. -/
noncomputable def shapeValue (V : SSet.{u}) (K : Fin (n + 1) → SimplexCategory) :
    ((gammaAmbient V n).obj (1 : ℕ)).obj (op K) ⟶ V :=
  SSet.evalAt _ (firstMember n K) ≫
    SSet.evalAt _ (nerveEquiv.symm (op (Over.mk (𝟙 (DeltaN.of.{u} ((initFunctor n).obj K)))))) ≫
      fst _ _ ≫ SSet.evalAt _ (nerveEquiv.symm (Under.mk (𝟙 _)))

/-- Lifts of composites along a left fibration are lifts of their values at the whole shape. -/
theorem keepsLifts_shapeValue {V V' : SSet.{u}} {U : V' ⟶ V} (hU : SSet.leftFibrations U)
    (K : Fin (n + 1) → SimplexCategory) :
    KeepsLifts (shapeValue V' K) (((gammaAmbientMap U n).app (1 : ℕ)).app (op K)) U
      (shapeValue V K) := by
  have h₁ := SSet.leftFibrations_ihom_map hU (gammaUnder.{u}.obj (op (1 : ℕ)))
  have h₂ := FoundationalLemmas.SigmaInfinity.leftFibrations_whiskerRight h₁ (NDelta.{u} n)
  have h₃ := SSet.leftFibrations_ihom_map h₂ (NDelta.over.{u} ((initFunctor n).obj K))
  refine (KeepsLifts.evalAt h₃ _ (leftAnodyne_vertexZero _)).comp ((KeepsLifts.evalAt h₂ _ ?_).comp
    ((KeepsLifts.of_isPullback ?_).comp (KeepsLifts.evalAt hU _ ?_)))
  · exact (SSet.yonedaEquiv_symm_zero _).symm ▸ sectionArrows.leftAnodyne_vertex_of_isInitial
      (initialOpOfTerminal Over.mkIdTerminal)
  · exact _root_.InfinityCat.isPullback_fst_whiskerRight _ _
  · exact (SSet.yonedaEquiv_symm_zero _).symm ▸ sectionArrows.leftAnodyne_vertex_of_isInitial
      Under.mkIdInitial

namespace MoritaPair

variable (P : MoritaPair n)

/-- Forgetting points is a weak equivalence of composite algebras whose shape is degenerate. -/
theorem isWeakEquivalence_forget (hn : 1 ≤ n) {K : Fin (n + 1) → SimplexCategory} {i : Fin n}
    (hi : (initFunctor n).obj K i = ⦋0⦌) :
    IsWeakEquivalence ((P.forget.app (1 : ℕ)).app (op K)) := by
  have h := (KeepsLifts.of_isPullback (P.isPullback_forget hn (1 : ℕ) (op K))).comp
    (keepsLifts_shapeValue
      (SatakeTheory.ClassifiedFibration.leftFibrations_proj SpacesTimes.memberProduct.{0}) K)
  have := P.fibration_forget hn (1 : ℕ) (op K)
  have := P.kanComplex_plain (1 : ℕ) (op K)
  have hb : ((P.plainι.app (1 : ℕ)).app (op K) ≫ shapeValue _ K) ≫ SpacesTimes.proj.{0} =
      SSet.const (NFin.pt 0) :=
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (Category.assoc _ _ _))))))).trans
          (P.isEmbedding_plainι.comp_value_comp_eq_pt_zero hi (firstMember n K))
  exact TangleGeneral.isWeakEquivalence_of_contractible_fibres _ fun x => ⟨x, rfl,
    h.isWeakEquivalence_toUnit_pullback_of_isPointedObjects
      SpacesTimes.isPointedObjects_memberProduct SpacesTimes.isSymmetricMonoidal_proj hb x⟩

/-- **Forgetting points is a weak equivalence of degenerate cells.** -/
theorem isWeakEquivalence_forgetCells (hn : 1 ≤ n) {K : Fin n → SimplexCategory} {i : Fin n}
    (hi : K i = ⦋0⦌) : IsWeakEquivalence (P.forgetCells.app (op K)) :=
  P.isWeakEquivalence_forget hn (i := i) ((congrFun
    (Functor.congr_obj (appendZeroFunctor_comp_initFunctor n) K) i).trans hi)

end MoritaPair

end Supplements
