import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.Crystals
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.EulerVectors
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.VerticalCovectors
import Canon.Lemmas.SatakeTheory.VacuumChart.SplitKoszul

/-!
# Restriction to an affine space in a chart with a dual frame

If a chart around an affine space has a dual frame the twisted restriction of the modules of a
crystal to the affine space is concentrated in one degree.

## Main result

* `SatakeTheory.CoarseFunctor.Joint.exactAt_sliceKoszul_iff`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack TensorProduct
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.MainEquivalence (IsCovectorOf)
open scoped ModuleCat

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] TensorProduct.Algebra.module

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} (hX : X.HasFibreProducts) {a : X.obj} {n : ℕ} {S : SliceChart X a n}
  {c : Fin n → k} (hc : ∀ i, S.weight i ≠ 1 → c i = 0) {I : Finset (Fin n)}
  {v : Fin n → Derivation k (X.p.obj S.point) (X.p.obj S.point)} (hv : S.IsDualFrame c I v)
  {F : StableHomotopy (isStableCategory_qcoh X.deRham)} {K : Type u} [CommRing K]
  [IsNoetherianRing K] [Algebra k K] (α : K →ₐ[k] End F)
  (hα : ∀ ⦃x : X.obj⦄ (ξ : Covector x), IsCovectorOf α ξ → ∀ g : S.point ⟶ x,
    (∀ l, S.weight l ≤ 0 → (X.p.map g).hom (S.coordinates.coord l) = 0) →
    (∀ l, 0 < S.weight l → ξ.coordinates S.coordinates g l = algebraMap k _ (c l)) →
    (∀ l ∈ I, S.weight l ≤ 0 → ξ.coordinates S.coordinates g l = 0) → ∀ l,
      (X.p.map g).hom (S.coordinates.coord l) = 0 ∧
        (S.weight l ≤ 0 → ξ.coordinates S.coordinates g l = 0)) (i : ℤ)

include hX hα

/-- The covectors of the modules of the crystal have the property of those of the crystal. -/
private theorem eq_zero_of_isCharacteristic {L : Type u} [Field L]
    {q : K ⊗[k] X.p.obj S.point →+* L} {η : Fin n → L} (h : haveI := S.smooth
      S.coordinates.IsCharacteristic (chartAction α S.coordinates i) q η)
    (hx : ∀ l, S.weight l ≤ 0 → q (1 ⊗ₜ S.coordinates.coord l) = 0)
    (hη : ∀ l, 0 < S.weight l → η l = q (algebraMap k _ (c l)))
    (hθ : ∀ l ∈ I, S.weight l ≤ 0 → η l = 0) (l : Fin n) :
    q (1 ⊗ₜ S.coordinates.coord l) = 0 ∧ (S.weight l ≤ 0 → η l = 0) := by
  have := S.smooth
  revert l
  let τ := algebraMap L (AlgebraicClosure L)
  obtain ⟨x, _, χ, ξ, g, e, hξ, hξη, hg⟩ := exists_covector_of_isCharacteristic α hX
    S.hasInfinitesimalLifting S.coordinates
      ((S.coordinates.isCharacteristic_comp_iff _ τ.injective q η).2 h)
  have hx' : IsField (X.p.obj x) := e.symm.toMulEquiv.isField (Field.toIsField _)
  have hξ' : IsCovectorOf α ξ :=
    ⟨hx', letI := hx'.toField; IsAlgClosed.of_ringEquiv _ _ e, χ, hξ⟩
  have key := hα ξ hξ' g (fun l hl => ?_) (fun l hl => ?_) fun l hl hl' => ?_
  · refine fun l => ⟨?_, fun hl => ?_⟩
    · have h1 := (hg _).symm.trans (key l).1
      exact τ.injective (e.injective (h1.trans (by simp)))
    · have h1 := (congrFun hξη l).symm.trans ((key l).2 hl)
      exact τ.injective (e.injective (h1.trans (by simp)))
  · refine (hg _).trans ?_
    change e (τ (q _)) = 0
    rw [hx l hl, map_zero, map_zero]
  · refine (congrFun hξη l).trans ?_
    change e (τ (η l)) = _
    rw [hη l hl, ← (X.p.map g).hom.commutes]
    refine Eq.trans ?_ (hg _).symm
    exact congrArg (fun y => e (τ (q y)))
      ((Algebra.TensorProduct.includeRight : _ →ₐ[k] K ⊗[k] X.p.obj S.point).commutes (c l)).symm
  · refine (congrFun hξη l).trans ?_
    change e (τ (η l)) = 0
    rw [hθ l hl hl', map_zero, map_zero]

include hv

/-- **The twisted restriction of a crystal to the affine space is concentrated in one degree**, and
zero there if and only if it has no vacuum covector, provided that its vacuum covectors on the
affine space that vanish along the dual frame are at the origin and vanish in all weights that are
not positive. -/
theorem exactAt_sliceKoszul_iff (m : ℤ) :
    haveI := S.smooth
    (S.sliceKoszul hc ((chartCohomology S.point i).obj F)).ExactAt m ↔
      m ≠ -(I.filter fun l => S.weight l ≤ 0).card ∨
        ∀ (L : Type u) [Field L] (q : K ⊗[k] X.p.obj S.point →+* L) (η : Fin n → L),
          S.coordinates.IsCharacteristic (chartAction α S.coordinates i) q η →
            ∃ l, if 0 < S.weight l then η l ≠ q (algebraMap k _ (c l)) else
              q (1 ⊗ₜ S.coordinates.coord l) ≠ 0 :=
  have := S.smooth
  (hv.exactAt_sliceKoszul_iff hc (chartAction α S.coordinates i) (closure_eigenvectors S hc F i)
    (fun _ _ _ _ h i hi => sum_eq_zero_of_isVertical α hX S.hasInfinitesimalLifting S.coordinates h
      (hv.isVertical i hi)) fun _ _ _ _ => eq_zero_of_isCharacteristic hX α hα i).1 m

/-- **The cohomology of the restriction** is finitely generated over the algebra that acts on the
crystal if the module on the chart is finitely generated over the operators and this algebra. -/
theorem isFiniteAt_toEnd (h : haveI := S.smooth
      letI := ModuleCat.actionModule (chartAction α S.coordinates i)
      haveI := ModuleCat.isScalarTower_actionModule (chartAction α S.coordinates i)
      haveI := ModuleCat.smulCommClass_actionModule (chartAction α S.coordinates i)
      Module.Finite (K ⊗[k] differentialOperators k (X.p.obj S.point))
        ((chartCohomology S.point i).obj F)) :
    haveI := S.smooth
    Koszul.IsFiniteAt (fun r => (chartAction α S.coordinates i r).hom)
      ((S.weightedCoordinates hc).toEnd ((chartCohomology S.point i).obj F)) Finset.univ
        (I.filter fun l => S.weight l ≤ 0)ᶜ.card :=
  have := S.smooth
  (hv.exactAt_sliceKoszul_iff hc (chartAction α S.coordinates i) (closure_eigenvectors S hc F i)
    (fun _ _ _ _ h i hi => sum_eq_zero_of_isVertical α hX S.hasInfinitesimalLifting S.coordinates h
      (hv.isVertical i hi)) fun _ _ _ _ => eq_zero_of_isCharacteristic hX α hα i).2 h

end SatakeTheory.CoarseFunctor.Joint

end
