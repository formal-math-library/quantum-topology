/-
Functions on two symplectic planes that `SL₂` fixes.
-/
import Canon.Lemmas.Supplements.Hamiltonian.ClosedVariety
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.SlTwoPlane
import Canon.Lemmas.Unicity.Density
import Mathlib.Topology.Algebra.MvPolynomial
import Canon.Lemmas.Hamiltonian.SlTwoPlane

/-!
# Invariant functions on two planes

The moment map of `SL₂` on two symplectic planes vanishes at the pairs `(x, y)` with `y = ± i x`.  A
function that `SL₂` fixes is constant there.

## Main definitions

* `Supplements.Hamiltonian.slPlaneVariety`: the symplectic plane under `SL₂`.
* `Supplements.Hamiltonian.pointVariety`: the point.

## Main results

* `Supplements.Hamiltonian.sub_mem_radical_twoPlaneIdeal`: invariant functions are constant where
  the moment map vanishes.
-/

noncomputable section

open TensorProduct HopfAlgebra MvPolynomial HamiltonianWitness PoissonPlane
open FurtherTheorems.MooreTachikawa GarsideBaxter.MooreTachikawa

namespace Supplements.Hamiltonian

/-- The value of a function on two planes at a pair of vectors. -/
abbrev twoPlaneValue (x y : Fin 2 → ℂ) : Plane ℂ ⊗[ℂ] Plane ℂ →ₐ[ℂ] ℂ :=
  Algebra.TensorProduct.productMap (aeval x) (aeval y)

/-- Every complex point of two planes is a pair of vectors. -/
theorem eq_twoPlaneValue (f : Plane ℂ ⊗[ℂ] Plane ℂ →ₐ[ℂ] ℂ) :
    f = twoPlaneValue (fun i ↦ f (X i ⊗ₜ 1)) fun i ↦ f (1 ⊗ₜ X i) :=
  Algebra.TensorProduct.ext (MvPolynomial.algHom_ext fun i ↦ by simp)
    (MvPolynomial.algHom_ext fun i ↦ by simp)

/-- A point of `SL₂` moves both vectors. -/
theorem twoPlaneValue_map (g : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ) (x y : Fin 2 → ℂ)
    (z : Plane ℂ ⊗[ℂ] Plane ℂ) :
    twoPlaneValue x y (Algebra.TensorProduct.map (slPlaneAct g) (slPlaneAct g) z) =
      twoPlaneValue ((g.mapMatrix (SpecialLinearFunctions.generic ℂ 2)).adjugate.mulVec x)
        ((g.mapMatrix (SpecialLinearFunctions.generic ℂ 2)).adjugate.mulVec y) z := by
  refine (DFunLike.congr_fun (eq_twoPlaneValue ((twoPlaneValue x y).comp
    (Algebra.TensorProduct.map (slPlaneAct g) (slPlaneAct g)))) z).trans ?_
  congr 2
  all_goals
    funext i
    simp [slPlaneAct_X, Matrix.mulVec, dotProduct]

/-- The values depend continuously on the vectors. -/
theorem continuous_twoPlaneValue (z : Plane ℂ ⊗[ℂ] Plane ℂ) :
    Continuous fun v : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ twoPlaneValue v.1 v.2 z := by
  induction z with
  | zero => simp [continuous_const]
  | add z w hz hw => exact (hz.add hw).congr fun _ ↦ (map_add _ z w).symm
  | tmul p q =>
    exact ((continuous_eval p).comp continuous_fst).mul ((continuous_eval q).comp continuous_snd)

/-- A matrix with determinant one scales two vectors on one line. -/
theorem exists_adjugate_mulVec_eq_smul {x y : Fin 2 → ℂ} (h : x 0 * y 1 = x 1 * y 0)
    (h0 : x 0 = 0 → y 0 = 0) {s : ℂ} (hs : s ≠ 0) : ∃ N : Matrix (Fin 2) (Fin 2) ℂ,
      N.det = 1 ∧ N.adjugate.mulVec x = s • x ∧ N.adjugate.mulVec y = s • y := by
  by_cases hx : x 0 = 0
  · refine ⟨!![s, 0; 0, s⁻¹], by simp [hs], ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp [Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, hx, h0 hx]
  · refine ⟨!![s⁻¹, 0; x 1 / x 0 * (s⁻¹ - s), s], by simp [hs], ?_, ?_⟩ <;> ext i <;>
      fin_cases i <;> simp [Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct] <;> field_simp
    · ring
    · linear_combination (1 - s ^ 2) * h

/-- A function on two planes that `SL₂` fixes is constant where the moment map vanishes. -/
theorem sub_mem_radical_twoPlaneIdeal {z : Plane ℂ ⊗[ℂ] Plane ℂ}
    (hz : ∀ g, Algebra.TensorProduct.map (slPlaneAct g) (slPlaneAct g) z = z) :
    z - algebraMap ℂ _ (twoPlaneValue 0 0 z) ∈ twoPlaneIdeal.radical := by
  have : Algebra.FiniteType ℂ (Plane ℂ ⊗[ℂ] Plane ℂ) :=
    .trans (S := Plane ℂ) inferInstance inferInstance
  have hJ : IsJacobsonRing (Plane ℂ ⊗[ℂ] Plane ℂ) := isJacobsonRing_of_finiteType (A := ℂ)
  rw [← IsJacobsonRing.out hJ (Ideal.radical_isRadical _)]
  refine Ideal.mem_sInf.2 fun {M} ⟨hI, hM⟩ ↦ ?_
  obtain ⟨χ, rfl⟩ := Unicity.exists_algHom_ker_eq (k := ℂ) M
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes, sub_eq_zero]
  replace hI := Ideal.le_radical.trans hI
  have hd : χ twoPlaneDet = 0 :=
    eq_zero_of_pow_eq_zero ((map_pow ..).symm.trans (hI twoPlaneDet_sq_mem))
  have h0 : χ ((X 0 ^ 2) ⊗ₜ 1 + 1 ⊗ₜ (X 0 ^ 2)) = 0 := by
    refine hI (Ideal.subset_span ⟨(-2 : ℂ) • SlTwo.tangentF, congrArg (fun p : Plane ℂ ↦
      p ⊗ₜ 1 + 1 ⊗ₜ p) (?_ : (2 : ℂ)⁻¹ • quadraticForm (SlTwo.mat _) = _)⟩)
    simp [SlTwo.mat_f, quadraticForm_apply]
  rw [eq_twoPlaneValue χ] at hd h0 ⊢
  generalize (fun i ↦ χ (X i ⊗ₜ 1)) = x at hd h0 ⊢
  generalize (fun i ↦ χ (1 ⊗ₜ X i)) = y at hd h0 ⊢
  have h := Continuous.ext_on (dense_compl_singleton (0 : ℂ)) ((continuous_twoPlaneValue z).comp
    (continuous_id.smul (continuous_const (y := (x, y))))) (continuous_const
      (y := twoPlaneValue x y z)) fun s hs ↦ by
        obtain ⟨N, hN, hx, hy⟩ := exists_adjugate_mulVec_eq_smul
          (by simpa [twoPlaneDet, sub_eq_zero] using hd) (fun h ↦ by simpa [h] using h0) hs
        have := twoPlaneValue_map (SpecialLinearFunctions.lift N hN) x y z
        rw [hz, show AlgHom.mapMatrix _ _ = N from
          Matrix.ext (SpecialLinearFunctions.lift_entry N hN), hx, hy] at this
        exact this.symm
  simpa using (congrFun h 0).symm

/-- A function vanishes at the origin if it vanishes where the moment map does. -/
theorem twoPlaneValue_zero_of_mem {z : Plane ℂ ⊗[ℂ] Plane ℂ} (hz : z ∈ twoPlaneIdeal.radical) :
    twoPlaneValue 0 0 z = 0 := by
  obtain ⟨n, hn⟩ := hz
  refine eq_zero_of_pow_eq_zero (n := n) ((map_pow ..).symm.trans
    ((Ideal.span_le.2 ?_ : twoPlaneIdeal ≤ RingHom.ker (twoPlaneValue 0 0)) hn))
  rintro _ ⟨η, rfl⟩
  have h : constantCoeff (slPlaneAction.comoment η) = 0 :=
    (mem_radical_span_slPlaneComoment _).1 (Ideal.le_radical (Ideal.subset_span ⟨η, rfl⟩))
  exact (map_add _ _ _).trans (by simp [h])

/-- Scaling the planes does not change the value at the origin. -/
theorem twoPlaneValue_zero_weightAct (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ)
    (z : Plane ℂ ⊗[ℂ] Plane ℂ) :
    twoPlaneValue 0 0 (Algebra.TensorProduct.map (weightAct (planeWeight 1 1) t)
      (weightAct (planeWeight 1 1) t) z) = twoPlaneValue 0 0 z := by
  refine (DFunLike.congr_fun (eq_twoPlaneValue ((twoPlaneValue 0 0).comp
    (Algebra.TensorProduct.map (weightAct (planeWeight 1 1) t)
      (weightAct (planeWeight 1 1) t)))) z).trans ?_
  congr 2
  all_goals
    funext i
    simp [weightAct_X]

/-- The symplectic plane under `SL₂`, its coordinates scaled with weight one. -/
def slPlaneVariety :
    HamiltonianAlgebra (fun _ : Unit ↦ ComplexAlgebraicGroup.specialLinear 2) True where
  carrier := Plane ℂ
  poisson := planePoisson
  action _ := slPlaneAction
  act_comm i j h := absurd (Subsingleton.elim i j) h
  act_comoment i j h := absurd (Subsingleton.elim i j) h
  isSymplectic _ := isHolomorphicSymplecticVariety_plane
  scaling _ := planeScaling 1 1 rfl
  scale_act _ _ t g p := by
    rw [planeScaling_act, planeScaling_act]
    exact weightAct_slPlaneAction t g p
  scale_comoment _ _ t ξ := by
    rw [planeScaling_act]
    exact weightAct_slPlaneComoment t ξ

/-- The point, on which no copy of `G` acts. -/
def pointVariety (G : ComplexAlgebraicGroup) : HamiltonianAlgebra (fun _ : Empty ↦ G) True :=
  { onePoint fun _ ↦ G with
    isSymplectic := closedPoint.isSymplectic
    scaling := fun _ ↦ trivialScaling ℂ
    scale_act := fun _ ↦ isEmptyElim
    scale_comoment := fun _ ↦ isEmptyElim }

end Supplements.Hamiltonian

end
