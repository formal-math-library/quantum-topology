/-
Contractions of covariant tensors along the edges of a graph with a bivector.
-/
import Canon.Lemmas.RozanskyWitten.TensorFields
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Contractions along edges

* `RozanskyWitten.contraction r π e s`: the contraction of tensors placed at the vertices of a
  graph, with the bivector `π` on every edge.
* `RozanskyWitten.contraction_tensorPullback`: it does not depend on the basis.
* `RozanskyWitten.dbarAt_contraction`: the product rule for `∂̄`.
-/

open scoped ContDiff Topology
open Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace RozanskyWitten

variable {m : ℕ} {H J ι : Type*} [Fintype H] [DecidableEq H] [Fintype J] [Fintype ι]

/-- The contraction of the tensors `t i`, placed at vertices with half-edges `s i`, with the matrix
`π` on each edge `e (j, 0), e (j, 1)`. -/
def contraction (r : ι → ℕ) (π : Matrix (Fin m) (Fin m) ℂ) (e : J × Fin 2 → H)
    (s : (i : ι) → Fin (r i) → H) :
    ContinuousMultilinearMap ℂ (fun i : ι => CovariantTensor (EuclideanSpace ℂ (Fin m)) (r i)) ℂ :=
  ∑ l : H → Fin m, (∏ j, π (l (e (j, 0))) (l (e (j, 1)))) •
    (ContinuousMultilinearMap.mkPiAlgebra ℂ ι ℂ).compContinuousLinearMap fun i =>
      ContinuousMultilinearMap.apply ℂ (fun _ : Fin (r i) => EuclideanSpace ℂ (Fin m)) ℂ
        fun q => EuclideanSpace.single (l (s i q)) (1 : ℂ)

theorem contraction_apply (r : ι → ℕ) (π : Matrix (Fin m) (Fin m) ℂ) (e : J × Fin 2 → H)
    (s : (i : ι) → Fin (r i) → H)
    (t : (i : ι) → CovariantTensor (EuclideanSpace ℂ (Fin m)) (r i)) :
    contraction r π e s t = ∑ l : H → Fin m, (∏ j, π (l (e (j, 0))) (l (e (j, 1)))) *
      ∏ i, t i fun q => EuclideanSpace.single (l (s i q)) (1 : ℂ) := by
  simp [contraction]

theorem euclidean_sum_single (v : EuclideanSpace ℂ (Fin m)) :
    ∑ a, v a • EuclideanSpace.single a (1 : ℂ) = v := by
  simpa using (EuclideanSpace.basisFun (Fin m) ℂ).sum_repr v

/-- The matrix of a linear map of coordinate space. -/
def coordMatrix (A : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a b => A (EuclideanSpace.single b 1) a

theorem coordMatrix_spec (A : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
    (b : Fin m) :
    A (EuclideanSpace.single b 1) =
      ∑ a, coordMatrix A a b • EuclideanSpace.single a (1 : ℂ) :=
  (euclidean_sum_single _).symm

/-- Pulling the tensors back is changing the bivector by the matrix of the map. -/
theorem contraction_tensorPullback (r : ι → ℕ) (π : Matrix (Fin m) (Fin m) ℂ)
    {e : J × Fin 2 → H} (he : Function.Bijective e) {s : (i : ι) → Fin (r i) → H}
    (hs : Function.Bijective fun p : Σ i, Fin (r i) => s p.1 p.2)
    (A : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
    (t : (i : ι) → CovariantTensor (EuclideanSpace ℂ (Fin m)) (r i)) :
    contraction r π e s (fun i => tensorPullback (r i) A (t i)) =
      contraction r (coordMatrix A * π * (coordMatrix A).transpose) e s t := by
  classical
  have hexp : ∀ l : H → Fin m,
      ∏ i, tensorPullback (r i) A (t i) (fun q => EuclideanSpace.single (l (s i q)) 1) =
        ∑ l' : H → Fin m, (∏ h, coordMatrix A (l' h) (l h)) *
          ∏ i, t i fun q => EuclideanSpace.single (l' (s i q)) 1 := by
    intro l
    have h1 : ∀ i, tensorPullback (r i) A (t i) (fun q => EuclideanSpace.single (l (s i q)) 1) =
        ∑ g : Fin (r i) → Fin m, (∏ q, coordMatrix A (g q) (l (s i q))) *
          t i fun q => EuclideanSpace.single (g q) 1 := fun i => by
      rw [tensorPullback_apply]
      simp only [coordMatrix_spec A]
      rw [ContinuousMultilinearMap.map_sum]
      exact Finset.sum_congr rfl fun g _ => by
        rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
    simp only [h1]
    rw [Fintype.prod_sum]
    let Φ : (H → Fin m) ≃ ((i : ι) → Fin (r i) → Fin m) :=
      ((Equiv.ofBijective _ hs).arrowCongr (Equiv.refl (Fin m))).symm.trans
        (Equiv.piCurry fun i (_ : Fin (r i)) => Fin m)
    rw [← Φ.sum_comp]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← (Equiv.ofBijective _ hs).prod_comp, Fintype.prod_sigma]
    rfl
  rw [contraction_apply, contraction_apply]
  simp only [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l' _ => ?_
  simp only [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  let χ : (H → Fin m) ≃ (J → Fin m × Fin m) :=
    (((Equiv.ofBijective e he).arrowCongr (Equiv.refl (Fin m))).symm.trans
      (Equiv.curry J (Fin 2) (Fin m))).trans
        (Equiv.arrowCongr (Equiv.refl J) (finTwoArrowEquiv (Fin m)))
  have hterm : ∀ l : H → Fin m,
      (∏ j, π (l (e (j, 0))) (l (e (j, 1)))) * ∏ h, coordMatrix A (l' h) (l h) =
        ∏ j, π (χ l j).1 (χ l j).2 * (coordMatrix A (l' (e (j, 0))) (χ l j).1 *
          coordMatrix A (l' (e (j, 1))) (χ l j).2) := fun l => by
    rw [← (Equiv.ofBijective e he).prod_comp, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [χ, Fin.prod_univ_two]
  simp only [hterm]
  rw [χ.sum_comp (fun f : J → Fin m × Fin m => ∏ j, π (f j).1 (f j).2 *
    (coordMatrix A (l' (e (j, 0))) (f j).1 * coordMatrix A (l' (e (j, 1))) (f j).2)),
    ← Fintype.prod_sum fun j (p : Fin m × Fin m) => π p.1 p.2 *
      (coordMatrix A (l' (e (j, 0))) p.1 * coordMatrix A (l' (e (j, 1))) p.2)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Fintype.sum_prod_type, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- The contraction is holomorphic in the bivector and the tensors. -/
theorem contDiff_contraction (r : ι → ℕ) (e : J × Fin 2 → H) (s : (i : ι) → Fin (r i) → H) :
    ContDiff ℂ ω fun p : (Fin m → Fin m → ℂ) ×
        ((i : ι) → CovariantTensor (EuclideanSpace ℂ (Fin m)) (r i)) =>
      contraction r (Matrix.of p.1) e s p.2 := by
  simp only [contraction_apply, Matrix.of_apply]
  refine ContDiff.sum fun l _ => ((contDiff_prod fun j _ => ?_).mul (contDiff_prod fun i _ => ?_))
  · exact (contDiff_apply_apply ℂ ℂ (l (e (j, 0))) (l (e (j, 1)))).comp contDiff_fst
  · exact (ContinuousMultilinearMap.apply ℂ (fun _ : Fin (r i) => EuclideanSpace ℂ (Fin m)) ℂ
      fun q => EuclideanSpace.single (l (s i q)) (1 : ℂ)).contDiff.comp
        ((ContinuousLinearMap.proj (R := ℂ)
          (φ := fun j => CovariantTensor (EuclideanSpace ℂ (Fin m)) (r j)) i).contDiff.comp
            contDiff_snd)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E}

/-- The product rule for `∂̄` of a contraction with a holomorphic bivector. -/
theorem dbarAt_contraction [DecidableEq ι] (r : ι → ℕ) (e : J × Fin 2 → H)
    (s : (i : ι) → Fin (r i) → H) {π : E → Fin m → Fin m → ℂ}
    {t : E → (i : ι) → CovariantTensor (EuclideanSpace ℂ (Fin m)) (r i)}
    (hπ : DifferentiableAt ℂ π z) (ht : DifferentiableAt ℝ t z) (u : E) :
    dbarAt (fun y => contraction r (Matrix.of (π y)) e s (t y)) z u =
      ∑ i, contraction r (Matrix.of (π z)) e s (Function.update (t z) i (dbarAt t z u i)) := by
  have hΨ := ((contDiff_contraction (m := m) r e s).differentiable (by simp)) (π z, t z)
  have h1 := dbarAt_comp_left (f := fun y => (π y, t y)) hΨ ((hπ.restrictScalars ℝ).prodMk ht) u
  rw [dbarAt_prodMk (hπ.restrictScalars ℝ) ht, dbarAt_eq_zero hπ] at h1
  refine h1.trans ?_
  have h2 : HasFDerivAt (fun τ => contraction r (Matrix.of (π z)) e s τ)
      ((fderiv ℂ (fun p : (Fin m → Fin m → ℂ) ×
          ((i : ι) → CovariantTensor (EuclideanSpace ℂ (Fin m)) (r i)) =>
        contraction r (Matrix.of p.1) e s p.2) (π z, t z)).comp (ContinuousLinearMap.inr ℂ _ _))
      (t z) :=
    hΨ.hasFDerivAt.comp (t z) (hasFDerivAt_prodMk_right (π z) (t z))
  have h3 := DFunLike.congr_fun
    (h2.unique ((contraction r (Matrix.of (π z)) e s).hasFDerivAt (t z))) (dbarAt t z u)
  simpa using h3

end RozanskyWitten

end
