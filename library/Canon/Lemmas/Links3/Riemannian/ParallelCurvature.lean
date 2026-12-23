/-
The curvature tensor of a metric of constant curvature is parallel.
-/
import Canon.Lemmas.Links3.Riemannian.CovariantDerivative
import Canon.Published3.Riemannian.RiemannTensor

/-!
# Parallel curvature

* `Published3.Riemannian.ParallelCurvature.covariantDerivative_riemannTensor`: the curvature tensor
  of a metric of constant curvature has the covariant derivative zero.
* `Published3.Riemannian.ParallelCurvature.iteratedCovariantDerivative_riemannTensor`: so have all
  its derivatives.
-/

open Riemannian (IsMetricOn christoffel sectionalCurvature)

namespace Published3.Riemannian.ParallelCurvature

variable {n : ℕ}
  {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {U : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)} {κ : ℝ}

/-- The curvature tensor of a metric of constant curvature is parallel. -/
theorem covariantDerivative_riemannTensor (hg : IsMetricOn g U) (hy : y ∈ U)
    (hκ : ∀ z ∈ U, ∀ u v, LinearIndependent ℝ ![u, v] → sectionalCurvature g z u v = κ)
    (I : Fin 5 → Fin n) : covariantDerivative g (riemannTensor g) I y = 0 := by
  have hR : ∀ z ∈ U, ∀ J : Fin 4 → Fin n, riemannTensor g J z =
      κ * (g z (EuclideanSpace.single (J 1) 1) (EuclideanSpace.single (J 2) 1) *
          g z (EuclideanSpace.single (J 0) 1) (EuclideanSpace.single (J 3) 1) -
        g z (EuclideanSpace.single (J 0) 1) (EuclideanSpace.single (J 2) 1) *
          g z (EuclideanSpace.single (J 1) 1) (EuclideanSpace.single (J 3) 1)) := fun z hz J => by
    simp [riemannTensor, hg.curvature_eq_of_sectionalCurvature_eq hz (hκ z hz)]
  have hd : DifferentiableAt ℝ g y := (hg.contDiffAt hy).differentiableAt (by simp)
  have hG : ∀ u v, DifferentiableAt ℝ (fun z => g z u v) y := fun u v =>
    (hd.clm_apply (differentiableAt_const u)).clm_apply (differentiableAt_const v)
  have hc : ∀ w u v, fderiv ℝ (fun z => g z u v) y w =
      g y (christoffel g y w u) v + g y u (christoffel g y w v) := fun w u v => by
    rw [_root_.Riemannian.fderiv_bilin_apply hd,
      _root_.Riemannian.fderiv_eq_christoffel hg.symm (hg.isInvertible hy)]
  obtain ⟨a, J, rfl⟩ : ∃ a J, I = Fin.cons a J := ⟨I 0, Fin.tail I, (Fin.cons_self_tail I).symm⟩
  set e : Fin 4 → EuclideanSpace ℝ (Fin n) := fun s => EuclideanSpace.single (J s) 1
  have hD : fderiv ℝ (riemannTensor g J) y (EuclideanSpace.single a 1) =
      κ * (g y (e 1) (e 2) * (fderiv ℝ (fun z => g z (e 0) (e 3)) y (EuclideanSpace.single a 1)) +
          g y (e 0) (e 3) * (fderiv ℝ (fun z => g z (e 1) (e 2)) y (EuclideanSpace.single a 1)) -
        (g y (e 0) (e 2) * (fderiv ℝ (fun z => g z (e 1) (e 3)) y (EuclideanSpace.single a 1)) +
          g y (e 1) (e 3) *
            (fderiv ℝ (fun z => g z (e 0) (e 2)) y (EuclideanSpace.single a 1)))) := by
    have hn : riemannTensor g J =ᶠ[nhds y] _ :=
      Filter.eventually_of_mem (hg.isOpen.mem_nhds hy) fun z hz => hR z hz J
    rw [hn.fderiv_eq]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L (EuclideanSpace.single a 1))
      ((((hG (e 1) (e 2)).hasFDerivAt.mul (hG (e 0) (e 3)).hasFDerivAt).sub
        ((hG (e 0) (e 2)).hasFDerivAt.mul (hG (e 1) (e 3)).hasFDerivAt)).const_mul κ).fderiv
  have hm : ∀ (w v : EuclideanSpace ℝ (Fin n)), ∑ k, w k * g y (EuclideanSpace.single k 1) v =
      g y w v := fun w v => by
    conv_rhs => rw [← CovariantTensor.sum_smul_single w]
    simp
  have hS : ∀ (w u v : EuclideanSpace ℝ (Fin n)) (A B : ℝ), κ * (A * g y w u - B * g y w v) =
      ∑ k, w k * (κ * (A * g y (EuclideanSpace.single k 1) u -
        B * g y (EuclideanSpace.single k 1) v)) := fun w u v A B => by
    rw [← hm w u, ← hm w v, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  set Γ : Fin 4 → EuclideanSpace ℝ (Fin n) :=
    fun s => christoffel g y (EuclideanSpace.single a 1) (e s)
  have h0 : ∑ k, Γ 0 k * riemannTensor g (Function.update J 0 k) y =
      κ * (g y (e 1) (e 2) * g y (Γ 0) (e 3) - g y (e 1) (e 3) * g y (Γ 0) (e 2)) := by
    rw [hS]
    refine Finset.sum_congr rfl fun k _ => congrArg _ ((hR y hy _).trans (congrArg (κ * ·) ?_))
    simp [e, mul_comm]
  have h1 : ∑ k, Γ 1 k * riemannTensor g (Function.update J 1 k) y =
      κ * (g y (e 0) (e 3) * g y (Γ 1) (e 2) - g y (e 0) (e 2) * g y (Γ 1) (e 3)) := by
    rw [hS]
    refine Finset.sum_congr rfl fun k _ => congrArg _ ((hR y hy _).trans (congrArg (κ * ·) ?_))
    simp [e, mul_comm]
  have h2 : ∑ k, Γ 2 k * riemannTensor g (Function.update J 2 k) y =
      κ * (g y (e 0) (e 3) * g y (e 1) (Γ 2) - g y (e 1) (e 3) * g y (e 0) (Γ 2)) := by
    rw [hg.symm y _ (Γ 2), hg.symm y _ (Γ 2), hS]
    refine Finset.sum_congr rfl fun k _ => congrArg _ ((hR y hy _).trans (congrArg (κ * ·) ?_))
    simp [e, mul_comm, hg.symm y (EuclideanSpace.single k 1)]
  have h3 : ∑ k, Γ 3 k * riemannTensor g (Function.update J 3 k) y =
      κ * (g y (e 1) (e 2) * g y (e 0) (Γ 3) - g y (e 0) (e 2) * g y (e 1) (Γ 3)) := by
    rw [hg.symm y _ (Γ 3), hg.symm y _ (Γ 3), hS]
    refine Finset.sum_congr rfl fun k _ => congrArg _ ((hR y hy _).trans (congrArg (κ * ·) ?_))
    simp [e, mul_comm, hg.symm y (EuclideanSpace.single k 1)]
  simp only [covariantDerivative, Fin.cons_zero, Fin.tail_cons]
  rw [hD, Fin.sum_univ_four, h0, h1, h2, h3, hc, hc, hc, hc]
  ring

/-- The covariant derivative of a tensor field that vanishes on an open set vanishes there. -/
theorem covariantDerivative_eq_zero {m : ℕ} {S : CovariantTensor n m} (hU : IsOpen U)
    (hS : ∀ z ∈ U, ∀ I, S I z = 0) (hy : y ∈ U) (I : Fin (m + 1) → Fin n) :
    covariantDerivative g S I y = 0 := by
  have h : S (Fin.tail I) =ᶠ[nhds y] fun _ => 0 :=
    Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => hS z hz _
  simp [covariantDerivative, h.fderiv_eq, hS y hy]

/-- All covariant derivatives of the curvature tensor of a metric of constant curvature vanish. -/
theorem iteratedCovariantDerivative_riemannTensor (hg : IsMetricOn g U)
    (hκ : ∀ z ∈ U, ∀ u v, LinearIndependent ℝ ![u, v] → sectionalCurvature g z u v = κ) (k : ℕ) :
    ∀ z ∈ U, ∀ I, iteratedCovariantDerivative g (riemannTensor g) (k + 1) I z = 0 := by
  induction k with
  | zero => exact fun z hz I => covariantDerivative_riemannTensor hg hz hκ I
  | succ k ih => exact fun z hz I => covariantDerivative_eq_zero hg.isOpen ih hz I

end Published3.Riemannian.ParallelCurvature
