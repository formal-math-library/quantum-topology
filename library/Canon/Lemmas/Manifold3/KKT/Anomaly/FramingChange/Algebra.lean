/-
The Pontryagin integrand of a multiple of a flat one-form.
-/
import Canon.Lemmas.Manifold.Pontryagin.ChernSimons
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.GroupTheory.Perm.Fin

/-!
# The Pontryagin integrand of a multiple of a flat one-form

A change of frame `S` carries a connection one-form `A` to the one-form `ω` with
`dS + A S = S ω`, and the curvatures are conjugate.  For a flat one-form `a` and a function `k`
the curvature of `k • a` is `dk ∧ a + (k² - k) a ∧ a`, and its Pontryagin integrand is a multiple
of `dk ∧ tr (a ∧ a ∧ a)`.

* `Manifold3.KKT.localCurvature_gauge`: gauge covariance of the curvature.
* `Manifold3.KKT.localCurvature_maurerCartan`: the form `G⁻¹ dG` is flat.
* `Manifold3.KKT.pontryaginDensity_smul_flat`: the integrand of `k • a`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold
open scoped ContDiff Topology

noncomputable section

namespace Manifold3.KKT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {U : Set E} {z : E}

/-- **Gauge covariance of the curvature.**  If `dS + A S = S C` near `z`, the curvatures satisfy
`F_A S = S F_C` at `z`. -/
theorem localCurvature_gauge (hU : UniqueDiffOn ℝ U) (hz : z ∈ U)
    (hz' : z ∈ closure (interior U)) {S : E → R} {A C : E → E →L[ℝ] R}
    (hS : ContDiffWithinAt ℝ 2 S U z) (hA : DifferentiableWithinAt ℝ A U z)
    (hC : DifferentiableWithinAt ℝ C U z)
    (heq : ∀ᶠ y in 𝓝[U] z, ∀ w, fderivWithin ℝ S U y w + A y w * S y = S y * C y w)
    (u v : E) :
    localCurvature A U z u v * S z = S z * localCurvature C U z u v := by
  have hu : UniqueDiffWithinAt ℝ U z := hU z hz
  have hSd : DifferentiableWithinAt ℝ S U z := hS.differentiableWithinAt (by norm_num)
  have hDd : DifferentiableWithinAt ℝ (fderivWithin ℝ S U) U z :=
    (hS.fderivWithin_right hU (m := 1) (by norm_num) hz).differentiableWithinAt (by norm_num)
  have sS : IsSymmSndFDerivWithinAt ℝ S U z := hS.isSymmSndFDerivWithinAt (by simp) hU hz' hz
  have hzero : ∀ w, fderivWithin ℝ S U z w + A z w * S z = S z * C z w :=
    heq.self_of_nhdsWithin hz
  set DS := fderivWithin ℝ S U z
  set D2 := fderivWithin ℝ (fderivWithin ℝ S U) U z
  set dA := fderivWithin ℝ A U z
  set dC := fderivWithin ℝ C U z
  have key : ∀ p q : E, D2 p q + (A z q * DS p + dA p q * S z) =
      S z * dC p q + DS p * C z q := by
    intro p q
    have h1 : HasFDerivWithinAt (fun y => fderivWithin ℝ S U y q)
        ((ContinuousLinearMap.apply ℝ R q).comp D2) U z :=
      (ContinuousLinearMap.apply ℝ R q).hasFDerivAt.comp_hasFDerivWithinAt z hDd.hasFDerivWithinAt
    have h2 : HasFDerivWithinAt (fun y => A y q)
        ((ContinuousLinearMap.apply ℝ R q).comp dA) U z :=
      (ContinuousLinearMap.apply ℝ R q).hasFDerivAt.comp_hasFDerivWithinAt z hA.hasFDerivWithinAt
    have h3 : HasFDerivWithinAt (fun y => C y q)
        ((ContinuousLinearMap.apply ℝ R q).comp dC) U z :=
      (ContinuousLinearMap.apply ℝ R q).hasFDerivAt.comp_hasFDerivWithinAt z hC.hasFDerivWithinAt
    have hl := h1.add (h2.mul' hSd.hasFDerivWithinAt)
    have hr := hSd.hasFDerivWithinAt.mul' h3
    have he : (fun y => S y * C y q) =ᶠ[𝓝[U] z]
        fun y => fderivWithin ℝ S U y q + A y q * S y := heq.mono fun y hy => (hy q).symm
    have h := hu.eq hl (hr.congr_of_eventuallyEq he.symm (hzero q))
    simpa [DS, D2, dA, dC] using congrArg (fun L : E →L[ℝ] R => L p) h
  have k1 := key u v
  have k2 := key v u
  have sD : D2 u v = D2 v u := sS.eq u v
  have eu : DS u = S z * C z u - A z u * S z := eq_sub_of_add_eq (hzero u)
  have ev : DS v = S z * C z v - A z v * S z := eq_sub_of_add_eq (hzero v)
  show (dA u v - dA v u + (A z u * A z v - A z v * A z u)) * S z =
    S z * (dC u v - dC v u + (C z u * C z v - C z v * C z u))
  have k1' : dA u v * S z = S z * dC u v + DS u * C z v - D2 u v - A z v * DS u := by
    rw [← k1]; abel
  have k2' : dA v u * S z = S z * dC v u + DS v * C z u - D2 v u - A z u * DS v := by
    rw [← k2]; abel
  rw [add_mul, sub_mul, k1', k2', sD, eu, ev]
  noncomm_ring

/-- **The Maurer–Cartan form is flat.**  Where `G` is invertible and `G a = dG` near `z`, the
one-form `a` has curvature zero at `z`. -/
theorem localCurvature_maurerCartan (hU : UniqueDiffOn ℝ U) (hz : z ∈ U)
    (hz' : z ∈ closure (interior U)) {G : E → R} {a : E → E →L[ℝ] R}
    (hG : ContDiffWithinAt ℝ 2 G U z) (hunit : IsUnit (G z))
    (ha : DifferentiableWithinAt ℝ a U z)
    (heq : ∀ᶠ y in 𝓝[U] z, ∀ w, G y * a y w = fderivWithin ℝ G U y w) (u v : E) :
    localCurvature a U z u v = 0 := by
  have h := localCurvature_gauge hU hz hz' hG
    (A := fun _ => (0 : E →L[ℝ] R)) (differentiableWithinAt_const _) ha
    (heq.mono fun y hy w => by simp [hy w]) u v
  have h0 : localCurvature (fun _ => (0 : E →L[ℝ] R)) U z u v = 0 := by
    simp [localCurvature]
  rw [h0, zero_mul, eq_comm] at h
  exact (hunit.mul_right_eq_zero).1 h

/-- The curvature of a multiple of a flat one-form. -/
theorem localCurvature_smul_flat (hz : UniqueDiffWithinAt ℝ U z) {k : E → ℝ} {a : E → E →L[ℝ] R}
    (hk : DifferentiableWithinAt ℝ k U z) (ha : DifferentiableWithinAt ℝ a U z)
    (hflat : ∀ u v, localCurvature a U z u v = 0) (u v : E) :
    localCurvature (fun y => k y • a y) U z u v =
      fderivWithin ℝ k U z u • a z v - fderivWithin ℝ k U z v • a z u +
        (k z ^ 2 - k z) • (a z u * a z v - a z v * a z u) := by
  have h := (hk.hasFDerivWithinAt.smul ha.hasFDerivWithinAt).fderivWithin hz
  have hf : fderivWithin ℝ a U z u v - fderivWithin ℝ a U z v u =
      -(a z u * a z v - a z v * a z u) := eq_neg_of_add_eq_zero_left (hflat u v)
  have e : localCurvature (fun y => k y • a y) U z u v =
      fderivWithin ℝ k U z u • a z v - fderivWithin ℝ k U z v • a z u +
        k z • (fderivWithin ℝ a U z u v - fderivWithin ℝ a U z v u) +
        (k z ^ 2) • (a z u * a z v - a z v * a z u) := by
    show fderivWithin ℝ (k • a) U z u v - fderivWithin ℝ (k • a) U z v u +
      ((k z • a z) u * (k z • a z) v - (k z • a z) v * (k z • a z) u) = _
    rw [h]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_mul_assoc,
      mul_smul_comm, smul_smul, smul_sub]
    rw [pow_two]
    abel
  rw [e, hf, sub_smul, smul_neg]
  abel

/-- An alternating sum whose terms vanish unless the first index is zero is a sum over the
permutations of the three others. -/
theorem altSum_fix_zero {f : Equiv.Perm (Fin 4) → ℝ} (h : ∀ σ, σ 0 ≠ 0 → f σ = 0) :
    altSum f = ∑ e : Equiv.Perm (Fin 3),
      ((Equiv.Perm.sign e : ℤ) : ℝ) * f (Equiv.Perm.decomposeFin.symm (0, e)) := by
  rw [altSum, ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type,
    Finset.sum_eq_single (0 : Fin 4)]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [Equiv.Perm.decomposeFin.symm_sign, if_pos rfl, one_mul]
  · intro p _ hp
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [h _ (by rw [Equiv.Perm.decomposeFin_symm_apply_zero]; exact hp), mul_zero]
  · simp

/-- **The Pontryagin integrand of a multiple of a flat one-form.** -/
theorem pontryaginDensity_smul_flat (hz : UniqueDiffWithinAt ℝ U z) {k : E → ℝ}
    {a : E → E →L[ℝ] R} (hk : DifferentiableWithinAt ℝ k U z)
    (ha : DifferentiableWithinAt ℝ a U z) (hflat : ∀ u v, localCurvature a U z u v = 0)
    (T : R →L[ℝ] ℝ) (hT : ∀ x y, T (x * y) = T (y * x)) (b : Fin 4 → E) :
    pontryaginDensity T (fun y => k y • a y) U b z =
      8 * (k z ^ 2 - k z) * altSum fun σ => fderivWithin ℝ k U z (b (σ 0)) *
        T (a z (b (σ 1)) * a z (b (σ 2)) * a z (b (σ 3))) := by
  set c : ℝ := k z ^ 2 - k z
  set κ : Fin 4 → ℝ := fun i => fderivWithin ℝ k U z (b i) with hκ
  set α : Fin 4 → R := fun i => a z (b i) with hα
  set D : Fin 4 → Fin 4 → R := fun i j => κ i • α j + c • (α i * α j) with hD
  have h1 : pontryaginDensity T (fun y => k y • a y) U b z =
      4 * altSum fun σ => T (D (σ 0) (σ 1) * D (σ 2) (σ 3)) := by
    have h := altSum_curvature_product T hT D 0
    simp only [Pi.zero_apply, mul_zero, sub_zero, add_zero, map_zero] at h
    rw [show altSum (fun _ : Equiv.Perm (Fin 4) => (0 : ℝ)) = 0 by simp [altSum], mul_zero,
      add_zero] at h
    rw [← h]
    refine congrArg altSum (funext fun σ => congrArg T ?_)
    have e : ∀ i j, localCurvature (fun y => k y • a y) U z (b i) (b j) = D i j - D j i := by
      intro i j
      rw [localCurvature_smul_flat hz hk ha hflat]
      simp only [hD, hκ, hα, smul_sub, c]
      abel
    rw [e, e]
  have h2 : ∀ σ : Equiv.Perm (Fin 4), T (D (σ 0) (σ 1) * D (σ 2) (σ 3)) =
      κ (σ 0) * κ (σ 2) * T (α (σ 1) * α (σ 3)) +
      c * (κ (σ 0) * T (α (σ 1) * α (σ 2) * α (σ 3))) +
      c * (κ (σ 2) * T (α (σ 0) * α (σ 1) * α (σ 3))) +
      c ^ 2 * T (α (σ 0) * α (σ 1) * α (σ 2) * α (σ 3)) := by
    intro σ
    simp only [hD, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul, smul_eq_mul,
      ← mul_assoc]
    ring
  have h3 : altSum (fun σ => κ (σ 0) * κ (σ 2) * T (α (σ 1) * α (σ 3))) = 0 := by
    refine altSum_eq_zero_of_odd (τ := Equiv.swap 0 2) (Equiv.Perm.sign_swap (by decide))
      fun σ => ?_
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (show (1 : Fin 4) ≠ 0 by decide)
        (show (1 : Fin 4) ≠ 2 by decide),
      Equiv.swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
        (show (3 : Fin 4) ≠ 2 by decide)]
    ring
  have h4 : altSum (fun σ => T (α (σ 0) * α (σ 1) * α (σ 2) * α (σ 3))) = 0 := by
    refine altSum_eq_zero_of_odd (τ := finRotate 4) ?_ fun σ => ?_
    · rw [sign_finRotate]; decide
    · simp only [Equiv.Perm.mul_apply, show finRotate 4 0 = (1 : Fin 4) by decide,
        show finRotate 4 1 = (2 : Fin 4) by decide, show finRotate 4 2 = (3 : Fin 4) by decide,
        show finRotate 4 3 = (0 : Fin 4) by decide]
      rw [hT]
      simp only [← mul_assoc]
  have h5 : altSum (fun σ => κ (σ 2) * T (α (σ 0) * α (σ 1) * α (σ 3))) =
      altSum fun σ => κ (σ 0) * T (α (σ 1) * α (σ 2) * α (σ 3)) := by
    refine (altSum_eq_of_even (τ := Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) fun σ => ?_).symm
    simp only [Equiv.Perm.mul_apply,
      show (Equiv.swap (0 : Fin 4) 2) ((Equiv.swap 1 3) 0) = 2 by decide,
      show (Equiv.swap (0 : Fin 4) 2) ((Equiv.swap 1 3) 1) = 3 by decide,
      show (Equiv.swap (0 : Fin 4) 2) ((Equiv.swap 1 3) 2) = 0 by decide,
      show (Equiv.swap (0 : Fin 4) 2) ((Equiv.swap 1 3) 3) = 1 by decide]
    rw [mul_assoc (α (σ 1)), hT]
  rw [h1, funext h2]
  rw [altSum_add, altSum_add, altSum_add, altSum_const_mul, altSum_const_mul, altSum_const_mul,
    h3, h4, h5]
  simp only [hκ, hα]
  ring

end Manifold3.KKT

end
