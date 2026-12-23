/-
Parallel families of forms in a frame of parallel families.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Parallel forms in a parallel frame

Let forms `Φ i t` on a vector space, independent at each time of an open set, have the derivative
`Φ i t ∘ D t` at each vector.  A family of forms in their span with the derivative
`F t ∘ D t + w t F t` has in this frame differentiable coefficients `b` with `b' = w b`; so its
coefficients are constant when `w = 0` and the set is connected.

## Main results

* `FarTopology.ConformalBlocks.exists_coeff_hasDerivAt`.
* `FarTopology.ConformalBlocks.exists_eq_sum_of_parallel`.
-/

noncomputable section

open Filter Topology

namespace FarTopology.ConformalBlocks

variable {H : Type*} [AddCommGroup H] [Module ℂ H] {r : ℕ} {J : Set ℝ}
  {Φ : Fin r → ℝ → Module.Dual ℂ H} {F : ℝ → Module.Dual ℂ H} {D : ℝ → Module.End ℂ H}

/-- Independent forms take all values on suitable vectors. -/
theorem exists_apply_eq_single {φ : Fin r → Module.Dual ℂ H} (h : LinearIndependent ℂ φ) :
    ∃ u : Fin r → H, ∀ i j, φ i (u j) = if i = j then 1 else 0 := by
  classical
  let ev : H →ₗ[ℂ] Fin r → ℂ := LinearMap.pi φ
  have hsurj : Function.Surjective ev := by
    rw [← LinearMap.dualMap_injective_iff, injective_iff_map_eq_zero]
    intro f hf
    have h0 : ∑ i, f (Pi.single i 1) • φ i = 0 := LinearMap.ext fun x => by
      have h1 := LinearMap.congr_fun hf x
      rw [LinearMap.dualMap_apply, LinearMap.zero_apply, pi_eq_sum_univ' (ev x), map_sum] at h1
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul]
      simpa [ev, mul_comm] using h1
    exact LinearMap.pi_ext' fun i => LinearMap.ext_ring <| by
      simpa using Fintype.linearIndependent_iff.1 h _ h0 i
  choose u hu using fun j => hsurj (Pi.single j 1)
  exact ⟨u, fun i j => by simpa [ev, Pi.single_apply] using congrFun (hu j) i⟩

variable {w : ℝ → ℂ} (hJ : IsOpen J) (hindep : ∀ t ∈ J, LinearIndependent ℂ fun i => Φ i t)
  (hΦ : ∀ t ∈ J, ∀ i u, HasDerivAt (fun s => Φ i s u) (Φ i t (D t u)) t)
  (hspan : ∀ t ∈ J, F t ∈ Submodule.span ℂ (Set.range fun i => Φ i t))

include hJ hindep hΦ hspan

/-- **The coefficients in a parallel frame.**  They are differentiable, and a defect `w t F t`
from being parallel is their derivative. -/
theorem exists_coeff_hasDerivAt
    (hF : ∀ t ∈ J, ∀ u, HasDerivAt (fun s => F s u) (F t (D t u) + w t * F t u) t) :
    ∃ b : ℝ → Fin r → ℂ, (∀ t ∈ J, F t = ∑ i, b t i • Φ i t) ∧
      ∀ t ∈ J, HasDerivAt b (w t • b t) t := by
  classical
  have hex : ∀ t, ∃ c : Fin r → ℂ, t ∈ J → F t = ∑ i, c i • Φ i t := fun t => by
    by_cases ht : t ∈ J
    · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hspan t ht)
      exact ⟨c, fun _ => hc.symm⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose b hb using hex
  refine ⟨b, hb, fun t ht => ?_⟩
  obtain ⟨u, hu⟩ := exists_apply_eq_single (hindep t ht)
  -- near `t` the coefficients are read off the values at the vectors `u`
  let L : ℝ → (Fin r → ℂ) →L[ℂ] Fin r → ℂ := fun s =>
    ∑ i, (ContinuousLinearMap.proj i).smulRight (fun j => Φ i s (u j))
  have hL_apply : ∀ s c j, L s c j = ∑ i, c i * Φ i s (u j) := fun s c j => by simp [L]
  have hL1 : L t = 1 := ContinuousLinearMap.ext fun c => funext fun j => by
    rw [hL_apply]
    simp [hu]
  have hLd : DifferentiableAt ℝ L t := by
    refine DifferentiableAt.fun_sum fun i _ => ?_
    have hi : DifferentiableAt ℝ (fun s j => Φ i s (u j)) t :=
      differentiableAt_pi.2 fun j => (hΦ t ht i (u j)).differentiableAt
    exact ((ContinuousLinearMap.smulRightL ℂ (Fin r → ℂ) (Fin r → ℂ)
      (ContinuousLinearMap.proj i)).restrictScalars ℝ).differentiableAt.comp t hi
  have hinv : DifferentiableAt ℝ (fun s => Ring.inverse (L s)) t :=
    DifferentiableAt.comp (g := Ring.inverse) t
      (differentiableAt_inverse (by rw [hL1]; exact isUnit_one)) hLd
  have hy : DifferentiableAt ℝ (fun s j => F s (u j)) t :=
    differentiableAt_pi.2 fun j => (hF t ht (u j)).differentiableAt
  have hunit : ∀ᶠ s in 𝓝 t, IsUnit (L s) :=
    hLd.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds (by rw [hL1]; exact isUnit_one))
  have hbeq : b =ᶠ[𝓝 t] fun s => Ring.inverse (L s) fun j => F s (u j) := by
    filter_upwards [hunit, hJ.mem_nhds ht] with s hs hsJ
    have h1 : (fun j => F s (u j)) = L s (b s) := funext fun j => by
      rw [hL_apply, hb s hsJ, LinearMap.sum_apply]
      rfl
    rw [h1, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hs, one_apply_eq_self]
  have hd : DifferentiableAt ℝ b t :=
    ((IsBoundedBilinearMap.differentiableAt (isBoundedBilinearMap_apply (𝕜 := ℝ)
      (E := Fin r → ℂ) (F := Fin r → ℂ)) _).comp t
      (((ContinuousLinearMap.restrictScalarsL ℂ (Fin r → ℂ) (Fin r → ℂ) ℝ
        ℝ).differentiableAt.comp t hinv).prodMk hy)).congr_of_eventuallyEq hbeq
  refine hd.hasDerivAt.congr_deriv (sub_eq_zero.1 (funext fun i => ?_))
  have h0 : ∑ i, (deriv b t i - w t * b t i) • Φ i t = 0 := LinearMap.ext fun x => by
    have h1 : HasDerivAt (fun s => ∑ i, b s i * Φ i s x)
        (∑ i, (deriv b t i * Φ i t x + b t i * Φ i t (D t x))) t :=
      HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 hd.hasDerivAt i).mul (hΦ t ht i x)
    have h2 := (hF t ht x).congr_of_eventuallyEq (f₁ := fun s => ∑ i, b s i * Φ i s x)
      (eventually_of_mem (hJ.mem_nhds ht) fun s hs => by simp [hb s hs, LinearMap.sum_apply])
    have h3 := h1.unique h2
    simp only [hb t ht, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_add_distrib] at h3
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib, mul_assoc]
    linear_combination h3
  simpa using Fintype.linearIndependent_iff.1 (hindep t ht) _ h0 i

/-- **Parallel forms have constant coefficients** in a parallel frame on a connected set. -/
theorem exists_eq_sum_of_parallel (hJc : IsPreconnected J)
    (hF : ∀ t ∈ J, ∀ u, HasDerivAt (fun s => F s u) (F t (D t u)) t) :
    ∃ a : Fin r → ℂ, ∀ t ∈ J, F t = ∑ i, a i • Φ i t := by
  obtain ⟨b, hb, hbd⟩ := exists_coeff_hasDerivAt (w := 0) hJ hindep hΦ hspan
    fun t ht u => by simpa using hF t ht u
  obtain ⟨a, ha⟩ := hJ.exists_is_const_of_deriv_eq_zero hJc
    (fun t ht => (hbd t ht).differentiableAt.differentiableWithinAt)
    fun t ht => (hbd t ht).deriv.trans (zero_smul ℂ _)
  exact ⟨a, fun t ht => by rw [hb t ht, ha t ht]⟩

end FarTopology.ConformalBlocks
