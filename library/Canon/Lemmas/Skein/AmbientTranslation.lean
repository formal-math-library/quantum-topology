/-
Translations of a compact subset of a normed space, cut off far away.
-/
import Canon.Lemmas.Manifold.SupportedPerturbation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Translates of compact subsets

A compact subset of a finite-dimensional normed space is moved onto its translate by a smooth
isotopy with compact support: the translations by `t • v`, cut off far away from the subset by a
function that falls so slowly that the maps stay diffeomorphisms.

## Main results

* `Skein.exists_isotopy_image_add`: a compact subset and its translates.
* `Skein.isCompact_circle`: the unit circle in `3`-space.
-/

open scoped Manifold ContDiff NNReal
open Set Metric

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every compact subset has a smooth cut-off function which is one there and falls so slowly that
the constant vector field `v`, cut off by it, has Lipschitz constant a half. -/
theorem exists_cutoff_lipschitzWith {S : Set E} (hS : IsCompact S) (v : E) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ x ∈ S, χ x = 1) ∧
      LipschitzWith (1 / 2) fun x => χ x • v := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := b.contDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (n := ∞)
    b.hasCompactSupport (by simp)
  obtain ⟨r, hr⟩ := hS.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max (max r 1) (2 * (C * ‖v‖))
  have hR : 0 < R := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨fun x => b (R⁻¹ • x), b.contDiff.comp (contDiff_const_smul _), ?_, fun x hx => ?_,
    LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  · exact b.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne'))
  · refine b.one_of_mem_closedBall ?_
    have h1 := hr hx
    rw [mem_closedBall, dist_zero_right] at h1 ⊢
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
    exact (inv_mul_le_one₀ hR).2 (h1.trans ((le_max_left _ _).trans (le_max_left _ _)))
  · have h1 := hC.dist_le_mul (R⁻¹ • x) (R⁻¹ • y)
    rw [dist_smul₀, norm_inv, Real.norm_of_nonneg hR.le] at h1
    have h2 : C * ‖v‖ * R⁻¹ ≤ 1 / 2 := by
      rw [mul_inv_le_iff₀ hR]
      linarith [le_max_right (max r 1) (2 * (C * ‖v‖))]
    calc dist (b (R⁻¹ • x) • v) (b (R⁻¹ • y) • v) = dist (b (R⁻¹ • x)) (b (R⁻¹ • y)) * ‖v‖ := by
          rw [dist_eq_norm, ← sub_smul, norm_smul, dist_eq_norm]
      _ ≤ C * (R⁻¹ * dist x y) * ‖v‖ := by gcongr
      _ = C * ‖v‖ * R⁻¹ * dist x y := by ring
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x y := by push_cast; gcongr

/-- **A compact subset of a finite-dimensional normed space is moved onto its translates** by an
isotopy with compact support, the translations being cut off far away. The isotopy is given as a
diffeomorphism of the product with the line of times. -/
theorem exists_isotopy_image_add {S : Set E} (hS : IsCompact S) (v : E) :
    ∃ Φ : (ℝ × E) ≃ₘ⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, E), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)⟯ (ℝ × E),
      (∀ p, (Φ p).1 = p.1) ∧ (∀ x, Φ (0, x) = (0, x)) ∧
      (∃ K : Set E, IsCompact K ∧ ∀ t, ∀ x ∉ K, Φ (t, x) = (t, x)) ∧
      (fun x => (Φ (1, x)).2) '' S = (· + v) '' S := by
  obtain ⟨χ, hχ, hc, h1, hL⟩ := exists_cutoff_lipschitzWith hS v
  let g (t : ℝ) (x : E) : E := Real.smoothTransition t • χ x • v
  have hg : ContDiff ℝ ∞ (Function.uncurry g) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).smul
      ((hχ.comp contDiff_snd).smul contDiff_const)
  have hLg (t : ℝ) : LipschitzWith (1 / 2) (g t) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_smul₀, Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
    exact (mul_le_of_le_one_left dist_nonneg (Real.smoothTransition.le_one t)).trans
      (hL.dist_le_mul x y)
  obtain ⟨hΘ, h0, ⟨Θ, hΘ', hinv⟩, K, hK, -, hout⟩ := Manifold.isSupportedFamily_add (O := univ) hg
    (fun x => by simp [g]) hc.isCompact (subset_univ _)
    (fun t x hx => by simp [g, image_eq_zero_of_notMem_tsupport hx])
    fun t x => norm_fderiv_le_of_lipschitz ℝ (hLg t)
  have hM {f : ℝ × E → E} (hf : ContDiff ℝ ∞ f) :
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ f := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hf.contMDiff
  exact ⟨
    { toFun := fun p => (p.1, p.2 + g p.1 p.2)
      invFun := fun p => (p.1, Θ p.1 p.2)
      left_inv := fun p => Prod.ext rfl (hinv p.1 p.2).1
      right_inv := fun p => Prod.ext rfl (hinv p.1 p.2).2
      contMDiff_toFun := contMDiff_fst.prodMk (hM hΘ)
      contMDiff_invFun := contMDiff_fst.prodMk (hM hΘ') },
    fun _ => rfl, fun x => Prod.ext rfl (h0 x), ⟨K, hK, fun t x hx => Prod.ext rfl (hout t x hx)⟩,
    image_congr fun x hx => show x + g 1 x = x + v by simp [g, h1 x hx]⟩

/-- The unit circle `t ↦ (cos t, sin t, 0)` of Euclidean `3`-space is compact. -/
theorem isCompact_circle : IsCompact
    (range fun t : ℝ => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))) := by
  have hp : Function.Periodic
      (fun t : ℝ => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))) (2 * Real.pi) :=
    fun t => by simp
  refine hp.compact_of_continuous (by positivity)
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  fin_cases i <;> simp <;> fun_prop

end Skein
