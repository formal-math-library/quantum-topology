/-
A reparametrisation of the half line with bounded image which is the identity near the origin.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Manifold.HalfLineProd
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Shrinking the half line

A collar `[0, ∞) × N → W` is often needed only near the boundary.  To cut it down to the part
`[0, δ) × N` without losing its domain, the half line is mapped into `[0, δ)` by a smooth
function with positive derivative which is the identity near `0`.

## Main definitions

* `SmoothReparam.shrink δ`: for `δ > 0`, a smooth real function with positive derivative which
  is the identity on `(-∞, δ / 4]` and takes its values below `δ`, those on `[0, ∞)` in
  `[0, δ)`.

## Main results

* `SmoothReparam.exists_contDiffOn_leftInverse`: a smooth real function with positive derivative
  has an open range and a smooth inverse on it.
* `Manifold.isLocalDiffeomorph_prodMap_halfLineMap`: the map `(t, y) ↦ (φ t, y)` of `[0, ∞) × N`
  induced by a smooth function `φ` with positive derivative and `φ 0 = 0` is a local
  diffeomorphism; `Manifold.injective_halfLineMap`: the map of the half line is injective.
-/

open scoped Manifold ContDiff
open Topology Set Function Filter

noncomputable section

namespace SmoothReparam

/-- A smooth function on the line with positive derivative has an open range, and a smooth
inverse on its range. -/
theorem exists_contDiffOn_leftInverse {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hd : ∀ t, 0 < deriv φ t) :
    IsOpen (range φ) ∧ ∃ ψ : ℝ → ℝ, ContDiffOn ℝ ∞ ψ (range φ) ∧ ∀ t, ψ (φ t) = t := by
  have hdiff : ∀ t, HasStrictDerivAt φ (deriv φ t) t := fun t =>
    (hφ.contDiffAt.hasStrictDerivAt (by simp))
  have hopen : IsOpenMap φ := isOpenMap_of_hasStrictDerivAt hdiff fun t => (hd t).ne'
  have hemb : IsOpenEmbedding φ :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hφ.continuous
      (strictMono_of_deriv_pos hd).injective hopen
  let e := hemb.toOpenPartialHomeomorph φ
  have he : ∀ t, e.symm (φ t) = t := fun t => e.left_inv (by simp [e])
  refine ⟨hemb.isOpen_range, e.symm, fun y hy => ?_, he⟩
  obtain ⟨t, rfl⟩ := hy
  have ht : φ t ∈ e.target := by simp [e]
  refine (e.contDiffAt_symm_deriv (f₀' := deriv φ (e.symm (φ t))) (hd _).ne' ht ?_
    hφ.contDiffAt).contDiffWithinAt
  exact (hφ.differentiable (by simp)).differentiableAt.hasDerivAt

/-- For `δ > 0`, a smooth function with positive derivative which is the identity on
`(-∞, δ / 4]` and takes its values below `δ`: it passes from `t` to `δ - (δ / 2) e^{-t}` between
`δ / 4` and `δ / 2`. -/
def shrink (δ t : ℝ) : ℝ :=
  (1 - step (δ / 4) (δ / 2) t) * t + step (δ / 4) (δ / 2) t * (δ - δ / 2 * Real.exp (-t))

/-- The shrinking function is smooth. -/
theorem contDiff_shrink (δ : ℝ) : ContDiff ℝ ∞ (shrink δ) := by
  have e1 : ContDiff ℝ ∞ (step (δ / 4) (δ / 2)) := contDiff_step _ _
  unfold shrink
  fun_prop

/-- The shrinking function is the identity on `(-∞, δ / 4]`. -/
theorem shrink_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ δ / 4) : shrink δ t = t := by
  unfold shrink
  rw [step_of_le (by linarith) ht]
  ring

/-- The shrinking function is `t ↦ δ - (δ / 2) e^{-t}` on `[δ / 2, ∞)`. -/
theorem shrink_of_ge {δ t : ℝ} (hδ : 0 < δ) (ht : δ / 2 ≤ t) :
    shrink δ t = δ - δ / 2 * Real.exp (-t) := by
  unfold shrink
  rw [step_of_ge (by linarith) ht]
  ring

/-- The values of the shrinking function lie below `δ`. -/
theorem shrink_lt {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : shrink δ t < δ := by
  have hexp : 0 < Real.exp (-t) := Real.exp_pos _
  have hq : δ - δ / 2 * Real.exp (-t) < δ := by nlinarith
  rcases le_or_gt t (δ / 2) with h | h
  · unfold shrink
    have h0 := step_nonneg (δ / 4) (δ / 2) t
    have h1 := step_le_one (δ / 4) (δ / 2) t
    have hA : 0 ≤ (1 - step (δ / 4) (δ / 2) t) * (δ - t) := mul_nonneg (by linarith) (by linarith)
    have hB : 0 ≤ step (δ / 4) (δ / 2) t * (δ - (δ - δ / 2 * Real.exp (-t))) :=
      mul_nonneg h0 (by linarith)
    rcases le_or_gt (step (δ / 4) (δ / 2) t) (1 / 2) with h2 | h2
    · have hA' : δ / 4 ≤ (1 - step (δ / 4) (δ / 2) t) * (δ - t) := by nlinarith
      nlinarith
    · have hB' : 0 < step (δ / 4) (δ / 2) t * (δ - (δ - δ / 2 * Real.exp (-t))) :=
        mul_pos (by linarith) (by linarith)
      nlinarith
  · rw [shrink_of_ge hδ h.le]
    exact hq

/-- The derivative of the shrinking function is positive. -/
theorem deriv_shrink_pos {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 < deriv (shrink δ) t := by
  set χ : ℝ → ℝ := step (δ / 4) (δ / 2) with hχ
  have hab : δ / 4 < δ / 2 := by linarith
  have d1 : HasDerivAt χ (deriv χ t) t := hasDerivAt_step _ _ _
  have dexp : HasDerivAt (fun t : ℝ => δ - δ / 2 * Real.exp (-t)) (δ / 2 * Real.exp (-t)) t := by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-t) * -1) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h2 := (h1.const_mul (δ / 2)).const_sub δ
    exact h2.congr_deriv (by ring)
  have hd : HasDerivAt (shrink δ)
      ((-deriv χ t) * t + (1 - χ t) * 1 +
        (deriv χ t * (δ - δ / 2 * Real.exp (-t)) + χ t * (δ / 2 * Real.exp (-t)))) t :=
    (((hasDerivAt_const t (1 : ℝ)).sub d1).mul (hasDerivAt_id t) |>.congr_deriv (by simp)).add
      (d1.mul dexp)
  rw [hd.deriv]
  have hexp : 0 < Real.exp (-t) := Real.exp_pos _
  have h0 := step_nonneg (δ / 4) (δ / 2) t
  have h1 := step_le_one (δ / 4) (δ / 2) t
  have hd0 := deriv_step_nonneg hab t
  rcases le_or_gt t (δ / 4) with h | h
  · rw [deriv_step_of_le hab h, hχ, step_of_le hab h]
    norm_num
  rcases le_or_gt (δ / 2) t with h' | h'
  · rw [deriv_step_of_ge hab h', hχ, step_of_ge hab h']
    have : 0 < δ / 2 * Real.exp (-t) := by positivity
    linarith
  · -- in the transition region the second function lies above the first
    have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hq : t ≤ δ - δ / 2 * Real.exp (-t) := by nlinarith
    have hmain : 0 < (1 - χ t) * 1 + χ t * (δ / 2 * Real.exp (-t)) := by
      have hp : 0 < δ / 2 * Real.exp (-t) := by positivity
      rcases eq_or_lt_of_le h1 with h1' | h1'
      · rw [hχ] at *
        rw [h1']
        linarith
      · have : 0 ≤ χ t * (δ / 2 * Real.exp (-t)) := mul_nonneg h0 hp.le
        rw [hχ] at *
        linarith
    have hextra : 0 ≤ deriv χ t * (δ - δ / 2 * Real.exp (-t) - t) :=
      mul_nonneg hd0 (by linarith)
    nlinarith

/-- The shrinking function is strictly increasing. -/
theorem strictMono_shrink {δ : ℝ} (hδ : 0 < δ) : StrictMono (shrink δ) :=
  strictMono_of_deriv_pos (deriv_shrink_pos hδ)

/-- The shrinking function vanishes at `0`. -/
theorem shrink_zero {δ : ℝ} (hδ : 0 < δ) : shrink δ 0 = 0 :=
  shrink_of_le hδ (by linarith)

/-- The shrinking function is nonnegative on `[0, ∞)`. -/
theorem shrink_nonneg {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) : 0 ≤ shrink δ t := by
  rw [← shrink_zero hδ]
  exact (strictMono_shrink hδ).monotone ht

end SmoothReparam

namespace Manifold

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type} [TopologicalSpace N] [ChartedSpace G N]

/-- The map `(p, y) ↦ (halfLineMap φ p, y)` of `[0, ∞) × N`, for a smooth real function `φ` with
positive derivative and `φ 0 = 0`, is a local diffeomorphism. -/
theorem isLocalDiffeomorph_prodMap_halfLineMap {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hd : ∀ t, 0 < deriv φ t) (h0 : φ 0 = 0) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
      (Prod.map (halfLineMap φ) (id : N → N)) := by
  intro q
  obtain ⟨hopen, ψ, hψ, hψφ⟩ := SmoothReparam.exists_contDiffOn_leftInverse hφ hd
  have hmono : StrictMono φ := strictMono_of_deriv_pos hd
  exact isRealCoord_halfLine.isLocalDiffeomorphAt_prod (I := J) (N := N) isRealCoord_halfLine
    (U := univ) (V := range φ) isOpen_univ hopen (φ := φ) (ψ := ψ) hφ.contDiffOn hψ
    (fun t _ ht => ⟨mem_range_self t, by
      have := hmono.monotone (show (0 : ℝ) ≤ t from ht)
      rw [h0] at this
      exact this⟩)
    (fun s hs hs0 => ⟨mem_univ _, by
      obtain ⟨t, rfl⟩ := hs
      rw [hψφ]
      by_contra hcon
      have := hmono (not_le.1 hcon)
      rw [h0] at this
      exact absurd hs0 (not_le.2 this)⟩)
    (fun t _ _ => hψφ t)
    (fun s hs _ => by
      obtain ⟨t, rfl⟩ := hs
      rw [hψφ])
    (p := q) (mem_univ _)

/-- The self-map of the half line induced by a strictly increasing real function `φ` with
`φ 0 = 0` is injective. -/
theorem injective_halfLineMap {φ : ℝ → ℝ} (hmono : StrictMono φ) (h0 : φ 0 = 0) :
    Injective (halfLineMap φ) := by
  intro p q hpq
  have hp : 0 ≤ φ (halfLineCoord p) := by
    rw [← h0]; exact hmono.monotone (halfLineCoord_nonneg p)
  have hq : 0 ≤ φ (halfLineCoord q) := by
    rw [← h0]; exact hmono.monotone (halfLineCoord_nonneg q)
  have h := congrArg halfLineCoord hpq
  unfold halfLineMap at h
  rw [halfLineCoord_mk_of_nonneg hp, halfLineCoord_mk_of_nonneg hq] at h
  exact halfLine_ext (hmono.injective h)

end Manifold
