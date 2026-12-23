/-
Approximate solutions of the Seiberg-Witten equations that are solutions at both ends.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.SeibergWitten.VortexSurface.ErrorSum
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldGluing

/-!
# Corrections at the ends

Let a perturbation, a connection and a spinor on the product of the line with a three-manifold be
constant for large times, and let there be variations at both ends that make them monopoles. We
switch these variations on after a while. Then the error in the Seiberg-Witten equations vanishes
for large times, and it is not much larger than before.

## Main definition

* `SeibergWitten.VortexSurface.endVariation`: the variation.

## Main result

* `SeibergWitten.VortexSurface.norm_pathError_endVariation_le`: the error.
-/

open Manifold FurtherProofs.MonopoleKnot
open scoped ContDiff Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*}

/-- The variation that is `V s` for large times `s * t`, with the signs `s`. -/
def endVariation (S : ℝ) (V : ℝ → Y → SpinorPair) (t : ℝ) (y : Y) : SpinorPair :=
  Real.smoothTransition (t - S) • V 1 y + Real.smoothTransition (-t - S) • V (-1) y

variable {S : ℝ} {V : ℝ → Y → SpinorPair}

/-- Only one end matters. -/
theorem endVariation_eq {s t : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) (ht : -S ≤ s * t) (y : Y) :
    endVariation S V t y = Real.smoothTransition (s * t - S) • V s y := by
  rcases hs with rfl | rfl
  · rw [endVariation, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, zero_add,
      neg_one_mul]
  · rw [endVariation, Real.smoothTransition.zero_of_nonpos (x := -t - S) (by linarith), zero_smul,
      add_zero, one_mul]

/-- The size of the variation. -/
theorem norm_endVariation_le (t : ℝ) (y : Y) :
    ‖endVariation S V t y‖ ≤ ‖V 1 y‖ + ‖V (-1) y‖ := by
  have h (x : ℝ) (v : SpinorPair) : ‖Real.smoothTransition x • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg x)]
    exact mul_le_of_le_one_left (norm_nonneg v) (Real.smoothTransition.le_one x)
  exact (norm_add_le _ _).trans (add_le_add (h _ _) (h _ _))

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The error depends on the perturbation at the same time. -/
theorem pathError_eq_of_eq [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ} {w' : Y → Fin 3 → ℝ}
    {A φ : ℝ → Y → ℍ[ℝ]} {t : ℝ} (h : w t = w') (y : Y) :
    pathError he u w A φ t y = pathError he u (fun _ => w') A φ t y := by
  rw [pathError, pathError, h]

variable (hV : ∀ s ∈ ({-1, 1} : Set ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ (V s))

include hV

/-- The variation is smooth. -/
theorem contMDiff_endVariation : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
    fun p : ℝ × Y => endVariation S V p.1 p.2 :=
  (((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).comp_contMDiff
    contMDiff_fst).smul ((hV 1 (by simp)).comp contMDiff_snd)).add
  (((Real.smoothTransition.contDiff.comp (contDiff_neg.sub contDiff_const)).comp_contMDiff
    contMDiff_fst).smul ((hV (-1) (by simp)).comp contMDiff_snd))

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  {A φ : ℝ → Y → ℍ[ℝ]}
  (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)

include hn1 hA hφ

/-- **The error after the correction at the ends.** -/
theorem norm_pathError_endVariation_le (hS : 0 < S) {w : ℝ → Y → Fin 3 → ℝ} {s t : ℝ}
    (hs : s ∈ ({-1, 1} : Set ℝ)) (ht : 0 ≤ s * t)
    (hend : ∀ t, S ≤ t → w (s * t) = w (s * S) ∧ A (s * t) = A (s * S) ∧ φ (s * t) = φ (s * S))
    (h0 : ∀ t y, pathError he u (fun _ => w (s * S))
      (fun _ y => A (s * S) y - 2 * star (V s y).fst) (fun _ y => φ (s * S) y + (V s y).snd) t y =
        0) (y : Y) {E : SpinorPair}
    (hE : E = pathError he u w (fun t y => A t y - 2 * star (endVariation S V t y).fst)
      (fun t y => φ t y + (endVariation S V t y).snd) t y) :
    ‖E‖ ≤ ‖pathError he u w A φ t y‖ + 24 * ‖V s y‖ + 9 * ‖V s y‖ ^ 2 ∧
      (S + 1 < s * t → E = 0) := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  set β : ℝ → ℝ := fun t => Real.smoothTransition (s * t - S)
  set A' : ℝ → Y → ℍ[ℝ] := fun t y => A t y - 2 * star (V s y).fst
  set φ' : ℝ → Y → ℍ[ℝ] := fun t y => φ t y + (V s y).snd
  have hlim {c : ℝ} (h : c < s * t) : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), c < s * p.1 :=
    (continuous_const.mul continuous_fst).continuousAt.eventually (lt_mem_nhds h)
  -- the exact solution
  have h1 (h : S < s * t) : pathError he u w A' φ' t y = 0 := by
    have hw : w t = w (s * S) := by
      rw [← (hend _ h.le).1, ← mul_assoc, hs2, one_mul]
    refine ((pathError_congr ?_ ?_).trans (pathError_eq_of_eq hw y)).trans (h0 t y) <;>
      filter_upwards [hlim h] with p hp <;>
        have h2 := hend _ hp.le <;> rw [← mul_assoc, hs2, one_mul] at h2
    · simp only [A', h2.2.1]
    · simp only [φ', h2.2.2]
  -- a convex combination
  have h2 : E = pathError he u w (fun t y => A t y + β t • (A' t y - A t y))
      (fun t y => φ t y + β t • (φ' t y - φ t y)) t y := by
    refine hE.trans (pathError_congr ?_ ?_) <;>
      filter_upwards [hlim (show -S < s * t by linarith)] with p hp <;>
        rw [endVariation_eq hs hp.le]
    · simp only [A', WithLp.smul_fst, Quaternion.star_smul, mul_smul_comm]
      module
    · simp only [φ', WithLp.smul_snd]
      module
  have hβ : HasDerivAt β (deriv Real.smoothTransition (s * t - S) * s) t := by
    have h1 := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) (s * t - S)
    have h2 : HasDerivAt (fun t => s * t - S) s t :=
      (((hasDerivAt_id t).const_mul s).sub_const S).congr_deriv (mul_one s)
    exact h1.hasDerivAt.comp t h2
  have hβ1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => β p.1) (t, y) :=
    (hβ.differentiableAt.mdifferentiableAt (x := t)).comp (t, y) mdifferentiableAt_fst
  have h3 : ‖pathGradient e (fun t (_ : Y) => β t) t y‖ ≤ 2 := by
    have h4 : (fun i => frameDeriv e i (fun _ => β t) y) = 0 := funext fun i => by
      simp only [frameDeriv, mfderiv_const]
      rfl
    have h5 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [pathGradient_eq, h4, show imQ 0 = 0 from imQCLM.map_zero, add_zero, Quaternion.norm_coe,
      hβ.deriv, Real.norm_eq_abs, abs_mul, h5, mul_one,
      abs_of_nonneg Real.smoothTransition.monotone.deriv_nonneg]
    exact Real.deriv_smoothTransition_le_two _
  have hA' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A' p.1 p.2 :=
    contMDiff_sub_two_mul_star_fst (V := fun _ => V s) hA ((hV s hs).comp contMDiff_snd)
  have hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ' p.1 p.2 :=
    contMDiff_add_snd (V := fun _ => V s) hφ ((hV s hs).comp contMDiff_snd)
  have h4 := norm_pathError_add_smul_le hn1 (w := w) (χ := fun t _ => β t) hβ1
    (hA.mdifferentiableAt (x := (t, y)) (by simp)) (hA'.mdifferentiableAt (by simp))
    (hφ.mdifferentiableAt (by simp)) (hφ'.mdifferentiableAt (by simp))
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ rfl
  rw [← h2] at h4
  constructor
  · have h5 : β t * ‖pathError he u w A' φ' t y‖ = 0 := by
      rcases le_or_gt (s * t) S with h | h
      · simp only [β, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h), zero_mul]
      · rw [h1 h, norm_zero, mul_zero]
    have h6 : ‖A' t y - A t y‖ + ‖φ' t y - φ t y‖ ≤ 3 * ‖V s y‖ := by
      have h7 : A' t y - A t y = -(2 * star (V s y).fst) := by simp only [A']; abel
      have h8 : φ' t y - φ t y = (V s y).snd := add_sub_cancel_left _ _
      have h9 := norm_add_le (star (V s y).fst) (star (V s y).fst)
      rw [← two_mul, norm_star] at h9
      rw [h7, h8, norm_neg]
      linarith [WithLp.norm_fst_le ℍ[ℝ] (V s y), WithLp.norm_snd_le ℍ[ℝ] (V s y)]
    have h7 : 0 ≤ ‖A' t y - A t y‖ + ‖φ' t y - φ t y‖ := by positivity
    have h8 := mul_le_mul h3 h6 h7 zero_le_two
    have h9 := pow_le_pow_left₀ h7 h6 2
    have h10 : (1 - β t) * ‖pathError he u w A φ t y‖ ≤ ‖pathError he u w A φ t y‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (by linarith [Real.smoothTransition.nonneg (s * t - S)])
    linarith
  · intro h
    refine h2.trans (Eq.trans (pathError_congr ?_ ?_) (h1 (by linarith))) <;>
      filter_upwards [hlim h] with p hp <;>
        simp only [β, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ s * p.1 - S), one_smul,
          add_sub_cancel]

end SeibergWitten.VortexSurface
