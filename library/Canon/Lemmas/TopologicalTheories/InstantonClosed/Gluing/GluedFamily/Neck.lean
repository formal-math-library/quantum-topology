/-
The neck of two spliced paths in a normed space.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.Preglue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The neck of two spliced paths

A path which approaches a point exponentially with its velocity is spliced to one which leaves
that point in the same way.  The spliced path is Lipschitz in the length and the time together,
and on the neck both its distance from the point and its variation are exponentially small in
the length.

## Main definitions

* `FarTopology.InstantonClosed.IsDecayingPiece`: a bounded path with a bounded velocity which
  approaches a point exponentially.

## Main results

* `FarTopology.InstantonClosed.exists_spliceCutOff_bounds`: bounds of the cut-off.
* `FarTopology.InstantonClosed.exists_norm_preglue_sub_le`: the spliced path is Lipschitz.
* `FarTopology.InstantonClosed.exists_neck_bounds`: it is exponentially constant on the neck.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FarTopology.InstantonClosed

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The path `p` has the velocity `d`, both are bounded by `C`, and after the time `0` the
distance from `b` and the velocity are at most `C` times `exp (-δ s)`. -/
structure IsDecayingPiece (p d : ℝ → Z) (b : Z) (C δ : ℝ) : Prop where
  /-- The velocity. -/
  hasDerivAt : ∀ s, HasDerivAt p (d s) s
  /-- The path is bounded. -/
  norm_le : ∀ s, ‖p s‖ ≤ C
  /-- The velocity is bounded. -/
  norm_velocity_le : ∀ s, ‖d s‖ ≤ C
  /-- The path approaches the point. -/
  norm_sub_le : ∀ s, 0 ≤ s → ‖p s - b‖ ≤ C * Real.exp (-δ * s)
  /-- The velocity decays. -/
  norm_velocity_le_exp : ∀ s, 0 ≤ s → ‖d s‖ ≤ C * Real.exp (-δ * s)

namespace IsDecayingPiece

variable {p d : ℝ → Z} {b : Z} {C δ : ℝ}

/-- The bound of a piece is not negative. -/
theorem nonneg (h : IsDecayingPiece p d b C δ) : 0 ≤ C :=
  (norm_nonneg _).trans (h.norm_le 0)

/-- A piece is continuous. -/
theorem continuous (h : IsDecayingPiece p d b C δ) : Continuous p :=
  continuous_iff_continuousAt.2 fun s => (h.hasDerivAt s).continuousAt

/-- A piece is Lipschitz. -/
theorem norm_sub_sub_le (h : IsDecayingPiece p d b C δ) (u v : ℝ) : ‖p u - p v‖ ≤ C * |u - v| := by
  simpa using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
    (fun s _ => (h.hasDerivAt s).hasDerivWithinAt) (fun s _ => h.norm_velocity_le s) convex_univ
    (mem_univ v) (mem_univ u)

/-- After a time a piece is exponentially near its point and varies exponentially little. -/
theorem norm_le_of_le (h : IsDecayingPiece p d b C δ) (hδ : 0 ≤ δ) {m u v : ℝ} (hm : 0 ≤ m)
    (hu : m ≤ u) (hv : m ≤ v) :
    ‖p u - b‖ ≤ C * Real.exp (-δ * m) ∧ ‖p u - p v‖ ≤ C * Real.exp (-δ * m) * |u - v| := by
  have hexp : ∀ {s}, m ≤ s → C * Real.exp (-δ * s) ≤ C * Real.exp (-δ * m) := fun hs =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) h.nonneg
  refine ⟨(h.norm_sub_le u (hm.trans hu)).trans (hexp hu), ?_⟩
  simpa using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Ici m)
    (fun s _ => (h.hasDerivAt s).hasDerivWithinAt)
    (fun s hs => (h.norm_velocity_le_exp s (hm.trans hs)).trans (hexp hs)) (convex_Ici m)
    (mem_Ici.2 hv) (mem_Ici.2 hu)

end IsDecayingPiece

/-- The cut-off and its derivative are bounded and Lipschitz, and the derivative vanishes outside
the interval of splicing. -/
theorem exists_spliceCutOff_bounds : ∃ D : ℝ, 0 ≤ D ∧ (∀ t, |deriv spliceCutOff t| ≤ D) ∧
    (∀ t t', |spliceCutOff t - spliceCutOff t'| ≤ D * |t - t'|) ∧
    (∀ t t', |deriv spliceCutOff t - deriv spliceCutOff t'| ≤ D * |t - t'|) ∧
    ∀ t, 1 ≤ |t| → deriv spliceCutOff t = 0 := by
  have h0 : ∀ t, 1 ≤ |t| → deriv spliceCutOff t = 0 := fun t ht => by
    rcases le_abs.1 ht with h | h
    · refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun s => ?_)
      rw [spliceCutOff_of_ge h]
      exact (spliceCutOff_mem s).1
    · refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun s => ?_)
      rw [spliceCutOff_of_le (t := t) (by linarith)]
      exact (spliceCutOff_mem s).2
  have hd : ContDiff ℝ ∞ (deriv spliceCutOff) :=
    (contDiff_infty_iff_deriv.1 contDiff_spliceCutOff).2
  have hsupp : ∀ {f : ℝ → ℝ}, (∀ t, 1 ≤ |t| → f t = 0) → HasCompactSupport f := fun hf =>
    HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht => hf t (by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h | h
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl h.le))
  obtain ⟨D, hD⟩ := hd.continuous.bounded_above_of_compact_support (hsupp h0)
  have hc : HasCompactSupport (deriv spliceCutOff) := hsupp h0
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc
    (hd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)) one_ne_zero
  refine ⟨max D L, le_max_of_le_right L.2, fun t => le_max_of_le_left (hD t), fun t t' => ?_,
    fun t t' => ?_, h0⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left D L) (abs_nonneg _))
    simpa using Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
      (fun s _ => (contDiff_spliceCutOff.differentiable (by simp)) s) (fun s _ => hD s) convex_univ
      (mem_univ t') (mem_univ t)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right D L) (abs_nonneg _))
    simpa [Real.dist_eq] using hL.dist_le_mul t t'

/-- A spliced path as a sum of its pieces. -/
theorem preglue_eq (b : Z) (p p' : ℝ → Z) (T t : ℝ) :
    preglue b p p' T t = spliceCutOff t • p (t + T) + (1 - spliceCutOff t) • p' (t - T) := by
  rw [preglue]
  module

/-- The difference of two multiples. -/
theorem norm_smul_sub_smul_le (r r' : ℝ) (x x' : Z) :
    ‖r • x - r' • x'‖ ≤ |r - r'| * ‖x‖ + |r'| * ‖x - x'‖ := by
  have h : r • x - r' • x' = (r - r') • x + r' • (x - x') := by module
  rw [h]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

/-- A convex combination is bounded by a bound of its terms. -/
theorem norm_spliceCutOff_add_le {t r : ℝ} {x y : Z} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖spliceCutOff t • x + (1 - spliceCutOff t) • y‖ ≤ r :=
  mem_closedBall_zero_iff.1 ((convex_closedBall (0 : Z) r) (mem_closedBall_zero_iff.2 hx)
    (mem_closedBall_zero_iff.2 hy) (spliceCutOff_mem t).1 (sub_nonneg.2 (spliceCutOff_mem t).2)
    (add_sub_cancel _ _))

variable {p d p' d' : ℝ → Z} {b : Z} {C δ : ℝ}

/-- The spliced path is bounded by the bound of the pieces. -/
theorem norm_preglue_le (hp : IsDecayingPiece p d b C δ)
    (hp' : IsDecayingPiece (fun s => p' (-s)) (fun s => -d' (-s)) b C δ) (T t : ℝ) :
    ‖preglue b p p' T t‖ ≤ C := by
  rw [preglue_eq]
  exact norm_spliceCutOff_add_le (hp.norm_le _) (by simpa using hp'.norm_le (-(t - T)))

/-- **The spliced path is Lipschitz in the length and the time together.** -/
theorem exists_norm_preglue_sub_le (hp : IsDecayingPiece p d b C δ)
    (hp' : IsDecayingPiece (fun s => p' (-s)) (fun s => -d' (-s)) b C δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T T' t t',
      ‖preglue b p p' T t - preglue b p p' T' t'‖ ≤ K * (|T - T'| + |t - t'|) := by
  obtain ⟨D, hD, -, hcut, -, -⟩ := exists_spliceCutOff_bounds
  have hC := hp.nonneg
  refine ⟨2 * D * C + C, by positivity, fun T T' t t' => ?_⟩
  set Δ := |T - T'| + |t - t'| with hΔ
  have hd : |spliceCutOff t - spliceCutOff t'| ≤ D * Δ :=
    (hcut t t').trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hD)
  have h1 : ‖p (t + T) - p (t' + T')‖ ≤ C * Δ :=
    (hp.norm_sub_sub_le _ _).trans (mul_le_mul_of_nonneg_left (by
      rw [show t + T - (t' + T') = (T - T') + (t - t') by ring]
      exact abs_add_le _ _) hC)
  have h2 : ‖p' (t - T) - p' (t' - T')‖ ≤ C * Δ := by
    have h := hp'.norm_sub_sub_le (-(t - T)) (-(t' - T'))
    simp only [neg_neg] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [show -(t - T) - -(t' - T') = (T - T') + (t' - t) by ring, hΔ, abs_sub_comm t t']
    exact abs_add_le _ _
  have h : preglue b p p' T t - preglue b p p' T' t' =
      (spliceCutOff t - spliceCutOff t') • (p (t + T) - p' (t - T)) +
        (spliceCutOff t' • (p (t + T) - p (t' + T')) +
          (1 - spliceCutOff t') • (p' (t - T) - p' (t' - T'))) := by
    simp only [preglue_eq]
    module
  rw [h]
  refine (norm_add_le _ _).trans ((add_le_add ?_ (norm_spliceCutOff_add_le h1 h2)).trans_eq
    (show 2 * D * C * Δ + C * Δ = _ by ring))
  rw [norm_smul, Real.norm_eq_abs]
  calc |spliceCutOff t - spliceCutOff t'| * ‖p (t + T) - p' (t - T)‖ ≤ D * Δ * (C + C) :=
        mul_le_mul hd ((norm_sub_le _ _).trans
          (add_le_add (hp.norm_le _) (by simpa using hp'.norm_le (-(t - T)))))
          (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- **The neck.**  Between the times `-1` and `1` both translated pieces and the spliced path are
exponentially near the point, and their variation is exponentially small. -/
theorem exists_neck_bounds (hp : IsDecayingPiece p d b C δ)
    (hp' : IsDecayingPiece (fun s => p' (-s)) (fun s => -d' (-s)) b C δ) (hδ : 0 ≤ δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m T T' t t', 1 ≤ m → m ≤ T → m ≤ T' → |t| ≤ 1 → |t'| ≤ 1 →
      (‖p (t + T) - b‖ ≤ K * Real.exp (-δ * m) ∧ ‖p' (t - T) - b‖ ≤ K * Real.exp (-δ * m) ∧
        ‖preglue b p p' T t - b‖ ≤ K * Real.exp (-δ * m)) ∧
      ‖p (t + T) - p (t' + T')‖ ≤ K * Real.exp (-δ * m) * (|T - T'| + |t - t'|) ∧
      ‖p' (t - T) - p' (t' - T')‖ ≤ K * Real.exp (-δ * m) * (|T - T'| + |t - t'|) ∧
      ‖preglue b p p' T t - preglue b p p' T' t'‖ ≤
        K * Real.exp (-δ * m) * (|T - T'| + |t - t'|) := by
  obtain ⟨D, hD, -, hcut, -, -⟩ := exists_spliceCutOff_bounds
  have hC := hp.nonneg
  refine ⟨(2 * D + 1) * (C * Real.exp δ), by positivity,
    fun m T T' t t' hm hT hT' ht ht' => ?_⟩
  obtain ⟨htl, htr⟩ := abs_le.1 ht
  obtain ⟨htl', htr'⟩ := abs_le.1 ht'
  set ε := C * Real.exp δ * Real.exp (-δ * m) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hεm : C * Real.exp (-δ * (m - 1)) = ε := by
    rw [hε, mul_assoc, ← Real.exp_add]
    ring_nf
  set Δ := |T - T'| + |t - t'| with hΔ
  obtain ⟨a₁, b₁⟩ := hp.norm_le_of_le hδ (sub_nonneg.2 hm) (u := t + T) (v := t' + T')
    (by linarith) (by linarith)
  obtain ⟨a₂, b₂⟩ := hp'.norm_le_of_le hδ (sub_nonneg.2 hm) (u := -(t - T)) (v := -(t' - T'))
    (by linarith) (by linarith)
  rw [hεm] at a₁ b₁ a₂ b₂
  simp only [neg_neg] at a₂ b₂
  have c₁ : ‖p (t + T) - p (t' + T')‖ ≤ ε * Δ := b₁.trans (mul_le_mul_of_nonneg_left (by
    rw [show t + T - (t' + T') = (T - T') + (t - t') by ring]
    exact abs_add_le _ _) hε0)
  have c₂ : ‖p' (t - T) - p' (t' - T')‖ ≤ ε * Δ := b₂.trans (mul_le_mul_of_nonneg_left (by
    rw [show -(t - T) - -(t' - T') = (T - T') + (t' - t) by ring, hΔ, abs_sub_comm t t']
    exact abs_add_le _ _) hε0)
  have hP : ‖preglue b p p' T t - b‖ ≤ ε := by
    rw [show preglue b p p' T t - b =
      spliceCutOff t • (p (t + T) - b) + (1 - spliceCutOff t) • (p' (t - T) - b) by
        simp [preglue]]
    exact norm_spliceCutOff_add_le a₁ a₂
  have h : preglue b p p' T t - preglue b p p' T' t' =
      (spliceCutOff t - spliceCutOff t') • (p (t + T) - b - (p' (t - T) - b)) +
        (spliceCutOff t' • (p (t + T) - p (t' + T')) +
          (1 - spliceCutOff t') • (p' (t - T) - p' (t' - T'))) := by
    simp only [preglue_eq]
    module
  have c₃ : ‖preglue b p p' T t - preglue b p p' T' t'‖ ≤ (2 * D + 1) * ε * Δ := by
    rw [h]
    refine (norm_add_le _ _).trans ((add_le_add ?_ (norm_spliceCutOff_add_le c₁ c₂)).trans_eq
      (show 2 * D * ε * Δ + ε * Δ = _ by ring))
    rw [norm_smul, Real.norm_eq_abs]
    calc |spliceCutOff t - spliceCutOff t'| * ‖p (t + T) - b - (p' (t - T) - b)‖
        ≤ D * Δ * (ε + ε) :=
          mul_le_mul ((hcut t t').trans (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (abs_nonneg _)) hD))
            ((norm_sub_le _ _).trans (add_le_add a₁ a₂)) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hK : ε ≤ (2 * D + 1) * ε := le_mul_of_one_le_left hε0 (by linarith)
  have hΔ0 : 0 ≤ Δ := by positivity
  rw [show (2 * D + 1) * (C * Real.exp δ) * Real.exp (-δ * m) = (2 * D + 1) * ε by rw [hε]; ring]
  exact ⟨⟨a₁.trans hK, a₂.trans hK, hP.trans hK⟩, c₁.trans (mul_le_mul_of_nonneg_right hK hΔ0),
    c₂.trans (mul_le_mul_of_nonneg_right hK hΔ0), c₃⟩

end FarTopology.InstantonClosed

end
