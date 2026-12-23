/-
Arcs of the disc: the straight chord, and the directions at the ends.
-/
import Canon.Lemmas.Skein.DiscArc.Heights
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Arcs of the disc

The straight chord between two points of the unit circle is an arc of the open unit disc.  The
disc lies on the inner side of the tangent line of the circle at each of the two points, and the
chord leaves the first point, and reaches the second, strictly inwards.  Two vectors which a
linear functional separates from the origin, one of them weakly and the other strictly, have
positive components along a common direction: this is how the velocity of any arc of the disc
at an end is compared with the velocity of the chord, even when the arc is tangent to the circle
there.

## Main definitions and statements

* `Skein.DiscArc.IsArc K P Q γ`: the curve `γ` is an embedded regular arc of `K` from `P` to `Q`.
* `Skein.DiscArc.IsPlanarBand.isArc_core`: the core of a vertical planar band is an arc.
* `Skein.DiscArc.chordArc P Q`, `Skein.DiscArc.isArc_chordArc`: the straight chord.
* `Skein.DiscArc.inner_neg_sub_nonneg`, `Skein.DiscArc.inner_neg_sub_pos`: the tangent line of
  the unit circle at a point supports the disc, and a chord from the point leaves it inwards.
* `Skein.DiscArc.exists_inner_pos_of_nonneg`: the common direction.
-/

open scoped ContDiff InnerProductSpace Topology
open Set

noncomputable section

namespace Skein.DiscArc

/-- The curve `γ` is an *arc* of the region `K` from the point `P` to the point `Q`: on `[0, 1]`
it is smooth, injective and regular, it runs in `K` for `0 < t < 1`, it starts at `P` and ends
at `Q`. -/
structure IsArc (K : Set (EuclideanSpace ℝ (Fin 2))) (P Q : EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ γ (Icc 0 1)
  injOn : InjOn γ (Icc 0 1)
  deriv_ne_zero : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin γ (Icc 0 1) t ≠ 0
  mem : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ K
  start : γ 0 = P
  finish : γ 1 = Q

/-- The core of a vertical planar band with injective core is an arc. -/
theorem IsPlanarBand.isArc_core {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P Q : EuclideanSpace ℝ (Fin 2)} {g : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {z : ℝ × ℝ → ℝ}
    (hb : IsPlanarBand K P Q g z) (hvert : ∀ p ∈ bandRect, g p = g (p.1, 0))
    (hinj : InjOn (fun t => g (t, 0)) (Icc 0 1)) : IsArc K P Q (fun t => g (t, 0)) :=
  ⟨hb.contDiffOn_core, hinj, fun _ ht => hb.derivWithin_core_ne_zero hvert ht,
    fun t ht => hb.mem (t, 0) ⟨Ioo_subset_Icc_self ht, by norm_num, by norm_num⟩ ht.1 ht.2,
    hb.start 0 ⟨by norm_num, by norm_num⟩, hb.finish 0 ⟨by norm_num, by norm_num⟩⟩

/-- A nonzero vector of the plane has a nonzero orthogonal vector. -/
theorem exists_ne_zero_inner_eq_zero {ν : EuclideanSpace ℝ (Fin 2)} (hν : ν ≠ 0) :
    ∃ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 ∧ ⟪ν, w⟫_ℝ = 0 := by
  refine ⟨!₂[-ν 1, ν 0], fun h => hν ?_, ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp at h0 h1
    ext i
    fin_cases i
    · simpa using h1
    · simpa using h0
  · simp [PiLp.inner_apply, Fin.sum_univ_two]
    ring

variable {P Q : EuclideanSpace ℝ (Fin 2)} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}

/-! ### The straight chord -/

/-- The straight chord from `P` to `Q`. -/
def chordArc (P Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  P + t • (Q - P)

/-- The velocity of the straight chord. -/
theorem derivWithin_chordArc (P Q : EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : derivWithin (chordArc P Q) (Icc 0 1) t = Q - P := by
  have h : HasDerivAt (fun t : ℝ => P + t • (Q - P)) ((1 : ℝ) • (Q - P)) t :=
    ((hasDerivAt_id t).smul_const (Q - P)).const_add P
  rw [one_smul] at h
  exact h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

/-- The straight chord between two distinct points of the unit circle is an arc of the open
unit disc. -/
theorem isArc_chordArc (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (hPQ : P ≠ Q) :
    IsArc (Metric.ball 0 1) P Q (chordArc P Q) := by
  refine ⟨?_, ?_, fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
  · exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
  · intro t _ t' _ h
    simp only [chordArc, add_right_inj] at h
    exact smul_left_injective ℝ (sub_ne_zero.2 hPQ.symm) h
  · rw [derivWithin_chordArc P Q ht]
    exact sub_ne_zero.2 hPQ.symm
  · have e : chordArc P Q t = (1 - t) • P + t • Q := by
      simp only [chordArc, smul_sub, sub_smul, one_smul]
      abel
    rw [mem_ball_zero_iff, e]
    exact norm_combo_lt_of_ne hP.le hQ.le hPQ (by linarith [ht.2]) ht.1 (by ring)
  · simp [chordArc]
  · simp [chordArc]

/-- The closed unit disc lies on the inner side of the tangent line of the unit circle at its
point `P`: the functional `⟪-P, ·⟫`, measured from `P`, is nonnegative on it. -/
theorem inner_neg_sub_nonneg (hP : ‖P‖ = 1) {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ 1) :
    0 ≤ ⟪-P, x - P⟫_ℝ := by
  have h := real_inner_le_norm P x
  rw [hP, one_mul] at h
  rw [inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq, hP]
  linarith

/-- The chord from a point `P` of the unit circle to another point of the circle leaves `P`
strictly inwards. -/
theorem inner_neg_sub_pos (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (hPQ : P ≠ Q) :
    0 < ⟪-P, Q - P⟫_ℝ := by
  have h := (inner_lt_one_iff_real_of_norm_eq_one hP hQ).2 hPQ
  rw [inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq, hP]
  linarith

/-- Two vectors `a ≠ 0` and `b` which a linear functional separates from the origin, weakly for
`a` and strictly for `b`, have positive components along a common direction. -/
theorem exists_inner_pos_of_nonneg {a b e : EuclideanSpace ℝ (Fin 2)} (ha : a ≠ 0)
    (hea : 0 ≤ ⟪e, a⟫_ℝ) (heb : 0 < ⟪e, b⟫_ℝ) :
    ∃ ν : EuclideanSpace ℝ (Fin 2), 0 < ⟪ν, a⟫_ℝ ∧ 0 < ⟪ν, b⟫_ℝ := by
  refine ⟨(|⟪a, b⟫_ℝ| + 1) • e + ⟪e, b⟫_ℝ • a, ?_, ?_⟩
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 : 0 ≤ (|⟪a, b⟫_ℝ| + 1) * ⟪e, a⟫_ℝ := mul_nonneg (by positivity) hea
    have h2 : 0 < ⟪e, b⟫_ℝ * ⟪a, a⟫_ℝ := mul_pos heb (real_inner_self_pos.2 ha)
    linarith
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 : 0 < |⟪a, b⟫_ℝ| + 1 + ⟪a, b⟫_ℝ := by linarith [neg_abs_le ⟪a, b⟫_ℝ]
    nlinarith [mul_pos heb h1]

end Skein.DiscArc
