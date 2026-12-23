/-
The class of vertical strands through a flat disk whose boundary circle has the framing of the disk.
-/
import Canon.Tangle.FramedRibbon
import Canon.Lemmas.Tangle.FramedExamples
import Canon.Lemmas.Tangle.GraphBraid.Levels
import Canon.Lemmas.Tangle.Ribbon.FTRibbon
import Canon.Lemmas.Tangle.Ribbon.StrandPass
import Canon.Lemmas.Tangle.Ribbon.WordClassBlackboard

/-!
# Strands through a disk

A circle that bounds a flat disk and has its framing, with vertical strands through the disk, is
drawn as a minimum, the right side of the circle passing in front of the strands and back behind
them, and a maximum.

## Main definitions

* `StatementNotions.encircledStrands v`: this class of framed tangles, written with the braiding.

## Main results

* `StatementNotions.RingClass.isMorseWord_ringed`: the diagram of the strands with the circle.
* `StatementNotions.isMember_encircledStrands`: strands through a disk have this class.
-/

open Set CategoryTheory MonoidalCategory TangleB Real Autonomous.WordCat
open scoped ContDiff

noncomputable section

namespace StatementNotions

namespace RingClass

/-! ### Vertical strands with a ring -/

/-- The ring: an ellipse about the middle of the box, its lower half in front. -/
def rimCurve (W R t : ℝ) : ℝ × ℝ × ℝ :=
  (W / 2 + R * cos (2 * π * t), sin (2 * π * t) / 2, 1 / 2 + sin (2 * π * t) / 4)

/-- The point of the ring at the angle with cosine `c` and sine `s`, with its velocity. -/
def rimJet (W R c s : ℝ) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  ((W / 2 + R * c, s / 2, 1 / 2 + s / 4), (-(2 * π * R * s), π * c, π * c / 2))

/-- The velocity of the ring. -/
theorem hasDerivAt_rimCurve (W R t : ℝ) : HasDerivAt (rimCurve W R)
    (rimJet W R (cos (2 * π * t)) (sin (2 * π * t))).2 t := by
  have h : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have hs := h.sin
  have hc := h.cos
  have h1 := (hc.const_mul R).const_add (W / 2)
  have h2 := hs.div_const 2
  have h3 := (hs.div_const 4).const_add (1 / 2)
  have := h1.prodMk (h2.prodMk h3)
  refine this.congr_deriv ?_
  simp only [rimJet, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- The ring is smooth. -/
theorem contDiff_rimCurve (W R : ℝ) : ContDiff ℝ ∞ (rimCurve W R) := by
  unfold rimCurve
  fun_prop

/-- The points of the ring with their velocities. -/
theorem rimCurve_eq (W R t : ℝ) : (rimCurve W R t, deriv (rimCurve W R) t) =
    rimJet W R (cos (2 * π * t)) (sin (2 * π * t)) := by
  rw [(hasDerivAt_rimCurve W R t).deriv]
  rfl

/-- Points of the ring at different parameters of one period are different. -/
theorem rimCurve_injOn {W R : ℝ} (hR : 0 < R) {t t' : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (ht' : t' ∈ Ico (0 : ℝ) 1) (h : rimCurve W R t = rimCurve W R t') : t = t' := by
  simp only [rimCurve, Prod.mk.injEq] at h
  have hc : cos (2 * π * t) = cos (2 * π * t') := mul_left_cancel₀ hR.ne' (by linarith [h.1])
  have hs : sin (2 * π * t) = sin (2 * π * t') := by linarith [h.2.1]
  have h0 := Real.Angle.cos_sin_inj hc hs
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h0
  obtain ⟨k, hk⟩ := h0
  have h2 : t - t' = k := by
    have : 2 * π * (t - t' - k) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left (by positivity)
    linarith
  have h3 : k = 0 := by
    have h4 : (k : ℝ) < 1 := by linarith [ht.2, ht'.1]
    have h5 : (-1 : ℝ) < k := by linarith [ht.1, ht'.2]
    have h6 : k < 1 := by exact_mod_cast h4
    have h7 : -1 < k := by exact_mod_cast h5
    omega
  rw [h3, Int.cast_zero] at h2
  linarith

/-- Vertical strands with the directions `v` over the points `p i`, and a ring round them. -/
def ringed (v : List Bool) {W R : ℝ} (hR : 0 < R) (hW : R < W / 2) (p : Fin v.length → ℝ)
    (hp : Function.Injective p) (hpR : ∀ i, |p i - W / 2| < R) : TangleB v.length 1 where
  width := W
  height := 1
  width_pos := by linarith
  height_pos := one_pos
  arc i := Curve.strand (p i) 1 (v.get i)
  circle _ := rimCurve W R
  arc_contDiff _ := Curve.contDiff_strand _ _ _
  circle_contDiff _ := contDiff_rimCurve W R
  circle_periodic _ t := by
    have h : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
    simp only [rimCurve, h, cos_add_two_pi, sin_add_two_pi]
  arc_deriv_ne_zero _ t _ := Curve.deriv_strand_ne_zero _ one_ne_zero _ t
  circle_deriv_ne_zero _ t h := by
    rw [(hasDerivAt_rimCurve W R t).deriv] at h
    simp only [rimJet, Prod.mk_eq_zero, neg_eq_zero, mul_eq_zero, pi_ne_zero, hR.ne', false_or,
      OfNat.ofNat_ne_zero, or_false] at h
    have := sin_sq_add_cos_sq (2 * π * t)
    rw [h.1, h.2.1] at this
    norm_num at this
  arc_injective _ _ _ _ _ _ h := Curve.strand_family_injective hp one_ne_zero (fun i => v.get i) h
  circle_injective j j' t ht t' ht' h := ⟨Subsingleton.elim j j', rimCurve_injOn hR ht ht' h⟩
  arc_ne_circle i _ t _ t' h := by
    simp only [Curve.strand, rimCurve, Prod.mk.injEq] at h
    obtain ⟨h1, h2, -⟩ := h
    have hs : sin (2 * π * t') = 0 := by linarith
    have hc := sin_sq_add_cos_sq (2 * π * t')
    rw [hs] at hc
    have hc' : |cos (2 * π * t')| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
      linarith
    have := hpR i
    rw [h1, add_sub_cancel_left, abs_mul, hc', abs_of_pos hR, mul_one] at this
    exact lt_irrefl _ this
  arc_mem_openBox i _ ht := Curve.strand_mem_box
    ⟨by linarith [(abs_lt.1 (hpR i)).1], by linarith [(abs_lt.1 (hpR i)).2]⟩ _ ht
  circle_mem_openBox _ t := by
    have h1 := neg_one_le_cos (2 * π * t)
    have h2 := cos_le_one (2 * π * t)
    have h3 := neg_one_le_sin (2 * π * t)
    have h4 := sin_le_one (2 * π * t)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [rimCurve] <;> nlinarith
  arc_zero_mem i := Curve.strand_zero_mem_ends
    ⟨by linarith [(abs_lt.1 (hpR i)).1], by linarith [(abs_lt.1 (hpR i)).2]⟩ _
  arc_one_mem i := Curve.strand_one_mem_ends
    ⟨by linarith [(abs_lt.1 (hpR i)).1], by linarith [(abs_lt.1 (hpR i)).2]⟩ _

section Jets

variable {v : List Bool} {W R : ℝ} {hR : 0 < R} {hW : R < W / 2} {p : Fin v.length → ℝ}
  {hp : Function.Injective p} {hpR : ∀ i, |p i - W / 2| < R}

/-- The point of the `i`-th strand at the height `z`, with its velocity. -/
def strandJet (v : List Bool) (p : Fin v.length → ℝ) (i : Fin v.length) (z : ℝ) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  ((p i, 0, z), (0, 0, if v.get i then -1 else 1))

/-- The points of the tangle with their velocities. -/
theorem mem_jets_ringed {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    j ∈ (ringed v hR hW p hp hpR).jets ↔ (∃ i, ∃ z ∈ Icc (0 : ℝ) 1, j = strandJet v p i z) ∨
      ∃ c s, c ^ 2 + s ^ 2 = 1 ∧ j = rimJet W R c s := by
  refine or_congr (exists_congr fun i => ?_) ⟨?_, ?_⟩
  · show (∃ t ∈ Icc (0 : ℝ) 1, j = (Curve.strand (p i) 1 (v.get i) t,
      deriv (Curve.strand (p i) 1 (v.get i)) t)) ↔ _
    simp only [Curve.deriv_strand, Curve.strand, strandJet, one_mul]
    cases v.get i
    · rfl
    · constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨1 - z, ⟨by linarith [hz.2], by linarith [hz.1]⟩, by simp⟩
  · rintro ⟨-, t, rfl⟩
    exact ⟨_, _, cos_sq_add_sin_sq _, rimCurve_eq W R t⟩
  · rintro ⟨c, s, h, rfl⟩
    have hn : ‖(⟨c, s⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h, Real.sqrt_one]
    have h1 := Complex.norm_mul_cos_arg ⟨c, s⟩
    have h2 := Complex.norm_mul_sin_arg ⟨c, s⟩
    rw [hn, one_mul] at h1 h2
    refine ⟨0, Complex.arg ⟨c, s⟩ / (2 * π), ?_⟩
    show _ = (rimCurve W R _, deriv (rimCurve W R) _)
    rw [rimCurve_eq, mul_div_cancel₀ _ (by positivity), h1, h2]

/-- The word of a window of a level that no point of the ring lies over. -/
theorem isStrandWord_ringed {x₀ x₁ z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) {σ : List (Fin v.length)}
    (hσ : σ.Pairwise fun i j => p i < p j) (hmem : ∀ i, i ∈ σ ↔ x₀ < p i ∧ p i < x₁)
    (hring : ∀ c s, c ^ 2 + s ^ 2 = 1 → 1 / 2 + s / 4 = z → x₀ < W / 2 + R * c →
      x₁ ≤ W / 2 + R * c) :
    (ringed v hR hW p hp hpR).IsStrandWord x₀ x₁ z (σ.map v.get) := by
  refine ⟨σ.map fun i => strandJet v p i z, fun j => ?_, List.pairwise_map.2 hσ, ?_, ?_⟩
  · rw [List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨mem_jets_ringed.2 (Or.inl ⟨i, z, hz, rfl⟩), rfl, (hmem i).1 hi⟩
    · rintro ⟨hj, hjz, h0, h1⟩
      rcases mem_jets_ringed.1 hj with ⟨i, z', -, rfl⟩ | ⟨c, s, hcs, rfl⟩
      · obtain rfl : z' = z := hjz
        exact ⟨i, (hmem i).2 ⟨h0, h1⟩, rfl⟩
      · exact absurd h1 (not_lt.2 (hring c s hcs hjz h0))
  · intro j hj
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hj
    simp only [strandJet]
    split_ifs <;> norm_num
  · unfold jetSigns
    rw [List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [strandJet, Function.comp_apply]
    cases v.get i <;> norm_num

/-- On the left of its middle the ring runs downwards. -/
theorem isStrandWord_ringed_left (hleft : ∀ i, W / 2 ≤ p i) {s : ℝ} (hs : s ^ 2 < 1) :
    (ringed v hR hW p hp hpR).IsStrandWord 0 (W / 2) (1 / 2 + s / 4) [true] := by
  have hq : 0 < √(1 - s ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hq2 : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by linarith)
  have hq1 : √(1 - s ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
  refine ⟨[rimJet W R (-√(1 - s ^ 2)) s], fun j => ?_, List.pairwise_singleton _ _, ?_, ?_⟩
  · rw [List.mem_singleton]
    constructor
    · rintro rfl
      refine ⟨mem_jets_ringed.2 (Or.inr ⟨_, s, by rw [neg_sq, hq2]; ring, rfl⟩), rfl, ?_, ?_⟩
      · show 0 < W / 2 + R * -√(1 - s ^ 2)
        nlinarith
      · show W / 2 + R * -√(1 - s ^ 2) < W / 2
        nlinarith
    · rintro ⟨hj, hjz, h0, h1⟩
      rcases mem_jets_ringed.1 hj with ⟨i, z', -, rfl⟩ | ⟨c, s', hcs, rfl⟩
      · exact absurd h1 (not_lt.2 (hleft i))
      · have h1' : W / 2 + R * c < W / 2 := h1
        have hjz' : 1 / 2 + s' / 4 = 1 / 2 + s / 4 := hjz
        obtain rfl : s' = s := by linarith
        have hc : c < 0 := by nlinarith
        have : (-c) = √(1 - s' ^ 2) := by
          rw [← Real.sqrt_sq (neg_pos.2 hc).le]
          congr 1
          linarith
        rw [← this, neg_neg]
  · intro j hj
    rw [List.mem_singleton.1 hj]
    show π * -√(1 - s ^ 2) / 2 ≠ 0
    have := mul_pos pi_pos hq
    exact ne_of_lt (by linarith)
  · show [true] = [decide (π * -√(1 - s ^ 2) / 2 < 0)]
    have := mul_pos pi_pos hq
    rw [decide_eq_true (by linarith)]

/-- The lowest and the highest point of the ring. -/
theorem isTurn_ringed (top : Bool) (hne : ∀ i, p i ≠ W / 2) :
    (ringed v hR hW p hp hpR).IsTurn (W / 2, if top then 3 / 4 else 1 / 4) top (!top) := by
  let t : ℝ := if top then 1 / 4 else 3 / 4
  have hct : cos (2 * π * t) = 0 ∧ sin (2 * π * t) = if top then 1 else -1 := by
    cases top
    · have h : 2 * π * t = π / 2 + π := by simp only [t]; norm_num; ring
      rw [h, cos_add_pi, sin_add_pi, cos_pi_div_two, sin_pi_div_two]
      simp
    · have h : 2 * π * t = π / 2 := by simp only [t]; norm_num; ring
      rw [h, cos_pi_div_two, sin_pi_div_two]
      simp
  have hd : deriv (rimCurve W R) t = (rimJet W R 0 (if top then 1 else -1)).2 := by
    rw [(hasDerivAt_rimCurve W R t).deriv, hct.1, hct.2]
  have h2 : iteratedDeriv 2 (fun τ => (rimCurve W R τ).2.2) t =
      if top then -π ^ 2 else π ^ 2 := by
    have h (t : ℝ) : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have h1 : deriv (fun τ => (rimCurve W R τ).2.2) = fun τ => cos (2 * π * τ) * (2 * π) / 4 :=
      funext fun τ => (((h τ).sin.div_const 4).const_add (1 / 2)).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1,
      (((h t).cos.mul_const (2 * π)).div_const 4).deriv, hct.2]
    cases top <;> simp <;> ring
  have hpi := pi_pos
  refine ⟨Sum.inr 0, t, mem_univ t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ((rimCurve W R t).1, (rimCurve W R t).2.2) = _
    simp only [rimCurve, hct.1, hct.2]
    cases top <;> norm_num
  · show (deriv (rimCurve W R) t).2.2 = 0
    simp [hd, rimJet]
  · show if top = true then iteratedDeriv 2 (fun τ => (rimCurve W R τ).2.2) t < 0 else
      0 < iteratedDeriv 2 (fun τ => (rimCurve W R τ).2.2) t
    rw [h2]
    cases top <;> simp <;> positivity
  · show (deriv (rimCurve W R) t).1 ≠ 0
    rw [hd]
    cases top <;> simp [rimJet, hR.ne', pi_ne_zero]
  · show _ ↔ 0 < (deriv (rimCurve W R) t).1
    rw [hd]
    have : 0 < π * R := by positivity
    cases top <;> simp [rimJet] <;> nlinarith
  · intro j hj hq
    show j.1 = rimCurve W R t
    rcases mem_jets_ringed.1 hj with ⟨i, z', -, rfl⟩ | ⟨c, s', hcs, rfl⟩
    · exact absurd (Prod.ext_iff.1 hq).1 (hne i)
    · have h1 : W / 2 + R * c = W / 2 := (Prod.ext_iff.1 hq).1
      have h2 : 1 / 2 + s' / 4 = if top then 3 / 4 else 1 / 4 := (Prod.ext_iff.1 hq).2
      have hc : c = 0 := by
        have : R * c = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hR.ne'
      have hs : s' = if top then 1 else -1 := by
        cases top <;> simp at h2 ⊢ <;> linarith
      simp only [rimJet, rimCurve, hct.1, hct.2, hc, hs]

/-- Only the ring and one strand lie over a crossing. -/
theorem eq_or_eq_ringed {i : Fin v.length} {k s : ℝ} (hi : p i = W / 2 + R * k)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ (ringed v hR hW p hp hpR).jets)
    (hq : proj j.1 = (p i, 1 / 2 + s / 4)) :
    j.1 = (rimJet W R k s).1 ∨ j.1 = (strandJet v p i (1 / 2 + s / 4)).1 := by
  rcases mem_jets_ringed.1 hj with ⟨m, z', -, rfl⟩ | ⟨c, s', -, rfl⟩
  · have h1 : p m = p i := (Prod.ext_iff.1 hq).1
    have h2 : z' = 1 / 2 + s / 4 := (Prod.ext_iff.1 hq).2
    rw [hp h1, h2]
    exact Or.inr rfl
  · have h1 : W / 2 + R * c = p i := (Prod.ext_iff.1 hq).1
    have h2 : 1 / 2 + s' / 4 = 1 / 2 + s / 4 := (Prod.ext_iff.1 hq).2
    have hc : c = k := mul_left_cancel₀ hR.ne' (by linarith)
    have hs' : s' = s := by linarith
    rw [hc, hs']
    exact Or.inl rfl

/-- In its lower half the ring passes in front of a strand. -/
theorem isCross_ringed_lower {i : Fin v.length} {k s : ℝ} (hk : 0 < k) (hs : s < 0)
    (h : k ^ 2 + s ^ 2 = 1) (hi : p i = W / 2 + R * k) :
    (ringed v hR hW p hp hpR).IsCross (p i, 1 / 2 + s / 4) true false (v.get i) := by
  have hz : 1 / 2 + s / 4 ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith, by linarith⟩
  have hpi := pi_pos
  refine ⟨rimJet W R k s, mem_jets_ringed.2 (Or.inr ⟨k, s, h, rfl⟩), strandJet v p i _,
    mem_jets_ringed.2 (Or.inl ⟨i, _, hz, rfl⟩), Prod.ext hi.symm rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · show s / 2 ≠ 0
    exact ne_of_lt (by linarith)
  · exact fun j hj hq => eq_or_eq_ringed hi hj hq
  · show π * k / 2 ≠ 0
    positivity
  · show (if v.get i then (-1 : ℝ) else 1) ≠ 0
    split_ifs <;> norm_num
  · show 0 / _ < -(2 * π * R * s) / (π * k / 2)
    rw [zero_div]
    exact div_pos (by nlinarith [mul_pos hpi hR]) (by positivity)
  · show true = true ↔ s / 2 < 0
    exact iff_of_true rfl (by linarith)
  · show false = true ↔ π * k / 2 < 0
    exact iff_of_false Bool.false_ne_true (not_lt.2 (by positivity))
  · show v.get i = true ↔ (if v.get i then (-1 : ℝ) else 1) < 0
    cases v.get i <;> norm_num

/-- In its upper half the ring passes behind a strand. -/
theorem isCross_ringed_upper {i : Fin v.length} {k s : ℝ} (hk : 0 < k) (hs : 0 < s)
    (h : k ^ 2 + s ^ 2 = 1) (hi : p i = W / 2 + R * k) :
    (ringed v hR hW p hp hpR).IsCross (p i, 1 / 2 + s / 4) true (v.get i) false := by
  have hz : 1 / 2 + s / 4 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by nlinarith⟩
  have hpi := pi_pos
  refine ⟨strandJet v p i _, mem_jets_ringed.2 (Or.inl ⟨i, _, hz, rfl⟩), rimJet W R k s,
    mem_jets_ringed.2 (Or.inr ⟨k, s, h, rfl⟩), rfl, Prod.ext hi.symm rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · show 0 ≠ s / 2
    exact ne_of_lt (by linarith)
  · exact fun j hj hq => (eq_or_eq_ringed hi hj hq).symm
  · show (if v.get i then (-1 : ℝ) else 1) ≠ 0
    split_ifs <;> norm_num
  · show π * k / 2 ≠ 0
    positivity
  · show -(2 * π * R * s) / (π * k / 2) < 0 / _
    rw [zero_div]
    exact div_neg_of_neg_of_pos (by nlinarith [mul_pos hpi hR]) (by positivity)
  · show true = true ↔ 0 < s / 2
    exact iff_of_true rfl (by linarith)
  · show v.get i = true ↔ (if v.get i then (-1 : ℝ) else 1) < 0
    cases v.get i <;> norm_num
  · show false = true ↔ π * k / 2 < 0
    exact iff_of_false Bool.false_ne_true (not_lt.2 (by positivity))

end Jets

end RingClass

/-! ### The word of the ring -/

/-- Strands of the directions `v` with a circle round them: a minimum on their left, its right side
braided round all of them, and a maximum. -/
def encircledStrands (v : List Bool) : FT.of v ⟶ FT.of v :=
  (λ_ (FT.of v)).inv ≫
    (FramedHom.cup true : 𝟙_ FT ⟶ FT.of [true] ⊗ FT.of [false]) ▷ FT.of v ≫ (α_ _ _ _).hom ≫
    FT.of [true] ◁ ((β_ (FT.of [false]) (FT.of v)).hom ≫ (β_ (FT.of v) (FT.of [false])).hom) ≫
    (α_ _ _ _).inv ≫ (FramedHom.cap false : FT.of [true] ⊗ FT.of [false] ⟶ 𝟙_ FT) ▷ FT.of v ≫
    (λ_ (FT.of v)).hom

namespace RingClass

open RibbonCat in
/-- The slabs of a circle round the strands of `v`. -/
def ringSlabs (v : List Bool) : List (Slab RibbonCat.sig) :=
  [⟨[], .cup true, v⟩] ++ strandPass true false [true] v [] ++ blockPass true false [true] v [] ++
    [⟨[], .cap false, v⟩]

open RibbonCat in
/-- The slabs of the circle start and end at `v`. -/
theorem isPath_ringSlabs (v : List Bool) : IsPath v (ringSlabs v) v := by
  have h1 := isPath_strandPass true false [true] v []
  have h2 := isPath_blockPass true false [true] v []
  have h0 : IsPath (S := RibbonCat.sig) v [⟨[], .cup true, v⟩] ([true] ++ false :: (v ++ [])) :=
    ⟨by simp [Slab.src, Gen.dom], by simp [Slab.tgt, Gen.cod, IsPath]⟩
  have h3 : IsPath (S := RibbonCat.sig) ([true] ++ false :: (v ++ [])) [⟨[], .cap false, v⟩] v :=
    ⟨by simp [Slab.src, Gen.dom], by simp [Slab.tgt, Gen.cod, IsPath]⟩
  exact ((h0.append h1).append h2).append h3

/-- The circle round the strands of `v` in the presented ribbon category. -/
def ringWord (v : List Bool) : RibbonCat.ofList v ⟶ RibbonCat.ofList v :=
  (λ_ (RibbonCat.ofList v)).inv ≫ RibbonCat.cup true ▷ RibbonCat.ofList v ≫ (α_ _ _ _).hom ≫
    RibbonCat.pt true ◁ ((β_ (RibbonCat.pt false) (RibbonCat.ofList v)).hom ≫
      (β_ (RibbonCat.ofList v) (RibbonCat.pt false)).hom) ≫ (α_ _ _ _).inv ≫
    RibbonCat.cap false ▷ RibbonCat.ofList v ≫ (λ_ (RibbonCat.ofList v)).hom

open RibbonCat in
/-- The circle in the presented ribbon category is the class of its slabs. -/
theorem ringWord_eq (v : List Bool) : ringWord v = ofWord (ringSlabs v) (isPath_ringSlabs v) := by
  let w : Diag := Obj.mk v
  have h : (λ_ w).inv ≫ Diag.cup true ▷ w ≫ (α_ _ _ _).hom ≫
      Diag.pt true ◁ (Diag.braid (Diag.pt false) w ≫ Diag.braid w (Diag.pt false)) ≫
      (α_ _ _ _).inv ≫ Diag.cap false ▷ w ≫ (λ_ w).hom =
      homMk ⟨ringSlabs v, isPath_ringSlabs v⟩ := by
    refine homMk_congr ?_
    simp [Word.comp, Word.whiskerLeft, Word.whiskerRight, Word.ofEq, tensor_as, ringSlabs,
      strandPass_true, blockPass_true, braidSlabs_singleton, strandOver_map_addLeft,
      braidSlabs_map_addLeft, Word.gen, Diag.pt, w, Slab.addRight]
  exact congrArg proj.map h

/-- The class of framed tangles of the circle in the presented ribbon category. -/
theorem classFunctor_map_ringWord (v : List Bool) :
    FT.classFunctor.map (ringWord v) = encircledStrands v := by
  have hc : ∀ {a b c : RibbonCat} {f : a ⟶ b} {g : b ⟶ c} {f' : FT.classFunctor.obj a ⟶ _}
      {g' : FT.classFunctor.obj b ⟶ _}, FT.classFunctor.map f = f' → FT.classFunctor.map g = g' →
      FT.classFunctor.map (f ≫ g) = f' ≫ g' := fun hf hg => by
    rw [Functor.map_comp, hf, hg]
  refine hc (FT.classFunctor.map_id _) (hc ((FT.classFunctor_map_whiskerRight _ _).trans
    (congrArg (· ▷ FT.of v) (FT.classFunctor_map_cup true)))
    (hc (FT.classFunctor_map_associator_hom _ _ _) (hc ((FT.classFunctor_map_whiskerLeft _ _).trans
      (congrArg (FT.of [true] ◁ ·) (hc (FT.classFunctor_map_braiding_hom [false] v)
        (FT.classFunctor_map_braiding_hom v [false]))))
      (hc (FT.classFunctor_map_associator_inv _ _ _)
        (hc ((FT.classFunctor_map_whiskerRight _ _).trans
          (congrArg (· ▷ FT.of v) (FT.classFunctor_map_cap false)))
          (FT.classFunctor.map_id _))))))

/-- The first `i` numbers are those less than `i`. -/
theorem mem_take_finRange {n : ℕ} {i m : Fin n} : m ∈ (List.finRange n).take i ↔ m < i := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa [Fin.lt_def] using (lt_min_iff.1 hj).1
  · intro h
    exact ⟨m, by simp [Fin.lt_def.1 h], by simp⟩

/-- The numbers after the first `i + 1` are those greater than `i`. -/
theorem mem_drop_finRange {n : ℕ} {i m : Fin n} : m ∈ (List.finRange n).drop (i + 1) ↔ i < m := by
  rw [List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simp [Fin.lt_def]
    omega
  · intro h
    have h' := Fin.lt_def.1 h
    exact ⟨m - (i + 1), by simp; omega, by ext; simp; omega⟩

open RibbonCat in
/-- The slabs of a strand that passes over or under the word `w`, by the place of the crossing. -/
theorem strandPass_eq_map (p s : Bool) (w r : List Bool) : ∀ l : List Bool, strandPass p s l w r =
    (List.finRange w.length).map fun i =>
      ⟨l ++ w.take i, .box (p, s, w.get i), w.drop (i + 1) ++ r⟩ := by
  induction w with
  | nil => intro l; rfl
  | cons t w ih =>
    intro l
    have e : List.finRange (t :: w).length = 0 :: (List.finRange w.length).map Fin.succ :=
      List.finRange_succ
    rw [strandPass, ih, e, List.map_cons, List.map_map]
    simp [Function.comp_def]

open RibbonCat in
/-- The slabs of the word `w` passing a strand, by the place of the crossing. -/
theorem blockPass_eq_reverse_map (p s : Bool) (w r : List Bool) : ∀ l : List Bool,
    blockPass p s l w r = ((List.finRange w.length).map fun i : Fin w.length =>
      (⟨l ++ w.take i, .box (p, w.get i, s), w.drop (i + 1) ++ r⟩ : Slab sig)).reverse := by
  induction w with
  | nil => intro l; rfl
  | cons t w ih =>
    intro l
    have e : List.finRange (t :: w).length = 0 :: (List.finRange w.length).map Fin.succ :=
      List.finRange_succ
    rw [blockPass, ih, e, List.map_cons, List.map_map, List.reverse_cons]
    simp [Function.comp_def]

section Word

variable {v : List Bool} {W R : ℝ} {hR : 0 < R} {hW : R < W / 2} {p : Fin v.length → ℝ}
  {hp : Function.Injective p} {hpR : ∀ i, |p i - W / 2| < R}

/-- The two layers in which the ring crosses a strand. -/
theorem isLayerAt_ringed_cross {k : Fin v.length → ℝ} (hk : StrictMono k) (hk0 : ∀ i, 0 < k i)
    (hpk : ∀ i, p i = W / 2 + R * k i) (i : Fin v.length) {s : ℝ} (h : k i ^ 2 + s ^ 2 = 1)
    {g : Bool × Bool × Bool}
    (hg : (ringed v hR hW p hp hpR).IsCross (p i, 1 / 2 + s / 4) g.1 g.2.1 g.2.2) :
    (ringed v hR hW p hp hpR).IsLayerAt 0 W (1 / 2 + s / 4)
      ⟨true :: v.take i, .box g, v.drop (i + 1)⟩ := by
  have hs : s ^ 2 < 1 := by nlinarith [hk0 i]
  have hs' := abs_lt.1 ((sq_lt_one_iff_abs_lt_one s).1 hs)
  have hz : 1 / 2 + s / 4 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hlt : ∀ i, W / 2 < p i := fun i => by
    rw [hpk]
    nlinarith [mul_pos hR (hk0 i)]
  have hmono : ∀ {i j}, p i < p j ↔ i < j := fun {i j} => by
    rw [hpk, hpk, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hR, hk.lt_iff_lt]
  have hpW : ∀ i, p i < W := fun i => by linarith [(abs_lt.1 (hpR i)).2]
  have hring : ∀ c t, c ^ 2 + t ^ 2 = 1 → 1 / 2 + t / 4 = 1 / 2 + s / 4 → 0 < c → c = k i :=
    fun c t hc ht h0 => by
      obtain rfl : t = s := by linarith
      exact (sq_eq_sq₀ h0.le (hk0 i).le).1 (by linarith)
  refine ⟨(ringed v hR hW p hp hpR).isClearLevel_zero_width _, p i, by linarith [hlt i], hpW i, hg,
    ?_, ?_⟩
  · refine (isStrandWord_ringed_left (fun i => (hlt i).le) hs).append (l' := v.take i) ?_
      (by linarith) (hlt i) fun j hj hjz => ?_
    · have := isStrandWord_ringed (hR := hR) (hW := hW) (hp := hp) (hpR := hpR) (x₀ := W / 2)
        (x₁ := p i) hz (σ := (List.finRange v.length).take i)
        (((List.pairwise_lt_finRange _).take).imp hmono.2)
        (fun m => by rw [mem_take_finRange, ← hmono]; exact ⟨fun h => ⟨hlt m, h⟩, fun h => h.2⟩)
        fun c t hc ht h0 => by
          rw [hpk, hring c t hc ht (by nlinarith)]
      rwa [List.map_take, List.map_get_finRange] at this
    · rcases mem_jets_ringed.1 hj with ⟨m, z', -, rfl⟩ | ⟨c, t, hc, rfl⟩
      · exact (hlt m).ne'
      · intro h0
        have h0' : W / 2 + R * c = W / 2 := h0
        have hjz' : 1 / 2 + t / 4 = 1 / 2 + s / 4 := hjz
        have hc0 : c = 0 := (mul_eq_zero.1 (by linarith : R * c = 0)).resolve_left hR.ne'
        obtain rfl : t = s := by linarith
        rw [hc0] at hc
        nlinarith
  · have := isStrandWord_ringed (hR := hR) (hW := hW) (hp := hp) (hpR := hpR) (x₀ := p i)
      (x₁ := W) hz (σ := (List.finRange v.length).drop (i + 1))
      (((List.pairwise_lt_finRange _).drop).imp hmono.2)
      (fun m => by rw [mem_drop_finRange, ← hmono]; exact ⟨fun h => ⟨h, hpW m⟩, fun h => h.1⟩)
      fun c t hc ht h0 => by
        have h1 := hlt i
        rw [hpk] at h0
        have h2 : k i < c := by nlinarith
        rw [hring c t hc ht ((hk0 i).trans h2)] at h2
        exact absurd h2 (lt_irrefl _)
    rwa [List.map_drop, List.map_get_finRange] at this

/-- The two layers in which the ring turns. -/
theorem isLayerAt_ringed_turn (hlt : ∀ i, W / 2 < p i) (hmono : StrictMono p) (top : Bool)
    {g : Gen RibbonCat.sig}
    (hg : (ringed v hR hW p hp hpR).IsNode (W / 2, if top then 3 / 4 else 1 / 4) g) :
    (ringed v hR hW p hp hpR).IsLayerAt 0 W (if top then 3 / 4 else 1 / 4) ⟨[], g, v⟩ := by
  have hz : (if top then 3 / 4 else 1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := by cases top <;> norm_num
  have hpW : ∀ i, p i < W := fun i => by linarith [(abs_lt.1 (hpR i)).2]
  have hring : ∀ c t, c ^ 2 + t ^ 2 = 1 → 1 / 2 + t / 4 = (if top then 3 / 4 else 1 / 4 : ℝ) →
      c = 0 := fun c t hc ht => by
    have : t ^ 2 = 1 := by
      cases top
      · obtain rfl : t = -1 := by simp at ht; linarith
        norm_num
      · obtain rfl : t = 1 := by simp at ht; linarith
        norm_num
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  refine ⟨(ringed v hR hW p hp hpR).isClearLevel_zero_width _, W / 2, by linarith, by linarith, hg,
    ?_, ?_⟩
  · exact isStrandWord_ringed hz (σ := []) .nil
      (fun m => ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h.2 (not_lt.2 (hlt m).le)⟩)
      fun c t hc ht _ => by rw [hring c t hc ht, mul_zero, add_zero]
  · have := isStrandWord_ringed (hR := hR) (hW := hW) (hp := hp) (hpR := hpR) (x₀ := W / 2)
      (x₁ := W) hz (σ := List.finRange v.length)
      ((List.pairwise_lt_finRange _).imp fun h => hmono h)
      (fun m => ⟨fun _ => ⟨hlt m, hpW m⟩, fun _ => List.mem_finRange m⟩)
      fun c t hc ht h0 => by
        rw [hring c t hc ht, mul_zero, add_zero] at h0
        exact absurd h0 (lt_irrefl _)
    rwa [List.map_get_finRange] at this

open RibbonCat in
/-- **The word of the ring**: a minimum, its right side passing in front of the strands and back
behind them, and a maximum. -/
theorem isMorseWord_ringed {k : Fin v.length → ℝ} (hk : StrictMono k) (hk0 : ∀ i, 0 < k i)
    (hk1 : ∀ i, k i < 1) (hpk : ∀ i, p i = W / 2 + R * k i) :
    (ringed v hR hW p hp hpR).IsMorseWord (ringSlabs v) := by
  let s i := √(1 - k i ^ 2)
  have hs0 i : 0 < s i := Real.sqrt_pos.2 (by nlinarith [hk0 i, hk1 i])
  have hs2 i : k i ^ 2 + s i ^ 2 = 1 := by
    rw [Real.sq_sqrt (by nlinarith [hk0 i, hk1 i])]
    ring
  have hs1 i : s i < 1 := by nlinarith [hk0 i, hs2 i, hs0 i]
  have hs {i j} (h : i < j) : s j < s i := by
    have := hk h
    have := hs2 i
    have := hs2 j
    have := hs0 i
    have := hs0 j
    have := hk0 i
    nlinarith
  have hlt : ∀ i, W / 2 < p i := fun i => by
    rw [hpk]
    nlinarith [mul_pos hR (hk0 i)]
  have hmono : StrictMono p := fun i j h => by
    rw [hpk, hpk]
    nlinarith [hk h]
  let E : List (ℝ × Slab sig) := (1 / 4, ⟨[], .cup true, v⟩) ::
    ((List.finRange v.length).map fun i => (1 / 2 + -s i / 4,
      (⟨true :: v.take i, .box (true, false, v.get i), v.drop (i + 1)⟩ : Slab sig))) ++
    (((List.finRange v.length).map fun i => (1 / 2 + s i / 4,
      (⟨true :: v.take i, .box (true, v.get i, false), v.drop (i + 1)⟩ : Slab sig))).reverse ++
    [(3 / 4, ⟨[], .cap false, v⟩)])
  have hmem : ∀ e : ℝ × Slab sig, e ∈ E ↔ e = (1 / 4, ⟨[], .cup true, v⟩) ∨ (∃ i, e =
      (1 / 2 + -s i / 4, ⟨true :: v.take i, .box (true, false, v.get i), v.drop (i + 1)⟩)) ∨
      (∃ i, e = (1 / 2 + s i / 4,
        ⟨true :: v.take i, .box (true, v.get i, false), v.drop (i + 1)⟩)) ∨
      e = (3 / 4, ⟨[], .cap false, v⟩) := fun e => by
    simp only [E, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_reverse,
      List.mem_finRange, true_and, List.not_mem_nil, or_false, eq_comm (b := e)]
  have hword : ringSlabs v = E.map Prod.snd := by
    simp [ringSlabs, E, strandPass_eq_map, blockPass_eq_reverse_map, Function.comp_def]
  rw [hword]
  refine ⟨E.map Prod.fst, E.map fun e => [e.2], List.pairwise_map.2 ?_, fun z hz => ?_, ?_, ?_,
    fun z hz hn => ⟨?_, fun m hm => absurd hm List.not_mem_nil⟩⟩
  · refine List.pairwise_append.2 ⟨List.pairwise_cons.2 ⟨fun e he => ?_, List.pairwise_map.2
      ((List.pairwise_lt_finRange _).imp fun h => ?_)⟩, List.pairwise_append.2
      ⟨List.pairwise_reverse.2 (List.pairwise_map.2
        ((List.pairwise_lt_finRange _).imp fun h => ?_)),
        List.pairwise_singleton _ _, fun e he e' he' => ?_⟩, fun e he e' he' => ?_⟩
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
      show 1 / 4 < 1 / 2 + -s i / 4
      linarith [hs1 i]
    · show 1 / 2 + -s _ / 4 < 1 / 2 + -s _ / 4
      linarith [hs h]
    · show 1 / 2 + s _ / 4 < 1 / 2 + s _ / 4
      linarith [hs h]
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 he)
      rw [List.mem_singleton.1 he']
      show 1 / 2 + s i / 4 < 3 / 4
      linarith [hs1 i]
    · have h1 : e.1 < 1 / 2 := by
        rcases List.mem_cons.1 he with rfl | he
        · norm_num
        · obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
          show 1 / 2 + -s i / 4 < 1 / 2
          linarith [hs0 i]
      refine h1.trans ?_
      rcases List.mem_append.1 he' with he' | he'
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 he')
        show 1 / 2 < 1 / 2 + s i / 4
        linarith [hs0 i]
      · rw [List.mem_singleton.1 he']
        norm_num
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
    show 0 < e.1 ∧ e.1 < 1
    rcases (hmem e).1 he with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · norm_num
    · exact ⟨by linarith [hs1 i], by linarith [hs0 i]⟩
    · exact ⟨by linarith [hs0 i], by linarith [hs1 i]⟩
    · norm_num
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun e he => isItemAt_nil_iff.2 ⟨_, ?_, rfl⟩
    rcases (hmem e).1 he with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · exact isLayerAt_ringed_turn hlt hmono false (isTurn_ringed false fun i => (hlt i).ne')
    · exact isLayerAt_ringed_cross hk hk0 hpk i (by rw [neg_sq]; exact hs2 i)
        (isCross_ringed_lower (hk0 i) (neg_neg_of_pos (hs0 i)) (by rw [neg_sq]; exact hs2 i)
          (hpk i))
    · exact isLayerAt_ringed_cross hk hk0 hpk i (hs2 i)
        (isCross_ringed_upper (hk0 i) (hs0 i) (hs2 i) (hpk i))
    · exact isLayerAt_ringed_turn hlt hmono true (isTurn_ringed true fun i => (hlt i).ne')
  · exact map_eq_flatten_map_singleton _ E
  · have hE : ∀ e ∈ E, e.1 ≠ z := fun e he h => hn (List.mem_map.2 ⟨e, he, h⟩)
    have hcross : ∀ i t, k i ^ 2 + t ^ 2 = 1 → 1 / 2 + t / 4 ≠ z := fun i t ht => by
      have h1 : t ^ 2 = s i ^ 2 := by linarith [hs2 i]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with rfl | rfl
      · exact hE _ ((hmem _).2 (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))))
      · exact hE _ ((hmem _).2 (Or.inr (Or.inl ⟨i, rfl⟩)))
    refine (ringed v hR hW p hp hpR).exists_isLevelWord_of_alone fun j hj hjz => ?_
    rcases mem_jets_ringed.1 hj with ⟨i, z', -, rfl⟩ | ⟨c, t, hc, rfl⟩
    · refine ⟨?_, fun j' hj' hq => ?_⟩
      · show (if v.get i then (-1 : ℝ) else 1) ≠ 0
        split_ifs <;> norm_num
      · rcases mem_jets_ringed.1 hj' with ⟨m, z'', -, rfl⟩ | ⟨c, t, hc, rfl⟩
        · have h1 : p m = p i := (Prod.ext_iff.1 hq).1
          have h2 : z'' = z' := (Prod.ext_iff.1 hq).2
          rw [hp h1, h2]
        · have h1 : W / 2 + R * c = p i := (Prod.ext_iff.1 hq).1
          have h2 : 1 / 2 + t / 4 = z' := (Prod.ext_iff.1 hq).2
          rw [hpk] at h1
          obtain rfl : c = k i := mul_left_cancel₀ hR.ne' (by linarith)
          exact absurd (h2.trans hjz) (hcross i t hc)
    · have hjz' : 1 / 2 + t / 4 = z := hjz
      refine ⟨fun h0 => ?_, fun j' hj' hq => ?_⟩
      · have h0' : π * c / 2 = 0 := h0
        have hc0 : c = 0 := by
          have : π * c = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_left pi_ne_zero
        have ht : t = 1 ∨ t = -1 := mul_self_eq_one_iff.1 (by rw [hc0] at hc; linarith)
        rcases ht with rfl | rfl
        · exact hE _ ((hmem _).2 (Or.inr (Or.inr (Or.inr rfl)))) (by linarith)
        · exact hE _ ((hmem _).2 (Or.inl rfl)) (by linarith)
      · rcases mem_jets_ringed.1 hj' with ⟨m, z'', -, rfl⟩ | ⟨c', t', hc', rfl⟩
        · have h1 : p m = W / 2 + R * c := (Prod.ext_iff.1 hq).1
          rw [hpk] at h1
          obtain rfl : c = k m := mul_left_cancel₀ hR.ne' (by linarith)
          exact absurd hjz' (hcross m t hc)
        · have h1 : W / 2 + R * c' = W / 2 + R * c := (Prod.ext_iff.1 hq).1
          have h2 : 1 / 2 + t' / 4 = 1 / 2 + t / 4 := (Prod.ext_iff.1 hq).2
          obtain rfl : c' = c := mul_left_cancel₀ hR.ne' (by linarith)
          obtain rfl : t' = t := by linarith
          rfl

/-- The directions of the strands at the bottom. -/
theorem botWord_ringed (hmono : StrictMono p) : (ringed v hR hW p hp hpR).botWord = v := by
  have h := isStrandWord_ringed (hR := hR) (hW := hW) (hp := hp) (hpR := hpR) (x₀ := 0)
    (x₁ := W) (z := 0) ⟨le_rfl, zero_le_one⟩ (σ := List.finRange v.length)
    ((List.pairwise_lt_finRange _).imp fun h => hmono h)
    (fun i => ⟨fun _ => ⟨by linarith [(abs_lt.1 (hpR i)).1], by linarith [(abs_lt.1 (hpR i)).2]⟩,
      fun _ => List.mem_finRange i⟩) fun c s hc hs _ => by nlinarith
  rw [List.map_get_finRange] at h
  exact (IsLevelWord.eq_botWord ⟨(ringed v hR hW p hp hpR).isClearLevel_zero_width 0, h⟩).symm

end Word

/-- A framing that turns from the disk of the ring to the viewer is nowhere tangent. -/
theorem ringFrame_ne_smul {W R c s u r : ℝ} (hR : 0 < R) (h : c ^ 2 + s ^ 2 = 1) :
    ((R * c, s / 2, s / 4) : ℝ × ℝ × ℝ) + u • ((0, -1, 0) - (R * c, s / 2, s / 4)) ≠
      r • (rimJet W R c s).2 := by
  intro e
  simp only [rimJet, Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
    Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  have hu : u = 0 := by linarith
  subst hu
  have h1 : c = -(2 * π * s * r) := mul_left_cancel₀ hR.ne' (by linarith)
  have h2 : s = 2 * π * c * r := by linarith
  have : c ^ 2 + s ^ 2 = 0 := by linear_combination c * h1 + s * h2
  linarith

/-- A strict inequality between convex combinations. -/
theorem mix_lt_mix {u a b a' b' : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (ha : a < a') (hb : b < b') :
    a + u * (b - a) < a' + u * (b' - a') := by
  rcases h0.eq_or_lt with rfl | h0
  · simpa using ha
  · nlinarith [mul_pos h0 (sub_pos.2 hb), mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 ha).le]

end RingClass

open RingClass in
/-- **The class of vertical strands through a flat disk** whose boundary circle has the framing of
the disk. -/
theorem isMember_encircledStrands (v : List Bool) {X : FramedTangleB v.length 1} {R : ℝ}
    (hR : R = max 1 (v.length : ℝ) / 2 - 1 / 4) (hw : X.width = max 1 (v.length : ℝ))
    (hh : X.height = 1) (harc : X.arc = (strands v).arc)
    (hcircle : ∀ t, X.circle 0 t = (max 1 (v.length : ℝ) / 2 + R * cos (2 * π * t),
      sin (2 * π * t) / 2, 1 / 2 + sin (2 * π * t) / 4))
    (harcFrame : ∀ i t, X.arcFrame i t = (0, -1, 0))
    (hcircleFrame : ∀ t, X.circleFrame 0 t =
      (R * cos (2 * π * t), sin (2 * π * t) / 2, sin (2 * π * t) / 4)) :
    FT.IsMember (encircledStrands v) X := by
  set W : ℝ := max 1 (v.length : ℝ)
  have hW1 : 1 ≤ W := le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hRW : R < W / 2 := by linarith
  let k (i : Fin v.length) : ℝ := (i + 1) / (v.length + 1)
  have hk : StrictMono k := fun i j h => by
    have : (i : ℝ) < j := by exact_mod_cast h
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hk0 i : 0 < k i := by positivity
  have hk1 i : k i < 1 := by
    rw [div_lt_one (by positivity)]
    have : (i : ℝ) < v.length := by exact_mod_cast i.2
    linarith
  let p (s : ℝ) (i : Fin v.length) : ℝ :=
    1 / 2 + i + smoothTransition s * (W / 2 + R * k i - (1 / 2 + i))
  have hpR s i : |p s i - W / 2| < R := by
    have h0 := smoothTransition.nonneg s
    have h1 := smoothTransition.le_one s
    have hi : (i : ℝ) + 1 ≤ v.length := by exact_mod_cast i.2
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have hWn : W = v.length := max_eq_right (by linarith)
    have hc1 := mul_pos hR0 (hk0 i)
    have hc2 := mul_lt_mul_of_pos_left (hk1 i) hR0
    have h2 := mix_lt_mix h0 h1 (a := W / 2 - R) (b := W / 2 - R) (a' := 1 / 2 + i)
      (b' := W / 2 + R * k i) (by linarith) (by linarith)
    have h3 := mix_lt_mix h0 h1 (a' := W / 2 + R) (b' := W / 2 + R) (a := 1 / 2 + i)
      (b := W / 2 + R * k i) (by linarith) (by linarith)
    rw [sub_self, mul_zero, add_zero] at h2 h3
    exact abs_lt.2 ⟨by simp only [p]; linarith, by simp only [p]; linarith⟩
  have hmono s : StrictMono (p s) := fun i j h => by
    have hij : (i : ℝ) < j := by exact_mod_cast h
    have := mul_lt_mul_of_pos_left (hk h) hR0
    exact mix_lt_mix (smoothTransition.nonneg s) (smoothTransition.le_one s) (by linarith)
      (by linarith)
  have hder (s : ℝ) (i : Fin v.length) (t : ℝ) :
      (deriv ((ringed v hR0 hRW (p s) (hmono s).injective (hpR s)).arc i) t).2.2 ≠ 0 := by
    show (deriv (Curve.strand (p s i) 1 (v.get i)) t).2.2 ≠ 0
    rw [Curve.deriv_strand]
    cases v.get i <;> norm_num
  have hcirc (s t : ℝ) :
      (deriv ((ringed v hR0 hRW (p s) (hmono s).injective (hpR s)).circle 0) t).1 ≠ 0 ∨
      (deriv ((ringed v hR0 hRW (p s) (hmono s).injective (hpR s)).circle 0) t).2.2 ≠ 0 := by
    show (deriv (rimCurve W R) t).1 ≠ 0 ∨ (deriv (rimCurve W R) t).2.2 ≠ 0
    rw [(hasDerivAt_rimCurve W R t).deriv]
    by_contra h
    push Not at h
    simp only [rimJet, neg_eq_zero, mul_eq_zero, div_eq_zero_iff, pi_ne_zero, hR0.ne', false_or,
      OfNat.ofNat_ne_zero, or_false] at h
    have := sin_sq_add_cos_sq (2 * π * t)
    rw [h.1, h.2] at this
    norm_num at this
  let F (s : ℝ) : FramedTangleB v.length 1 := FramedTangleB.blackboard
    (ringed v hR0 hRW (p s) (hmono s).injective (hpR s)) (fun i t _ => Or.inr (hder s i t))
    (fun j t => by rw [Subsingleton.elim j 0]; exact hcirc s t)
  have hF : FramedTangleB.IsSmoothFamily F := by
    refine FramedTangleB.isSmoothFamily_blackboard ⟨fun _ => rfl, fun _ => rfl, fun i => ?_,
      fun _ => (contDiff_rimCurve W R).comp contDiff_snd⟩ _ _
    have hp : ContDiff ℝ ∞ fun q : ℝ × ℝ => p q.1 i :=
      contDiff_const.add ((smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const)
    show ContDiff ℝ ∞ fun q : ℝ × ℝ => Curve.strand (p q.1 i) 1 (v.get i) q.2
    cases v.get i
    · exact hp.prodMk (contDiff_const.prodMk (contDiff_const.mul contDiff_snd))
    · exact hp.prodMk (contDiff_const.prodMk
        (contDiff_const.mul (contDiff_const.sub contDiff_snd)))
  have hX : X.toTangleB = (F 0).toTangleB := by
    refine TangleB.ext_of hw hh (fun i t => ?_) fun j t => ?_
    · rw [harc]
      show Curve.strand _ 1 _ t = Curve.strand (p 0 i) 1 _ t
      simp [p]
    · rw [Subsingleton.elim j 0, hcircle]
      rfl
  have h1 : X.FixedEndIsotopic (F 0) := by
    refine FramedTangleB.fixedEndIsotopic_of_segment hX (fun i t ht u _ r => ?_) fun j t u _ r => ?_
    · have := X.arcFrame_not_tangent i t ht r
      rw [harcFrame] at this ⊢
      simpa [F] using this
    · have := ringFrame_ne_smul (W := W) (u := u) (r := r) hR0 (cos_sq_add_sin_sq (2 * π * t))
      rw [Subsingleton.elim j 0, hcircleFrame]
      have e : deriv (X.circle 0) t = (rimJet W R (cos (2 * π * t)) (sin (2 * π * t))).2 := by
        rw [show X.circle 0 = rimCurve W R from funext hcircle, (hasDerivAt_rimCurve W R t).deriv]
      rw [e]
      exact this
  have h2 : (F 0).FreeEndIsotopic (F 1) :=
    ⟨_, FramedTangleB.IsRescaling.refl _, F, hF, FramedTangleB.IsReparam.refl _,
      FramedTangleB.IsReparam.refl _⟩
  have h3 : (F 1).toTangleB.IsMorseWord (ringSlabs v) :=
    isMorseWord_ringed (hR := hR0) (hW := hRW) (hp := (hmono 1).injective) (hpR := hpR 1) hk hk0
      hk1 fun i => by simp [p]
  have h4 : (encircledStrands v : FramedHom v v).IsClassOf (F 1) := by
    have := FramedHom.stacking.isClassOf_wordClass_of_botWord_eq _ (F 1)
      ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩ (fun i => ⟨1, one_pos, fun t _ => ?_⟩) h3
      (isPath_ringSlabs v) (botWord_ringed (hR := hR0) (hW := hRW) (hp := (hmono 1).injective)
        (hpR := hpR 1) (hmono 1))
    · rw [← FramedHom.Stacking.real_ofWord, ← ringWord_eq] at this
      exact classFunctor_map_ringWord v ▸ this
    · show (deriv (Curve.strand _ 1 _) t).1 = 0 ∧ (deriv (Curve.strand _ 1 _) t).2.1 = 0
      simp [Curve.deriv_strand]
  exact h4.of_freeEndIsotopic (h1.isotopic.freeEndIsotopic.trans h2).symm

end StatementNotions
