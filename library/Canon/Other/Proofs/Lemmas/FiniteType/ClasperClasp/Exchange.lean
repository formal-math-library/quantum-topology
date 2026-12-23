import Canon.Other.Proofs.Lemmas.FiniteType.ClasperClasp.SphereModel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Exchanging the two circles of a clasp

On the unit sphere of `ℂ²` less the circles `w = 0` and `z = 0` the map
`(z, w) ↦ (|w| conj z / |z|, |z| w / |w|)` exchanges meridians and longitudes of the two circles.
In the coordinates `(im z / |z|, |w|² - |z|²)` near the pole it is a half turn, so composing it
with a half turn cut off near the pole gives a map, `exchange`, that is the identity there.
-/

noncomputable section

open Complex Set Real
open scoped ContDiff ComplexConjugate Topology

namespace Canon.ClaspModel

/-- The exchange `(z, w) ↦ (|w| conj z / |z|, |z| w / |w|)`. -/
def flipPair (q : ℂ × ℂ) : ℂ × ℂ :=
  (((‖q.2‖ / ‖q.1‖ : ℝ) : ℂ) * conj q.1, ((‖q.1‖ / ‖q.2‖ : ℝ) : ℂ) * q.2)

/-- The sine of the argument of the first coordinate. -/
def tilt (q : ℂ × ℂ) : ℝ := q.1.im / ‖q.1‖

/-- The difference of the squared lengths of the coordinates. -/
def bias (q : ℂ × ℂ) : ℝ := ‖q.2‖ ^ 2 - ‖q.1‖ ^ 2

/-- The cutoff: one near the pole, zero away from it. -/
def bump (q : ℂ × ℂ) : ℝ :=
  if 0 < q.1.re then
    (1 - smoothTransition (16 / 3 * (tilt q ^ 2 + bias q ^ 2) - 1 / 3)) *
      smoothTransition (4 * (q.2.re / ‖q.2‖) - 2)
  else 0

/-- The tilt after a turn by `θ` about the pole. -/
def newTilt (θ : ℝ) (q : ℂ × ℂ) : ℝ := Real.cos θ * tilt q - Real.sin θ * bias q

/-- The bias after a turn by `θ` about the pole. -/
def newBias (θ : ℝ) (q : ℂ × ℂ) : ℝ := Real.sin θ * tilt q + Real.cos θ * bias q

/-- The point with the turned tilt and bias and the same argument of the second coordinate. -/
def rebuild (θ : ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  ((√((‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 - newBias θ q) / 2) : ℂ) *
      ((√(1 - newTilt θ q ^ 2) : ℂ) + (newTilt θ q : ℂ) * I),
    ((√((‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 + newBias θ q) / 2) / ‖q.2‖ : ℝ) : ℂ) * q.2)

/-- The region where the turn is made. -/
def turnRegion : Set (ℂ × ℂ) :=
  {q | 0 < q.1.re ∧ q.2 ≠ 0 ∧ tilt q ^ 2 + bias q ^ 2 < 1 / 2 ∧ 3 / 4 < ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2}

open scoped Classical in
/-- The turn about the pole by the angle `ε π` times the cutoff. -/
def turnPair (ε : ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  if q ∈ turnRegion then rebuild (ε * π * bump q) q else q

/-- The exchange, equal to the identity near the pole. -/
def exchange (q : ℂ × ℂ) : ℂ × ℂ := flipPair (turnPair 1 q)

/-- The inverse of the exchange. -/
def exchangeInv (q : ℂ × ℂ) : ℂ × ℂ := turnPair (-1) (flipPair q)

/-- The points of the sphere off the two circles. -/
def offCircles : Set (ℂ × ℂ) := {q | ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 = 1 ∧ q.1 ≠ 0 ∧ q.2 ≠ 0}

/-- The pole is off the circles. -/
lemma pole_mem_offCircles : pole ∈ offCircles := by
  have h : halfRoot ≠ 0 := fun e => by simpa [e] using two_mul_halfRoot_sq
  refine ⟨?_, by simpa [pole] using h, by simpa [pole] using h⟩
  simp only [pole, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  linarith [two_mul_halfRoot_sq]

/-- The flip of a point off both axes exchanges the lengths. -/
lemma norm_flipPair {q : ℂ × ℂ} (h1 : q.1 ≠ 0) (h2 : q.2 ≠ 0) :
    ‖(flipPair q).1‖ = ‖q.2‖ ∧ ‖(flipPair q).2‖ = ‖q.1‖ := by
  have := norm_ne_zero_iff.2 h1
  have := norm_ne_zero_iff.2 h2
  constructor <;>
    simp only [flipPair, norm_mul, Complex.norm_real, Complex.norm_conj, Real.norm_eq_abs,
      abs_div, abs_norm] <;>
    field_simp

/-- The flip keeps the points off the circles. -/
lemma flipPair_mem {q : ℂ × ℂ} (hq : q ∈ offCircles) : flipPair q ∈ offCircles := by
  obtain ⟨h, h1, h2⟩ := hq
  obtain ⟨e1, e2⟩ := norm_flipPair h1 h2
  refine ⟨by rw [e1, e2]; linarith, ?_, ?_⟩
  · rw [← norm_ne_zero_iff, e1]; exact norm_ne_zero_iff.2 h2
  · rw [← norm_ne_zero_iff, e2]; exact norm_ne_zero_iff.2 h1

/-- The flip is an involution. -/
lemma flipPair_flipPair {q : ℂ × ℂ} (h1 : q.1 ≠ 0) (h2 : q.2 ≠ 0) :
    flipPair (flipPair q) = q := by
  obtain ⟨e1, e2⟩ := norm_flipPair h1 h2
  conv_lhs => rw [flipPair, e1, e2]
  have a1 := norm_ne_zero_iff.2 h1
  have a2 := norm_ne_zero_iff.2 h2
  refine Prod.ext ?_ ?_
  · simp only [flipPair, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    rw [← mul_assoc, ← Complex.ofReal_mul]
    field_simp
    simp
  · simp only [flipPair]
    rw [← mul_assoc, ← Complex.ofReal_mul]
    field_simp
    simp

/-- The square of the length of the new tilt and bias is the old one. -/
lemma newTilt_sq_add (θ : ℝ) (q : ℂ × ℂ) :
    newTilt θ q ^ 2 + newBias θ q ^ 2 = tilt q ^ 2 + bias q ^ 2 := by
  simp only [newTilt, newBias]
  linear_combination (tilt q ^ 2 + bias q ^ 2) * Real.sin_sq_add_cos_sq θ

/-- The bounds that hold in the turn region. -/
lemma turn_bounds {q : ℂ × ℂ} (hq : q ∈ turnRegion) (θ : ℝ) :
    0 < (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 - newBias θ q) / 2 ∧
      0 < (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 + newBias θ q) / 2 ∧ 0 < 1 - newTilt θ q ^ 2 := by
  obtain ⟨-, -, h, hn⟩ := hq
  have e := newTilt_sq_add θ q
  have := sq_nonneg (newTilt θ q)
  have := sq_nonneg (newBias θ q)
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- The coordinates of a rebuilt point. -/
lemma rebuild_coords {q : ℂ × ℂ} (hq : q ∈ turnRegion) (θ : ℝ) :
    ‖(rebuild θ q).1‖ ^ 2 = (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 - newBias θ q) / 2 ∧
    ‖(rebuild θ q).2‖ ^ 2 = (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 + newBias θ q) / 2 ∧
    0 < (rebuild θ q).1.re ∧ (rebuild θ q).2 ≠ 0 ∧ tilt (rebuild θ q) = newTilt θ q ∧
    bias (rebuild θ q) = newBias θ q ∧
    (rebuild θ q).2.re / ‖(rebuild θ q).2‖ = q.2.re / ‖q.2‖ := by
  obtain ⟨hm, hp, ht⟩ := turn_bounds hq θ
  have hw := norm_ne_zero_iff.2 hq.2.1
  set a := √((‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 - newBias θ q) / 2) with ha
  set b := √((‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 + newBias θ q) / 2) with hb
  set c := √(1 - newTilt θ q ^ 2) with hc
  have a0 : 0 < a := Real.sqrt_pos.2 hm
  have b0 : 0 < b := Real.sqrt_pos.2 hp
  have c0 : 0 < c := Real.sqrt_pos.2 ht
  have a2 : a ^ 2 = _ := Real.sq_sqrt hm.le
  have b2 : b ^ 2 = _ := Real.sq_sqrt hp.le
  have c2 : c ^ 2 = _ := Real.sq_sqrt ht.le
  have e1 : (rebuild θ q).1 = (a : ℂ) * ((c : ℂ) + (newTilt θ q : ℂ) * I) := rfl
  have e2 : (rebuild θ q).2 = ((b / ‖q.2‖ : ℝ) : ℂ) * q.2 := rfl
  have n1 : ‖(rebuild θ q).1‖ = a := by
    rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos a0, Complex.norm_def,
      Complex.normSq_add_mul_I, c2, sub_add_cancel, Real.sqrt_one, mul_one]
  have n2 : ‖(rebuild θ q).2‖ = b := by
    rw [e2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_norm, abs_of_pos b0]
    field_simp
  refine ⟨by rw [n1, a2], by rw [n2, b2], ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]; simpa using mul_pos a0 c0
  · rw [← norm_ne_zero_iff, n2]; exact b0.ne'
  · rw [tilt, n1, e1]
    simp
    field_simp
  · rw [bias, n1, n2, a2, b2]; ring
  · rw [n2, e2, Complex.re_ofReal_mul]
    field_simp

/-- A rebuilt point is again in the turn region, with the same cutoff. -/
lemma rebuild_mem {q : ℂ × ℂ} (hq : q ∈ turnRegion) (θ : ℝ) :
    rebuild θ q ∈ turnRegion ∧ bump (rebuild θ q) = bump q ∧
      ‖(rebuild θ q).1‖ ^ 2 + ‖(rebuild θ q).2‖ ^ 2 = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
  obtain ⟨n1, n2, h1, h2, ht, hb, hm⟩ := rebuild_coords hq θ
  have hn : ‖(rebuild θ q).1‖ ^ 2 + ‖(rebuild θ q).2‖ ^ 2 = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
    rw [n1, n2]; ring
  have hs : tilt (rebuild θ q) ^ 2 + bias (rebuild θ q) ^ 2 = tilt q ^ 2 + bias q ^ 2 := by
    rw [ht, hb, newTilt_sq_add]
  refine ⟨⟨h1, h2, hs ▸ hq.2.2.1, hn ▸ hq.2.2.2⟩, ?_, hn⟩
  rw [bump, bump, if_pos h1, if_pos hq.1, hs, hm]

/-- A turn by `0` does nothing. -/
lemma rebuild_zero {q : ℂ × ℂ} (hre : 0 < q.1.re) (hw : q.2 ≠ 0) : rebuild 0 q = q := by
  have hz : q.1 ≠ 0 := fun h => by simpa [h] using hre
  have h1 := norm_ne_zero_iff.2 hz
  have h2 := norm_ne_zero_iff.2 hw
  have e1 : (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 - bias q) / 2 = ‖q.1‖ ^ 2 := by rw [bias]; ring
  have e2 : (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 + bias q) / 2 = ‖q.2‖ ^ 2 := by rw [bias]; ring
  have e3 : 1 - tilt q ^ 2 = (q.1.re / ‖q.1‖) ^ 2 := by
    rw [tilt]
    field_simp
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp only [rebuild, newBias, newTilt, Real.sin_zero, Real.cos_zero, zero_mul, one_mul, sub_zero,
    zero_add, e1, e2, e3, Real.sqrt_sq (norm_nonneg _)]
  rw [Real.sqrt_sq (div_nonneg hre.le (norm_nonneg _))]
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simp; field_simp
  · simp [tilt]; field_simp
  · simp [h2]

/-- Turns add up. -/
lemma rebuild_rebuild {q : ℂ × ℂ} (hq : q ∈ turnRegion) (θ φ : ℝ) :
    rebuild φ (rebuild θ q) = rebuild (φ + θ) q := by
  obtain ⟨-, -, -, -, ht, hb, -⟩ := rebuild_coords hq θ
  obtain ⟨-, hp, -⟩ := turn_bounds hq θ
  obtain ⟨-, -, hn⟩ := rebuild_mem hq θ
  have h2 := norm_ne_zero_iff.2 hq.2.1
  have e1 : newTilt φ (rebuild θ q) = newTilt (φ + θ) q := by
    simp only [newTilt, ht, hb, newBias, Real.cos_add, Real.sin_add]; ring
  have e2 : newBias φ (rebuild θ q) = newBias (φ + θ) q := by
    simp only [newBias, ht, hb, newTilt, Real.cos_add, Real.sin_add]; ring
  have hb' : ‖(rebuild θ q).2‖ = √((‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 + newBias θ q) / 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (rebuild θ q).2), (rebuild_coords hq θ).2.1]
  have hb0 := (Real.sqrt_pos.2 hp).ne'
  rw [rebuild, e1, e2, hn, hb']
  refine Prod.ext rfl ?_
  show (_ : ℂ) * (_ * q.2) = _ * q.2
  rw [← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  field_simp

/-- A half turn is the flip. -/
lemma rebuild_pi {q : ℂ × ℂ} (hq : q ∈ turnRegion) : rebuild π q = flipPair q := by
  have hz : q.1 ≠ 0 := fun h => by simpa [h] using hq.1
  have h1 := norm_ne_zero_iff.2 hz
  have h2 := norm_ne_zero_iff.2 hq.2.1
  have e1 : (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 + bias q) / 2 = ‖q.2‖ ^ 2 := by rw [bias]; ring
  have e2 : (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 + -bias q) / 2 = ‖q.1‖ ^ 2 := by rw [bias]; ring
  have e3 : 1 - tilt q ^ 2 = (q.1.re / ‖q.1‖) ^ 2 := by
    rw [tilt]
    field_simp
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp only [rebuild, newBias, newTilt, Real.sin_pi, Real.cos_pi, zero_mul, neg_mul, one_mul,
    sub_zero, zero_add, sub_neg_eq_add, e1, e2, neg_sq, e3, Real.sqrt_sq (norm_nonneg _)]
  rw [Real.sqrt_sq (div_nonneg hq.1.le (norm_nonneg _))]
  refine Prod.ext (Complex.ext ?_ ?_) rfl
  · simp [flipPair]; field_simp
  · simp [flipPair, tilt]; field_simp

/-- The turn keeps the points off the circles. -/
lemma turnPair_mem {q : ℂ × ℂ} (hq : q ∈ offCircles) (ε : ℝ) : turnPair ε q ∈ offCircles := by
  unfold turnPair
  split_ifs with h
  · obtain ⟨⟨h1, h2, -, -⟩, -, hn⟩ := rebuild_mem h (ε * π * bump q)
    exact ⟨hn.trans hq.1, fun e => by simp [e] at h1, h2⟩
  · exact hq

/-- Opposite turns cancel. -/
lemma turnPair_turnPair (ε : ℝ) (q : ℂ × ℂ) : turnPair (-ε) (turnPair ε q) = q := by
  by_cases h : q ∈ turnRegion
  · obtain ⟨h', hb, -⟩ := rebuild_mem h (ε * π * bump q)
    rw [turnPair, turnPair, if_pos h, if_pos h', hb, rebuild_rebuild h]
    ring_nf
    exact rebuild_zero h.1 h.2.1
  · rw [turnPair, turnPair, if_neg h, if_neg h]

/-- The exchange keeps the points off the circles, and so does its inverse. -/
lemma exchange_mem {q : ℂ × ℂ} (hq : q ∈ offCircles) :
    exchange q ∈ offCircles ∧ exchangeInv q ∈ offCircles :=
  ⟨flipPair_mem (turnPair_mem hq 1), turnPair_mem (flipPair_mem hq) _⟩

/-- The two maps are inverse to each other off the circles. -/
lemma exchange_inverse {q : ℂ × ℂ} (hq : q ∈ offCircles) :
    exchangeInv (exchange q) = q ∧ exchange (exchangeInv q) = q := by
  constructor
  · obtain ⟨-, h1, h2⟩ := turnPair_mem hq 1
    rw [exchangeInv, exchange, flipPair_flipPair h1 h2]
    exact turnPair_turnPair 1 q
  · have h := turnPair_turnPair (-1) (flipPair q)
    rw [neg_neg] at h
    rw [exchange, exchangeInv, h, flipPair_flipPair hq.2.1 hq.2.2]

/-- Where the cutoff is one the exchange is the identity. -/
lemma exchange_eq_self {q : ℂ × ℂ} (hq : q ∈ turnRegion) (hb : bump q = 1) : exchange q = q := by
  rw [exchange, turnPair, if_pos hq, hb, one_mul, mul_one, rebuild_pi hq,
    flipPair_flipPair (fun h => by simpa [h] using hq.1) hq.2.1]

/-- The open set on which the cutoff vanishes. -/
def quietRegion : Set (ℂ × ℂ) :=
  {q | q.1.re < 0 ∨ 1 / 4 < bias q ^ 2 ∨ q.1 ≠ 0 ∧ 1 / 4 < tilt q ^ 2 + bias q ^ 2}

/-- The cutoff vanishes on the quiet region. -/
lemma bump_quiet {q : ℂ × ℂ} (hq : q ∈ quietRegion) : bump q = 0 := by
  unfold bump
  split_ifs with h
  · rw [smoothTransition.one_of_one_le, sub_self, zero_mul]
    rcases hq with h' | h' | ⟨-, h'⟩
    · linarith
    · nlinarith [sq_nonneg (tilt q)]
    · linarith
  · rfl

/-- On the quiet region the turn does nothing. -/
lemma turnPair_quiet {q : ℂ × ℂ} (hq : q ∈ quietRegion) (ε : ℝ) : turnPair ε q = q := by
  unfold turnPair
  split_ifs with h
  · rw [bump_quiet hq, mul_zero, rebuild_zero h.1 h.2.1]
  · rfl

/-- Every point of the sphere is in the turn region or in the quiet region. -/
lemma mem_turn_or_quiet {q : ℂ × ℂ} (hq : ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 = 1) :
    q ∈ turnRegion ∨ q ∈ quietRegion := by
  rcases lt_trichotomy q.1.re 0 with h | h | h
  · exact .inr (.inl h)
  · right; right
    rcases eq_or_ne q.1 0 with hz | hz
    · left
      rw [hz, norm_zero] at hq
      simp [bias, hz]
      nlinarith
    · right
      refine ⟨hz, ?_⟩
      have hh : ‖q.1‖ = |q.1.im| := by
        rw [Complex.norm_def, Complex.normSq_apply, h]
        simp [← sq, Real.sqrt_sq_eq_abs]
      have : tilt q ^ 2 = 1 := by
        rw [tilt, div_pow, hh, sq_abs, div_self]
        exact pow_ne_zero _ fun e => hz (Complex.ext h e)
      nlinarith [sq_nonneg (bias q)]
  · rcases eq_or_ne q.2 0 with hw | hw
    · right; right; left
      rw [hw, norm_zero] at hq
      simp [bias, hw]
      nlinarith
    · rcases lt_or_ge (tilt q ^ 2 + bias q ^ 2) (1 / 2) with hs | hs
      · exact .inl ⟨h, hw, hs, by linarith⟩
      · exact .inr (.inr (.inr ⟨fun e => by simp [e] at h, by linarith⟩))

/-- The length of a coordinate is smooth where the coordinate is not zero. -/
lemma contDiffAt_norm_fst {q : ℂ × ℂ} (h : q.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ‖p.1‖) q :=
  (contDiffAt_norm ℝ h).comp q contDiffAt_fst

/-- The length of the second coordinate is smooth where it is not zero. -/
lemma contDiffAt_norm_snd {q : ℂ × ℂ} (h : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ‖p.2‖) q :=
  (contDiffAt_norm ℝ h).comp q contDiffAt_snd

/-- The flip is smooth off the axes. -/
lemma contDiffAt_flipPair {q : ℂ × ℂ} (h1 : q.1 ≠ 0) (h2 : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ flipPair q := by
  refine ContDiffAt.prodMk ?_ ?_
  · exact (ofRealCLM.contDiff.contDiffAt.comp q ((contDiffAt_norm_snd h2).div
      (contDiffAt_norm_fst h1) (norm_ne_zero_iff.2 h1))).mul
      (conjCLE.contDiff.contDiffAt.comp q contDiffAt_fst)
  · exact (ofRealCLM.contDiff.contDiffAt.comp q ((contDiffAt_norm_fst h1).div
      (contDiffAt_norm_snd h2) (norm_ne_zero_iff.2 h2))).mul contDiffAt_snd

/-- The turn region is open. -/
lemma isOpen_turnRegion : IsOpen turnRegion := by
  refine isOpen_iff_mem_nhds.2 fun q ⟨h1, h2, h3, h4⟩ => ?_
  have hz : q.1 ≠ 0 := fun h => by simp [h] at h1
  have hc : ContinuousAt (fun p => tilt p ^ 2 + bias p ^ 2) q := by
    unfold tilt bias
    fun_prop (disch := simpa using hz)
  have c1 : Continuous fun p : ℂ × ℂ => p.1.re := by fun_prop
  have c4 : Continuous fun p : ℂ × ℂ => ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by fun_prop
  exact Filter.inter_mem ((isOpen_lt continuous_const c1).mem_nhds h1)
    (Filter.inter_mem ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds h2)
      (Filter.inter_mem (hc.eventually_lt continuousAt_const h3)
        ((isOpen_lt continuous_const c4).mem_nhds h4)))

/-- The quiet region is open. -/
lemma isOpen_quietRegion : IsOpen quietRegion := by
  refine isOpen_iff_mem_nhds.2 fun q hq => ?_
  rcases hq with h | h | ⟨hz, h⟩
  · have c1 : Continuous fun p : ℂ × ℂ => p.1.re := by fun_prop
    filter_upwards [(isOpen_lt c1 continuous_const).mem_nhds h] with p hp
    exact .inl hp
  · have hc : Continuous fun p : ℂ × ℂ => bias p ^ 2 := by unfold bias; fun_prop
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with p hp
    exact .inr (.inl hp)
  · have hc : ContinuousAt (fun p => tilt p ^ 2 + bias p ^ 2) q := by
      unfold tilt bias
      fun_prop (disch := simpa using hz)
    filter_upwards [(isOpen_ne_fun continuous_fst continuous_const).mem_nhds hz,
      continuousAt_const.eventually_lt hc h] with p hp hp'
    exact .inr (.inr ⟨hp, hp'⟩)

/-- The turn is smooth at every point of the sphere. -/
lemma contDiffAt_turnPair {q : ℂ × ℂ} (hq : ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 = 1) (ε : ℝ) :
    ContDiffAt ℝ ∞ (turnPair ε) q := by
  rcases mem_turn_or_quiet hq with h | h
  · refine ContDiffAt.congr_of_eventuallyEq ?_
      ((isOpen_turnRegion.eventually_mem h).mono fun p hp => if_pos hp)
    have hz : q.1 ≠ 0 := fun e => by simpa [e] using h.1
    have a := contDiffAt_norm_fst hz
    have b := contDiffAt_norm_snd h.2.1
    have re1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => p.2.re) q :=
      reCLM.contDiff.contDiffAt.comp q contDiffAt_snd
    have im1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => p.1.im) q :=
      imCLM.contDiff.contDiffAt.comp q contDiffAt_fst
    have ht : ContDiffAt ℝ ∞ tilt q := im1.div a (norm_ne_zero_iff.2 hz)
    have hbias : ContDiffAt ℝ ∞ bias q := (b.pow 2).sub (a.pow 2)
    have hm := re1.div b (norm_ne_zero_iff.2 h.2.1)
    have hbump : ContDiffAt ℝ ∞ bump q := by
      have key : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ =>
          (1 - smoothTransition (16 / 3 * (tilt p ^ 2 + bias p ^ 2) - 1 / 3)) *
            smoothTransition (4 * (p.2.re / ‖p.2‖) - 2)) q :=
        (contDiffAt_const.sub (smoothTransition.contDiffAt.comp q
          ((contDiffAt_const.mul ((ht.pow 2).add (hbias.pow 2))).sub contDiffAt_const))).mul
          (smoothTransition.contDiffAt.comp q ((contDiffAt_const.mul hm).sub contDiffAt_const))
      refine key.congr_of_eventuallyEq ((isOpen_turnRegion.eventually_mem h).mono fun p hp => ?_)
      simp [bump, hp.1]
    have hθ : ContDiffAt ℝ ∞ (fun p => ε * π * bump p) q := contDiffAt_const.mul hbump
    have hsin := Real.contDiff_sin.contDiffAt.comp q hθ
    have hcos := Real.contDiff_cos.contDiffAt.comp q hθ
    have nt : ContDiffAt ℝ ∞ (fun p => newTilt (ε * π * bump p) p) q :=
      (hcos.mul ht).sub (hsin.mul hbias)
    have nb : ContDiffAt ℝ ∞ (fun p => newBias (ε * π * bump p) p) q :=
      (hsin.mul ht).add (hcos.mul hbias)
    obtain ⟨p1, p2, p3⟩ := turn_bounds h (ε * π * bump q)
    refine ContDiffAt.prodMk ?_ ?_
    · exact (ofRealCLM.contDiff.contDiffAt.comp q (((((a.pow 2).add (b.pow 2)).sub nb).div_const
        2).sqrt p1.ne')).mul ((ofRealCLM.contDiff.contDiffAt.comp q
          ((contDiffAt_const.sub (nt.pow 2)).sqrt p3.ne')).add
            ((ofRealCLM.contDiff.contDiffAt.comp q nt).mul contDiffAt_const))
    · exact (ofRealCLM.contDiff.contDiffAt.comp q ((((((a.pow 2).add (b.pow 2)).add nb).div_const
        2).sqrt p2.ne').div b (norm_ne_zero_iff.2 h.2.1))).mul contDiffAt_snd
  · exact contDiffAt_id.congr_of_eventuallyEq
      ((isOpen_quietRegion.eventually_mem h).mono fun p hp => turnPair_quiet hp ε)

/-- The exchange and its inverse are smooth off the circles. -/
lemma contDiffAt_exchange {q : ℂ × ℂ} (hq : q ∈ offCircles) :
    ContDiffAt ℝ ∞ exchange q ∧ ContDiffAt ℝ ∞ exchangeInv q := by
  obtain ⟨-, h1, h2⟩ := turnPair_mem hq 1
  exact ⟨(contDiffAt_flipPair h1 h2).comp q (contDiffAt_turnPair hq.1 1),
    (contDiffAt_turnPair (flipPair_mem hq).1 (-1)).comp q (contDiffAt_flipPair hq.2.1 hq.2.2)⟩

end Canon.ClaspModel

end
