/-
Piecewise linear profiles of compact support on the line and on the circle.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.GraphShift
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.IntermediateValue

/-!
# Profiles

An increasing map of the line that is the identity far out is a bijection. Three families of
them are built from the piecewise linear profile: one carries a point to a point, one carries a
symmetric interval to a symmetric interval, and the periodic extension of the second carries an
arc of the circle to an arc.

## Main definitions

* `Manifold3.SeifertIsotopy.centredShift`, `Manifold3.SeifertIsotopy.oddShift`,
  `Manifold3.SeifertIsotopy.circleShift`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- An increasing map of the line that fixes the points far out is a bijection. -/
theorem bijective_of_strictMono_of_eq_id {f : ℝ → ℝ} (hf : Continuous f) (hm : StrictMono f)
    {R : ℝ} (hR : 0 ≤ R) (hid : ∀ s, R ≤ |s| → f s = s) : Bijective f := by
  refine ⟨hm.injective, fun y => ?_⟩
  have h1 : f (-(|y| + R)) = -(|y| + R) := hid _ (by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    linarith [abs_nonneg y])
  have h2 : f (|y| + R) = |y| + R := hid _ (by
    rw [abs_of_nonneg (by positivity)]
    linarith [abs_nonneg y])
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc
    (show -(|y| + R) ≤ |y| + R by linarith [abs_nonneg y]) hf.continuousOn
    (show y ∈ Icc (f (-(|y| + R))) (f (|y| + R)) by
      rw [h1, h2]
      constructor <;> linarith [le_abs_self y, neg_abs_le y])
  exact ⟨s, hs⟩

variable {p q R s : ℝ}

/-- The profile is increasing. -/
theorem strictMono_shiftProfile (hp : p ∈ Ioo 0 R) (hq : q ∈ Ioo 0 R) :
    StrictMono (shiftProfile p q R) := by
  have hc : Continuous (shiftProfile p q R) :=
    continuous_shiftProfile continuous_const continuous_const continuous_const continuous_id fun _ => hp
  rcases hc.strictMono_of_inj (LeftInverse.injective (shiftProfile_shiftProfile hp hq)) with h | h
  · exact h
  · have := h (show R < R + 1 by linarith)
    rw [shiftProfile_of_notMem hp (Or.inr le_rfl),
      shiftProfile_of_notMem hp (Or.inr (by linarith : R ≤ R + 1))] at this
    linarith

theorem shiftProfile_self (p R s : ℝ) : shiftProfile p p R s = s := by
  simp [shiftProfile]

theorem shiftProfile_apply (hp : p ∈ Ioo 0 R) : shiftProfile p q R p = q := by
  rw [shiftProfile_of_le hp ⟨hp.1.le, le_rfl⟩, div_mul_cancel₀ _ hp.1.ne']

/-- The map of the line, fixed off `[-R, R]`, that carries `a` to `b`. -/
def centredShift (a b R s : ℝ) : ℝ :=
  shiftProfile (a + R) (b + R) (2 * R) (s + R) - R

theorem centredShift_mem {a R : ℝ} (ha : |a| < R) : a + R ∈ Ioo 0 (2 * R) := by
  constructor <;> linarith [(abs_lt.1 ha).1, (abs_lt.1 ha).2]

theorem centredShift_apply {a b R : ℝ} (ha : |a| < R) : centredShift a b R a = b := by
  rw [centredShift, shiftProfile_apply (centredShift_mem ha), add_sub_cancel_right]

theorem centredShift_self (a R s : ℝ) : centredShift a a R s = s := by
  rw [centredShift, shiftProfile_self, add_sub_cancel_right]

theorem centredShift_of_ge {a b R : ℝ} (ha : |a| < R) {s : ℝ} (hs : R ≤ |s|) :
    centredShift a b R s = s := by
  rw [centredShift, shiftProfile_of_notMem (centredShift_mem ha), add_sub_cancel_right]
  rcases le_abs.1 hs with h | h
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

theorem strictMono_centredShift {a b R : ℝ} (ha : |a| < R) (hb : |b| < R) :
    StrictMono (centredShift a b R) := fun _ _ h =>
  sub_lt_sub_right (strictMono_shiftProfile (centredShift_mem ha) (centredShift_mem hb)
    (add_lt_add_left h R)) _

theorem continuous_centredShift {X : Type*} [TopologicalSpace X] {a b s : X → ℝ} {R : ℝ}
    (hac : Continuous a) (hbc : Continuous b) (hsc : Continuous s) (ha : ∀ x, |a x| < R) :
    Continuous fun x => centredShift (a x) (b x) R (s x) :=
  (continuous_shiftProfile (hac.add continuous_const) (hbc.add continuous_const) continuous_const
    (hsc.add continuous_const) fun x => centredShift_mem (ha x)).sub continuous_const

/-- The odd map of the line, fixed off `[-R, R]`, that carries `[-p, p]` linearly to `[-q, q]`. -/
def oddShift (p q R s : ℝ) : ℝ :=
  shiftProfile p q R s - shiftProfile p q R (-s) - s

theorem oddShift_neg (p q R s : ℝ) : oddShift p q R (-s) = -oddShift p q R s := by
  simp [oddShift]
  ring

theorem oddShift_self (p R s : ℝ) : oddShift p p R s = s := by
  simp [oddShift, shiftProfile_self]

theorem oddShift_of_nonneg (hp : p ∈ Ioo 0 R) (hs : 0 ≤ s) :
    oddShift p q R s = shiftProfile p q R s := by
  rw [oddShift, shiftProfile_of_notMem hp (s := -s) (Or.inl (by linarith))]
  ring

theorem oddShift_of_nonpos (hp : p ∈ Ioo 0 R) (hs : s ≤ 0) :
    oddShift p q R s = -shiftProfile p q R (-s) := by
  rw [oddShift, shiftProfile_of_notMem hp (s := s) (Or.inl hs)]
  ring

theorem oddShift_zero (p q R : ℝ) : oddShift p q R 0 = 0 := by
  simp [oddShift]

theorem oddShift_of_abs_le (hp : p ∈ Ioo 0 R) (hs : |s| ≤ p) :
    oddShift p q R s = q / p * s := by
  rcases le_total 0 s with h | h
  · rw [oddShift_of_nonneg hp h, shiftProfile_of_le hp ⟨h, (le_abs_self s).trans hs⟩]
  · rw [oddShift_of_nonpos hp h,
      shiftProfile_of_le hp ⟨neg_nonneg.2 h, (neg_le_abs s).trans hs⟩]
    ring

theorem oddShift_of_ge (hp : p ∈ Ioo 0 R) (hs : R ≤ |s|) : oddShift p q R s = s := by
  rcases le_total 0 s with h | h
  · rw [oddShift_of_nonneg hp h, shiftProfile_of_notMem hp
      (Or.inr (by rwa [abs_of_nonneg h] at hs))]
  · rw [oddShift_of_nonpos hp h, shiftProfile_of_notMem hp
      (Or.inr (by rwa [abs_of_nonpos h] at hs)), neg_neg]

theorem strictMono_oddShift (hp : p ∈ Ioo 0 R) (hq : q ∈ Ioo 0 R) :
    StrictMono (oddShift p q R) := by
  have hz : shiftProfile p q R 0 = 0 := shiftProfile_of_notMem hp (Or.inl le_rfl)
  have hm := strictMono_shiftProfile hp hq
  intro s t h
  rcases le_total 0 s with hs | hs
  · rw [oddShift_of_nonneg hp hs, oddShift_of_nonneg hp (hs.trans h.le)]
    exact hm h
  rcases le_total t 0 with ht | ht
  · rw [oddShift_of_nonpos hp hs, oddShift_of_nonpos hp ht, neg_lt_neg_iff]
    exact hm (neg_lt_neg h)
  rw [oddShift_of_nonpos hp hs, oddShift_of_nonneg hp ht]
  have h1 := hm.monotone (neg_nonneg.2 hs)
  have h2 := hm.monotone ht
  rw [hz] at h1 h2
  rcases hs.eq_or_lt with rfl | hs'
  · have := hm h
    rw [hz] at this
    simpa [hz] using this
  · have := hm (neg_pos.2 hs')
    rw [hz] at this
    linarith

theorem oddShift_oddShift (hp : p ∈ Ioo 0 R) (hq : q ∈ Ioo 0 R) (s : ℝ) :
    oddShift q p R (oddShift p q R s) = s := by
  have hm := (strictMono_oddShift hp hq).monotone
  rcases le_total 0 s with h | h
  · have h' := hm h
    rw [oddShift_zero] at h'
    rw [oddShift_of_nonneg hq h', oddShift_of_nonneg hp h, shiftProfile_shiftProfile hp hq]
  · have h' := hm h
    rw [oddShift_zero] at h'
    rw [oddShift_of_nonpos hq h', oddShift_of_nonpos hp h, neg_neg,
      shiftProfile_shiftProfile hp hq, neg_neg]

theorem abs_oddShift_le_iff (hp : p ∈ Ioo 0 R) (hq : q ∈ Ioo 0 R) :
    q ≤ |oddShift p q R s| ↔ p ≤ |s| := by
  have hm := strictMono_oddShift hp hq
  have h1 : oddShift p q R p = q := by
    rw [oddShift_of_nonneg hp hp.1.le, shiftProfile_apply hp]
  rw [le_abs, le_abs]
  refine or_congr ?_ ?_
  · exact Iff.trans (by rw [h1]) (hm.le_iff_le (a := p))
  · rw [← oddShift_neg]
    exact Iff.trans (by rw [h1]) (hm.le_iff_le (a := p))

theorem continuous_oddShift {X : Type*} [TopologicalSpace X] {p q s : X → ℝ} {R : ℝ}
    (hpc : Continuous p) (hqc : Continuous q) (hsc : Continuous s) (hp : ∀ x, p x ∈ Ioo 0 R) :
    Continuous fun x => oddShift (p x) (q x) R (s x) :=
  ((continuous_shiftProfile hpc hqc continuous_const hsc hp).sub
    (continuous_shiftProfile hpc hqc continuous_const hsc.neg hp)).sub hsc

/-- The place of a point in the period centred at the nearest whole number. -/
def centredFract (ψ : ℝ) : ℝ :=
  Int.fract (ψ + 1 / 2) - 1 / 2

theorem centredFract_mem (ψ : ℝ) : centredFract ψ ∈ Ico (-(1 / 2) : ℝ) (1 / 2) := by
  constructor <;> unfold centredFract <;>
    linarith [Int.fract_nonneg (ψ + 1 / 2), Int.fract_lt_one (ψ + 1 / 2)]

theorem centredFract_eq {v : ℝ} (hv : v ∈ Ico (-(1 / 2) : ℝ) (1 / 2)) (n : ℤ) :
    centredFract (n + v) = v := by
  have h : ⌊(n : ℝ) + v + 1 / 2⌋ = n :=
    Int.floor_eq_iff.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
  rw [centredFract, Int.fract, h]
  ring

theorem sub_centredFract (ψ : ℝ) : ∃ n : ℤ, ψ = n + centredFract ψ :=
  ⟨⌊ψ + 1 / 2⌋, by rw [centredFract, Int.fract]; ring⟩

theorem cos_centredFract (ψ : ℝ) :
    Real.cos (2 * Real.pi * ψ) = Real.cos (2 * Real.pi * |centredFract ψ|) := by
  obtain ⟨n, hn⟩ := sub_centredFract ψ
  set v := centredFract ψ
  rw [hn, show 2 * Real.pi * ((n : ℝ) + v) = 2 * Real.pi * v + n * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, ← Real.cos_abs, abs_mul, abs_of_pos Real.two_pi_pos]

/-- The map of the circle `ℝ / ℤ`, lifted, that carries the arc `|ψ| ≤ p` onto `|ψ| ≤ q`. -/
def circleShift (p q ψ : ℝ) : ℝ :=
  ψ + (oddShift p q (1 / 2) (centredFract ψ) - centredFract ψ)

theorem circleShift_add_int (p q ψ : ℝ) (n : ℤ) :
    circleShift p q (ψ + n) = circleShift p q ψ + n := by
  have h : centredFract (ψ + n) = centredFract ψ := by
    rw [centredFract, centredFract, show ψ + n + 1 / 2 = ψ + 1 / 2 + n by ring,
      Int.fract_add_intCast]
  rw [circleShift, circleShift, h]
  ring

theorem circleShift_self (p ψ : ℝ) : circleShift p p ψ = ψ := by
  simp [circleShift, oddShift_self]

theorem centredFract_circleShift (hp : p ∈ Ioo 0 (1 / 2)) (hq : q ∈ Ioo 0 (1 / 2)) (ψ : ℝ) :
    centredFract (circleShift p q ψ) = oddShift p q (1 / 2) (centredFract ψ) := by
  obtain ⟨n, hn⟩ := sub_centredFract ψ
  have hm := strictMono_oddShift hp hq
  obtain ⟨h1, h2⟩ := centredFract_mem ψ
  have e1 : oddShift p q (1 / 2) (-(1 / 2)) = -(1 / 2) :=
    oddShift_of_ge hp (by rw [abs_neg]; exact le_abs_self _)
  have e2 : oddShift p q (1 / 2) (1 / 2) = 1 / 2 := oddShift_of_ge hp (le_abs_self _)
  rw [show circleShift p q ψ = n + oddShift p q (1 / 2) (centredFract ψ) by
    rw [circleShift]; linarith]
  exact centredFract_eq ⟨e1.ge.trans (hm.monotone h1), (hm h2).trans_le e2.le⟩ n

theorem circleShift_circleShift (hp : p ∈ Ioo 0 (1 / 2)) (hq : q ∈ Ioo 0 (1 / 2)) (ψ : ℝ) :
    circleShift q p (circleShift p q ψ) = ψ := by
  rw [circleShift, centredFract_circleShift hp hq, oddShift_oddShift hp hq, circleShift]
  ring

theorem continuous_circleShift {X : Type*} [TopologicalSpace X] {p q s : X → ℝ}
    (hpc : Continuous p) (hqc : Continuous q) (hsc : Continuous s)
    (hp : ∀ x, p x ∈ Ioo 0 (1 / 2)) : Continuous fun x => circleShift (p x) (q x) (s x) := by
  have h : ContinuousOn (uncurry fun (x : X) (u : ℝ) =>
      oddShift (p x) (q x) (1 / 2) (u - 1 / 2) - (u - 1 / 2)) (univ ×ˢ Icc 0 1) :=
    ((continuous_oddShift (hpc.comp continuous_fst) (hqc.comp continuous_fst)
      (continuous_snd.sub continuous_const) fun x => hp x.1).sub
      (continuous_snd.sub continuous_const)).continuousOn
  refine hsc.add (h.comp_fract (s := fun x => s x + 1 / 2) (hsc.add continuous_const) fun x => ?_)
  rw [zero_sub, oddShift_of_ge (hp x) (by rw [abs_neg]; exact le_abs_self _),
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, oddShift_of_ge (hp x) (le_abs_self _)]
  ring

end Manifold3.SeifertIsotopy

end
