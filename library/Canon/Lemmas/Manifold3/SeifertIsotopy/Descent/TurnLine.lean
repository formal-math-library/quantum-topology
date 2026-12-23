/-
A trimmed segment closed by an arc of the circle is homotopic to a band line.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.LevelLine
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TurnAngles

/-!
# The turn line

A trimmed segment followed by the arc of the circle about its second spot, between the angles of
the two ends, repeats to a periodic line. It is simple modulo the lattice, and level in the
strips of the part: a passage through an end has the level that the angle rule gives it. So it is
homotopic off the spots to a band line.

## Main definitions

* `Manifold3.SeifertIsotopy.turnLine`

## Main results

* `Manifold3.SeifertIsotopy.IsTrimmedSegment.turnLine_notMem`,
  `Manifold3.SeifertIsotopy.IsTrimmed.turnLine_simple`
* `Manifold3.SeifertIsotopy.IsTrimmed.exists_turn`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Complex
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- In one period the segment and then the arc from the angle `ψ` to the angle `φ`. -/
def turnPiece (c : ℝ → ℂ) (a b : ℝ) (Q : ℂ) (σ : ℤ) (r φ ψ x : ℝ) : ℂ :=
  c (a + 2 * min x (1 / 2) * (b - a)) +
    (turnPoint Q σ r (ψ + max 0 (2 * x - 1) * (φ - ψ)) - turnPoint Q σ r ψ)

/-- The segment `c` and the arc at the centre `P + v`, repeated with the period `v`. -/
def turnLine (c : ℝ → ℂ) (a b : ℝ) (P v : ℂ) (σ : ℤ) (r φ ψ t : ℝ) : ℂ :=
  (t : ℂ) * v +
    (turnPiece c a b (P + v) σ r φ ψ (Int.fract t) - ((Int.fract t : ℝ) : ℂ) * v)

theorem turnLine_add_int (c : ℝ → ℂ) (a b : ℝ) (P v : ℂ) (σ : ℤ) (r φ ψ t : ℝ) (j : ℤ) :
    turnLine c a b P v σ r φ ψ (t + j) = turnLine c a b P v σ r φ ψ t + j * v := by
  simp only [turnLine, Int.fract_add_intCast]
  push_cast
  ring

theorem turnLine_of_mem_segment (c : ℝ → ℂ) (a b : ℝ) (P v : ℂ) (σ : ℤ) (r φ ψ : ℝ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    turnLine c a b P v σ r φ ψ x = c (a + 2 * x * (b - a)) := by
  have hf : Int.fract x = x := Int.fract_eq_self.2 ⟨hx.1, by linarith [hx.2]⟩
  simp only [turnLine, turnPiece, hf, min_eq_left hx.2,
    max_eq_left (by linarith [hx.2] : 2 * x - 1 ≤ 0), zero_mul, add_zero, sub_self]
  ring

theorem turnLine_of_mem_arc {c : ℝ → ℂ} {a b : ℝ} {P v : ℂ} {σ : ℤ} {r φ ψ : ℝ}
    (hφ : turnPoint P σ r φ = c a) (hψ : turnPoint (P + v) σ r ψ = c b) {x : ℝ}
    (hx : x ∈ Icc (1 / 2 : ℝ) 1) :
    turnLine c a b P v σ r φ ψ x = turnPoint (P + v) σ r (ψ + (2 * x - 1) * (φ - ψ)) := by
  rcases hx.2.eq_or_lt with rfl | h1
  · rw [show (1 : ℝ) = 0 + ((1 : ℤ) : ℝ) by norm_num, turnLine_add_int,
      turnLine_of_mem_segment c a b P v σ r φ ψ ⟨le_rfl, by norm_num⟩]
    simp only [mul_zero, zero_mul, add_zero]
    rw [← hφ, Int.cast_one, one_mul, turnPoint_add]
    norm_num
  have hf : Int.fract x = x := Int.fract_eq_self.2 ⟨by linarith [hx.1], h1⟩
  simp only [turnLine, turnPiece, hf, min_eq_right hx.1,
    max_eq_right (by linarith [hx.1] : 0 ≤ 2 * x - 1)]
  rw [show a + 2 * (1 / 2) * (b - a) = b by ring, ← hψ]
  ring

theorem continuous_turnLine {c : ℝ → ℂ} {a b : ℝ} {P v : ℂ} {σ : ℤ} {r φ ψ : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn c (Icc a b)) (hφ : turnPoint P σ r φ = c a)
    (hψ : turnPoint (P + v) σ r ψ = c b) : Continuous (turnLine c a b P v σ r φ ψ) := by
  set δ : ℝ → ℂ := fun x => turnPiece c a b (P + v) σ r φ ψ x - (x : ℂ) * v
  have hδ : ContinuousOn δ (Icc 0 1) := by
    refine ((hc.comp (s := Icc (0 : ℝ) 1) (by fun_prop) fun x hx => ?_).add
      (((continuous_turnPoint _ _ _).comp (by fun_prop)).continuousOn.sub continuousOn_const)).sub
      (by fun_prop)
    have h2 := min_le_right x (1 / 2 : ℝ)
    have h1 : (0 : ℝ) ≤ min x (1 / 2) := le_min hx.1 (by norm_num)
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hab),
      mul_nonneg h1 (sub_nonneg.2 hab)]
  have hδ01 : δ 0 = δ 1 := by
    simp only [δ, turnPiece, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul, sub_zero,
      mul_zero, mul_one, add_zero, min_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
      min_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1), max_eq_left (by norm_num : (0 : ℝ) - 1 ≤ 0),
      max_eq_right (by norm_num : (0 : ℝ) ≤ 2 - 1)]
    rw [show a + 2 * (1 / 2) * (b - a) = b by ring, show ψ + (2 - 1) * (φ - ψ) = φ by ring, ← hψ,
      turnPoint_add _ _ _ _ φ, hφ]
    ring
  exact (Complex.continuous_ofReal.mul continuous_const).add (hδ.comp_fract'' hδ01)

/-- In the domain of the angles the cosine vanishes at two angles alone. -/
private theorem eq_of_cos_eq_zero {θ : ℝ} (hθ : θ ∈ Ioo (-(π / 2)) (5 * π / 2))
    (h : Real.cos θ = 0) : θ = π / 2 ∨ θ = 3 * π / 2 := by
  obtain ⟨k, rfl⟩ := Real.cos_eq_zero_iff.1 h
  have h1 : ((-1 : ℤ) : ℝ) < k := by push_cast; nlinarith [Real.pi_pos, hθ.1]
  have h2 : (k : ℝ) < (2 : ℤ) := by push_cast; nlinarith [Real.pi_pos, hθ.2]
  norm_cast at h1 h2
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  exacts [Or.inl (by push_cast; ring), Or.inr (by push_cast; ring)]

/-- Where the cosine is positive in the domain. -/
private theorem lt_or_lt_of_cos_pos {θ : ℝ} (h : 0 < Real.cos θ) :
    θ < π / 2 ∨ 3 * π / 2 < θ := by
  by_contra hn
  simp only [not_or, not_lt] at hn
  exact (Real.cos_nonpos_of_pi_div_two_le_of_le hn.1 (by linarith [hn.2])).not_gt h

/-- No zero of the cosine is passed between two angles with positive cosine between them. -/
private theorem side_of_cos_pos {θ ψ : ℝ}
    (h : ∀ z ∈ uIcc ψ θ, z ≠ θ → 0 < Real.cos z) :
    (ψ < π / 2 → θ ≤ π / 2) ∧ (3 * π / 2 < ψ → 3 * π / 2 ≤ θ) := by
  constructor <;> intro hψ <;> refine not_lt.1 fun hθ => ?_
  · have := h (π / 2) (Icc_subset_uIcc ⟨hψ.le, hθ.le⟩) hθ.ne
    rw [Real.cos_pi_div_two] at this
    exact this.false
  · have := h (3 * π / 2) (Icc_subset_uIcc' ⟨hθ.le, hψ.le⟩) hθ.ne'
    rw [show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero] at this
    exact this.false

/-- A point between two values of an affine function is a value between. -/
private theorem exists_affine_between {u w φ ψ z : ℝ} (huw : u ≤ w)
    (h : z ∈ uIcc (ψ + (2 * u - 1) * (φ - ψ)) (ψ + (2 * w - 1) * (φ - ψ))) :
    ∃ x ∈ Icc u w, ψ + (2 * x - 1) * (φ - ψ) = z := by
  have := intermediate_value_uIcc (a := u) (b := w)
    (f := fun x => ψ + (2 * x - 1) * (φ - ψ)) (by fun_prop) h
  rwa [uIcc_of_le huw] at this

namespace IsTrimmedSegment

variable {p q : ℤ} {P : ℂ} {r : ℝ} {c : ℝ → ℂ} {a b : ℝ}

/-- The turn line avoids the spots. -/
theorem turnLine_notMem (h : IsTrimmedSegment p q P r c a b) {k₀ σ : ℤ} (hs : IsSpotSide P k₀ σ)
    {φ ψ : ℝ} (hφ : turnPoint P σ r φ = c a)
    (hψ : turnPoint (P + (p + q * I)) σ r ψ = c b) (t : ℝ) :
    turnLine c a b P (p + q * I) σ r φ ψ t ∉ spots := by
  set v : ℂ := (p : ℂ) + (q : ℂ) * I with hv
  set g := turnLine c a b P v σ r φ ψ
  set τ : ℝ → ℝ := fun x => a + 2 * x * (b - a)
  set θ : ℝ → ℝ := fun x => ψ + (2 * x - 1) * (φ - ψ)
  have hba : 0 < b - a := sub_pos.2 h.lt
  have hsQ := hs.add_lattice p q
  rw [← hv] at hsQ
  -- the values on one period
  have hτ : ∀ {x}, x ∈ Icc (0 : ℝ) (1 / 2) → τ x ∈ Icc a b := fun hx =>
    ⟨by nlinarith [mul_nonneg hx.1 hba.le], by nlinarith [mul_le_mul_of_nonneg_right hx.2 hba.le]⟩
  have hθ : ∀ {x}, x ∈ Icc (1 / 2 : ℝ) 1 → θ x ∈ uIcc ψ φ := fun {x} hx => by
    rcases le_total ψ φ with e | e
    · rw [uIcc_of_le e]; constructor <;> nlinarith [hx.1, hx.2]
    · rw [uIcc_of_ge e]; constructor <;> nlinarith [hx.1, hx.2]
  have hgadd : ∀ (x : ℝ) (j : ℤ), g (x + j) = g x + j * v :=
    turnLine_add_int c a b P v σ r φ ψ
  have hseg : ∀ {x}, x ∈ Icc (0 : ℝ) (1 / 2) → g x = c (τ x) :=
    turnLine_of_mem_segment c a b P v σ r φ ψ
  have harc : ∀ {x}, x ∈ Icc (1 / 2 : ℝ) 1 → g x = turnPoint (P + v) σ r (θ x) :=
    turnLine_of_mem_arc hφ hψ
  have hnorm : ∀ θ, ‖turnPoint (P + v) σ r θ - (P + v)‖ = r := hsQ.norm_turnPoint_sub h.pos.le
  have hoff0 : ∀ {x}, x ∈ Ico (0 : ℝ) 1 → g x ∉ spots := fun {x} hx hmem => by
    rcases le_total x (1 / 2) with g1 | g1
    · rw [hseg ⟨hx.1, g1⟩] at hmem
      exact h.notMem (hτ ⟨hx.1, g1⟩) hmem
    · rw [harc ⟨g1, hx.2.le⟩] at hmem
      have e := hnorm (θ x)
      rw [eq_of_mem_spots hsQ.mem hmem (by rw [e]; linarith [h.small]), sub_self, norm_zero] at e
      exact h.pos.ne e
  have hsplit : ∀ x : ℝ, ∃ j : ℤ, ∃ x₀ ∈ Ico (0 : ℝ) 1, x = x₀ + j := fun x =>
    ⟨⌊x⌋, Int.fract x, ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, (Int.fract_add_floor x).symm⟩
  have hoff : ∀ x, g x ∉ spots := fun x hmem => by
    obtain ⟨j, x₀, hx₀, rfl⟩ := hsplit x
    obtain ⟨m, n, e₁, e₂⟩ := hmem
    refine hoff0 hx₀ ⟨m - 2 * j * p, n - j * q, ?_, ?_⟩ <;>
      simp [hgadd, hv] at e₁ e₂ ⊢ <;> linarith
  exact hoff t

end IsTrimmedSegment

namespace IsTrimmed

variable {i : Fin 3} {d p q : ℤ} {P : ℂ} {r : ℝ} {c : ℝ → ℂ} {a b : ℝ}

/-- The turn line is simple modulo the lattice. -/
theorem turnLine_simple (h : IsTrimmed i d p q P r c a b) {k₀ σ : ℤ} (hs : IsSpotSide P k₀ σ)
    {φ ψ : ℝ} (hne : φ ≠ ψ) (hlt2 : |φ - ψ| < 2 * π)
    (hφ : turnPoint P σ r φ = c a) (hψ : turnPoint (P + (p + q * I)) σ r ψ = c b) (s t : ℝ)
    (m n : ℤ) (e : turnLine c a b P (p + q * I) σ r φ ψ t =
      turnLine c a b P (p + q * I) σ r φ ψ s + (m + n * I)) : ∃ j : ℤ, t = s + j := by
  set v : ℂ := (p : ℂ) + (q : ℂ) * I with hv
  set g := turnLine c a b P v σ r φ ψ
  set τ : ℝ → ℝ := fun x => a + 2 * x * (b - a)
  set θ : ℝ → ℝ := fun x => ψ + (2 * x - 1) * (φ - ψ)
  have hba : 0 < b - a := sub_pos.2 h.lt
  have hsQ := hs.add_lattice p q
  rw [← hv] at hsQ
  -- the values on one period
  have hτ : ∀ {x}, x ∈ Icc (0 : ℝ) (1 / 2) → τ x ∈ Icc a b := fun hx =>
    ⟨by nlinarith [mul_nonneg hx.1 hba.le], by nlinarith [mul_le_mul_of_nonneg_right hx.2 hba.le]⟩
  have hθ : ∀ {x}, x ∈ Icc (1 / 2 : ℝ) 1 → θ x ∈ uIcc ψ φ := fun {x} hx => by
    rcases le_total ψ φ with e | e
    · rw [uIcc_of_le e]; constructor <;> nlinarith [hx.1, hx.2]
    · rw [uIcc_of_ge e]; constructor <;> nlinarith [hx.1, hx.2]
  have hgadd : ∀ (x : ℝ) (j : ℤ), g (x + j) = g x + j * v :=
    turnLine_add_int c a b P v σ r φ ψ
  have hseg : ∀ {x}, x ∈ Icc (0 : ℝ) (1 / 2) → g x = c (τ x) :=
    turnLine_of_mem_segment c a b P v σ r φ ψ
  have harc : ∀ {x}, x ∈ Icc (1 / 2 : ℝ) 1 → g x = turnPoint (P + v) σ r (θ x) :=
    turnLine_of_mem_arc hφ hψ
  have hnorm : ∀ θ, ‖turnPoint (P + v) σ r θ - (P + v)‖ = r := hsQ.norm_turnPoint_sub h.pos.le
  have hsplit : ∀ x : ℝ, ∃ j : ℤ, ∃ x₀ ∈ Ico (0 : ℝ) 1, x = x₀ + j := fun x =>
    ⟨⌊x⌋, Int.fract x, ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, (Int.fract_add_floor x).symm⟩
  obtain ⟨j, s₀, hs₀, rfl⟩ := hsplit s
  obtain ⟨l, t₀, ht₀, rfl⟩ := hsplit t
  suffices t₀ = s₀ from ⟨l - j, by push_cast; rw [this]; ring⟩
  obtain ⟨m, n, e⟩ : ∃ m n : ℤ, g t₀ = g s₀ + (m + n * I) := by
    refine ⟨m + j * p - l * p, n + j * q - l * q, ?_⟩
    rw [hgadd, hgadd] at e
    rw [hv] at e
    push_cast
    linear_combination e
  -- a point of the segment is on an arc point at the ends alone
  have hmix : ∀ {x y}, x ∈ Icc (0 : ℝ) (1 / 2) → y ∈ Ioo (1 / 2 : ℝ) 1 → ∀ m n : ℤ,
      g x ≠ g y + (m + n * I) := by
    intro x y hx hy m n e
    rw [hseg hx, harc ⟨hy.1.le, hy.2.le⟩] at e
    have hQ := hsQ.add_lattice m n
    have hdist : ‖c (τ x) - (P + v + (m + n * I))‖ = r := by
      rw [e, add_sub_add_right_eq_sub]
      exact hnorm _
    rw [← turnPoint_add] at e
    -- both angles give one point of one circle
    have hang : ∀ {Q : ℂ} {η : ℝ}, P + v + (m + n * I) = Q → η ∈ uIcc ψ φ →
        turnPoint Q σ r η = c (τ x) → η = θ y := by
      intro Q η hQe hη he
      rw [e, ← hQe] at he
      obtain ⟨e₁, e₂⟩ := Complex.ext_iff.1 he
      simp only [turnPoint_re, turnPoint_im, add_right_inj,
        mul_right_inj' h.pos.ne'] at e₁ e₂
      have hσ : (σ : ℝ) ≠ 0 := fun e => by simpa [e] using hs.cast_sq
      rw [mul_right_inj' hσ, mul_right_inj' h.pos.ne'] at e₁
      obtain ⟨z, hz⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
        (Real.Angle.cos_sin_inj e₁ e₂)
      have hd : |η - θ y| < 2 * π := (abs_sub_le_of_uIcc_subset_uIcc
        (uIcc_subset_uIcc (hθ ⟨hy.1.le, hy.2.le⟩) hη)).trans_lt hlt2
      have hz0 : z = 0 := by
        rw [hz, abs_mul, abs_of_pos Real.two_pi_pos] at hd
        have : |(z : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
      rw [hz0, Int.cast_zero, mul_zero, sub_eq_zero] at hz
      exact hz
    rcases hx.1.eq_or_lt with rfl | g1
    · have : φ = θ y := hang (Q := P) (eq_of_mem_spots h.mem hQ.mem (by
        have h1 := h.left
        simp only [τ, mul_zero, zero_mul, add_zero] at hdist
        linarith [norm_sub_le_norm_sub_add_norm_sub (P + v + (m + n * I)) (c a) P,
          norm_sub_rev (P + v + (m + n * I)) (c a), h.small])) right_mem_uIcc (by simpa [τ] using hφ)
      have : (2 * y - 2) * (φ - ψ) = 0 := by simp only [θ] at this; linarith
      rcases mul_eq_zero.1 this with g | g
      · linarith [hy.2]
      · exact hne (sub_eq_zero.1 g)
    rcases hx.2.eq_or_lt with rfl | g2
    · have hb : τ (1 / 2) = b := by simp only [τ]; ring
      have : ψ = θ y := hang (Q := P + v) (eq_of_mem_spots hsQ.mem hQ.mem (by
        have h1 := h.right
        rw [hb] at hdist
        linarith [norm_sub_le_norm_sub_add_norm_sub (P + v + (m + n * I)) (c b) (P + v),
          norm_sub_rev (P + v + (m + n * I)) (c b), h.small])) left_mem_uIcc (by rw [hb]; exact hψ)
      have : (2 * y - 1) * (φ - ψ) = 0 := by simp only [θ] at this; linarith
      rcases mul_eq_zero.1 this with g | g
      · linarith [hy.1]
      · exact hne (sub_eq_zero.1 g)
    have := h.far (τ x) ⟨by simp only [τ]; nlinarith, by simp only [τ]; nlinarith⟩ _ hQ.mem
    linarith
  have hIcc : ∀ {x}, x ∈ Ico (0 : ℝ) 1 → ¬x ≤ 1 / 2 → x ∈ Ioo (1 / 2 : ℝ) 1 := fun hx g =>
    ⟨not_le.1 g, hx.2⟩
  by_cases gs : s₀ ≤ 1 / 2 <;> by_cases gt : t₀ ≤ 1 / 2
  · rw [hseg ⟨hs₀.1, gs⟩, hseg ⟨ht₀.1, gt⟩] at e
    have := h.eq_of_eq _ (hτ ⟨hs₀.1, gs⟩) _ (hτ ⟨ht₀.1, gt⟩) m n e
    simp only [τ, add_right_inj, mul_eq_mul_right_iff, hba.ne', or_false] at this
    linarith
  · exact absurd (by rw [e]; push_cast; ring) (hmix ⟨hs₀.1, gs⟩ (hIcc ht₀ gt) (-m) (-n))
  · exact absurd e (hmix ⟨ht₀.1, gt⟩ (hIcc hs₀ gs) m n)
  · have hs' := Ioo_subset_Icc_self (hIcc hs₀ gs)
    have ht' := Ioo_subset_Icc_self (hIcc ht₀ gt)
    rw [harc hs', harc ht'] at e
    have h0 : ((m : ℂ) + n * I) = 0 := by
      have hlt : ‖(m : ℂ) + n * I‖ < 1 / 2 := by
        rw [show ((m : ℂ) + n * I) = turnPoint (P + v) σ r (θ t₀) - (P + v) -
          (turnPoint (P + v) σ r (θ s₀) - (P + v)) by linear_combination -e]
        exact (norm_sub_le _ _).trans_lt (by rw [hnorm, hnorm]; linarith [h.small])
      have h1 := (Complex.abs_re_le_norm _).trans_lt hlt
      have h2 := (Complex.abs_im_le_norm _).trans_lt hlt
      simp at h1 h2
      have e1 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast (show |(m : ℝ)| < 1 by linarith))
      have e2 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast (show |(n : ℝ)| < 1 by linarith))
      simp [e1, e2]
    rw [h0, add_zero] at e
    obtain ⟨e₁, e₂⟩ := Complex.ext_iff.1 e
    simp only [turnPoint_re, turnPoint_im, add_right_inj] at e₁ e₂
    have hσ : (σ : ℝ) ≠ 0 := fun e => by simpa [e] using hs.cast_sq
    rw [mul_right_inj' hσ, mul_right_inj' h.pos.ne'] at e₁
    rw [mul_right_inj' h.pos.ne'] at e₂
    obtain ⟨z, hz⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj e₁ e₂)
    have hd : |θ t₀ - θ s₀| < 2 * π :=
      (abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc (hθ hs') (hθ ht'))).trans_lt hlt2
    have hz0 : z = 0 := by
      rw [hz, abs_mul, abs_of_pos Real.two_pi_pos] at hd
      have : |(z : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    rw [hz0, Int.cast_zero, mul_zero, sub_eq_zero] at hz
    simp only [θ, add_right_inj, mul_eq_mul_right_iff, sub_eq_zero.not.2 hne, or_false] at hz
    linarith

/-- The turn line is level in the strips of the part. -/
private theorem turnLine_level (h : IsTrimmed i d p q P r c a b) {k₀ σ : ℤ} (hs : IsSpotSide P k₀ σ)
    {φ ψ : ℝ} (hi : i ≠ 0) (hk₀ : stripPart k₀ = i)
    (hne : φ ≠ ψ) (hφd : φ ∈ Ioo (-(π / 2)) (5 * π / 2)) (hψd : ψ ∈ Ioo (-(π / 2)) (5 * π / 2))
    (hφ : turnPoint P σ r φ = c a) (hψ : turnPoint (P + (p + q * I)) σ r ψ = c b)
    (hφr : IsExitAngle d k₀ P c a b φ)
    (hψr : IsExitAngle d (k₀ + 2 * p) (P + (p + q * I)) (fun t => c (a + b - t)) a b ψ) {k : ℤ}
    (hk : stripPart k = i) : IsLevelIn d k (turnLine c a b P (p + q * I) σ r φ ψ) := by
  set v : ℂ := (p : ℂ) + (q : ℂ) * I with hv
  set g := turnLine c a b P v σ r φ ψ
  set τ : ℝ → ℝ := fun x => a + 2 * x * (b - a)
  set θ : ℝ → ℝ := fun x => ψ + (2 * x - 1) * (φ - ψ)
  have hba : 0 < b - a := sub_pos.2 h.lt
  have hsQ := hs.add_lattice p q
  have hk₀' : stripPart (k₀ + 2 * p) = i := by
    rw [← hk₀]
    simp [stripPart, Int.even_add]
  rw [← hv] at hsQ
  -- the values on one period
  have hτ : ∀ {x}, x ∈ Icc (0 : ℝ) (1 / 2) → τ x ∈ Icc a b := fun hx =>
    ⟨by nlinarith [mul_nonneg hx.1 hba.le], by nlinarith [mul_le_mul_of_nonneg_right hx.2 hba.le]⟩
  have hθ : ∀ {x}, x ∈ Icc (1 / 2 : ℝ) 1 → θ x ∈ uIcc ψ φ := fun {x} hx => by
    rcases le_total ψ φ with e | e
    · rw [uIcc_of_le e]; constructor <;> nlinarith [hx.1, hx.2]
    · rw [uIcc_of_ge e]; constructor <;> nlinarith [hx.1, hx.2]
  have hdom : ∀ {x}, x ∈ Icc (1 / 2 : ℝ) 1 → θ x ∈ Ioo (-(π / 2)) (5 * π / 2) := fun hx =>
    ordConnected_Ioo.uIcc_subset hψd hφd (hθ hx)
  have hgadd : ∀ (x : ℝ) (j : ℤ), g (x + j) = g x + j * v :=
    turnLine_add_int c a b P v σ r φ ψ
  have hseg : ∀ {x}, x ∈ Icc (0 : ℝ) (1 / 2) → g x = c (τ x) :=
    turnLine_of_mem_segment c a b P v σ r φ ψ
  have harc : ∀ {x}, x ∈ Icc (1 / 2 : ℝ) 1 → g x = turnPoint (P + v) σ r (θ x) :=
    turnLine_of_mem_arc hφ hψ
  have hgc : Continuous g := continuous_turnLine h.lt.le h.continuousOn hφ hψ
  have hoff : ∀ x, g x ∉ spots := h.turnLine_notMem hs hφ hψ
  have hnorm : ∀ θ, ‖turnPoint (P + v) σ r θ - (P + v)‖ = r := hsQ.norm_turnPoint_sub h.pos.le
  have hsplit : ∀ x : ℝ, ∃ j : ℤ, ∃ x₀ ∈ Ico (0 : ℝ) 1, x = x₀ + j := fun x =>
    ⟨⌊x⌋, Int.fract x, ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, (Int.fract_add_floor x).symm⟩
  refine isLevelIn_of_passages hgc hoff fun s t hst hsS htS hin => ?_
  obtain ⟨j, s₀, hs₀, rfl⟩ := hsplit s
  obtain ⟨t₀, rfl⟩ : ∃ t₀, t = t₀ + j := ⟨t - j, by ring⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 * (j * p) := ⟨k - 2 * (j * p), by ring⟩
  replace hk : stripPart k' = i := by rw [← hk]; simp [stripPart, Int.even_add]
  have hj : ∀ x : ℝ, g (x + j) = g x + (((j * p : ℤ) : ℂ) + ((j * q : ℤ) : ℂ) * I) := fun x => by
    rw [hgadd, hv]; push_cast; ring
  rw [hj, add_mem_stripSides_iff] at hsS htS
  rw [hj, hj, sideLevel_add, sideLevel_add]
  refine congrArg (· + ((j * q : ℤ) : ℝ)) ?_
  have hst₀ : s₀ < t₀ := by linarith
  replace hin : ∀ x ∈ Ioo s₀ t₀, (g x).re ∈ Ioo ((k' : ℝ) / 2) ((k' + 1) / 2) := fun x hx => by
    have := hin (x + j) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hj] at this
    simp at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hnear : ∀ θ, |(turnPoint (P + v) σ r θ).re - (P + v).re| < 1 / 4 := fun θ => by
    have := Complex.abs_re_le_norm (turnPoint (P + v) σ r θ - (P + v))
    rw [hnorm, sub_re] at this
    linarith [h.small]
  have harcIn : ∀ {x}, x ∈ Icc (1 / 2 : ℝ) 1 → x ∈ Ioo s₀ t₀ →
      k' = k₀ + 2 * p ∧ 0 < Real.cos (θ x) := fun {x} hx hx' => by
    have hm := hin x hx'
    rw [harc hx] at hm
    obtain rfl : k' = k₀ + 2 * p := by
      obtain ⟨m, em⟩ := (BandCoord.stripPart_eq_iff hi _).1 hk
      obtain ⟨m', em'⟩ := (BandCoord.stripPart_eq_iff hi _).1 hk₀'
      obtain ⟨g1, g2⟩ := abs_lt.1 (hnear (θ x))
      have f1 : (((k₀ + 2 * p : ℤ) : ℝ) - 2) < k' := by
        rcases hsQ.side with ⟨-, g⟩ | ⟨-, g⟩ <;> linarith [hm.2]
      have f2 : (k' : ℝ) < ((k₀ + 2 * p : ℤ) : ℝ) + 2 := by
        rcases hsQ.side with ⟨-, g⟩ | ⟨-, g⟩ <;> linarith [hm.1]
      have f1' : k₀ + 2 * p - 2 < k' := by exact_mod_cast f1
      have f2' : k' < k₀ + 2 * p + 2 := by exact_mod_cast f2
      omega
    exact ⟨rfl, (hsQ.turnPoint_mem_Ioo_iff h.pos h.small _).1 hm⟩
  have harcSide : ∀ {x}, x ∈ Icc (1 / 2 : ℝ) 1 → g x ∈ stripSides k' → Real.cos (θ x) = 0 :=
    fun {x} hx hm => by
    rw [harc hx] at hm
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (turnPoint (P + v) σ r (θ x)).re = m / 2 := by
      rcases hm with g | g
      exacts [⟨k', g⟩, ⟨k' + 1, by push_cast; exact g⟩]
    obtain ⟨m', -, hm', -⟩ := id hsQ.mem
    obtain ⟨g1, g2⟩ := abs_lt.1 (hnear (θ x))
    rw [hm, hm'] at g1 g2
    have f1 : ((m' - 1 : ℤ) : ℝ) < m := by push_cast; linarith
    have f2 : (m : ℝ) < ((m' + 1 : ℤ) : ℝ) := by push_cast; linarith
    norm_cast at f1 f2
    obtain rfl : m = m' := by omega
    rw [← hm', turnPoint_re, add_eq_left, mul_eq_zero, mul_eq_zero] at hm
    have hσ : (σ : ℝ) ≠ 0 := fun e => by simpa [e] using hs.cast_sq
    simpa [hσ, h.pos.ne'] using hm
  -- the level at a zero on the arc
  have harcLevel : ∀ {x}, x ∈ Icc (1 / 2 : ℝ) 1 →
      (θ x = π / 2 → sideLevel d (k₀ + 2 * p) (g x) = sideLevel d (k₀ + 2 * p) (P + v)) ∧
      (θ x = 3 * π / 2 →
        sideLevel d (k₀ + 2 * p) (g x) = sideLevel d (k₀ + 2 * p) (P + v) - 1) := fun {x} hx => by
    have hsmall := h.small
    have hpos := h.pos
    rw [harc hx, hsQ.sideLevel_eq d (turnPoint _ _ _ _)]
    constructor <;> intro e <;>
      simp only [e, stripCoord_re, stripCoord_im, turnPoint_re, turnPoint_im]
    · have hfl : ⌊(P + v).im + r * Real.sin (π / 2) - (P + v).im⌋ = 0 := by
        rw [Real.sin_pi_div_two, Int.floor_eq_zero_iff]; constructor <;> linarith
      rw [hfl, Real.cos_pi_div_two]
      simp
    · have h32 : 3 * π / 2 = π / 2 + π := by ring
      have hfl : ⌊(P + v).im + r * Real.sin (3 * π / 2) - (P + v).im⌋ = -1 := by
        rw [h32, Real.sin_add_pi, Real.sin_pi_div_two, Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      rw [hfl, h32, Real.cos_add_pi, Real.cos_pi_div_two]
      push_cast
      ring
  have hbase : sideLevel d (k₀ + 2 * p) (P + v) = sideLevel d k₀ P + q := sideLevel_add d k₀ p q P
  -- a passage from the arc into the next segment ends by the rule
  have hnext : 1 ∈ Ioo s₀ t₀ → k' = k₀ + 2 * p ∧
      (φ < π / 2 → sideLevel d k' (g t₀) = sideLevel d k' (P + v)) ∧
      (3 * π / 2 < φ → sideLevel d k' (g t₀) = sideLevel d k' (P + v) - 1) := fun h1 => by
    obtain ⟨rfl, -⟩ := harcIn ⟨by norm_num, le_rfl⟩ h1
    have hshift : ∀ {x}, x ∈ Icc (0 : ℝ) (1 / 2) → g (x + 1) = c (τ x) + v := fun {x} hx => by
      have := hgadd x 1
      simp only [Int.cast_one, one_mul] at this
      rw [this, hseg hx]
    have ht32 : t₀ ≤ 3 / 2 := by
      by_contra hlt
      have := hin (1 / 2 + 1) ⟨by linarith [h1.1], by linarith⟩
      rw [hshift ⟨by norm_num, le_rfl⟩, show τ (1 / 2) = b by simp only [τ]; ring] at this
      refine h.right_notMem hs ((add_mem_spotStrip_iff k₀ p q (c b)).1 ?_)
      exact Ioo_subset_Icc_self this
    have htI : t₀ - 1 ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [h1.2], by linarith⟩
    have hgt : g t₀ = c (τ (t₀ - 1)) + v := by
      rw [← hshift htI, sub_add_cancel]
    rw [hgt, hv, add_mem_stripSides_iff] at htS
    have hne' : τ (t₀ - 1) ≠ b := fun e => by
      rw [e] at htS
      exact h.right_notMem hs (stripSides_subset_spotStrip _ htS)
    have hrule := hφr (τ (t₀ - 1))
      ⟨by simp only [τ]; nlinarith [h1.2], lt_of_le_of_ne (hτ htI).2 hne'⟩ htS fun u hu => by
      obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Ico (0 : ℝ) (t₀ - 1), τ x = u :=
        ⟨(u - a) / (2 * (b - a)), ⟨div_nonneg (by linarith [hu.1]) (by linarith),
          by rw [div_lt_iff₀ (by linarith)]; simp only [τ] at hu; linarith [hu.2]⟩,
          by simp only [τ]; field_simp; ring⟩
      have := hin (x + 1) ⟨by linarith [h1.1, hx.1], by linarith [hx.2]⟩
      rw [hshift ⟨hx.1, by linarith [hx.2, ht32]⟩] at this
      simp [hv] at this
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    rw [hgt, hbase]
    refine ⟨rfl, fun g1 => ?_, fun g1 => ?_⟩ <;> rw [hv, sideLevel_add]
    · rw [hrule.1 g1]
    · rw [hrule.2 g1]; ring
  -- between two times of a passage on the arc the cosine is positive
  have hbetween : ∀ {u w}, 1 / 2 ≤ u → u ≤ w → w ≤ 1 →
      ∀ z ∈ uIcc (θ u) (θ w), (z ≠ θ s₀ ∨ s₀ < u) → (z ≠ θ t₀ ∨ w < t₀) →
        s₀ ≤ u → w ≤ t₀ → 0 < Real.cos z := by
    intro u w hu huw hw z hz hzs hzt hus hwt
    obtain ⟨x, hx, rfl⟩ := exists_affine_between huw hz
    refine (harcIn ⟨hu.trans hx.1, hx.2.trans hw⟩ ⟨?_, ?_⟩).2
    · refine lt_of_le_of_ne (hus.trans hx.1) fun e => ?_
      rcases hzs with g | g
      exacts [g (by simp only [θ, e]), by linarith [hx.1]]
    · refine lt_of_le_of_ne (hx.2.trans hwt) fun e => ?_
      rcases hzt with g | g
      exacts [g (by simp only [θ, e]), by linarith [hx.2]]
  have hθ1 : θ 1 = φ := by simp only [θ]; ring
  have hθhalf : θ (1 / 2) = ψ := by simp only [θ]; ring
  by_cases gs : s₀ < 1 / 2
  · have hsI : s₀ ∈ Icc (0 : ℝ) (1 / 2) := ⟨hs₀.1, gs.le⟩
    by_cases gt : t₀ ≤ 1 / 2
    · -- inside the segment
      have htI : t₀ ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hs₀.1], gt⟩
      rw [hseg hsI, hseg htI] at *
      refine h.level k' _ _ hk (hτ hsI).1 ?_ (hτ htI).2 hsS htS fun u hu => ?_
      · simp only [τ]; nlinarith
      · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Ioo s₀ t₀, τ x = u :=
          ⟨(u - a) / (2 * (b - a)), ⟨by
            rw [lt_div_iff₀ (by linarith)]; simp only [τ] at hu; linarith [hu.1], by
            rw [div_lt_iff₀ (by linarith)]; simp only [τ] at hu; linarith [hu.2]⟩,
            by simp only [τ]; field_simp; ring⟩
        have := hin x hx
        rwa [hseg ⟨by linarith [hx.1, hs₀.1], by linarith [hx.2]⟩] at this
    -- through the second end
    obtain ⟨rfl, hcosψ⟩ := harcIn ⟨le_rfl, by norm_num⟩ ⟨gs, not_le.1 gt⟩
    rw [hθhalf] at hcosψ
    rw [hseg hsI] at hsS ⊢
    have hτa : τ s₀ ≠ a := fun e => by
      rw [e] at hsS
      have hno := h.reverse.right_notMem hsQ
      simp only [add_sub_cancel_right] at hno
      exact hno (stripSides_subset_spotStrip _ hsS)
    have hrule := hψr (a + b - τ s₀) ⟨by simp only [τ]; nlinarith,
        by linarith [lt_of_le_of_ne (hτ hsI).1 (Ne.symm hτa)]⟩
      (by simpa using hsS) fun u hu => by
      obtain ⟨x, hx, e⟩ : ∃ x ∈ Ioc s₀ (1 / 2), τ x = a + b - u :=
        ⟨(b - u) / (2 * (b - a)), ⟨by
          rw [lt_div_iff₀ (by linarith)]; simp only [τ] at hu; linarith [hu.2], by
          rw [div_le_iff₀ (by linarith)]; linarith [hu.1]⟩,
          by simp only [τ]; field_simp; ring⟩
      have := hin x ⟨hx.1, by linarith [hx.2, not_le.1 gt]⟩
      rwa [hseg ⟨by linarith [hx.1, hs₀.1], hx.2⟩, e] at this
    simp only [sub_sub_cancel] at hrule
    by_cases gt1 : t₀ ≤ 1
    · have ht1 : t₀ ∈ Icc (1 / 2 : ℝ) 1 := ⟨(not_le.1 gt).le, gt1⟩
      have hzero := eq_of_cos_eq_zero (hdom ht1) (harcSide ht1 htS)
      obtain ⟨i1, i2⟩ := side_of_cos_pos (θ := θ t₀) (ψ := θ (1 / 2)) fun z hz hzne =>
        hbetween le_rfl ht1.1 gt1 z hz (Or.inr gs) (Or.inl hzne) gs.le le_rfl
      rw [hθhalf] at i1 i2
      rcases lt_or_lt_of_cos_pos hcosψ with g1 | g1
      · have := hzero.resolve_right fun e => by linarith [i1 g1, Real.pi_pos]
        rw [(harcLevel ht1).1 this, hrule.1 g1]
      · have := hzero.resolve_left fun e => by linarith [i2 g1, Real.pi_pos]
        rw [(harcLevel ht1).2 this, hrule.2 g1]
    obtain ⟨-, hn1, hn2⟩ := hnext ⟨by linarith, not_le.1 gt1⟩
    have hpos1 := hbetween (u := 1 / 2) (w := 1) le_rfl (by norm_num) le_rfl
    obtain ⟨i1, i2⟩ := side_of_cos_pos (θ := θ 1) (ψ := θ (1 / 2)) fun z hz _ =>
      hpos1 z hz (Or.inr gs) (Or.inr (not_le.1 gt1)) gs.le (not_le.1 gt1).le
    have hcosφ : 0 < Real.cos (θ 1) :=
      (harcIn ⟨by norm_num, le_rfl⟩ ⟨by linarith, not_le.1 gt1⟩).2
    rw [hθhalf, hθ1] at i1 i2
    rw [hθ1] at hcosφ
    rcases lt_or_lt_of_cos_pos hcosψ with g1 | g1 <;>
      rcases lt_or_lt_of_cos_pos hcosφ with g2 | g2
    · rw [hrule.1 g1, hn1 g2]
    · linarith [i1 g1, Real.pi_pos]
    · linarith [i2 g1, Real.pi_pos]
    · rw [hrule.2 g1, hn2 g2]
  -- from a zero on the arc
  have hsI : s₀ ∈ Icc (1 / 2 : ℝ) 1 := ⟨not_lt.1 gs, hs₀.2.le⟩
  have hzs := eq_of_cos_eq_zero (hdom hsI) (harcSide hsI hsS)
  by_cases gt1 : t₀ ≤ 1
  · exfalso
    have ht1 : t₀ ∈ Icc (1 / 2 : ℝ) 1 := ⟨hsI.1.trans hst₀.le, gt1⟩
    have hzt := eq_of_cos_eq_zero (hdom ht1) (harcSide ht1 htS)
    have hdiff : θ s₀ ≠ θ t₀ := fun e => by
      simp only [θ, add_right_inj, mul_eq_mul_right_iff, sub_eq_zero.not.2 hne, or_false] at e
      linarith
    have hmid : π ∈ uIcc (θ s₀) (θ t₀) := by
      rcases hzs with e | e <;> rcases hzt with e' | e' <;> rw [e, e'] at hdiff ⊢
      exacts [absurd rfl hdiff, Icc_subset_uIcc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
        Icc_subset_uIcc' ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, absurd rfl hdiff]
    have := hbetween hsI.1 hst₀.le gt1 π hmid
      (Or.inl (by rcases hzs with e | e <;> rw [e] <;> linarith [Real.pi_pos]))
      (Or.inl (by rcases hzt with e | e <;> rw [e] <;> linarith [Real.pi_pos])) le_rfl le_rfl
    rw [Real.cos_pi] at this
    linarith
  obtain ⟨rfl, hn1, hn2⟩ := hnext ⟨hs₀.2, not_le.1 gt1⟩
  have hcosφ : 0 < Real.cos (θ 1) :=
    (harcIn ⟨by norm_num, le_rfl⟩ ⟨hs₀.2, not_le.1 gt1⟩).2
  obtain ⟨i1, i2⟩ := side_of_cos_pos (θ := θ s₀) (ψ := θ 1) fun z hz hzne =>
    hbetween hsI.1 hsI.2 le_rfl z (uIcc_comm (θ 1) (θ s₀) ▸ hz) (Or.inl hzne)
      (Or.inr (not_le.1 gt1)) le_rfl (not_le.1 gt1).le
  rw [hθ1] at i1 i2 hcosφ
  rcases lt_or_lt_of_cos_pos hcosφ with g1 | g1
  · have := hzs.resolve_right fun e => by linarith [i1 g1, Real.pi_pos]
    rw [(harcLevel hsI).1 this, hn1 g1]
  · have := hzs.resolve_left fun e => by linarith [i2 g1, Real.pi_pos]
    rw [(harcLevel hsI).2 this, hn2 g1]

/-- **The turn line.** A trimmed segment has angles at its ends, less than a turn apart, for which
the turn line is homotopic off the spots to a band line. -/
theorem exists_turn (h : IsTrimmed i d p q P r c a b) (hi : i ≠ 0) :
    ∃ (σ : ℤ) (φ ψ : ℝ), (σ = 1 ∨ σ = -1) ∧ φ ≠ ψ ∧ |φ - ψ| < 2 * π ∧
      turnPoint P σ r φ = c a ∧ turnPoint (P + (p + q * I)) σ r ψ = c b ∧
      ∃ g₁, IsBandLine i d (p + q * I) g₁ ∧
        IsPeriodicHomotopy spots (p + q * I) (turnLine c a b P (p + q * I) σ r φ ψ) g₁ := by
  obtain ⟨k₀, σ, hk₀, hs⟩ := IsSpotSide.exists_of_mem hi h.mem
  obtain ⟨φ, ψ, hφd, hψd, hφ, hψ, hne, hlt2, hφr, hψr⟩ := h.exists_angles hs hk₀
  refine ⟨σ, φ, ψ, hs.side.imp And.left And.left, hne, hlt2, hφ, hψ, ?_⟩
  set v : ℂ := (p : ℂ) + (q : ℂ) * I with hv
  set g := turnLine c a b P v σ r φ ψ
  set τ : ℝ → ℝ := fun x => a + 2 * x * (b - a)
  set θ : ℝ → ℝ := fun x => ψ + (2 * x - 1) * (φ - ψ)
  have hba : 0 < b - a := sub_pos.2 h.lt
  have hsQ := hs.add_lattice p q
  rw [← hv] at hsQ
  -- the values on one period
  have hτ : ∀ {x}, x ∈ Icc (0 : ℝ) (1 / 2) → τ x ∈ Icc a b := fun hx =>
    ⟨by nlinarith [mul_nonneg hx.1 hba.le], by nlinarith [mul_le_mul_of_nonneg_right hx.2 hba.le]⟩
  have hθ : ∀ {x}, x ∈ Icc (1 / 2 : ℝ) 1 → θ x ∈ uIcc ψ φ := fun {x} hx => by
    rcases le_total ψ φ with e | e
    · rw [uIcc_of_le e]; constructor <;> nlinarith [hx.1, hx.2]
    · rw [uIcc_of_ge e]; constructor <;> nlinarith [hx.1, hx.2]
  have hgadd : ∀ (x : ℝ) (j : ℤ), g (x + j) = g x + j * v :=
    turnLine_add_int c a b P v σ r φ ψ
  have hseg : ∀ {x}, x ∈ Icc (0 : ℝ) (1 / 2) → g x = c (τ x) :=
    turnLine_of_mem_segment c a b P v σ r φ ψ
  have harc : ∀ {x}, x ∈ Icc (1 / 2 : ℝ) 1 → g x = turnPoint (P + v) σ r (θ x) :=
    turnLine_of_mem_arc hφ hψ
  have hgc : Continuous g := continuous_turnLine h.lt.le h.continuousOn hφ hψ
  refine exists_bandLine_of_levelIn hi (p := p) (q := q) (g := g) ?_ hgc
    (fun t => by have := hgadd t 1; simpa using this)
    (turnLine_simple h hs hne hlt2 hφ hψ) (h.turnLine_notMem hs hφ hψ)
    (fun _ => turnLine_level h hs hi hk₀ hne hφd hψd hφ hψ hφr hψr) ?_
  · rintro rfl
    have := h.two_le
    simp at this
  -- a passage across a strip
  obtain ⟨j, u, w, hu, huw, hw, hend, hpass⟩ := h.exists_passage hs
  have hx : ∀ {x}, x ∈ Icc u w →
      (x - a) / (2 * (b - a)) ∈ Icc (0 : ℝ) (1 / 2) ∧ τ ((x - a) / (2 * (b - a))) = x := fun hx =>
    ⟨⟨div_nonneg (by linarith [hx.1]) (by linarith),
      by rw [div_le_iff₀ (by linarith)]; linarith [hx.2]⟩, by simp only [τ]; field_simp; ring⟩
  have hval : ∀ {x}, x ∈ Icc u w → g ((x - a) / (2 * (b - a))) = c x := fun hxm => by
    rw [hseg (hx hxm).1, (hx hxm).2]
  refine ⟨k₀ + 2 * j, by rw [← hk₀]; simp [stripPart, Int.even_add], (u - a) / (2 * (b - a)),
    (w - a) / (2 * (b - a)), div_lt_div_of_pos_right (by linarith) (by linarith), ?_,
    fun x hx' => ?_⟩
  · rw [hval (left_mem_Icc.2 huw.le), hval (right_mem_Icc.2 huw.le)]
    exact hend
  · have hxm : τ x ∈ Ioo u w := by
      obtain ⟨g1, g2⟩ := hx'
      rw [div_lt_iff₀ (by linarith)] at g1
      rw [lt_div_iff₀ (by linarith)] at g2
      simp only [τ]
      constructor <;> linarith
    have := hval (Ioo_subset_Icc_self hxm)
    rw [show (τ x - a) / (2 * (b - a)) = x by simp only [τ]; field_simp; ring] at this
    rw [this]
    exact hpass _ hxm

end IsTrimmed

end Manifold3.SeifertIsotopy

end
