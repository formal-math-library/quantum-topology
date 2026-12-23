/-
The total linking integral under a crossing change in Euclidean 3-space.
-/
import Canon.Lemmas.Skein.FramedSkein.CrossingVelocity
import Canon.Lemmas.Skein.Framing
import Canon.Lemmas.Analysis.GaussLinking.JumpFormula

/-!
# The total linking integral under a crossing change

Let a family of bands `b` of `ℝ³` run through an oriented coordinate ball as the standard
crossing (`Skein.CrossingJump.IsCrossing`), with speeds `c₁`, `c₂` along the upper and the lower
band, and let `b'` be the family with the same parametrisation outside the ball and the two
strands exchanged in height.  Along the change of the crossing the edge `τ = 1` of a band and
the edge `τ = -1` of a band meet only at the middle stage, at one point for each of the two
pairs (upper band, lower band) and (lower band, upper band), and they cross there transversally.
The jump formula for the Gauss linking integral gives

`totalLinkingIntegral b = totalLinkingIntegral b' + 8π sign (c₁ c₂)`.

So a crossing whose two strands both run in the directions of their axes, or both against
them, contributes `2` more to the total linking number than the opposite crossing.

## Main results

* `Skein.CrossingJump.IsCrossing.gaussLinking_push_sub`: the change of the Gauss linking integral
  of an edge of a band and an edge of a band.
* `Skein.CrossingJump.IsCrossing.totalLinkingIntegral_eq`: the total linking integral of the two
  families.
-/

open Set

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

namespace CrossingJump

open Knot (coords3 coords3_injective coords3_apply)

open GaussLinking

open StripSurgery (coord)

open KauffmanSphere (E3)

/-! ### Auxiliary facts -/

/-- Two real numbers have representatives modulo `1` in a common open interval of length `1`. -/
theorem exists_Ioo_pair (a b : ℝ) :
    ∃ (x₀ : ℝ) (m : ℤ), a ∈ Ioo x₀ (x₀ + 1) ∧ b + m ∈ Ioo x₀ (x₀ + 1) := by
  have key : ∀ x₀ : ℝ, Int.fract (b - x₀) ≠ 0 →
      b + ((-⌊b - x₀⌋ : ℤ) : ℝ) ∈ Ioo x₀ (x₀ + 1) := by
    intro x₀ hne
    have h1 := Int.fract_nonneg (b - x₀)
    have h2 := Int.fract_lt_one (b - x₀)
    have h3 : b + ((-⌊b - x₀⌋ : ℤ) : ℝ) = x₀ + Int.fract (b - x₀) := by
      rw [Int.fract]
      push_cast
      ring
    rw [h3]
    exact ⟨by linarith [lt_of_le_of_ne h1 (Ne.symm hne)], by linarith⟩
  by_cases hf : Int.fract (b - (a - 1 / 2)) = 0
  · refine ⟨a - 1 / 3, -⌊b - (a - 1 / 3)⌋, ⟨by linarith, by linarith⟩, key _ ?_⟩
    intro hf'
    have e1 : b - (a - 1 / 2) = ⌊b - (a - 1 / 2)⌋ := by
      have := Int.self_sub_floor (b - (a - 1 / 2))
      linarith
    have e2 : b - (a - 1 / 3) = ⌊b - (a - 1 / 3)⌋ := by
      have := Int.self_sub_floor (b - (a - 1 / 3))
      linarith
    have e3 : (6 : ℝ) * ((⌊b - (a - 1 / 2)⌋ - ⌊b - (a - 1 / 3)⌋ : ℤ) : ℝ) = 1 := by
      push_cast
      linarith
    have e4 : 6 * (⌊b - (a - 1 / 2)⌋ - ⌊b - (a - 1 / 3)⌋) = 1 := by exact_mod_cast e3
    omega
  · exact ⟨a - 1 / 2, -⌊b - (a - 1 / 2)⌋, ⟨by linarith, by linarith⟩, key _ hf⟩

/-- The window coordinate of a point of a short window. -/
theorem coord_window {t₀ c : ℝ} (hc0 : c ≠ 0) (hc : |c| < 1 / 6) {x : ℝ} (hx : |x| ≤ 3) (k : ℤ) :
    coord t₀ c (t₀ + c * x + k) = x := by
  refine StripSurgery.coord_apply hc0 t₀ ?_ k
  rw [abs_mul]
  nlinarith [abs_nonneg c, abs_nonneg x]

/-- A parameter with a given window coordinate. -/
theorem eq_add_round_of_coord {t₀ c : ℝ} (hc0 : c ≠ 0) {s x : ℝ} (h : coord t₀ c s = x) :
    s = t₀ + c * x + round (s - t₀) := by
  rw [← h, StripSurgery.mul_coord hc0]

/-- The triple product at a double point of the first kind. -/
theorem det3_first (X Y Z : ℝ × ℝ × ℝ) (c₁ c₂ h₁ h₂ : ℝ) :
    det3 (c₁⁻¹ • X) (c₂⁻¹ • Y) ((-2 * h₁) • Z - (2 * h₂) • Z) =
      -(2 * (h₁ + h₂) * det3 X Y Z) * (c₁ * c₂)⁻¹ := by
  simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
  rw [mul_inv]
  ring

/-- The triple product at a double point of the second kind. -/
theorem det3_second (X Y Z : ℝ × ℝ × ℝ) (c₁ c₂ h₁ h₂ : ℝ) :
    det3 (c₂⁻¹ • Y) (c₁⁻¹ • X) ((2 * h₂) • Z - (-2 * h₁) • Z) =
      -(2 * (h₁ + h₂) * det3 X Y Z) * (c₁ * c₂)⁻¹ := by
  simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
  rw [mul_inv]
  ring

/-- The sign of a negative multiple of an inverse. -/
theorem sign_neg_mul_inv {K c : ℝ} (hK : 0 < K) (hc : c ≠ 0) :
    Real.sign (-K * c⁻¹) = -Real.sign c := by
  rcases lt_or_gt_of_ne hc with h | h
  · rw [Real.sign_of_neg h,
      Real.sign_of_pos (mul_pos_of_neg_of_neg (by linarith) (inv_lt_zero.2 h)), neg_neg]
  · rw [Real.sign_of_pos h, Real.sign_of_neg (mul_neg_of_neg_of_pos (by linarith) (inv_pos.2 h))]

/-- The coordinates of a point of the lower band of the opposite crossing. -/
theorem coords3_oppositeUnderStrip (x σ : ℝ) :
    coords3 (oppositeUnderStrip (x, σ)) = ovPt σ (-1) x := by
  simp [coords3_apply, oppositeUnderStrip, ovPt]

/-- The coordinates of a point of the upper band of the opposite crossing. -/
theorem coords3_oppositeOverStrip (x σ : ℝ) :
    coords3 (oppositeOverStrip (x, σ)) = unPt σ (-1) x := by
  simp [coords3_apply, oppositeOverStrip, unPt]

variable {φ : E3 → E3} {n : ℕ} {b : Fin n → ℝ × ℝ → E3} {i₁ i₂ : Fin n}
  {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}

namespace IsCrossing

/-! ### The two kinds of double points -/

/-- A quarter of a sign is a window coordinate. -/
theorem abs_quarter {e : ℝ} (he : |e| = 1) : |e / 4| < 1 ∧ |-e / 4| < 1 := by
  have h4 : |(4 : ℝ)| = 4 := abs_of_pos (by norm_num)
  rw [abs_div, abs_div, abs_neg, he, h4]
  constructor <;> norm_num

/-- At the middle stage the edge `τ = 1` of the upper band meets the edge `τ = -1` of the lower
band. -/
theorem push_eq_first (h : IsCrossing φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) {s s' : ℝ}
    (hs : coord t₁ c₁ s = -e₂ / 4) (hs' : coord t₂ c₂ s' = e₁ / 4) :
    push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i₁ 1 (0 + 1 / 2) s =
      push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i₂ (-1) (0 + 1 / 2) s' := by
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have hm1 : |(-1 : ℝ)| ≤ 1 := by norm_num
  rw [h.push_over _ (by rw [hs]; linarith [(abs_quarter h.abs_e₂).2]) h1,
    h.push_under _ (by rw [hs']; linarith [(abs_quarter h.abs_e₁).1]) hm1, hs, hs']
  congr 1
  simp only [ovPt, unPt, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- At the middle stage the edge `τ = 1` of the lower band meets the edge `τ = -1` of the upper
band. -/
theorem push_eq_second (h : IsCrossing φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) {s s' : ℝ}
    (hs : coord t₂ c₂ s = -e₁ / 4) (hs' : coord t₁ c₁ s' = e₂ / 4) :
    push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i₂ 1 (0 + 1 / 2) s =
      push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i₁ (-1) (0 + 1 / 2) s' := by
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have hm1 : |(-1 : ℝ)| ≤ 1 := by norm_num
  rw [h.push_under _ (by rw [hs]; linarith [(abs_quarter h.abs_e₁).2]) h1,
    h.push_over _ (by rw [hs']; linarith [(abs_quarter h.abs_e₂).1]) hm1, hs, hs']
  congr 1
  simp only [ovPt, unPt, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- The sign of the double point of the edge `τ = 1` of the upper band and the edge `τ = -1` of
the lower band. -/
theorem sign_det_first (h : IsCrossing φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) {s s' : ℝ}
    (hs : coord t₁ c₁ s = -e₂ / 4) (hs' : coord t₂ c₂ s' = e₁ / 4) :
    Real.sign (det3 (deriv (fun x => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i₁ 1 (0 + 1 / 2) x) s)
      (deriv (fun x => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i₂ (-1) (0 + 1 / 2) x) s')
      (deriv (fun u => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i₁ 1 (u + 1 / 2) s) 0 -
        deriv (fun u => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i₂ (-1) (u + 1 / 2) s') 0)) =
      -Real.sign (c₁ * c₂) := by
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have hm1 : |(-1 : ℝ)| ≤ 1 := by norm_num
  have hq₂ := (abs_quarter h.abs_e₂).2
  have hq₁ := (abs_quarter h.abs_e₁).1
  have d1 := (h.hasDerivAt_push_over h1 (s₀ := s) (by rw [hs]; linarith)).deriv
  have d2 := (h.hasDerivAt_push_under hm1 (s₀ := s') (by rw [hs']; linarith)).deriv
  have d3 := (h.hasDerivAt_push_over_stage h1 (s₀ := s) (by rw [hs]; linarith)).deriv
  have d4 := (h.hasDerivAt_push_under_stage hm1 (s₀ := s') (by rw [hs']; linarith)).deriv
  have e1 : e₁ * 1 / 4 = e₁ / 4 := by ring
  have e2 : e₂ * (-1) / 4 = -e₂ / 4 := by ring
  rw [d1, d2, d3, d4, hs, hs', e1, e2, det3_first]
  exact sign_neg_mul_inv (mul_pos (mul_pos two_pos
    (add_pos (hill_pos_iff.2 hq₂) (hill_pos_iff.2 hq₁))) (h.ball.det3_pos _))
    (mul_ne_zero h.c₁_ne h.c₂_ne)

/-- The sign of the double point of the edge `τ = 1` of the lower band and the edge `τ = -1` of
the upper band. -/
theorem sign_det_second (h : IsCrossing φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) {s s' : ℝ}
    (hs : coord t₂ c₂ s = -e₁ / 4) (hs' : coord t₁ c₁ s' = e₂ / 4) :
    Real.sign (det3 (deriv (fun x => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i₂ 1 (0 + 1 / 2) x) s)
      (deriv (fun x => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i₁ (-1) (0 + 1 / 2) x) s')
      (deriv (fun u => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i₂ 1 (u + 1 / 2) s) 0 -
        deriv (fun u => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i₁ (-1) (u + 1 / 2) s') 0)) =
      -Real.sign (c₁ * c₂) := by
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have hm1 : |(-1 : ℝ)| ≤ 1 := by norm_num
  have hq₁ := (abs_quarter h.abs_e₁).2
  have hq₂ := (abs_quarter h.abs_e₂).1
  have d1 := (h.hasDerivAt_push_under h1 (s₀ := s) (by rw [hs]; linarith)).deriv
  have d2 := (h.hasDerivAt_push_over hm1 (s₀ := s') (by rw [hs']; linarith)).deriv
  have d3 := (h.hasDerivAt_push_under_stage h1 (s₀ := s) (by rw [hs]; linarith)).deriv
  have d4 := (h.hasDerivAt_push_over_stage hm1 (s₀ := s') (by rw [hs']; linarith)).deriv
  have e1 : e₁ * (-1) / 4 = -e₁ / 4 := by ring
  have e2 : e₂ * 1 / 4 = e₂ / 4 := by ring
  rw [d1, d2, d3, d4, hs, hs', e1, e2, det3_second]
  exact sign_neg_mul_inv (mul_pos (mul_pos two_pos
    (add_pos (hill_pos_iff.2 hq₂) (hill_pos_iff.2 hq₁))) (h.ball.det3_pos _))
    (mul_ne_zero h.c₁_ne h.c₂_ne)

/-! ### The jump -/

/-- **The change of the Gauss linking integral of two edges along the change of a crossing.**
The Gauss linking integral of the edge `τ = 1` of the band `i` and the edge `τ = -1` of the band
`j` drops by `4π sign (c₁ c₂)` for each of the two ways in which the pair of edges runs through
the crossing: the first edge on the upper band and the second on the lower, or the other way. -/
theorem gaussLinking_push_sub (h : IsCrossing φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) (i j : Fin n) :
    gaussLinking 1 (push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i 1 1)
        (push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ j (-1) 1) -
      gaussLinking 1 (push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i 1 0)
        (push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ j (-1) 0) =
      -(4 * Real.pi * Real.sign (c₁ * c₂)) *
        ((if i = i₁ ∧ j = i₂ then 1 else 0) + if i = i₂ ∧ j = i₁ then 1 else 0) := by
  classical
  have hq₁ := abs_quarter h.abs_e₁
  have hq₂ := abs_quarter h.abs_e₂
  -- the parameters of the two double points, in a common period square
  obtain ⟨x₀, m, hx₁, hx₂⟩ := exists_Ioo_pair (t₁ + c₁ * (-e₂ / 4)) (t₂ + c₂ * (-e₁ / 4))
  obtain ⟨y₀, m', hy₁, hy₂⟩ := exists_Ioo_pair (t₂ + c₂ * (e₁ / 4)) (t₁ + c₁ * (e₂ / 4))
  obtain ⟨P, hP⟩ : ∃ P : ℝ × ℝ, P = (t₁ + c₁ * (-e₂ / 4), t₂ + c₂ * (e₁ / 4)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ × ℝ, Q = (t₂ + c₂ * (-e₁ / 4) + m, t₁ + c₁ * (e₂ / 4) + m') :=
    ⟨_, rfl⟩
  have cP₁ : coord t₁ c₁ P.1 = -e₂ / 4 := by
    have := coord_window (t₀ := t₁) h.c₁_ne h.abs_c₁_lt (x := -e₂ / 4) (by linarith [hq₂.2]) 0
    rw [hP]
    rwa [Int.cast_zero, add_zero] at this
  have cP₂ : coord t₂ c₂ P.2 = e₁ / 4 := by
    have := coord_window (t₀ := t₂) h.c₂_ne h.abs_c₂_lt (x := e₁ / 4) (by linarith [hq₁.1]) 0
    rw [hP]
    rwa [Int.cast_zero, add_zero] at this
  have cQ₁ : coord t₂ c₂ Q.1 = -e₁ / 4 := by
    rw [hQ]
    exact coord_window h.c₂_ne h.abs_c₂_lt (by linarith [hq₁.2]) m
  have cQ₂ : coord t₁ c₁ Q.2 = e₂ / 4 := by
    rw [hQ]
    exact coord_window h.c₁_ne h.abs_c₁_lt (by linarith [hq₂.1]) m'
  obtain ⟨S, hS⟩ : ∃ S : Finset (ℝ × ℝ), S =
      (if i = i₁ ∧ j = i₂ then {P} else ∅) ∪ (if i = i₂ ∧ j = i₁ then {Q} else ∅) := ⟨_, rfl⟩
  have hmemS : ∀ p ∈ S, (i = i₁ ∧ j = i₂ ∧ p = P) ∨ (i = i₂ ∧ j = i₁ ∧ p = Q) := by
    intro p hp
    rw [hS, Finset.mem_union] at hp
    rcases hp with hp | hp
    · split_ifs at hp with hc
      · exact Or.inl ⟨hc.1, hc.2, Finset.mem_singleton.1 hp⟩
      · exact absurd hp (Finset.notMem_empty _)
    · split_ifs at hp with hc
      · exact Or.inr ⟨hc.1, hc.2, Finset.mem_singleton.1 hp⟩
      · exact absurd hp (Finset.notMem_empty _)
  have hsm₁ : ContDiff ℝ 2 fun p : ℝ × ℝ =>
      push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i 1 (p.1 + 1 / 2) p.2 :=
    (h.contDiff_push i 1).comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  have hsm₂ : ContDiff ℝ 2 fun p : ℝ × ℝ =>
      push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ j (-1) (p.1 + 1 / 2) p.2 :=
    (h.contDiff_push j (-1)).comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  have hSq : ∀ p ∈ S, p.1 ∈ Ioo x₀ (x₀ + 1) ∧ p.2 ∈ Ioo y₀ (y₀ + 1) := by
    intro p hp
    rcases hmemS p hp with ⟨-, -, hp'⟩ | ⟨-, -, hp'⟩
    · rw [hp', hP]
      exact ⟨hx₁, hy₁⟩
    · rw [hp', hQ]
      exact ⟨hx₂, hy₂⟩
  have hSeq : ∀ p ∈ S, push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i 1 (0 + 1 / 2) p.1 =
      push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ j (-1) (0 + 1 / 2) p.2 := by
    intro p hp
    rcases hmemS p hp with ⟨hi, hj, hp'⟩ | ⟨hi, hj, hp'⟩
    · rw [hp', hi, hj]
      exact h.push_eq_first cP₁ cP₂
    · rw [hp', hi, hj]
      exact h.push_eq_second cQ₁ cQ₂
  have honly : ∀ u ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∀ s t,
      push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i 1 (u + 1 / 2) s =
        push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ j (-1) (u + 1 / 2) t →
      u = 0 ∧ ∃ p ∈ S, (∃ m : ℤ, s = p.1 + m * 1) ∧ ∃ n : ℤ, t = p.2 + n * 1 := by
    intro u hu s t heq
    obtain ⟨hv, hcase⟩ := h.eq_of_push_eq (v := u + 1 / 2)
      ⟨by linarith [hu.1], by linarith [hu.2]⟩ heq
    refine ⟨by linarith, ?_⟩
    rcases hcase with ⟨hi, hj, hs, ht⟩ | ⟨hi, hj, hs, ht⟩
    · refine ⟨P, ?_, ⟨round (s - t₁), ?_⟩, ⟨round (t - t₂), ?_⟩⟩
      · rw [hS]
        exact Finset.mem_union_left _ (by rw [if_pos ⟨hi, hj⟩]; exact Finset.mem_singleton_self _)
      · rw [hP, mul_one]
        exact eq_add_round_of_coord h.c₁_ne hs
      · rw [hP, mul_one]
        exact eq_add_round_of_coord h.c₂_ne ht
    · refine ⟨Q, ?_, ⟨round (s - t₂) - m, ?_⟩, ⟨round (t - t₁) - m', ?_⟩⟩
      · rw [hS]
        exact Finset.mem_union_right _ (by rw [if_pos ⟨hi, hj⟩]; exact Finset.mem_singleton_self _)
      · have := eq_add_round_of_coord h.c₂_ne hs
        rw [hQ]
        push_cast
        linarith
      · have := eq_add_round_of_coord h.c₁_ne ht
        rw [hQ]
        push_cast
        linarith
  have hsign : ∀ p ∈ S,
      Real.sign (det3 (deriv (fun x => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i 1 (0 + 1 / 2) x) p.1)
        (deriv (fun x => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ j (-1) (0 + 1 / 2) x) p.2)
        (deriv (fun u => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i 1 (u + 1 / 2) p.1) 0 -
          deriv (fun u => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ j (-1) (u + 1 / 2) p.2) 0)) =
        -Real.sign (c₁ * c₂) := by
    intro p hp
    rcases hmemS p hp with ⟨hi, hj, hp'⟩ | ⟨hi, hj, hp'⟩
    · rw [hp', hi, hj]
      exact h.sign_det_first cP₁ cP₂
    · rw [hp', hi, hj]
      exact h.sign_det_second cQ₁ cQ₂
  have hD : ∀ p ∈ S,
      det3 (deriv (fun x => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i 1 (0 + 1 / 2) x) p.1)
        (deriv (fun x => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ j (-1) (0 + 1 / 2) x) p.2)
        (deriv (fun u => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i 1 (u + 1 / 2) p.1) 0 -
          deriv (fun u => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ j (-1) (u + 1 / 2) p.2) 0) ≠ 0 := by
    intro p hp h0
    have h1 := hsign p hp
    rw [h0, Real.sign_zero] at h1
    have h2 : Real.sign (c₁ * c₂) = 0 := by linarith
    exact mul_ne_zero h.c₁_ne h.c₂_ne (Real.sign_eq_zero_iff.1 h2)
  have hcard : (S.card : ℝ) =
      (if i = i₁ ∧ j = i₂ then 1 else 0) + if i = i₂ ∧ j = i₁ then 1 else 0 := by
    rw [hS]
    by_cases hA : i = i₁ ∧ j = i₂ <;> by_cases hB : i = i₂ ∧ j = i₁
    · have hne : P ≠ Q := by
        intro hPQ
        have h3 : coord t₂ c₂ P.1 = -e₁ / 4 := by rw [hPQ]; exact cQ₁
        exact h.windows_disjoint (hA.1.symm.trans hB.1) (s := P.1)
          (by rw [cP₁]; linarith [hq₂.2]) (by rw [h3]; linarith [hq₁.2])
      simp only [if_pos hA, if_pos hB]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.2 hne),
        Finset.card_singleton]
      norm_num
    · simp only [if_pos hA, if_neg hB, Finset.union_empty, Finset.card_singleton]
      norm_num
    · simp only [if_neg hA, if_pos hB, Finset.empty_union, Finset.card_singleton]
      norm_num
    · simp only [if_neg hA, if_neg hB, Finset.union_empty, Finset.card_empty]
      norm_num
  have key := gaussLinking_jump_finset (T := 1) (a := -(1 / 2)) (b := 1 / 2) (x₀ := x₀)
    (y₀ := y₀) (c₁ := fun u s => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i 1 (u + 1 / 2) s)
    (c₂ := fun u s => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ j (-1) (u + 1 / 2) s)
    one_pos (by norm_num) (by norm_num) hsm₁ hsm₂ (fun u s => h.push_add_one _ _ _ _)
    (fun u s => h.push_add_one _ _ _ _) S hSq hSeq honly hD
  have e1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have e0 : (-(1 / 2) : ℝ) + 1 / 2 = 0 := by norm_num
  simp only [e1, e0] at key
  refine key.trans ?_
  rw [Finset.sum_congr rfl hsign, Finset.sum_const, nsmul_eq_mul, hcard]
  ring

/-! ### The total linking integral -/

/-- At the last stage the curves are the curves of the family with the crossing changed. -/
theorem push_one (h : IsCrossing φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) {b' : Fin n → ℝ × ℝ → E3}
    (hper : ∀ i s t, b' i (s + 1, t) = b' i (s, t))
    (h₁ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b' i₁ (t₁ + c₁ * t, e₁ * s) = φ (oppositeUnderStrip (t, s)))
    (h₂ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b' i₂ (t₂ + c₂ * t, e₂ * s) = φ (oppositeOverStrip (t, s)))
    (hout : ∀ i s t, |t| ≤ 1 → b i (s, t) ∉ φ '' standardBall → b' i (s, t) = b i (s, t))
    (k : Fin n) {τ : ℝ} (hτ : |τ| ≤ 1) (s : ℝ) :
    push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ k τ 1 s = coords3 (b' k (s, τ)) := by
  have e0 : (1 : ℝ) - 2 * 1 = -1 := by norm_num
  rcases h.push_cases 1 k s hτ with ⟨hk, hs, e⟩ | ⟨hk, hs, e⟩ | ⟨e, hn⟩
  · rw [e, hk, KauffmanSphere.apply_eq_of_window hper h.c₁_ne h.abs_e₁
      (g := fun p => φ (oppositeUnderStrip p)) h₁ hs hτ, e0, ← coords3_oppositeUnderStrip,
      cubeMap_coords3]
  · rw [e, hk, KauffmanSphere.apply_eq_of_window hper h.c₂_ne h.abs_e₂
      (g := fun p => φ (oppositeOverStrip p)) h₂ hs hτ, e0, ← coords3_oppositeOverStrip,
      cubeMap_coords3]
  · rw [e, hout k s τ hτ hn]

/-- **The total linking integral under the change of a crossing.**  Let the family of bands `b`
of `ℝ³` run through an oriented coordinate ball as the standard crossing, with speeds `c₁` along
the upper band and `c₂` along the lower band, and let `b'` be a family of periodic maps which
agrees with `b` outside the ball and runs through the ball as the opposite crossing, with the
same parameters.  Then the total linking integral of `b` exceeds that of `b'` by
`8π sign (c₁ c₂)`. -/
theorem totalLinkingIntegral_eq (h : IsCrossing φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂)
    {b' : Fin n → ℝ × ℝ → E3} (hper : ∀ i s t, b' i (s + 1, t) = b' i (s, t))
    (h₁ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b' i₁ (t₁ + c₁ * t, e₁ * s) = φ (oppositeUnderStrip (t, s)))
    (h₂ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b' i₂ (t₂ + c₂ * t, e₂ * s) = φ (oppositeOverStrip (t, s)))
    (hout : ∀ i s t, |t| ≤ 1 → b i (s, t) ∉ φ '' standardBall → b' i (s, t) = b i (s, t)) :
    totalLinkingIntegral b = totalLinkingIntegral b' + 8 * Real.pi * Real.sign (c₁ * c₂) := by
  classical
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have hm1 : |(-1 : ℝ)| ≤ 1 := by norm_num
  have e0 : ∀ (k : Fin n) (τ : ℝ),
      edgeCurve b k τ = push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ k τ 0 :=
    fun k τ => funext fun s => (push_zero k τ s).symm
  have e1 : ∀ (k : Fin n) {τ : ℝ}, |τ| ≤ 1 →
      edgeCurve b' k τ = push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ k τ 1 :=
    fun k τ hτ => funext fun s => (h.push_one hper h₁ h₂ hout k hτ s).symm
  have key : ∀ i j, gaussLinking 1 (edgeCurve b i 1) (edgeCurve b j (-1)) =
      gaussLinking 1 (edgeCurve b' i 1) (edgeCurve b' j (-1)) +
        4 * Real.pi * Real.sign (c₁ * c₂) *
          ((if i = i₁ ∧ j = i₂ then 1 else 0) + if i = i₂ ∧ j = i₁ then 1 else 0) := by
    intro i j
    rw [e0, e0, e1 i h1, e1 j hm1]
    linarith [h.gaussLinking_push_sub i j]
  have hsum : ∑ i : Fin n, ∑ j : Fin n,
      (((if i = i₁ ∧ j = i₂ then 1 else 0) : ℝ) + if i = i₂ ∧ j = i₁ then 1 else 0) = 2 := by
    have a1 : ∀ i j : Fin n, ((if i = i₁ ∧ j = i₂ then 1 else 0) : ℝ) =
        if j = i₂ then (if i = i₁ then 1 else 0) else 0 := by
      intro i j
      by_cases hi : i = i₁ <;> by_cases hj : j = i₂ <;> simp [hi, hj]
    have a2 : ∀ i j : Fin n, ((if i = i₂ ∧ j = i₁ then 1 else 0) : ℝ) =
        if j = i₁ then (if i = i₂ then 1 else 0) else 0 := by
      intro i j
      by_cases hi : i = i₂ <;> by_cases hj : j = i₁ <;> simp [hi, hj]
    simp only [a1, a2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    norm_num
  rw [totalLinkingIntegral, totalLinkingIntegral]
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib] at hsum
  rw [hsum]
  ring

end IsCrossing

end CrossingJump

end Skein
