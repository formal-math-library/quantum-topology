import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Word
import Mathlib.Analysis.Complex.Norm

/-!
# Cusps on the unit circle

Cusps are placed on the unit circle so that the circular order becomes the anticlockwise order,
each Farey triangle thus becomes a straight triangle inscribed in the circle, and different
triangles have disjoint interiors.
-/

noncomputable section

namespace Canon

open scoped ComplexConjugate
open Complex (I)

namespace FareyCusp

variable {a b c : FareyCusp}

/-- The squared length of the vector of a cusp. -/
def normSq (a : FareyCusp) : ℝ := (a.num : ℝ) ^ 2 + (a.den : ℝ) ^ 2

lemma normSq_pos (a : FareyCusp) : 0 < normSq a := by
  have h : a.num ≠ 0 ∨ a.den ≠ 0 := by
    rcases a.normal with h | ⟨-, h⟩ <;> omega
  rcases h with h | h <;> unfold normSq <;> positivity

/-- The point of the unit circle of a cusp. -/
def circlePoint (a : FareyCusp) : ℂ :=
  ⟨((a.num : ℝ) ^ 2 - (a.den : ℝ) ^ 2) / normSq a, -2 * a.num * a.den / normSq a⟩

/-- The points of cusps lie on the unit circle. -/
lemma norm_circlePoint (a : FareyCusp) : ‖circlePoint a‖ = 1 := by
  have h := (normSq_pos a).ne'
  rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply, circlePoint]
  field_simp
  unfold normSq
  ring

/-- The signed area of the triangle of three points of the plane, doubled. -/
def area (A B C : ℂ) : ℝ := (conj (B - A) * (C - A)).im

/-- The area of a triangle of cusps has the sign of their turn. -/
lemma area_circlePoint (a b c : FareyCusp) :
    area (circlePoint a) (circlePoint b) (circlePoint c) =
      4 * (turn a b c : ℝ) / (normSq a * normSq b * normSq c) := by
  have ha := (normSq_pos a).ne'
  have hb := (normSq_pos b).ne'
  have hc := (normSq_pos c).ne'
  simp only [area, circlePoint, map_sub, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  field_simp
  simp only [normSq, turn, det]
  push_cast
  ring

/-- Three points of cusps turn anticlockwise exactly in the circular order. -/
lemma area_pos_iff :
    0 < area (circlePoint a) (circlePoint b) (circlePoint c) ↔ sbtw a b c := by
  have h := mul_pos (mul_pos (normSq_pos a) (normSq_pos b)) (normSq_pos c)
  rw [area_circlePoint, div_pos_iff_of_pos_right h, sbtw_iff]
  simp

/-- The area is not positive exactly when the turn is not. -/
lemma area_nonpos_iff :
    area (circlePoint a) (circlePoint b) (circlePoint c) ≤ 0 ↔ turn a b c ≤ 0 := by
  rw [← not_lt, area_pos_iff, sbtw_iff, not_lt]

/-- Different cusps have different points. -/
lemma circlePoint_injective : Function.Injective circlePoint := by
  intro a b h
  have ha := (normSq_pos a).ne'
  have hb := (normSq_pos b).ne'
  have h₁ := congrArg Complex.re h
  have h₂ := congrArg Complex.im h
  simp only [circlePoint, div_eq_div_iff ha hb] at h₁ h₂
  refine eq_of_det_eq_zero ?_
  have key : (det a b : ℝ) ^ 2 * normSq a = 0 := by
    simp only [det, normSq] at *
    push_cast
    linear_combination (1 / 2) * ((a.num : ℝ) ^ 2 - (a.den : ℝ) ^ 2) * h₁ +
      (1 / 2) * (-2 * (a.num : ℝ) * a.den) * h₂
  rcases mul_eq_zero.1 key with h | h
  · exact_mod_cast pow_eq_zero_iff two_ne_zero |>.1 h
  · exact absurd h (normSq_pos a).ne'

/-- The open straight triangle of three cusps met anticlockwise. -/
def openTriangle (a b c : FareyCusp) : Set ℂ :=
  {z | 0 < area (circlePoint a) (circlePoint b) z ∧ 0 < area (circlePoint b) (circlePoint c) z ∧
    0 < area (circlePoint c) (circlePoint a) z}

/-- A weighted mean of three points has the mean area with respect to a side. -/
lemma area_combination (A B : ℂ) {x y z : ℝ} (P Q R : ℂ) (h : x + y + z = 1) :
    area A B ((x : ℂ) * P + (y : ℂ) * Q + (z : ℂ) * R) =
      x * area A B P + y * area A B Q + z * area A B R := by
  simp only [area, map_sub, Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  obtain rfl : z = 1 - x - y := by linarith
  ring

/-- Positive weights give exactly the points of the open triangle. -/
lemma mem_openTriangle (h : sbtw a b c) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hs : x + y + z = 1) :
    (x : ℂ) * circlePoint a + (y : ℂ) * circlePoint b + (z : ℂ) * circlePoint c ∈
      openTriangle a b c := by
  have h₀ : ∀ P Q : ℂ, area P Q P = 0 ∧ area P Q Q = 0 := fun P Q => by
    constructor <;>
      simp only [area, map_sub, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
        Complex.conj_im] <;> ring
  have p₁ := area_pos_iff.2 h
  have p₂ := area_pos_iff.2 h.cyclic_left
  have p₃ := area_pos_iff.2 h.cyclic_right
  refine ⟨?_, ?_, ?_⟩ <;> rw [area_combination _ _ _ _ _ hs]
  · rw [(h₀ _ _).1, (h₀ _ _).2]; positivity
  · rw [(h₀ _ _).1, (h₀ _ _).2]; positivity
  · rw [(h₀ _ _).1, (h₀ _ _).2]; positivity

/-- A point on the inner side of the three sides of a triangle is a mean of its vertices with
positive weights. -/
lemma exists_weights {A B C z : ℂ} (h : 0 < area A B C) (h₀ : 0 < area A B z)
    (h₁ : 0 < area B C z) (h₂ : 0 < area C A z) :
    ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u + v + w = 1 ∧
      z = (u : ℂ) * A + (v : ℂ) * B + (w : ℂ) * C := by
  have hs : area B C z + area C A z + area A B z = area A B C := by
    simp only [area, map_sub, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have hz : (area A B C : ℂ) * z =
      (area B C z : ℂ) * A + (area C A z : ℂ) * B + (area A B z : ℂ) * C := by
    apply Complex.ext <;>
      simp only [area, map_sub, Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im] <;>
      ring
  refine ⟨_, _, _, div_pos h₁ h, div_pos h₂ h, div_pos h₀ h, ?_, ?_⟩
  · rw [← add_div, ← add_div, hs, div_self h.ne']
  · have hne : (area A B C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.ne'
    refine mul_left_cancel₀ hne ?_
    rw [hz]
    push_cast
    field_simp

/-- Some side of a triangle has all corners of another on its outer side unless every corner of
the other is a corner of the first. -/
lemma exists_side_le {p : Fin 3 → FareyCusp} (hp : ∀ i j, i ≠ j → IsEdge (p i) (p j))
    {s t : FareyCusp} (hst : IsEdge s t) (i : Fin 3) (hi : turn s t (p i) < 0) (j : Fin 3) :
    turn s t (p j) ≤ 0 := by
  rcases eq_or_ne i j with rfl | hij
  · exact hi.le
  by_contra hn
  refine hst.not_crosses (hp i j hij) (crosses_iff_turn.2 ?_)
  rw [← turn_cyclic s (p i) t, ← turn_cyclic s (p j) t, turn_reverse s t (p i),
    turn_reverse s t (p j)]
  push Not at hn
  nlinarith

end FareyCusp

namespace ModularWord

open FareyCusp

/-- The corners of the triangle of a word, anticlockwise. -/
def corner (g : ModularWord) (k : Fin 3) : FareyCusp := (g * rotGen ^ (k : ℕ)) • FareyCusp.infty

lemma corner_eq (g : ModularWord) :
    corner g 0 = g • FareyCusp.infty ∧ corner g 1 = g • ofInt 0 ∧ corner g 2 = g • ofInt 1 := by
  refine ⟨by simp [corner], ?_, ?_⟩
  · simp only [corner, Fin.val_one, pow_one, mul_smul, rotGen_smul_infty]
  · simp only [corner, Fin.val_two, pow_two, mul_smul, rotGen_smul_infty, rotGen_smul_zero]

/-- The corner after a corner is where the word of that corner takes `0`. -/
lemma corner_succ (g : ModularWord) (k : Fin 3) :
    corner g (k + 1) = (g * rotGen ^ (k : ℕ)) • ofInt 0 := by
  rw [← rotGen_smul_infty, ← mul_smul, mul_assoc, ← pow_succ, corner]
  fin_cases k <;> simp

/-- The corners of a triangle are met anticlockwise. -/
lemma sbtw_corner (g : ModularWord) : sbtw (corner g 0) (corner g 1) (corner g 2) := by
  obtain ⟨h₀, h₁, h₂⟩ := corner_eq g
  rw [h₀, h₁, h₂, ModularWord.sbtw_smul, sbtw_iff]
  simp [turn, FareyCusp.det, FareyCusp.infty, ofInt]

/-- Any two corners of a triangle span an edge. -/
lemma isEdge_corner (g : ModularWord) {i j : Fin 3} (h : i ≠ j) :
    IsEdge (corner g i) (corner g j) := by
  obtain ⟨h₀, h₁, h₂⟩ := corner_eq g
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl h
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h₀, h₁, h₂, ModularWord.isEdge_smul]
       simp [IsEdge, FareyCusp.det, FareyCusp.infty, ofInt])

/-- A cusp on the inner side of all three sides of a triangle is one of its corners. -/
lemma eq_corner_of_turn_nonneg (g : ModularWord) {x : FareyCusp}
    (h₀ : 0 ≤ turn (corner g 0) (corner g 1) x) (h₁ : 0 ≤ turn (corner g 1) (corner g 2) x)
    (h₂ : 0 ≤ turn (corner g 2) (corner g 0) x) : ∃ k, corner g k = x := by
  obtain ⟨M, hM⟩ := exists_matrix g
  obtain ⟨y, rfl⟩ : ∃ y, g • y = x := ⟨g⁻¹ • x, smul_inv_smul g x⟩
  obtain ⟨c₀, c₁, c₂⟩ := corner_eq g
  rw [c₀, c₁] at h₀
  rw [c₁, c₂] at h₁
  rw [c₂, c₀] at h₂
  simp only [hM, turn_smul] at h₀ h₁ h₂
  simp [turn, FareyCusp.det, FareyCusp.infty, ofInt] at h₀ h₁ h₂
  rcases y.normal with hd | ⟨hd, hn⟩
  · have hn₀ : 0 ≤ y.num := by
      by_contra hn
      nlinarith [mul_pos hd (neg_pos.2 (not_le.1 hn))]
    have hn₁ : y.num ≤ y.den := by
      by_contra hn
      nlinarith [mul_pos hd (sub_pos.2 (not_le.1 hn))]
    rcases hn₀.eq_or_lt with e | e
    · refine ⟨1, by rw [c₁]; congr 1; refine eq_of_det_eq_zero ?_; simp [FareyCusp.det, ofInt, ← e]⟩
    rcases hn₁.eq_or_lt with e' | e'
    · refine ⟨2, by rw [c₂]; congr 1; refine eq_of_det_eq_zero ?_; simp [FareyCusp.det, ofInt, e']⟩
    exact absurd (mul_pos e (sub_pos.2 e')) (by nlinarith)
  · exact ⟨0, by rw [c₀]; congr 1; exact (FareyCusp.ext hn hd).symm⟩

/-- The triangles of two words have disjoint interiors unless one is a rotation of the other. -/
theorem disjoint_openTriangle {g g' : ModularWord} (h : ∀ k : Fin 3, g' ≠ g * rotGen ^ (k : ℕ)) :
    Disjoint (openTriangle (corner g 0) (corner g 1) (corner g 2))
      (openTriangle (corner g' 0) (corner g' 1) (corner g' 2)) := by
  rw [Set.disjoint_left]
  rintro z ⟨z₀, z₁, z₂⟩ ⟨w₀, w₁, w₂⟩
  set p := corner g'
  set q := corner g
  have pos := area_pos_iff.2 (sbtw_corner g')
  -- the point is a mean of the corners of `g'` with positive weights
  obtain ⟨u, v, w, hu, hv, hw, hs, rfl⟩ : ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u + v + w = 1 ∧
      z = (u : ℂ) * circlePoint (p 0) + (v : ℂ) * circlePoint (p 1) +
        (w : ℂ) * circlePoint (p 2) := by
    have hne := pos.ne'
    exact exists_weights pos w₀ w₁ w₂
  have out : ∀ a b : Fin 3, a ≠ b →
      0 < area (circlePoint (q a)) (circlePoint (q b)) ((u : ℂ) * circlePoint (p 0) +
        (v : ℂ) * circlePoint (p 1) + (w : ℂ) * circlePoint (p 2)) →
      ∀ i, ¬turn (q a) (q b) (p i) < 0 := by
    intro a b hab hz i hi
    have hle : ∀ j, area (circlePoint (q a)) (circlePoint (q b)) (circlePoint (p j)) ≤ 0 :=
      fun j => area_nonpos_iff.2
        (exists_side_le (fun i j => isEdge_corner g') (isEdge_corner g hab) i hi j)
    rw [area_combination _ _ _ _ _ hs] at hz
    nlinarith [mul_nonneg hu.le (neg_nonneg.2 (hle 0)), mul_nonneg hv.le (neg_nonneg.2 (hle 1)),
      mul_nonneg hw.le (neg_nonneg.2 (hle 2))]
  have hmem : ∀ i, ∃ k, q k = p i := fun i => eq_corner_of_turn_nonneg g
    (not_lt.1 (out 0 1 (by decide) z₀ i)) (not_lt.1 (out 1 2 (by decide) z₁ i))
    (not_lt.1 (out 2 0 (by decide) z₂ i))
  choose σ hσ using hmem
  have hs' := sbtw_corner g'
  change sbtw (p 0) (p 1) (p 2) at hs'
  have hs₀ : sbtw (q 0) (q 1) (q 2) := sbtw_corner g
  rw [← hσ 0, ← hσ 1, ← hσ 2] at hs'
  -- the first two corners determine the word
  have hσ₁ : σ 1 = σ 0 + 1 := by
    generalize σ 0 = a, σ 1 = b, σ 2 = c at hs'
    fin_cases a <;> fin_cases b <;> fin_cases c <;> first
      | rfl
      | exact absurd hs' sbtw_irrefl_left
      | exact absurd hs' sbtw_irrefl_right
      | exact absurd hs' sbtw_irrefl_left_right
      | exact absurd hs' hs₀.not_sbtw
      | exact absurd hs' hs₀.cyclic_left.not_sbtw
      | exact absurd hs' hs₀.cyclic_right.not_sbtw
  refine h (σ 0) (eq_of_smul_eq ?_ ?_)
  · rw [← (corner_eq g').1]; exact (hσ 0).symm
  · rw [← (corner_eq g').2.1]
    refine (hσ 1).symm.trans ?_
    rw [hσ₁]
    exact corner_succ g (σ 0)

end ModularWord

end Canon

end
