import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Connected.PathConnected

/-!
# Space as a punctured sphere carrying a clasp

`toPair` is an inverse stereographic projection of space onto the unit sphere of `ℂ²` less the
point `pole = (√½, √½)`. The circles `w = 0` and `z = 0` of the sphere become two round circles
of radius `√2` in space, about `(-1, 0, 0)` in the plane `z = 0` and about `(1, 0, 0)` in the
plane `y = 0`: a clasp.
-/

noncomputable section

open Complex Set
open scoped ContDiff

namespace Canon.ClaspModel

/-- The real number `√2 / 2`. -/
def halfRoot : ℝ := Real.sqrt 2 / 2

/-- Twice the square of `√2 / 2` is one. -/
lemma two_mul_halfRoot_sq : 2 * halfRoot ^ 2 = 1 := by
  rw [halfRoot, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- The point of the sphere at infinity of space. -/
def pole : ℂ × ℂ := ((halfRoot : ℂ), (halfRoot : ℂ))

/-- The square of the length of a vector. -/
def sq3 (x : EuclideanSpace ℝ (Fin 3)) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

/-- The square of the length is not negative. -/
lemma sq3_add_one_pos (x : EuclideanSpace ℝ (Fin 3)) : 0 < sq3 x + 1 := by
  rw [sq3]; positivity

/-- The inverse stereographic projection. -/
def toPair (x : EuclideanSpace ℝ (Fin 3)) : ℂ × ℂ :=
  (⟨halfRoot * ((sq3 x - 1 - 2 * x 0) / (sq3 x + 1)), 2 * x 1 / (sq3 x + 1)⟩,
    ⟨halfRoot * ((sq3 x - 1 + 2 * x 0) / (sq3 x + 1)), 2 * x 2 / (sq3 x + 1)⟩)

/-- The denominator of the stereographic projection from the pole. -/
def den (q : ℂ × ℂ) : ℝ := 1 - halfRoot * (q.2.re + q.1.re)

/-- The stereographic projection from the pole. -/
def ofPair (q : ℂ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[halfRoot * (q.2.re - q.1.re) / den q, q.1.im / den q, q.2.im / den q]

/-- The unit sphere of `ℂ²`. -/
def unitPairs : Set (ℂ × ℂ) := {q | normSq q.1 + normSq q.2 = 1}

/-- Space maps into the sphere. -/
lemma toPair_mem (x : EuclideanSpace ℝ (Fin 3)) : toPair x ∈ unitPairs := by
  have h := (sq3_add_one_pos x).ne'
  simp only [unitPairs, mem_ofPred_eq, toPair, normSq_mk]
  field_simp
  linear_combination (sq3 x ^ 2 - 2 * sq3 x + 1 + 4 * x 0 ^ 2) * two_mul_halfRoot_sq +
    (-4 : ℝ) * (by rw [sq3] : sq3 x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)

/-- The denominator at the image of a point of space. -/
lemma den_toPair (x : EuclideanSpace ℝ (Fin 3)) : den (toPair x) = 2 / (sq3 x + 1) := by
  have h := (sq3_add_one_pos x).ne'
  simp only [den, toPair]
  field_simp
  linear_combination -(sq3 x - 1) * two_mul_halfRoot_sq

/-- The projection undoes its inverse. -/
lemma ofPair_toPair (x : EuclideanSpace ℝ (Fin 3)) : ofPair (toPair x) = x := by
  have h := (sq3_add_one_pos x).ne'
  have hd := den_toPair x
  ext i
  fin_cases i <;> simp only [ofPair, hd] <;> simp [toPair] <;> field_simp
  linear_combination 2 * x 0 * two_mul_halfRoot_sq

/-- A point of the sphere with vanishing denominator is the pole. -/
lemma eq_pole_of_den_eq_zero {q : ℂ × ℂ} (hq : q ∈ unitPairs) (h : den q = 0) : q = pole := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := q
  simp only [den] at h
  simp only [unitPairs, mem_ofPred_eq, normSq_mk] at hq
  have h2 := two_mul_halfRoot_sq
  have key : (a - halfRoot) ^ 2 + b ^ 2 + (c - halfRoot) ^ 2 + d ^ 2 = 0 := by nlinarith
  have ha : a = halfRoot := by
    nlinarith [sq_nonneg (a - halfRoot), sq_nonneg b, sq_nonneg (c - halfRoot), sq_nonneg d]
  have hb : b = 0 := by
    nlinarith [sq_nonneg (a - halfRoot), sq_nonneg b, sq_nonneg (c - halfRoot), sq_nonneg d]
  have hc : c = halfRoot := by
    nlinarith [sq_nonneg (a - halfRoot), sq_nonneg b, sq_nonneg (c - halfRoot), sq_nonneg d]
  have hd : d = 0 := by
    nlinarith [sq_nonneg (a - halfRoot), sq_nonneg b, sq_nonneg (c - halfRoot), sq_nonneg d]
  subst hb hd
  rw [ha, hc]
  rfl

/-- The denominator vanishes at the pole only. -/
lemma den_ne_zero {q : ℂ × ℂ} (hq : q ∈ unitPairs) (h : q ≠ pole) : den q ≠ 0 :=
  fun h' => h (eq_pole_of_den_eq_zero hq h')

/-- No point of space goes to the pole. -/
lemma toPair_ne_pole (x : EuclideanSpace ℝ (Fin 3)) : toPair x ≠ pole := fun h => by
  have h1 := den_toPair x
  rw [h] at h1
  have h2 : den pole = 0 := by
    simp only [den, pole, ofReal_re]
    linear_combination -two_mul_halfRoot_sq
  rw [h2] at h1
  exact (div_ne_zero two_ne_zero (sq3_add_one_pos x).ne') h1.symm

/-- The inverse projection undoes the projection away from the pole. -/
lemma toPair_ofPair {q : ℂ × ℂ} (hq : q ∈ unitPairs) (h : q ≠ pole) : toPair (ofPair q) = q := by
  have hd := den_ne_zero hq h
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := q
  simp only [unitPairs, mem_ofPred_eq, normSq_mk] at hq
  have h2 := two_mul_halfRoot_sq
  set D := den (⟨a, b⟩, ⟨c, d⟩) with hD
  have hD' : D = 1 - halfRoot * (c + a) := hD
  have hs : sq3 (ofPair (⟨a, b⟩, ⟨c, d⟩)) + 1 = 2 / D := by
    simp only [sq3, ofPair, ← hD, PiLp.toLp_apply, Matrix.cons_val]
    field_simp
    rw [hD']
    linear_combination hq + (c ^ 2 + a ^ 2) * h2
  have hs' : sq3 (ofPair (⟨a, b⟩, ⟨c, d⟩)) - 1 = 2 / D - 2 := by linarith
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    simp only [toPair, hs, hs'] <;>
    simp only [ofPair, ← hD, PiLp.toLp_apply, Matrix.cons_val] <;>
    field_simp <;> rw [hD']
  · linear_combination a * h2
  · linear_combination c * h2

/-- The inverse projection is smooth. -/
lemma contDiff_toPair : ContDiff ℝ ∞ toPair := by
  have h : ∀ x, sq3 x + 1 ≠ 0 := fun x => (sq3_add_one_pos x).ne'
  have hs : ContDiff ℝ ∞ sq3 := by unfold sq3; fun_prop
  have mk : ∀ f g : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun x => (⟨f x, g x⟩ : ℂ) := fun f g hf hg => by
    have : (fun x => (⟨f x, g x⟩ : ℂ)) = fun x => (f x : ℂ) + (g x : ℂ) * I :=
      funext fun x => (Complex.re_add_im (⟨f x, g x⟩ : ℂ)).symm
    rw [this]
    exact (ofRealCLM.contDiff.comp hf).add ((ofRealCLM.contDiff.comp hg).mul contDiff_const)
  refine (mk _ _ ?_ ?_).prodMk (mk _ _ ?_ ?_) <;>
    first
      | exact contDiff_const.mul ((by fun_prop : ContDiff ℝ ∞ _).div (hs.add contDiff_const) h)
      | exact (by fun_prop : ContDiff ℝ ∞ _).div (hs.add contDiff_const) h

/-- The projection is smooth where its denominator does not vanish. -/
lemma contDiffAt_ofPair {q : ℂ × ℂ} (h : den q ≠ 0) : ContDiffAt ℝ ∞ ofPair q := by
  have hd : ContDiffAt ℝ ∞ den q := by
    unfold den
    exact contDiffAt_const.sub (contDiffAt_const.mul
      ((reCLM.contDiff.contDiffAt.comp q contDiffAt_snd).add
        (reCLM.contDiff.contDiffAt.comp q contDiffAt_fst)))
  rw [contDiffAt_piLp]
  intro i
  fin_cases i <;> simp only [ofPair, PiLp.toLp_apply] <;>
    refine ContDiffAt.div ?_ hd h
  · exact contDiffAt_const.mul ((reCLM.contDiff.contDiffAt.comp q contDiffAt_snd).sub
        (reCLM.contDiff.contDiffAt.comp q contDiffAt_fst))
  · exact imCLM.contDiff.contDiffAt.comp q contDiffAt_fst
  · exact imCLM.contDiff.contDiffAt.comp q contDiffAt_snd

/-- The horizontal circle. -/
def circleA : Set (EuclideanSpace ℝ (Fin 3)) := {x | (toPair x).2 = 0}

/-- The vertical circle. -/
def circleB : Set (EuclideanSpace ℝ (Fin 3)) := {x | (toPair x).1 = 0}

/-- The horizontal circle has centre `(-1, 0, 0)` and radius `√2` in the plane `z = 0`. -/
lemma mem_circleA {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ circleA ↔ (x 0 + 1) ^ 2 + x 1 ^ 2 = 2 ∧ x 2 = 0 := by
  have h := (sq3_add_one_pos x).ne'
  have hr : halfRoot ≠ 0 := fun e => by simpa [e] using two_mul_halfRoot_sq
  simp only [circleA, mem_ofPred_eq, toPair, Complex.ext_iff, zero_re, zero_im, mul_eq_zero, hr,
    false_or, div_eq_zero_iff, h, or_false, two_ne_zero]
  constructor
  · rintro ⟨h1, h2⟩
    have hz : x 2 = 0 := by linarith
    refine ⟨?_, hz⟩
    rw [sq3, hz] at h1
    linarith
  · rintro ⟨h1, h2⟩
    rw [sq3, h2]
    exact ⟨by linarith, by ring⟩

/-- The vertical circle has centre `(1, 0, 0)` and radius `√2` in the plane `y = 0`. -/
lemma mem_circleB {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ circleB ↔ (x 0 - 1) ^ 2 + x 2 ^ 2 = 2 ∧ x 1 = 0 := by
  have h := (sq3_add_one_pos x).ne'
  have hr : halfRoot ≠ 0 := fun e => by simpa [e] using two_mul_halfRoot_sq
  simp only [circleB, mem_ofPred_eq, toPair, Complex.ext_iff, zero_re, zero_im, mul_eq_zero, hr,
    false_or, div_eq_zero_iff, h, or_false, two_ne_zero]
  constructor
  · rintro ⟨h1, h2⟩
    have hy : x 1 = 0 := by linarith
    refine ⟨?_, hy⟩
    rw [sq3, hy] at h1
    linarith
  · rintro ⟨h1, h2⟩
    rw [sq3, h2]
    exact ⟨by linarith, by ring⟩

end Canon.ClaspModel

end
