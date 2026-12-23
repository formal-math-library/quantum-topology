/-
A punctured ellipse of a row that holds half of the ellipse about two squares.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.RowLoop
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.BandRound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The band about one of two squares

For `σ = ± 1` an ellipse inside a box of width one holds the half of the ellipse about two squares
on the side `σ`, with its chord. Less the centre `(1 + σ/2, 1/2)` of the square in it, it is an
infinite band, and the half ellipse runs round this band.

## Main definitions

* `Manifold3.SeifertIsotopy.holeBand`: the band.
* `Manifold3.SeifertIsotopy.halfLoop`: the half ellipse with its chord.

## Main results

* `Manifold3.SeifertIsotopy.injective_holeBand`
* `Manifold3.SeifertIsotopy.exists_round_halfLoop`
-/

open Set Function Topology Metric

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The bijection of the line with the unit interval. -/
def lineRadius (r : ℝ) : ℝ :=
  Real.arctan r / Real.pi + 1 / 2

theorem lineRadius_mem (r : ℝ) : lineRadius r ∈ Ioo (0 : ℝ) 1 := by
  have h1 := Real.neg_pi_div_two_lt_arctan r
  have h2 := Real.arctan_lt_pi_div_two r
  constructor <;> simp only [lineRadius]
  · have : -(1 / 2) < Real.arctan r / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]; linarith
    linarith
  · have : Real.arctan r / Real.pi < 1 / 2 := by
      rw [div_lt_iff₀ Real.pi_pos]; linarith
    linarith

/-- The disc about `1/4` in polar form. -/
def offPolar (u : Circle) (ρ : ℝ) : ℂ :=
  (ρ : ℂ) * (u : ℂ) + ((1 - ρ) / 4 : ℝ)

theorem norm_offPolar_lt (u : Circle) {ρ : ℝ} (h : ρ ∈ Ioo (0 : ℝ) 1) : ‖offPolar u ρ‖ < 1 := by
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos h.1, abs_of_pos (by linarith [h.2])]
  linarith [h.2]

/-- The point `1/4` is left out. -/
theorem offPolar_ne (u : Circle) {ρ : ℝ} (h : ρ ≠ 0) : offPolar u ρ ≠ ((1 / 4 : ℝ) : ℂ) := fun e => by
  simp only [offPolar] at e
  have he : (ρ : ℂ) * ((u : ℂ) - ((1 / 4 : ℝ) : ℂ)) = 0 := by
    push_cast at e ⊢
    linear_combination e
  rcases mul_eq_zero.1 he with h' | h'
  · exact h (by exact_mod_cast h')
  · have := Circle.norm_coe u
    rw [sub_eq_zero.1 h', Complex.norm_real] at this
    norm_num at this

theorem offPolar_injective {u v : Circle} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (h : offPolar u ρ = offPolar v ρ') : u = v ∧ ρ = ρ' := by
  have key : ∀ {a b : ℝ} {p q : Circle}, 0 < a → a < b → offPolar p a ≠ offPolar q b := by
    intro a b p q ha hab e
    simp only [offPolar] at e
    have hb : ‖(b : ℂ) * (q : ℂ)‖ ≤ ‖(a : ℂ) * (p : ℂ)‖ + ‖(((b - a) / 4 : ℝ) : ℂ)‖ := by
      refine le_trans (le_of_eq (congrArg norm ?_)) (norm_add_le _ _)
      push_cast at e ⊢
      linear_combination -e
    simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs] at hb
    rw [abs_of_pos ha, abs_of_pos (ha.trans hab),
      abs_of_pos (by linarith : (0 : ℝ) < (b - a) / 4)] at hb
    linarith
  rcases lt_trichotomy ρ ρ' with h' | h' | h'
  · exact absurd h (key hρ h')
  · subst h'
    refine ⟨Circle.ext ?_, rfl⟩
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne') (add_right_cancel h)
  · exact absurd h.symm (key hρ' h')

theorem exists_offPolar {q : ℂ} (hq : ‖q‖ < 1) (h4 : q ≠ ((1 / 4 : ℝ) : ℂ)) :
    ∃ (u : Circle) (r : ℝ), offPolar u (lineRadius r) = q := by
  set f : ℝ → ℝ := fun ρ => ‖q - ((1 - ρ) / 4 : ℝ)‖ - ρ
  have h0 : 0 < f 0 := by
    simp only [f, sub_zero]
    exact norm_pos_iff.2 (sub_ne_zero.2 (by simpa using h4))
  have h1 : f 1 < 0 := by simp [f]; linarith
  obtain ⟨ρ, hρ, hρ0⟩ := intermediate_value_Ioo' (show (0 : ℝ) ≤ 1 by norm_num)
    (by fun_prop : Continuous f).continuousOn ⟨h1, h0⟩
  have hn : ‖q - ((1 - ρ) / 4 : ℝ)‖ = ρ := by simp only [f] at hρ0; linarith
  refine ⟨⟨(q - ((1 - ρ) / 4 : ℝ)) / ρ, mem_sphere_zero_iff_norm.2 ?_⟩,
    Real.tan (Real.pi * (ρ - 1 / 2)), ?_⟩
  · rw [norm_div, hn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ.1, div_self hρ.1.ne']
  · have hl : lineRadius (Real.tan (Real.pi * (ρ - 1 / 2))) = ρ := by
      rw [lineRadius, Real.arctan_tan (by nlinarith [Real.pi_pos, hρ.1])
        (by nlinarith [Real.pi_pos, hρ.2]), mul_div_cancel_left₀ _ Real.pi_ne_zero]
      ring
    rw [hl]
    show (ρ : ℂ) * ((q - ((1 - ρ) / 4 : ℝ)) / ρ) + _ = q
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hρ.1.ne'), sub_add_cancel]

/-- The coordinates of the ellipse on the side `σ`. -/
def holeFrame (σ : ℝ) (q : ℂ) : ℝ × ℝ :=
  (1 + σ * (3 / 8 + q.re / 2), 1 / 2 + 7 / 16 * q.im)

/-- **The band** about the centre `(1 + σ/2, 1/2)`. -/
def holeBand (σ : ℝ) (p : Circle × ℝ) : ℝ × ℝ :=
  holeFrame σ (offPolar p.1 (lineRadius p.2))

variable {σ : ℝ}

theorem continuous_holeBand : Continuous (holeBand σ) := by
  unfold holeBand holeFrame offPolar lineRadius
  fun_prop

theorem injective_holeBand (hσ : σ = 1 ∨ σ = -1) : Injective (holeBand σ) := fun p p' h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [holeBand, holeFrame] at h1 h2
  obtain ⟨hu, hρ⟩ := offPolar_injective (lineRadius_mem _).1 (lineRadius_mem _).1
    (Complex.ext (by rcases hσ with rfl | rfl <;> linarith) (by linarith) :
      offPolar p.1 (lineRadius p.2) = offPolar p'.1 (lineRadius p'.2))
  refine Prod.ext hu (Real.arctan_injective ?_)
  simp only [lineRadius, add_left_inj] at hρ
  exact (div_left_inj' Real.pi_ne_zero).1 hρ

/-- The band lies in the box and misses the centre. -/
theorem holeBand_mem (hσ : σ = 1 ∨ σ = -1) (p : Circle × ℝ) :
    |(holeBand σ p).1 - (1 + σ * (3 / 8))| < 1 / 2 ∧ |(holeBand σ p).2 - 1 / 2| < 1 / 2 ∧
      holeBand σ p ≠ (1 + σ / 2, 1 / 2) := by
  set q := offPolar p.1 (lineRadius p.2) with hq
  have hn := norm_offPolar_lt p.1 (lineRadius_mem p.2)
  have hre : |q.re| < 1 := (Complex.abs_re_le_norm q).trans_lt hn
  have him : |q.im| < 1 := (Complex.abs_im_le_norm q).trans_lt hn
  refine ⟨?_, ?_, fun e => ?_⟩
  · simp only [holeBand, holeFrame, ← hq]
    rw [abs_lt] at hre ⊢
    rcases hσ with rfl | rfl <;> constructor <;> linarith [hre.1, hre.2]
  · simp only [holeBand, holeFrame, ← hq]
    rw [abs_lt] at him ⊢
    constructor <;> linarith [him.1, him.2]
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    simp only [holeBand, holeFrame, ← hq] at e1 e2
    refine offPolar_ne p.1 (lineRadius_mem p.2).1.ne' (Complex.ext ?_ ?_)
    · rw [Complex.ofReal_re, ← hq]
      rcases hσ with rfl | rfl <;> linarith
    · rw [Complex.ofReal_im, ← hq]
      linarith

/-- The points near the centre are in the band. -/
theorem exists_holeBand_eq (hσ : σ = 1 ∨ σ = -1) {z : ℝ × ℝ}
    (hz : dist z (1 + σ / 2, 1 / 2) < 1 / 8) (hne : z ≠ (1 + σ / 2, 1 / 2)) :
    ∃ p, holeBand σ p = z := by
  obtain ⟨x, y⟩ := z
  simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at hz
  set q : ℂ := ⟨2 * σ * (x - 1) - 3 / 4, 16 / 7 * (y - 1 / 2)⟩
  have hzq : holeFrame σ q = (x, y) := by
    rcases hσ with rfl | rfl <;> ext <;> simp [holeFrame, q] <;> ring
  have hq : ‖q‖ < 1 := by
    have hre : |q.re| ≤ 1 / 2 := by
      rw [abs_le]
      simp only [q]
      rcases hσ with rfl | rfl <;> constructor <;> linarith [hz.1.1, hz.1.2]
    have him : |q.im| ≤ 1 / 3 := by
      rw [abs_le]
      simp only [q]
      constructor <;> linarith [hz.2.1, hz.2.2]
    linarith [Complex.norm_le_abs_re_add_abs_im q]
  have h4 : q ≠ ((1 / 4 : ℝ) : ℂ) := fun e => hne <| by
    rw [← hzq, e]
    rcases hσ with rfl | rfl <;> ext <;> simp [holeFrame] <;> norm_num
  obtain ⟨u, r, h⟩ := exists_offPolar hq h4
  exact ⟨(u, r), by rw [holeBand, h, hzq]⟩

/-- The half of the ellipse on the side `σ`, with its chord. -/
def halfLoop (σ : ℝ) (u : Circle) : ℝ × ℝ :=
  (1 + σ * (3 / 4 * max (u : ℂ).re 0), 1 / 2 + 1 / 4 * (u : ℂ).im)

theorem continuous_halfLoop : Continuous (halfLoop σ) := by
  unfold halfLoop
  fun_prop

/-- The loop is on the ellipse or on the chord. -/
theorem halfLoop_cases (hσ : σ = 1 ∨ σ = -1) (u : Circle) :
    bandGauge (halfLoop σ u) = 1 ∨
      (halfLoop σ u).1 = 1 ∧ (halfLoop σ u).2 ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  have h1 : (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  rcases le_total 0 (u : ℂ).re with h | h
  · refine Or.inl ?_
    simp only [bandGauge, halfLoop, max_eq_left h]
    rcases hσ with rfl | rfl <;> nlinarith
  · refine Or.inr ⟨by simp [halfLoop, max_eq_right h], ?_⟩
    have := abs_le.1 ((Complex.abs_im_le_norm (u : ℂ)).trans (Circle.norm_coe u).le)
    constructor <;> simp only [halfLoop] <;> linarith [this.1, this.2]

theorem injective_halfLoop (hσ : σ = 1 ∨ σ = -1) : Injective (halfLoop σ) := fun u v h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [halfLoop] at h1 h2
  have hm : max (u : ℂ).re 0 = max (v : ℂ).re 0 := by rcases hσ with rfl | rfl <;> linarith
  have hi : (u : ℂ).im = (v : ℂ).im := by linarith
  have hu : (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  have hv : (v : ℂ).re * (v : ℂ).re + (v : ℂ).im * (v : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  rw [hi] at hu
  rcases mul_self_eq_mul_self_iff.1 (by linarith : (u : ℂ).re * (u : ℂ).re = (v : ℂ).re * (v : ℂ).re)
    with e | e
  · exact Circle.ext (Complex.ext e hi)
  · refine Circle.ext (Complex.ext ?_ hi)
    rcases le_total 0 (v : ℂ).re with h' | h'
    · rw [max_eq_left h', max_eq_right (by linarith)] at hm
      linarith
    · rw [max_eq_right h', max_eq_left (by linarith)] at hm
      linarith

/-- **The half ellipse runs round the band.** Any lift of it never reaches the antipode. -/
theorem exists_round_halfLoop (u : Circle) :
    ∃ p : Circle × ℝ, holeBand σ p = halfLoop σ u ∧ (p.1 : ℂ) ≠ -(u : ℂ) := by
  set c := (u : ℂ).re
  set s := (u : ℂ).im
  set q : ℂ := ⟨-(3 / 4) + 3 / 2 * max c 0, 4 / 7 * s⟩
  have hcs : c * c + s * s = 1 := by rw [← Complex.normSq_apply, Circle.normSq_coe]
  have hzq : holeFrame σ q = halfLoop σ u := by
    refine Prod.ext ?_ ?_ <;> simp only [holeFrame, halfLoop, q, c, s] <;> ring
  have hq : ‖q‖ < 1 := by
    have h2 : ‖q‖ ^ 2 < 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [q]
      rcases le_total 0 c with h | h
      · rw [max_eq_left h]
        nlinarith
      · rw [max_eq_right h]
        nlinarith
    nlinarith [norm_nonneg q]
  have h4 : q ≠ ((1 / 4 : ℝ) : ℂ) := fun e => by
    obtain ⟨e1, e2⟩ := Complex.ext_iff.1 e
    simp only [q, Complex.ofReal_re, Complex.ofReal_im] at e1 e2
    have hs : s = 0 := by linarith
    rw [hs, mul_zero, add_zero, mul_self_eq_one_iff] at hcs
    rcases hcs with h | h <;> rw [h] at e1 <;> norm_num at e1
  obtain ⟨v, r, h⟩ := exists_offPolar hq h4
  refine ⟨(v, r), by rw [holeBand, h, hzq], fun e => ?_⟩
  simp only [offPolar] at h e
  rw [e] at h
  obtain ⟨e1, e2⟩ := Complex.ext_iff.1 h
  simp [q] at e1 e2
  obtain ⟨hρ0, hρ1⟩ := lineRadius_mem r
  change -(lineRadius r * c) + (1 - lineRadius r) / 4 = _ at e1
  change -(lineRadius r * s) = _ at e2
  have hs : s = 0 := by
    rcases mul_eq_zero.1 (show (lineRadius r + 4 / 7) * s = 0 by linarith) with h' | h'
    · linarith
    · exact h'
  rw [hs, mul_zero, add_zero, mul_self_eq_one_iff] at hcs
  rcases hcs with h' | h' <;> rw [h'] at e1 <;> norm_num at e1 <;> linarith

end Manifold3.SeifertIsotopy

end
