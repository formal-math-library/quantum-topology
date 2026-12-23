/-
Pairs of round circles which meet in two points are carried to each other by diffeomorphisms.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Pairs of round circles

The circles through the points `± i √3 / 2` of the plane have real centres.  For `α > 0` and `β` an
explicit diffeomorphism of the plane carries the circle with centre `u` to the one with centre
`α u + β`: it multiplies the abscissa `x` by the positive root `l` of
`x² l² - (α (x² - 3 / 4) + 2 β x) l = 3 / 4` and the ordinate by `√(α l)`.  With a similarity it
carries the circles of radius one about `± 1 / 2` to any two round circles which meet in exactly two
points.

## Main results

* `Links5.pencilDiffeo`: the diffeomorphism, `Links5.power_pencilMap` its effect on the circles.
* `Links5.exists_carriesDiscs`: two circles which meet in two points are in standard position.
-/

open Set Metric Complex
open scoped Manifold ContDiff

noncomputable section

namespace Links5

/-- The linear coefficient of the equation of the abscissa. -/
def pencilTerm (α β x : ℝ) : ℝ := α * (x ^ 2 - 3 / 4) + 2 * β * x

/-- The factor by which the abscissa is multiplied: the positive root `l` of
`x² l² - pencilTerm α β x l = 3 / 4`. -/
def pencilFactor (α β x : ℝ) : ℝ :=
  3 / 2 / (√(pencilTerm α β x ^ 2 + 3 * x ^ 2) - pencilTerm α β x)

variable {α β x : ℝ}

/-- The linear term is negative where the abscissa vanishes. -/
theorem pencilTerm_neg_or (hα : 0 < α) : pencilTerm α β x < 0 ∨ 0 < x ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · left
    simp only [pencilTerm]
    linarith
  · right
    positivity

/-- The denominator of the factor is positive. -/
theorem sqrt_sub_pencilTerm_pos (hα : 0 < α) :
    0 < √(pencilTerm α β x ^ 2 + 3 * x ^ 2) - pencilTerm α β x := by
  rcases lt_or_ge (pencilTerm α β x) 0 with h | h
  · linarith [Real.sqrt_nonneg (pencilTerm α β x ^ 2 + 3 * x ^ 2)]
  · have hx : 0 < x ^ 2 := (pencilTerm_neg_or hα).resolve_left h.not_gt
    have := (Real.lt_sqrt h (y := pencilTerm α β x ^ 2 + 3 * x ^ 2)).2 (by linarith)
    linarith

/-- The factor is positive. -/
theorem pencilFactor_pos (hα : 0 < α) : 0 < pencilFactor α β x :=
  div_pos (by norm_num) (sqrt_sub_pencilTerm_pos hα)

/-- The factor is a root of its equation. -/
theorem pencilFactor_spec (hα : 0 < α) :
    x ^ 2 * pencilFactor α β x ^ 2 - pencilTerm α β x * pencilFactor α β x = 3 / 4 := by
  have h := sqrt_sub_pencilTerm_pos (β := β) (x := x) hα
  have hs := Real.sq_sqrt (show 0 ≤ pencilTerm α β x ^ 2 + 3 * x ^ 2 by positivity)
  unfold pencilFactor
  set S := √(pencilTerm α β x ^ 2 + 3 * x ^ 2)
  set B := pencilTerm α β x
  field_simp
  linarith

/-- The equation has no other positive root. -/
theorem eq_pencilFactor (hα : 0 < α) {m : ℝ} (hm : 0 < m)
    (h : x ^ 2 * m ^ 2 - pencilTerm α β x * m = 3 / 4) : m = pencilFactor α β x := by
  have h' := pencilFactor_spec (β := β) (x := x) hα
  have hl := pencilFactor_pos (β := β) (x := x) hα
  set l := pencilFactor α β x
  have h1 : 0 < x ^ 2 * m - pencilTerm α β x := by
    by_contra hc
    nlinarith
  have h2 : (m - l) * (x ^ 2 * m - pencilTerm α β x + x ^ 2 * l) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · exact absurd h3 (by positivity)

/-- The factor is a smooth function of the abscissa. -/
theorem contDiff_pencilFactor (hα : 0 < α) : ContDiff ℝ ∞ (pencilFactor α β) := by
  have h1 : ContDiff ℝ ∞ (pencilTerm α β) := by
    unfold pencilTerm
    fun_prop
  have h2 : ContDiff ℝ ∞ fun x => pencilTerm α β x ^ 2 + 3 * x ^ 2 := by fun_prop
  refine contDiff_const.div ((h2.sqrt fun x => ?_).sub h1)
    fun x => (sqrt_sub_pencilTerm_pos hα).ne'
  rcases pencilTerm_neg_or (β := β) (x := x) hα with h | h
  · have : 0 < pencilTerm α β x ^ 2 := sq_pos_iff.2 h.ne
    positivity
  · exact (by linarith [sq_nonneg (pencilTerm α β x)] : 0 < pencilTerm α β x ^ 2 + 3 * x ^ 2).ne'

/-- The factor of the inverse. -/
theorem pencilFactor_inv (hα : 0 < α) :
    pencilFactor α⁻¹ (-(β / α)) (pencilFactor α β x * x) = (pencilFactor α β x)⁻¹ := by
  have hl := pencilFactor_pos (β := β) (x := x) hα
  have h := pencilFactor_spec (β := β) (x := x) hα
  refine (eq_pencilFactor (inv_pos.2 hα) (inv_pos.2 hl) ?_).symm
  unfold pencilTerm at h ⊢
  set l := pencilFactor α β x
  field_simp
  linarith

/-- The map of the plane which carries the circle through `± i √3 / 2` with centre `u` to the one
with centre `α u + β`. -/
def pencilMap (α β : ℝ) (z : ℂ) : ℂ :=
  ⟨pencilFactor α β z.re * z.re, √(α * pencilFactor α β z.re) * z.im⟩

/-- The map is smooth. -/
theorem contDiff_pencilMap (hα : 0 < α) : ContDiff ℝ ∞ (pencilMap α β) := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => pencilFactor α β z.re :=
    (contDiff_pencilFactor hα).comp Complex.reCLM.contDiff
  have h2 : ContDiff ℝ ∞ fun z : ℂ => √(α * pencilFactor α β z.re) :=
    (contDiff_const.mul h1).sqrt fun z => (mul_pos hα (pencilFactor_pos hα)).ne'
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    ((h1.mul Complex.reCLM.contDiff).prodMk (h2.mul Complex.imCLM.contDiff))

/-- The map with the inverse parameters is a left inverse. -/
theorem pencilMap_pencilMap (hα : 0 < α) (z : ℂ) :
    pencilMap α⁻¹ (-(β / α)) (pencilMap α β z) = z := by
  have hl := pencilFactor_pos (β := β) (x := z.re) hα
  refine Complex.ext ?_ ?_
  · simp only [pencilMap, pencilFactor_inv hα]
    exact inv_mul_cancel_left₀ hl.ne' _
  · simp only [pencilMap, pencilFactor_inv hα]
    rw [← mul_assoc, ← Real.sqrt_mul (by positivity)]
    rw [show α⁻¹ * (pencilFactor α β z.re)⁻¹ * (α * pencilFactor α β z.re) = 1 by field_simp,
      Real.sqrt_one, one_mul]

/-- The diffeomorphism of the plane. -/
def pencilDiffeo (α β : ℝ) (hα : 0 < α) : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ where
  toFun := pencilMap α β
  invFun := pencilMap α⁻¹ (-(β / α))
  left_inv := pencilMap_pencilMap hα
  right_inv z := by
    have h := pencilMap_pencilMap (β := -(β / α)) (inv_pos.2 hα) z
    rwa [inv_inv, show -(-(β / α) / α⁻¹) = β by field_simp] at h
  contMDiff_toFun := (contDiff_pencilMap hα).contMDiff
  contMDiff_invFun := (contDiff_pencilMap (inv_pos.2 hα)).contMDiff

/-- The power of the point with respect to a circle of the pencil is multiplied by a positive
factor. -/
theorem power_pencilMap (hα : 0 < α) (u : ℝ) (z : ℂ) :
    (pencilMap α β z).re ^ 2 + (pencilMap α β z).im ^ 2 - 3 / 4 -
        2 * (α * u + β) * (pencilMap α β z).re =
      α * pencilFactor α β z.re * (z.re ^ 2 + z.im ^ 2 - 3 / 4 - 2 * u * z.re) := by
  have hl := pencilFactor_pos (β := β) (x := z.re) hα
  have h := pencilFactor_spec (β := β) (x := z.re) hα
  simp only [pencilMap, mul_pow]
  rw [Real.sq_sqrt (by positivity)]
  unfold pencilTerm at h
  set l := pencilFactor α β z.re
  linear_combination h

/-- The similarity `z ↦ m + κ z` of the plane. -/
def similarity (m κ : ℂ) (hκ : κ ≠ 0) : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ where
  toFun z := m + κ * z
  invFun z := κ⁻¹ * (z - m)
  left_inv z := by field_simp; ring
  right_inv z := by field_simp; ring
  contMDiff_toFun := (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
  contMDiff_invFun := (contDiff_const.mul (contDiff_id.sub contDiff_const)).contMDiff

/-- A diffeomorphism which carries two discs to two discs. -/
def CarriesDiscs (Φ : ℂ → ℂ) (a b : ℂ) (r s : ℝ) : Prop :=
  (∀ z, (Φ z ∈ ball a r ↔ z ∈ ball (-(1 / 2) : ℂ) 1) ∧
    (Φ z ∈ closedBall a r ↔ z ∈ closedBall (-(1 / 2) : ℂ) 1)) ∧
  ∀ z, (Φ z ∈ ball b s ↔ z ∈ ball (1 / 2 : ℂ) 1) ∧
    (Φ z ∈ closedBall b s ↔ z ∈ closedBall (1 / 2 : ℂ) 1)

/-- A round disc in terms of the power of a point. -/
theorem norm_sub_lt_iff {z a : ℂ} {r : ℝ} (hr : 0 < r) :
    (‖z - a‖ < r ↔ (z.re - a.re) ^ 2 + (z.im - a.im) ^ 2 - r ^ 2 < 0) ∧
      (‖z - a‖ ≤ r ↔ (z.re - a.re) ^ 2 + (z.im - a.im) ^ 2 - r ^ 2 ≤ 0) := by
  have h : ‖z - a‖ ^ 2 = (z.re - a.re) ^ 2 + (z.im - a.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  rw [← h, sub_neg, sub_nonpos]
  exact ⟨(pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).symm,
    (pow_le_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).symm⟩

/-- The standard discs go to any two discs whose centres are ordered along the line of symmetry. -/
theorem carriesDiscs_similarity {m κ : ℂ} (hκ : κ ≠ 0) {u v : ℝ} (huv : u < v) :
    CarriesDiscs ((pencilDiffeo (v - u) ((u + v) / 2) (sub_pos.2 huv)).trans (similarity m κ hκ))
      (m + κ * u) (m + κ * v) (‖κ‖ * √(u ^ 2 + 3 / 4)) (‖κ‖ * √(v ^ 2 + 3 / 4)) := by
  have key : ∀ (c e : ℝ), (v - u) * e + (u + v) / 2 = c → e ^ 2 = 1 / 4 → ∀ z : ℂ,
      (m + κ * pencilMap (v - u) ((u + v) / 2) z ∈ ball (m + κ * c) (‖κ‖ * √(c ^ 2 + 3 / 4)) ↔
        z ∈ ball (e : ℂ) 1) ∧
      (m + κ * pencilMap (v - u) ((u + v) / 2) z ∈
          closedBall (m + κ * c) (‖κ‖ * √(c ^ 2 + 3 / 4)) ↔ z ∈ closedBall (e : ℂ) 1) := by
    intro c e hc he z
    have hα : 0 < v - u := sub_pos.2 huv
    have hl := pencilFactor_pos (β := (u + v) / 2) (x := z.re) hα
    have hp := power_pencilMap (β := (u + v) / 2) hα e z
    have hκ' : 0 < ‖κ‖ := norm_pos_iff.2 hκ
    have hR : 0 < √(c ^ 2 + 3 / 4) := by positivity
    have hsq := Real.sq_sqrt (show 0 ≤ c ^ 2 + 3 / 4 by positivity)
    simp only [mem_ball, mem_closedBall, dist_eq_norm]
    rw [show m + κ * pencilMap (v - u) ((u + v) / 2) z - (m + κ * c) =
      κ * (pencilMap (v - u) ((u + v) / 2) z - c) by ring, norm_mul, mul_lt_mul_iff_right₀ hκ',
      mul_le_mul_iff_right₀ hκ', (norm_sub_lt_iff hR).1, (norm_sub_lt_iff hR).2,
      (norm_sub_lt_iff one_pos).1, (norm_sub_lt_iff one_pos).2, hsq]
    rw [hc] at hp
    set w := pencilMap (v - u) ((u + v) / 2) z
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    have h1 : (w.re - c) ^ 2 + (w.im - 0) ^ 2 - (c ^ 2 + 3 / 4) =
        (v - u) * pencilFactor (v - u) ((u + v) / 2) z.re *
          ((z.re - e) ^ 2 + (z.im - 0) ^ 2 - 1 ^ 2) := by
      linear_combination hp - (v - u) * pencilFactor (v - u) ((u + v) / 2) z.re * he
    rw [h1]
    have h2 := mul_pos hα hl
    exact ⟨⟨fun h => by_contra fun h' => (mul_nonneg h2.le (not_lt.1 h')).not_gt h,
      mul_neg_of_pos_of_neg h2⟩, ⟨fun h => by_contra fun h' => (mul_pos h2 (not_le.1 h')).not_ge h,
      mul_nonpos_of_nonneg_of_nonpos h2.le⟩⟩
  refine ⟨fun z => ?_, fun z => ?_⟩
  · have := key u (-(1 / 2)) (by ring) (by norm_num) z
    push_cast at this
    exact this
  · have := key v (1 / 2) (by ring) (by norm_num) z
    push_cast at this
    exact this

/-- **Two round circles which meet in two points.**  Any two such pairs of circles are carried to
each other by a diffeomorphism of the plane; here the first pair are the circles of radius one about
`-1/2` and `1/2`. -/
theorem exists_carriesDiscs {a b : ℂ} {r s : ℝ} (h : (sphere a r ∩ sphere b s).encard = 2) :
    ∃ Φ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ, CarriesDiscs Φ a b r s := by
  obtain ⟨p, q, hpq, hset⟩ := Set.encard_eq_two.1 h
  have hp : p ∈ sphere a r ∩ sphere b s := hset ▸ mem_insert _ _
  have hq : q ∈ sphere a r ∩ sphere b s := hset ▸ mem_insert_of_mem _ rfl
  simp only [mem_inter_iff, mem_sphere, dist_eq_norm] at hp hq
  set κ : ℂ := (q - p) * I / √3
  have h3 : (√3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 three_pos).ne'
  have hκ : κ ≠ 0 := by
    simp [κ, sub_ne_zero.2 hpq.symm]
  -- the centres on the line of symmetry
  have centre : ∀ (c : ℂ) (ρ : ℝ), ‖p - c‖ = ρ → ‖q - c‖ = ρ →
      ∃ t : ℝ, c = (p + q) / 2 + κ * t ∧ ρ = ‖κ‖ * √(t ^ 2 + 3 / 4) := by
    intro c ρ h1 h2
    set τ : ℂ := (c - (p + q) / 2) / κ
    have hc : c = (p + q) / 2 + κ * τ := by
      simp only [τ]
      field_simp
      ring
    have hI : κ * ((√3 / 2 : ℝ) * I) = (p - q) / 2 := by
      simp only [κ]
      push_cast
      field_simp
      linear_combination (q - p) * I_sq
    have h1' : p - c = κ * ((√3 / 2 : ℝ) * I - τ) := by
      rw [mul_sub, hI, hc]
      ring
    have h2' : q - c = -(κ * ((√3 / 2 : ℝ) * I + τ)) := by
      rw [mul_add, hI, hc]
      ring
    have hn : ∀ z : ℂ, ‖z‖ = √(z.re ^ 2 + z.im ^ 2) := fun z => by
      rw [Complex.norm_def, Complex.normSq_apply, sq, sq]
    have h3' := Real.sqrt_pos.2 (three_pos (α := ℝ))
    have h33 := Real.sq_sqrt (zero_le_three (α := ℝ))
    have him : τ.im = 0 := by
      have h := h1.trans h2.symm
      rw [h1', h2', norm_neg, norm_mul, norm_mul, mul_right_inj' (norm_ne_zero_iff.2 hκ), hn, hn,
        Real.sqrt_inj (by positivity) (by positivity)] at h
      simp at h
      nlinarith
    refine ⟨τ.re, ?_, ?_⟩
    · rw [show (τ.re : ℂ) = τ from Complex.ext rfl (by simp [him]), ← hc]
    · rw [← h1, h1', norm_mul, hn (_ - τ)]
      congr 2
      simp [him]
      linarith
  obtain ⟨u, hu, hr⟩ := centre a r hp.1 hq.1
  obtain ⟨v, hv, hs⟩ := centre b s hp.2 hq.2
  rcases lt_trichotomy u v with huv | huv | huv
  · exact ⟨_, hu ▸ hv ▸ hr ▸ hs ▸ carriesDiscs_similarity hκ huv⟩
  · have hab : a = b := by rw [hu, hv, huv]
    have hrs : r = s := by rw [hr, hs, huv]
    have hr0 : 0 < r := hr ▸ by positivity
    have hmem : ∀ e : ℂ, ‖e‖ = 1 → a + r * e ∈ ({p, q} : Set ℂ) := fun e he => by
      rw [← hset, ← hab, ← hrs, inter_self, mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul,
        he, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hne : ∀ e e' : ℂ, e ≠ e' → a + r * e ≠ a + r * e' := fun e e' he h =>
      he (mul_left_cancel₀ (ofReal_ne_zero.2 hr0.ne') (add_left_cancel h))
    have h1 := hne 1 (-1) (by norm_num)
    have h2 := hne 1 I (fun h => by simpa using congrArg Complex.re h)
    have h3 := hne (-1) I (fun h => by simpa using congrArg Complex.im h)
    rcases hmem 1 (by simp) with e1 | e1 <;> rcases hmem (-1) (by simp) with e2 | e2 <;>
      rcases hmem I (by simp) with e3 | e3
    all_goals
      first
        | exact absurd (e1.trans e2.symm) h1
        | exact absurd (e1.trans e3.symm) h2
        | exact absurd (e2.trans e3.symm) h3
  · have := carriesDiscs_similarity (m := (p + q) / 2) (neg_ne_zero.2 hκ) (neg_lt_neg huv)
    simp only [neg_sq, norm_neg, ← hr, ← hs, ofReal_neg, neg_mul_neg, ← hu, ← hv] at this
    exact ⟨_, this⟩

end Links5
