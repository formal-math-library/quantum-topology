/-
Points of the surfaces that are swept out by moving curves.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GraphEquation
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Points of surfaces

At a point of the surface that a moving curve sweeps out, the normal plane has a frame in which the
almost complex structure is near its standard form. We find the coefficients of the linearised
equation of the surface in this frame.

## Main definitions

* `SeibergWitten.HeegaardPlug.graphLead`: the first coefficient.
* `SeibergWitten.HeegaardPlug.graphSide`: the second coefficient, divided by the first.
* `SeibergWitten.HeegaardPlug.IsGraphPoint`: the properties of the normal plane.
-/

open Complex Set
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The first coefficient of the linearised equation. -/
def graphLead (σ : ℝ) (v x : ℂ) : ℂ := 1 - σ * (conj v * x).re * I

/-- The second coefficient of the linearised equation, divided by the first. -/
def graphSide (σ u : ℝ) (v x : ℂ) : ℂ :=
  σ * (1 + σ * (conj v * x).re * I) / (u - σ * (conj v * x).im : ℝ)

/-- At a point of the surface, whose slopes are `x` and `y`, the normal plane has a frame in which
the almost complex structure is near its standard form. -/
structure IsGraphPoint (C σ u : ℝ) (v x y : ℂ) : Prop where
  mem : u ∈ Icc (15 / 16) 1
  norm_mul_le : ‖v‖ * ‖x‖ ≤ 1 / 64
  norm_shear_le : ‖graphShear σ u v x‖ ≤ 1 / 2
  norm_speed_le : ‖x‖ ≤ C
  norm_slope_le : ‖y‖ ≤ C
  turn_frame (b : ℂ) : graphTurn σ u v x y (graphFrame u (graphShear σ u v x) b) =
    graphFrame u (graphShear σ u v x) (I * b)
  im_eq : (conj v * y).im = -σ * (conj v * x).re
  re_eq : u + (conj v * y).re = (1 + (conj v * x).re ^ 2) / (u - σ * (conj v * x).im)

variable {C σ u c : ℝ} {ν v x y : ℂ}

/-- Points in the page. -/
theorem isGraphPoint_zero (σ : ℝ) (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C) : IsGraphPoint C σ 1 0 x y where
  mem := by norm_num
  norm_mul_le := by simp
  norm_shear_le := by simp [graphShear]
  norm_speed_le := hx
  norm_slope_le := hy
  turn_frame b := by
    apply Complex.ext <;> simp [graphTurn, graphShear, graphFrame_apply]
  im_eq := by simp
  re_eq := by simp

theorem isGraphPoint_graphSlope (hσ : |σ| = 1) (hu : u ∈ Icc (15 / 16) 1) (hv : ‖v‖ ^ 2 + u ^ 2 = 1)
    (hvx : ‖v‖ * ‖x‖ ≤ 1 / 64) (hζ : ‖graphShear σ u v x‖ ≤ 1 / 2) (hx : ‖x‖ ≤ C)
    (hy : ‖graphSlope σ u v x‖ ≤ C) (h : u - σ * (conj v * x).im ≠ 0) :
    IsGraphPoint C σ u v x (graphSlope σ u v x) where
  mem := hu
  norm_mul_le := hvx
  norm_shear_le := hζ
  norm_speed_le := hx
  norm_slope_le := hy
  turn_frame := graphTurn_graphFrame hσ (by linarith [hu.1]) hv h
  im_eq := im_conj_mul_graphSlope σ u v x
  re_eq := add_re_conj_mul_graphSlope hσ hv h

namespace IsGraphPoint

variable (H : IsGraphPoint C σ u v x y)

include H

theorem mono {C' : ℝ} (h : C ≤ C') : IsGraphPoint C' σ u v x y :=
  { H with
    norm_speed_le := H.norm_speed_le.trans h
    norm_slope_le := H.norm_slope_le.trans h }

theorem abs_le (hσ : |σ| = 1) :
    |σ * (conj v * x).re| ≤ 1 / 64 ∧ |σ * (conj v * x).im| ≤ 1 / 64 := by
  have h : ‖conj v * x‖ ≤ 1 / 64 := by simpa using H.norm_mul_le
  rw [abs_mul, abs_mul, hσ, one_mul, one_mul]
  exact ⟨(abs_re_le_norm _).trans h, (abs_im_le_norm _).trans h⟩

theorem norm_graphLead_sub_le (hσ : |σ| = 1) : ‖graphLead σ v x - 1‖ ≤ 1 / 8 := by
  have h : ‖graphLead σ v x - 1‖ = |σ * (conj v * x).re| := by
    rw [graphLead, sub_sub_cancel_left, norm_neg, norm_mul, norm_I, mul_one, ← ofReal_mul,
      norm_real, Real.norm_eq_abs]
  rw [h]
  linarith [(H.abs_le hσ).1]

theorem sub_mem (hσ : |σ| = 1) : u - σ * (conj v * x).im ∈ Icc (9 / 10) (11 / 10) := by
  have h := _root_.abs_le.1 (H.abs_le hσ).2
  constructor <;> linarith [H.mem.1, H.mem.2]

theorem norm_graphSide_sub_le (hσ : |σ| = 1) : ‖graphSide σ u v x - σ‖ ≤ 1 / 8 := by
  obtain ⟨h1, h2⟩ := H.abs_le hσ
  obtain ⟨h3, h4⟩ := H.sub_mem hσ
  have h5 := _root_.abs_le.1 h2
  have hg : ((u - σ * (conj v * x).im : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have h6 : graphSide σ u v x - σ = σ * ((1 - (u - σ * (conj v * x).im) : ℝ) +
      (σ * (conj v * x).re : ℝ) * I) / (u - σ * (conj v * x).im : ℝ) := by
    rw [graphSide]
    field_simp
    push_cast
    ring
  have h7 : |1 - (u - σ * (conj v * x).im)| ≤ 1 / 16 + 1 / 64 := by
    rw [_root_.abs_le]
    constructor <;> linarith [H.mem.1, H.mem.2]
  rw [h6, norm_div, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, hσ, one_mul,
    abs_of_pos (by linarith : 0 < u - σ * (conj v * x).im), div_le_iff₀ (by linarith)]
  refine (norm_add_le_of_le ((norm_real _).trans_le h7) (r₂ := 1 / 64) ?_).trans (by linarith)
  rwa [norm_mul, norm_I, mul_one, norm_real]

theorem norm_graphFrame_le (b : ℂ) : ‖graphFrame u (graphShear σ u v x) b‖ ≤ 4 * ‖b‖ := by
  have h1 : |u⁻¹| ≤ 2 := by
    rw [abs_inv, abs_of_pos (by linarith [H.mem.1] : 0 < u)]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith [H.mem.1])
  have h2 : ‖I + graphShear σ u v x‖ ≤ 1 + 1 / 2 := norm_add_le_of_le norm_I.le H.norm_shear_le
  rw [graphFrame_apply, ← ofReal_inv]
  refine (norm_add_le_of_le (norm_mul_le_of_le ((norm_real _).trans_le (abs_re_le_norm b))
    ((norm_real _).trans_le h1)) (norm_mul_le_of_le ((norm_real _).trans_le (abs_im_le_norm b))
      h2)).trans ?_
  linarith [norm_nonneg b]

theorem graphCoord_graphFrame' (b : ℂ) : graphCoord u (graphShear σ u v x)
    (graphFrame u (graphShear σ u v x) b) = b :=
  graphCoord_graphFrame (by linarith [H.mem.1])
    (by linarith [neg_le_of_abs_le ((abs_im_le_norm _).trans H.norm_shear_le)]) b

theorem graphFrame_graphCoord' (b : ℂ) : graphFrame u (graphShear σ u v x)
    (graphCoord u (graphShear σ u v x) b) = b :=
  graphFrame_graphCoord (by linarith [H.mem.1])
    (by linarith [neg_le_of_abs_le ((abs_im_le_norm _).trans H.norm_shear_le)]) b

variable {ξ' : ℂ →L[ℝ] ℂ} {J : ℂ × ℂ →L[ℝ] ℂ × ℂ}

/-- The coefficients of the linearised equation. -/
theorem lineTurn_lead (hσ : |σ| = 1) (hν : 0 < ν.im) (hc : c ≠ 0)
    (hξ : ∀ a, ξ' a = turnFrame ν (c * (a.im * x - a.re * y)))
    (hJ : ∀ a, J a = let y := lineTurn σ ν (turnFrame ν v, u) (c * a.1, a.2); (y.1 / c, y.2))
    (b : ℂ) : let E := turnFrame ν ∘L graphFrame u (graphShear σ u v x)
    E (graphLead σ v x * (I * b)) = (J (0, E b)).2 - ξ' (J (0, E b)).1 -
        (J (1, ξ' 1)).1.re • E b ∧
      graphLead σ v x * (graphSide σ u v x * b) = -(J (1, ξ' 1)).1.im • b := by
  have h1 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have h2 := lineTurn_normal hν hc hξ hJ (graphFrame u (graphShear σ u v x) b)
  have h3 := lineTurn_tangent hν hc hξ hJ
  intro E
  have h4 (b : ℂ) : E b = turnFrame ν (graphFrame u (graphShear σ u v x) b) := rfl
  rw [h3, h4 b, h2, H.turn_frame, H.im_eq, H.re_eq]
  constructor
  · rw [h4, ← map_smul, ← map_smul, ← map_sub, ← map_sub, graphLead]
    congr 2
    apply Complex.ext <;> simp
  · have hg : ((u - σ * (conj v * x).im : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (by linarith [(H.sub_mem hσ).1])
    have h5 : graphLead σ v x * (1 + σ * (conj v * x).re * I) = (1 + (conj v * x).re ^ 2 : ℝ) := by
      have h6 : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast h1
      rw [graphLead]
      push_cast
      linear_combination (conj v * x).re ^ 2 * h6 - (σ * (conj v * x).re : ℂ) ^ 2 * I_sq
    rw [graphSide, real_smul]
    push_cast at h5 hg ⊢
    field_simp
    linear_combination σ * h5 * b

theorem le_turnSq (hν : 0 < ν.im) (hC : 1 ≤ C) (hc : |c| ≤ 1)
    (hξ : ∀ a, ξ' a = turnFrame ν (c * (a.im * x - a.re * y))) (a b : ℂ) :
    let E := turnFrame ν ∘L graphFrame u (graphShear σ u v x)
    let l := ‖a‖ ^ 2 + turnSq ν (ξ' a + E b, 0)
    ‖(a, b)‖ ^ 2 ≤ 200 * C ^ 2 * l ∧ l ≤ 200 * C ^ 2 * ‖(a, b)‖ ^ 2 := by
  intro E l
  set w := c * (a.im * x - a.re * y) + graphFrame u (graphShear σ u v x) b with hw
  have h1 : l = ‖a‖ ^ 2 + ‖w‖ ^ 2 := by
    have h2 : ξ' a + E b = turnFrame ν w := by
      rw [hξ, hw, map_add]
      rfl
    simp only [l, h2, turnSq_turnFrame hν]
    ring
  have h2 : ‖c * (a.im * x - a.re * y)‖ ≤ 2 * C * ‖a‖ := by
    refine (norm_mul_le_of_le ((norm_real _).trans_le hc) (norm_sub_le_of_le (norm_mul_le_of_le
      ((norm_real _).trans_le (abs_im_le_norm a)) H.norm_speed_le) (norm_mul_le_of_le
        ((norm_real _).trans_le (abs_re_le_norm a)) H.norm_slope_le))).trans_eq (by ring)
  have h3 : ‖w‖ ≤ 2 * C * ‖a‖ + 4 * ‖b‖ := norm_add_le_of_le h2 (H.norm_graphFrame_le b)
  have h4 : ‖b‖ ≤ 4 * (‖w‖ + 2 * C * ‖a‖) := by
    have h5 := norm_graphCoord_le (u := u) (by rw [abs_of_pos] <;> linarith [H.mem.1, H.mem.2])
      H.norm_shear_le (graphFrame u (graphShear σ u v x) b)
    rw [H.graphCoord_graphFrame'] at h5
    refine h5.trans ?_
    gcongr
    have h6 : graphFrame u (graphShear σ u v x) b = w - c * (a.im * x - a.re * y) := by
      rw [hw]
      ring
    rw [h6]
    exact norm_sub_le_of_le le_rfl h2
  have h8 : ‖a‖ ≤ ‖(a, b)‖ := norm_fst_le (a, b)
  have h9 : ‖b‖ ≤ ‖(a, b)‖ := norm_snd_le (a, b)
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  rw [h1]
  constructor
  · have h10 : ‖(a, b)‖ ^ 2 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      rw [Prod.norm_def]
      obtain h | h := max_cases ‖a‖ ‖b‖ <;> rw [h.1] <;> nlinarith
    have h11 : ‖b‖ ^ 2 ≤ 32 * ‖w‖ ^ 2 + 128 * C ^ 2 * ‖a‖ ^ 2 := by
      calc _ ≤ (4 * (‖w‖ + 2 * C * ‖a‖)) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (‖w‖ - 2 * C * ‖a‖)]
    nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖w‖]
  · have h10 : ‖w‖ ^ 2 ≤ (2 * C * ‖(a, b)‖ + 4 * ‖(a, b)‖) ^ 2 := by
      gcongr
      exact h3.trans (by gcongr)
    have h11 : ‖a‖ ^ 2 ≤ ‖(a, b)‖ ^ 2 := by gcongr
    nlinarith [sq_nonneg ‖(a, b)‖, norm_nonneg (a, b)]

/-- The term of order zero in the linearised equation is near that of a wall, for the vectors `b` of
the frame. -/
theorem norm_sub_wall_le {S F T μ m c' u' u₂ : ℝ} {ζ₁ ζ₂ g g₂ : ℂ} {t : ℂ → ℂ} {b : ℂ}
    (hσ : |σ| = 1) (hS : 1 ≤ S) (hF : 0 ≤ F) (hFS : 22 * F + T ≤ S) (hμ : 0 < μ)
    (hy : y = graphSlope σ u v x)
    (hv : ‖v‖ ^ 2 + u ^ 2 = 1) (hζ : ‖graphShear σ u v x‖ ≤ S * μ) (hvx : ‖v‖ * ‖x‖ ≤ S * μ)
    (hg : ‖g‖ ≤ S / μ) (hu' : |u'| ≤ S / μ) (hζ₁ : ‖ζ₁‖ ≤ S) (hgu : |g.re * (u - 1)| ≤ S)
    (hg₂ : ‖g₂‖ ≤ F) (hu₂ : |u₂| ≤ F) (hζ₂ : ‖ζ₂‖ ≤ F)
    (ht : ∀ b, b = 1 ∨ b = I → ‖t b + (b.im * (u' / u ^ 2) : ℝ)‖ ≤ T)
    (hm : |m - (g.im / 2 + u' / u)| ≤ S) (hc' : |2 * c' - g.re| ≤ S) (hb : b = 1 ∨ b = I) :
    ‖(graphLead σ v x)⁻¹ * graphCoord u (graphShear σ u v x) (graphTurn σ u v x y
      (graphRate u u' (graphShear σ u v x) ζ₁ g b) - (conj v * y).im *
        graphRate u u' (graphShear σ u v x) ζ₁ g b + σ * (u + (conj v * y).re) *
          graphRate u u₂ (graphShear σ u v x) ζ₂ g₂ b + t b) -
        (c' * (b - conj b) - m * I * conj b)‖ ≤ 20 * S ^ 2 := by
  set ζ := graphShear σ u v x
  set Θ : ℂ → ℂ := fun b => σ * (u + (conj v * y).re) * graphRate u u₂ ζ ζ₂ g₂ b + t b with hΘ
  have h1 : |u + (conj v * y).re| ≤ 2 := by
    obtain ⟨h2, -⟩ := H.sub_mem hσ
    have h3 := (H.abs_le hσ).1
    rw [abs_mul, hσ, one_mul] at h3
    rw [H.re_eq, abs_of_pos (by positivity), div_le_iff₀ (by linarith), ← sq_abs]
    nlinarith [abs_nonneg (conj v * x).re]
  have h2 (b : ℂ) (hb : b = 1 ∨ b = I) : ‖Θ b + (b.im * (u' / u ^ 2) : ℝ)‖ ≤ S := by
    have hb' : ‖b‖ = 1 := by obtain rfl | rfl := hb <;> simp
    have h3 : ‖frameRate g₂ (graphFrame u ζ b)‖ ≤ 2 * F * (4 * 1) :=
      (norm_frameRate_le _ _).trans (by
        gcongr
        exact hb' ▸ H.norm_graphFrame_le b)
    have h4 : |u₂ / u ^ 2| ≤ 2 * F := by
      have h5 : 1 / 2 ≤ u ^ 2 :=
        (by norm_num : (1 / 2 : ℝ) ≤ (15 / 16) ^ 2).trans (pow_le_pow_left₀ (by norm_num) H.mem.1 2)
      rw [abs_div, abs_of_pos (by linarith : 0 < u ^ 2), div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ 2 * F)]
    have h5 : ‖graphRate u u₂ ζ ζ₂ g₂ b‖ ≤ 11 * F := by
      refine (norm_add_le_of_le h3 (norm_sub_le_of_le (norm_mul_le_of_le ((norm_real _).trans_le
        ((abs_im_le_norm b).trans hb'.le)) hζ₂) (norm_mul_le_of_le ((norm_real _).trans_le
          ((abs_re_le_norm b).trans hb'.le)) ((norm_real _).trans_le h4)))).trans_eq (by ring)
    have h6 : ‖σ * (u + (conj v * y).re) * graphRate u u₂ ζ ζ₂ g₂ b‖ ≤ 1 * 2 * (11 * F) := by
      refine norm_mul_le_of_le (norm_mul_le_of_le ((norm_real _).trans_le hσ.le) ?_) h5
      rw [← ofReal_add]
      exact (norm_real _).trans_le h1
    rw [hΘ, add_assoc]
    exact (norm_add_le_of_le h6 (ht b hb)).trans (by linarith)
  set θ : ℂ →L[ℝ] ℂ := reCLM.smulRight (Θ 1) + imCLM.smulRight (Θ I)
  have h3 : θ 1 = Θ 1 := by simp [θ]
  have h4 : θ I = Θ I := by simp [θ]
  have h5 : θ b = Θ b := by obtain rfl | rfl := hb; exacts [h3, h4]
  have h6 : |(conj v * y).im| ≤ S * μ := by
    rw [H.im_eq, abs_mul, abs_neg, hσ, one_mul]
    exact (abs_re_le_norm _).trans (by simpa using hvx)
  have h7 := norm_graph_sub_le (θ := θ) hσ ⟨by linarith [H.mem.1], H.mem.2⟩ hv
    (by linarith [(H.sub_mem hσ).1]) hμ hS rfl H.norm_shear_le hζ h6 hg hu' hζ₁ hgu
      (by simpa [h3] using h2 1 (.inl rfl)) (by simpa [h4] using h2 I (.inr rfl)) hm hc' b
  have hb' : ‖b‖ = 1 := by obtain rfl | rfl := hb <;> simp
  have h8 : graphLead σ v x = 1 + (conj v * y).im * I := by
    rw [graphLead, H.im_eq]
    push_cast
    ring
  rw [← hy, h5, hb', mul_one] at h7
  rw [h8, add_assoc]
  exact h7

end IsGraphPoint

section Smooth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Set F} {n v x y : F → ℂ}
  {u : F → ℝ}

theorem contDiffOn_graphSide (hσ : |σ| = 1) (hu : ContDiffOn ℝ ∞ u O) (hv : ContDiffOn ℝ ∞ v O)
    (hx : ContDiffOn ℝ ∞ x O) (h : ∀ z ∈ O, IsGraphPoint C σ (u z) (v z) (x z) (y z)) :
    ContDiffOn ℝ ∞ (fun z => graphLead σ (v z) (x z)) O ∧
      ContDiffOn ℝ ∞ (fun z => graphSide σ (u z) (v z) (x z)) O := by
  have h1 : ContDiffOn ℝ ∞ (fun z => conj (v z) * x z) O :=
    (conjCLE.contDiff.comp_contDiffOn hv).mul hx
  have h2 : ContDiffOn ℝ ∞ (fun z => σ * (conj (v z) * x z).re * I) O :=
    (contDiffOn_const.mul (ofRealCLM.contDiff.comp_contDiffOn
      (reCLM.contDiff.comp_contDiffOn h1))).mul contDiffOn_const
  have h3 : ContDiffOn ℝ ∞ (fun z => ((u z - σ * (conj (v z) * x z).im : ℝ) : ℂ)) O :=
    ofRealCLM.contDiff.comp_contDiffOn (hu.sub (contDiffOn_const.mul
      (imCLM.contDiff.comp_contDiffOn h1)))
  refine ⟨contDiffOn_const.sub h2, ?_⟩
  simp only [graphSide, div_eq_mul_inv]
  exact (contDiffOn_const.mul (contDiffOn_const.add h2)).mul (h3.inv fun z hz =>
    ofReal_ne_zero.2 (by linarith [((h z hz).sub_mem hσ).1]))

theorem contDiffOn_graphShear (hσ : |σ| = 1) (hu : ContDiffOn ℝ ∞ u O) (hv : ContDiffOn ℝ ∞ v O)
    (hx : ContDiffOn ℝ ∞ x O) (h : ∀ z ∈ O, IsGraphPoint C σ (u z) (v z) (x z) (y z)) :
    ContDiffOn ℝ ∞ (fun z => graphShear σ (u z) (v z) (x z)) O := by
  have h1 : ContDiffOn ℝ ∞ (fun z => conj (v z) * x z) O :=
    (conjCLE.contDiff.comp_contDiffOn hv).mul hx
  have h2 : ContDiffOn ℝ ∞ (fun z => u z - σ * (conj (v z) * x z).im) O :=
    hu.sub (contDiffOn_const.mul (imCLM.contDiff.comp_contDiffOn h1))
  have h3 : ContDiffOn ℝ ∞ (fun z => graphScale σ (u z) (v z) (x z)) O :=
    (contDiffOn_const.add (ContDiffOn.norm_sq ℝ hx)).div h2 fun z hz => by
      linarith [((h z hz).sub_mem hσ).1]
  have h4 : ContDiffOn ℝ ∞ (fun z => (u z : ℂ)) O := ofRealCLM.contDiff.comp_contDiffOn hu
  have h5 : ContDiffOn ℝ ∞ (fun z => ((v z).im : ℂ)) O :=
    ofRealCLM.contDiff.comp_contDiffOn (imCLM.contDiff.comp_contDiffOn hv)
  simp only [graphShear, div_eq_mul_inv]
  exact ((((ofRealCLM.contDiff.comp_contDiffOn h3).mul h5).mul hv).sub
    (contDiffOn_const.mul (hv.mul hx))).mul (h4.inv fun z hz =>
      ofReal_ne_zero.2 (by linarith [(h z hz).mem.1]))

theorem contDiffOn_graphFrame (hσ : |σ| = 1) (hn : ContDiffOn ℝ ∞ n O) (hu : ContDiffOn ℝ ∞ u O)
    (hv : ContDiffOn ℝ ∞ v O) (hx : ContDiffOn ℝ ∞ x O) (hn0 : ∀ z ∈ O, 0 < (n z).im)
    (h : ∀ z ∈ O, IsGraphPoint C σ (u z) (v z) (x z) (y z)) :
    ContDiffOn ℝ ∞ (fun z => turnFrame (n z) ∘L graphFrame (u z) (graphShear σ (u z) (v z) (x z)))
      O ∧ ContDiffOn ℝ ∞
        (fun z => graphCoord (u z) (graphShear σ (u z) (v z) (x z)) ∘L turnCoord (n z))
        O := by
  have h1 := contDiffOn_graphShear hσ hu hv hx h
  have h2 : ContDiffOn ℝ ∞ (fun z => (u z : ℂ)) O := ofRealCLM.contDiff.comp_contDiffOn hu
  constructor
  · refine (contDiffOn_turnFrame.comp hn hn0).clm_comp (contDiffOn_clm_apply.2 fun b => ?_)
    simp only [graphFrame_apply]
    exact (contDiffOn_const.mul (h2.inv fun z hz => ofReal_ne_zero.2 (by
      linarith [(h z hz).mem.1]))).add (contDiffOn_const.mul (contDiffOn_const.add h1))
  · refine ContDiffOn.clm_comp (contDiffOn_clm_apply.2 fun b => ?_)
      (contDiffOn_turnCoord.comp hn hn0)
    have h3 : ContDiffOn ℝ ∞ (fun z => 1 + (graphShear σ (u z) (v z) (x z)).im) O :=
      contDiffOn_const.add (imCLM.contDiff.comp_contDiffOn h1)
    have h4 (z : F) (hz : z ∈ O) : 1 + (graphShear σ (u z) (v z) (x z)).im ≠ 0 := by
      linarith [neg_le_of_abs_le ((abs_im_le_norm _).trans (h z hz).norm_shear_le)]
    have h5 : ContDiffOn ℝ ∞ (fun z => equivRealProdCLM.symm (u z * (b.re - b.im *
        (graphShear σ (u z) (v z) (x z)).re / (1 + (graphShear σ (u z) (v z) (x z)).im)),
        b.im / (1 + (graphShear σ (u z) (v z) (x z)).im))) O :=
      equivRealProdCLM.symm.contDiff.comp_contDiffOn ((hu.mul (contDiffOn_const.sub
        ((contDiffOn_const.mul (reCLM.contDiff.comp_contDiffOn h1)).div h3 h4))).prodMk
          (contDiffOn_const.div h3 h4))
    exact h5.congr fun z hz => by
      rw [graphCoord_apply]
      apply Complex.ext <;> simp

end Smooth

end SeibergWitten.HeegaardPlug
