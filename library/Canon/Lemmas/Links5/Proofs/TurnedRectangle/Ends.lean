/-
The four ends of a rectangle under the turn, in their own coordinates.
-/
import Canon.Lemmas.FloerApplications.Signs.Dual.Turn
import Canon.Lemmas.Links5.Proofs.PuncturedStrip.MovedCoordinate
import Canon.Lemmas.Links5.Proofs.TurnedRectangle.Basic

/-!
# The ends of a rectangle under the turn

Each of the four ends of the strip of a rectangle has a coordinate in the strip that tends to
`t → -∞` there.  The turn carries the ends of the strip of height `k` cyclically to those of the
strip of the dual height, and between their coordinates it is an affine map of the half plane: a
translation of the strip up to a term that decays with all derivatives.

## Main definitions

* `Links5.affineCoordinate`: an affine map of the half plane in the coordinate of the strip.
* `Links5.endPoint`, `Links5.endFactor`: the coordinates of the four ends and their derivatives.

## Main results

* `Links5.endLimit_comp_affineCoordinate`: functions with a limit.
* `Links5.exists_turnPoint_endPoint`: **the turn at the four ends**.
-/

open Set Complex FloerTheory.RectangleSigns
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding rectangleStrip
open FloerAnalysis.Orientation (EndLimit)
open FloerAnalysis.Punctured (puncturedStrip)
open FloerAnalysis.StripTurn (turn turn_mem_strip_iff)
open FarFloer.Signs (turn_fst turn_snd eq_of_halfPlanePoint_eq cornerPoint_mem)
open FarFloer.ContactIndependence (halfPlanePoint cornerPoint cornerDerivative norm_halfPlanePoint
  halfPlanePoint_cornerPoint)
open scoped Real ContDiff

noncomputable section

namespace Links5

variable {k h α β : ℝ} {p q : ℝ × ℝ}

/-! ### Affine maps of the half plane -/

/-- The point whose point in the half plane is that of `q` under `w ↦ α w + β`. -/
def affineCoordinate (α β : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  movedCoordinate (β / α) q + (0, -(Real.log α / π))

/-- Translations of the strip are multiplications of the half plane. -/
theorem halfPlanePoint_add_time (p : ℝ × ℝ) (c : ℝ) :
    halfPlanePoint (p + (0, c)) = (Real.exp (-(π * c)) : ℂ) * halfPlanePoint p := by
  rw [halfPlanePoint, halfPlanePoint, ofReal_exp, ← Complex.exp_add]
  congr 1
  simp
  linear_combination (π * c : ℂ) * I_sq

/-- The half plane point of the new coordinate. -/
theorem halfPlanePoint_affineCoordinate (hα : 0 < α)
    (hq : 1 + (β / α : ℝ) * (halfPlanePoint q)⁻¹ ≠ 0) :
    halfPlanePoint (affineCoordinate α β q) = α * halfPlanePoint q + β := by
  rw [affineCoordinate, halfPlanePoint_add_time, halfPlanePoint_movedCoordinate hq]
  rw [show -(π * -(Real.log α / π)) = Real.log α by field_simp, Real.exp_log hα]
  have : (α : ℂ) ≠ 0 := ofReal_ne_zero.2 hα.ne'
  push_cast
  field_simp

/-- **Functions with a limit** have it in the new coordinate. -/
theorem endLimit_comp_affineCoordinate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {l : ℝ → F} (hf : EndLimit f l (-1)) (α β : ℝ) :
    EndLimit (f ∘ affineCoordinate α β) l (-1) := by
  obtain ⟨T, -, hT⟩ := exists_norm_mul_inv_halfPlanePoint_le (β / α)
  have := hf.comp_near (η := 1) (σ := -1) (endLimit_movedCoordinate_sub (β / α))
    (v := (0, -(Real.log α / π))) (fun s hs => by simpa using hs) (T₀ := T)
    (Φ := affineCoordinate α β) fun q hq ht => ⟨by simp [affineCoordinate]; abel, ?_⟩
  · simpa using this
  · have hm := movedCoordinate_mem_strip hq (hT q (by simpa using neg_le_neg ht))
    exact ⟨by simpa [affineCoordinate] using hm.1, mem_univ _⟩

/-- Far down the half plane points are large. -/
theorem exists_lt_norm_halfPlanePoint (M : ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ q : ℝ × ℝ, q.2 ≤ -T → M < ‖halfPlanePoint q‖ := by
  refine ⟨|M| + 1, by positivity, fun q hq => ?_⟩
  rw [norm_halfPlanePoint]
  refine lt_of_lt_of_le ?_ (Real.add_one_le_exp _)
  nlinarith [Real.two_le_pi, abs_nonneg M, le_abs_self M]

/-- **The new coordinate** of a point far down is in the lower half of the strip. -/
theorem affineCoordinate_mem (hα : 0 < α) (hq : q ∈ strip)
    (h : max (2 * |β / α|) ((|β| + 1) / α) < ‖halfPlanePoint q‖) :
    affineCoordinate α β q ∈ strip ∧ (affineCoordinate α β q).2 < 0 ∧
      halfPlanePoint (affineCoordinate α β q) = α * halfPlanePoint q + β := by
  obtain ⟨h1, h2⟩ := max_lt_iff.1 h
  have h0 : 0 < ‖halfPlanePoint q‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have hs : ‖((β / α : ℝ) : ℂ) * (halfPlanePoint q)⁻¹‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_inv, norm_real, Real.norm_eq_abs, ← div_eq_mul_inv, div_le_iff₀ h0]
    linarith
  have he := halfPlanePoint_affineCoordinate (β := β) hα
    (FarFloer.Signs.re_im_log_one_add hs).1
  refine ⟨⟨by simpa [affineCoordinate] using (movedCoordinate_mem_strip hq hs).1, mem_univ _⟩,
    ?_, he⟩
  have h3 : 1 < ‖halfPlanePoint (affineCoordinate α β q)‖ := by
    rw [he]
    refine lt_of_lt_of_le ?_ (norm_sub_le_norm_add _ _)
    rw [norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hα]
    rw [div_lt_iff₀ hα] at h2
    linarith
  rw [norm_halfPlanePoint, Real.one_lt_exp_iff] at h3
  nlinarith [Real.pi_pos]

/-! ### The ends -/

/-- The points of the four ends of the rectangle of height `h`, each with the coordinate in the
strip that tends to `t → -∞`. -/
def endPoint (h : ℝ) : Fin 4 → ℝ × ℝ → ℝ × ℝ :=
  ![id, puncturePoint 0, puncturePoint h, turn]

/-- The derivatives of the points in these coordinates. -/
def endFactor : Fin 4 → ℝ × ℝ → ℂ :=
  ![fun _ => 1, cornerDerivative, cornerDerivative, fun _ => -1]

/-- The half plane points at a puncture. -/
theorem halfPlanePoint_puncturePoint (c : ℝ) (hq : q.2 < 0) :
    halfPlanePoint (puncturePoint c q) =
      (Real.exp (-(π * c)) : ℂ) * ((halfPlanePoint q - 1) / (halfPlanePoint q + 1)) := by
  rw [← halfPlanePoint_cornerPoint hq, ← halfPlanePoint_add_time, puncturePoint, moveTime_eq_add,
    neg_neg]

/-- The half plane points at the upper end. -/
theorem halfPlanePoint_turn (q : ℝ × ℝ) : halfPlanePoint (turn q) = -(halfPlanePoint q)⁻¹ := by
  rw [halfPlanePoint, halfPlanePoint, ← Complex.exp_neg, ← neg_one_mul, ← exp_pi_mul_I,
    ← Complex.exp_add, turn_fst, turn_snd]
  congr 1
  push_cast
  ring

/-- The points of the ends are in the strip. -/
theorem endPoint_mem_strip (h : ℝ) (hq : q ∈ strip) (h0 : q.2 < 0) (j : Fin 4) :
    endPoint h j q ∈ strip := by
  have hpunct : ∀ c, puncturePoint c q ∈ strip := fun c =>
    moveTime_mem_strip.2 (cornerPoint_mem hq h0).1.1
  fin_cases j
  exacts [hq, hpunct 0, hpunct h, turn_mem_strip_iff.2 hq]

/-- Far down in its coordinate the points of an end are on the rectangle. -/
theorem exists_endPoint_mem (h : ℝ) (j : Fin 4) : ∃ T : ℝ, 0 < T ∧ ∀ q ∈ strip, q.2 ≤ -T →
    endPoint h j q ∈ puncturedStrip ({0, h} : Finset ℝ) := by
  have hfar : ∀ p ∈ strip, |h| < |p.2| → p ∈ puncturedStrip ({0, h} : Finset ℝ) := fun p hp ht => by
    rw [← rectangleStrip_eq]
    refine ⟨hp, ?_⟩
    rintro (rfl | rfl)
    · exact absurd ht (by simp)
    · exact lt_irrefl _ ht
  have hpunct : ∀ c, ∃ T : ℝ, 0 < T ∧ ∀ q ∈ strip, q.2 ≤ -T →
      puncturePoint c q ∈ puncturedStrip ({0, h} : Finset ℝ) := fun c =>
    let ⟨T, hT, hT0⟩ := ((eventually_puncturePoint_mem {0, h} c).and
      (Filter.eventually_gt_atTop 0)).exists
    ⟨T, hT0, hT⟩
  have habs : ∀ q : ℝ × ℝ, q.2 ≤ -(|h| + 1) → |h| < |q.2| := fun q hq => by
    linarith [neg_le_abs q.2]
  fin_cases j
  · exact ⟨|h| + 1, by positivity, fun q hq ht => hfar q hq (habs q ht)⟩
  · exact hpunct 0
  · exact hpunct h
  · exact ⟨|h| + 1, by positivity, fun q hq ht => hfar (turn q) (turn_mem_strip_iff.2 hq)
      (by rw [turn_snd, abs_neg]; exact habs q ht)⟩

/-- **The turn at the four ends.**  Between the coordinates of an end and of the next one it is an
affine map of the half plane. -/
theorem exists_turnPoint_endPoint (hk : 0 < k) (j : Fin 4) : ∃ α β T : ℝ, 0 < α ∧ 0 < T ∧
    ∀ q ∈ strip, q.2 ≤ -T →
      turnPoint k (endPoint k j q) = endPoint (dualHeight k) (j + 1) (affineCoordinate α β q) ∧
      turnDeriv k (equivRealProdCLM.symm (endPoint k j q)) * endFactor j q =
        endFactor (j + 1) (affineCoordinate α β q) *
          (1 + (β / α : ℝ) * (halfPlanePoint q)⁻¹)⁻¹ := by
  set a := Real.exp (-(π * k)) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have hb0 : 0 < 1 - a := sub_pos.2 (exp_neg_pi_mul_lt_one hk)
  have hb : Real.exp (-(π * dualHeight k)) = 1 - a := exp_neg_dualHeight hk
  -- it is enough to compare the half plane points and the derivatives there
  have key : ∀ α β M : ℝ, 0 < α → (∀ q : ℝ × ℝ, q.2 < 0 → M < ‖halfPlanePoint q‖ →
      (affineCoordinate α β q).2 < 0 →
      halfPlanePoint (affineCoordinate α β q) = α * halfPlanePoint q + β →
      1 - (a : ℂ) / halfPlanePoint (endPoint k j q) =
        halfPlanePoint (endPoint (dualHeight k) (j + 1) (affineCoordinate α β q)) ∧
      (a : ℂ) / (halfPlanePoint (endPoint k j q) - a) * endFactor j q =
        endFactor (j + 1) (affineCoordinate α β q) *
          (1 + (β / α : ℝ) * (halfPlanePoint q)⁻¹)⁻¹) →
      ∃ α β T : ℝ, 0 < α ∧ 0 < T ∧ ∀ q ∈ strip, q.2 ≤ -T →
        turnPoint k (endPoint k j q) = endPoint (dualHeight k) (j + 1) (affineCoordinate α β q) ∧
        turnDeriv k (equivRealProdCLM.symm (endPoint k j q)) * endFactor j q =
          endFactor (j + 1) (affineCoordinate α β q) *
            (1 + (β / α : ℝ) * (halfPlanePoint q)⁻¹)⁻¹ := by
    intro α β M hα h
    obtain ⟨T₁, hT₁, h₁⟩ := exists_endPoint_mem k j
    obtain ⟨T₂, hT₂, h₂⟩ := exists_lt_norm_halfPlanePoint
      (max M (max (2 * |β / α|) ((|β| + 1) / α)))
    refine ⟨α, β, max T₁ T₂, hα, lt_max_of_lt_left hT₁, fun q hq ht => ?_⟩
    have hp := h₁ q hq (ht.trans (neg_le_neg (le_max_left _ _)))
    have hn := h₂ q (ht.trans (neg_le_neg (le_max_right _ _)))
    obtain ⟨hs, h0, he⟩ := affineCoordinate_mem hα hq ((le_max_right _ _).trans_lt hn)
    have hq0 : q.2 < 0 := by linarith [le_max_left T₁ T₂]
    obtain ⟨e₁, e₂⟩ := h q hq0 ((le_max_left _ _).trans_lt hn) h0 he
    have hstrip := endPoint_mem_strip (dualHeight k) hs h0 (j + 1)
    constructor
    · refine eq_of_halfPlanePoint_eq ?_ ?_
      · rw [← e₁, ← FarFloer.Signs.cornerExp_zero, ← FarFloer.Signs.cornerExp_zero, turnPoint,
          cornerExp_zero_holoMap_turnStrip hp]
      · have h3 := (mapsTo_turnStrip_puncturedStrip hk hp).1.1
        have h4 := hstrip.1
        rw [abs_lt, turnPoint]
        constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    · rw [← e₂, turnDeriv_eq_inv (cornerExp_ne_one_of_mem hp (by simp)), cornerExp_eq_mul,
        FarFloer.Signs.cornerExp_zero]
      congr 1
      rw [show π * k = -(-(π * k)) by ring, Real.exp_neg, ← ha, ofReal_inv]
      have := ofReal_ne_zero.2 ha0.ne'
      rw [inv_eq_iff_eq_inv, inv_div, sub_div, div_self this, div_eq_inv_mul]
  have hr : ∀ {q : ℝ × ℝ} (r : ℝ), |r| < ‖halfPlanePoint q‖ → halfPlanePoint q - r ≠ 0 :=
    fun r h e => by
      rw [sub_eq_zero.1 e, norm_real, Real.norm_eq_abs] at h
      exact lt_irrefl _ h
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha0.ne'
  have hb' : (1 - a : ℂ) ≠ 0 := by exact_mod_cast ofReal_ne_zero.2 hb0.ne'
  have hA : cexp (-(π * k)) = a := by rw [ha]; push_cast; rfl
  have hB : cexp (-(π * dualHeight k)) = 1 - a := by exact_mod_cast congrArg ofReal hb
  fin_cases j
  · refine key (2 / a) (-1) 1 (by positivity) fun q hq hM h0 he => ?_
    simp [endPoint, endFactor, halfPlanePoint_puncturePoint, h0, he, cornerDerivative]
    have hw : halfPlanePoint q ≠ 0 := Complex.exp_ne_zero _
    have h1 := hr (q := q) a (by rw [abs_of_pos ha0]; linarith)
    have h2 := hr (q := q) (a / 2) (by rw [abs_of_pos (by positivity)]; linarith)
    set w := halfPlanePoint q
    have h3 : w * 2 - a ≠ 0 := fun e => h2 (by push_cast; linear_combination e / 2)
    rw [show (2 / a * w + -1) ^ 2 - 1 = 4 / a ^ 2 * w * (w - a) by field_simp; ring,
      show 1 + -1 / (2 / a) * w⁻¹ = (w * 2 - a) / (2 * w) by field_simp; ring,
      show 2 / a * w + -1 = (w * 2 - a) / a by field_simp; ring]
    constructor
    · field_simp
      ring
    · field_simp
      norm_num
  · refine key ((1 - a) / a) (-a⁻¹) (2 / (1 - a)) (by positivity) fun q hq hM h0 he => ?_
    simp [endPoint, endFactor, halfPlanePoint_puncturePoint, hq, h0, he, cornerDerivative, hB]
    have hw : halfPlanePoint q ≠ 0 := Complex.exp_ne_zero _
    have hbound : ∀ x : ℝ, |x| ≤ 2 → halfPlanePoint q - (x / (1 - a) : ℝ) ≠ 0 := fun x hx =>
      hr _ (by
        rw [abs_div, abs_of_pos hb0]
        exact (div_le_div_of_nonneg_right hx hb0.le).trans_lt hM)
    have h1 := hbound (1 - a) (abs_le.2 ⟨by linarith, by linarith⟩)
    have h2 := hbound (-(1 - a)) (abs_le.2 ⟨by linarith, by linarith⟩)
    have h3 := hbound 1 (by norm_num)
    have h4 := hbound (1 + a) (abs_le.2 ⟨by linarith, by linarith⟩)
    set w := halfPlanePoint q
    push_cast at h1 h2 h3 h4
    rw [div_self hb'] at h1
    rw [neg_div, div_self hb', sub_neg_eq_add] at h2
    have h3' : (1 - a) * w - 1 ≠ 0 := fun e => h3 (by field_simp; linear_combination e)
    have h4' : (1 - a) * w - (1 + a) ≠ 0 := fun e => h4 (by field_simp; linear_combination e)
    rw [show w ^ 2 - 1 = (w - 1) * (w + 1) by ring,
      show (w - 1) / (w + 1) - a = ((1 - a) * w - (1 + a)) / (w + 1) by field_simp; ring,
      show ((1 - a) / a * w + -(a : ℂ)⁻¹) ^ 2 - 1 =
        ((1 - a) * w - (1 + a)) * ((1 - a) * (w - 1)) / a ^ 2 by field_simp; ring,
      show (1 - a) / a * w + -(a : ℂ)⁻¹ + 1 = (1 - a) * (w - 1) / a by field_simp; ring,
      show 1 + -(a : ℂ)⁻¹ / ((1 - a) / a) * w⁻¹ = ((1 - a) * w - 1) / ((1 - a) * w) by
        field_simp; ring,
      show (1 - a) / a * w + -(a : ℂ)⁻¹ = ((1 - a) * w - 1) / a by field_simp; ring]
    constructor
    · field_simp
      ring
    · field_simp
  · refine key 2⁻¹ (-2⁻¹) 1 (by positivity) fun q hq hM h0 he => ?_
    simp [endPoint, endFactor, halfPlanePoint_puncturePoint, halfPlanePoint_turn, hq, he,
      cornerDerivative, hA]
    have hw : halfPlanePoint q ≠ 0 := Complex.exp_ne_zero _
    have h1 := hr (q := q) 1 (by simpa using hM)
    have h2 := hr (q := q) (-1) (by simpa using hM)
    set w := halfPlanePoint q
    rw [ofReal_one] at h1
    rw [ofReal_neg, ofReal_one, sub_neg_eq_add] at h2
    rw [show w ^ 2 - 1 = (w - 1) * (w + 1) by ring,
      show (a : ℂ) * ((w - 1) / (w + 1)) - a = -2 * a / (w + 1) by field_simp; ring,
      show 1 + -w⁻¹ = (w - 1) / w by field_simp; ring,
      show 2⁻¹ * w + -2⁻¹ = (w - 1) / 2 by ring]
    constructor
    · field_simp
      ring
    · field_simp
  · refine key a 1 a⁻¹ (by positivity) fun q hq hM h0 he => ?_
    simp [endPoint, endFactor, halfPlanePoint_turn, he]
    have hw : halfPlanePoint q ≠ 0 := Complex.exp_ne_zero _
    have h1 := hr (q := q) (-a⁻¹) (by rwa [abs_neg, abs_of_pos (by positivity)])
    set w := halfPlanePoint q
    have h2 : a * w + 1 ≠ 0 := fun e => h1 (by push_cast; field_simp; linear_combination e)
    rw [show -w⁻¹ - (a : ℂ) = -(a * w + 1) / w by field_simp; ring,
      show 1 + (a : ℂ)⁻¹ * w⁻¹ = (a * w + 1) / (a * w) by field_simp]
    constructor
    · field_simp
      ring
    · field_simp

end Links5

end
