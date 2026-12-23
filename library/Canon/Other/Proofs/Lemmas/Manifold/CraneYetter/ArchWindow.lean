import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.ArchModel
import Canon.Other.Proofs.Lemmas.Manifold.Disc

/-!
# The window of an arch

An arch has coordinates in the product of the plane and the line. The cut of the half plane,
turned round the axis, carries the window less the two open cones onto the window cut along the
disc of the meridian, less a thin tube round the meridian.

## Main definitions

* `Canon.CraneYetter.archWindow`, `openConeModel`, `coneBoundaryModel`: the window and its cones;
* `Canon.CraneYetter.cutPoint`, `cutOffset`: the cut in these coordinates.

## Main results

* `Canon.CraneYetter.continuousOn_mul_direction`
-/

open Set Metric Function Topology Filter

noncomputable section

namespace Canon.CraneYetter

open Canon.Manifold.CollaredDisc (direction coe_direction contMDiffOn_direction)

/-- The sign of a side of an arch. -/
def sideSign (b : Bool) : ℝ := cond b 1 (-1)

/-- The window of an arch. -/
def archWindow : Set (ℂ × ℝ) := {x | ‖x.1‖ ≤ 2 ∧ |x.2| ≤ 2}

/-- The open cone on one side of an arch. -/
def openConeModel (b : Bool) : Set (ℂ × ℝ) :=
  {x | ‖x.1‖ < sideSign b * x.2 - 1 / 2 ∧ sideSign b * x.2 < 1}

/-- The boundary of the cone on one side of an arch. -/
def coneBoundaryModel (b : Bool) : Set (ℂ × ℝ) :=
  {x | ‖x.1‖ ≤ sideSign b * x.2 - 1 / 2 ∧ sideSign b * x.2 ≤ 1 ∧
    (‖x.1‖ = sideSign b * x.2 - 1 / 2 ∨ sideSign b * x.2 = 1)}

/-- The reflection of an arch in its middle. -/
def archReflection (x : ℂ × ℝ) : ℂ × ℝ := (x.1, -x.2)

/-- The point of the cut half plane over a point of an arch. -/
def cutPlane (x : ℂ × ℝ) : ℝ × ℝ := ArchModel.cut (‖x.1‖, x.2)

/-- The displacement from the meridian in the cut half plane. -/
def cutOffset (x : ℂ × ℝ) : ℂ := ⟨(cutPlane x).1 - 1, (cutPlane x).2⟩

/-- The point of the arch over the cut half plane, in the direction of the given point. -/
def cutPoint (x : ℂ × ℝ) : ℂ × ℝ :=
  (((cutPlane x).1 : ℂ) * (x.1 / (‖x.1‖ : ℂ)), (cutPlane x).2)

/-- An arch less the open cones. -/
def windowOutside : Set (ℂ × ℝ) :=
  {x | x ∈ archWindow ∧ ¬(‖x.1‖ < |x.2| - 1 / 2 ∧ |x.2| < 1)}

theorem mem_outside_of_mem_windowOutside {x : ℂ × ℝ} (hx : x ∈ windowOutside) :
    (‖x.1‖, x.2) ∈ ArchModel.outside :=
  ⟨⟨norm_nonneg _, hx.1.1⟩, hx.1.2, hx.2⟩

theorem mem_openConeModel_iff {x : ℂ × ℝ} :
    (∃ b, x ∈ openConeModel b) ↔ ‖x.1‖ < |x.2| - 1 / 2 ∧ |x.2| < 1 := by
  constructor
  · rintro ⟨b, h1, h2⟩
    have := norm_nonneg x.1
    cases b <;> simp only [sideSign, cond_true, cond_false] at h1 h2
    · rw [abs_of_neg (by linarith)]
      constructor <;> linarith
    · rw [abs_of_pos (by linarith)]
      constructor <;> linarith
  · rintro ⟨h1, h2⟩
    rcases le_or_gt 0 x.2 with h | h
    · rw [abs_of_nonneg h] at h1 h2
      exact ⟨true, by simp [openConeModel, sideSign, h2]; linarith⟩
    · rw [abs_of_neg h] at h1 h2
      exact ⟨false, by simp [openConeModel, sideSign]; constructor <;> linarith⟩

theorem coneBoundaryModel_subset {b : Bool} {x : ℂ × ℝ} (hx : x ∈ coneBoundaryModel b) :
    x ∈ windowOutside ∧ |x.2| ∈ Icc (1 / 2) 1 ∧ ‖x.1‖ ≤ |x.2| - 1 / 2 ∧
      (‖x.1‖ = |x.2| - 1 / 2 ∨ |x.2| = 1) := by
  obtain ⟨h1, h2, h3⟩ := hx
  have := norm_nonneg x.1
  have hs : sideSign b * x.2 = |x.2| := by
    cases b <;> simp only [sideSign, cond_true, cond_false] at h1 ⊢
    · rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  rw [hs] at h1 h2 h3
  refine ⟨⟨⟨by linarith, by linarith⟩, ?_⟩, ⟨by linarith, h2⟩, h1, h3⟩
  rintro ⟨h4, h5⟩
  rcases h3 with h3 | h3 <;> linarith

theorem archReflection_mem_windowOutside {x : ℂ × ℝ} (hx : x ∈ windowOutside) :
    archReflection x ∈ windowOutside := by
  simpa [windowOutside, archWindow, archReflection] using hx

theorem norm_cutOffset_mul_self (x : ℂ × ℝ) :
    ‖cutOffset x‖ ^ 2 = ((cutPlane x).1 - 1) ^ 2 + (cutPlane x).2 ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, cutOffset]
  ring

theorem one_sixth_le_norm_cutOffset {x : ℂ × ℝ} (hx : x ∈ windowOutside) :
    1 / 6 ≤ ‖cutOffset x‖ := by
  have := (ArchModel.cut_mem (mem_outside_of_mem_windowOutside hx)).2.2
  rw [← cutPlane, ← norm_cutOffset_mul_self] at this
  exact (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).1 this

/-- Where the cut half plane touches the removed disc the arch point is on the axis. -/
theorem eq_zero_of_norm_cutOffset {x : ℂ × ℝ} (hx : x ∈ windowOutside)
    (h : ‖cutOffset x‖ = 1 / 6) : x.1 = 0 :=
  norm_eq_zero.1 (ArchModel.fst_eq_zero_of_dist (mem_outside_of_mem_windowOutside hx)
    ((norm_cutOffset_mul_self x).symm.trans (by rw [h])))

/-- On the axis the cut goes to the axis above the cones, and to the removed disc below. -/
theorem cutPlane_of_fst_eq_zero {x : ℂ × ℝ} (hx : x ∈ windowOutside) (h : x.1 = 0) :
    (cutPlane x).1 = 0 ∨ ‖cutOffset x‖ = 1 / 6 := by
  have h' := mem_outside_of_mem_windowOutside hx
  rw [h, norm_zero] at h'
  refine (ArchModel.cut_of_fst_eq_zero h').imp
    (fun e => by rwa [cutPlane, h, norm_zero]) fun e => ?_
  refine (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 ?_
  rw [norm_cutOffset_mul_self, cutPlane, h, norm_zero]
  exact e

theorem norm_fst_cutPoint {x : ℂ × ℝ} (hx : x ∈ windowOutside) :
    ‖(cutPoint x).1‖ = (cutPlane x).1 ∨ ‖cutOffset x‖ = 1 / 6 := by
  have h0 := (ArchModel.cut_mem (mem_outside_of_mem_windowOutside hx)).1.1
  by_cases h : x.1 = 0
  · refine (cutPlane_of_fst_eq_zero hx h).imp_left fun e => ?_
    simp [cutPoint, e]
  · refine .inl ?_
    simp [cutPoint, norm_ne_zero_iff.2 h, abs_of_nonneg (show (0 : ℝ) ≤ (cutPlane x).1 from h0)]

theorem cutPoint_mem_archWindow {x : ℂ × ℝ} (hx : x ∈ windowOutside) :
    cutPoint x ∈ archWindow := by
  obtain ⟨⟨h0, h2⟩, hs, -⟩ := ArchModel.cut_mem (mem_outside_of_mem_windowOutside hx)
  refine ⟨?_, hs⟩
  by_cases h : x.1 = 0
  · simp [cutPoint, h]
  · simp [cutPoint, norm_ne_zero_iff.2 h, abs_of_nonneg (show (0 : ℝ) ≤ (cutPlane x).1 from h0)]
    exact h2

/-- Above the tops of the cones the cut moves along the arch only. -/
theorem fst_cutPoint_of_one_le {x : ℂ × ℝ} (hu : 1 ≤ |x.2|) : (cutPoint x).1 = x.1 := by
  by_cases h : x.1 = 0
  · simp [cutPoint, h]
  · rw [cutPoint, cutPlane, ArchModel.cut_fst hu]
    field_simp [show (‖x.1‖ : ℂ) ≠ 0 by simpa using h]

theorem continuous_cutPlane_norm : Continuous fun x : ℂ × ℝ => (‖x.1‖, x.2) := by fun_prop

theorem continuousOn_cutPlane : ContinuousOn cutPlane windowOutside :=
  ArchModel.continuousOn_cut.comp continuous_cutPlane_norm.continuousOn
    fun _ hx => mem_outside_of_mem_windowOutside hx

theorem continuousOn_cutOffset : ContinuousOn cutOffset windowOutside := by
  have h := Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
    (((continuous_fst.comp_continuousOn continuousOn_cutPlane).sub
      (continuousOn_const (c := (1 : ℝ)))).prodMk
      (continuous_snd.comp_continuousOn continuousOn_cutPlane))
  exact h.congr fun x _ => Complex.ext (by simp [cutOffset]) (by simp [cutOffset])

/-- A continuous radius vanishing on the axis gives a continuous multiple of the direction. -/
theorem continuousOn_mul_direction {S : Set (ℂ × ℝ)} {f : ℂ × ℝ → ℝ} (hf : ContinuousOn f S)
    (h0 : ∀ x ∈ S, x.1 = 0 → f x = 0) :
    ContinuousOn (fun x : ℂ × ℝ => (f x : ℂ) * (x.1 / (‖x.1‖ : ℂ))) S := by
  intro x hx
  by_cases h : x.1 = 0
  · have hlim : Tendsto (fun y : ℂ × ℝ => (f y : ℂ)) (𝓝[S] x) (𝓝 0) := by
      have := (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hf x hx)).tendsto
      simpa [h0 x hx h, Function.comp_def] using this
    rw [ContinuousWithinAt, h]
    simp only [zero_div, mul_zero]
    refine squeeze_zero_norm (fun y => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 hlim)
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) (div_self_le_one _)
  · refine (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hf x hx)).mul
      (ContinuousWithinAt.div continuous_fst.continuousWithinAt
        (Complex.continuous_ofReal.comp continuous_fst.norm).continuousWithinAt ?_)
    simpa using h

theorem coe_direction_eq_div {c : ℂ} (h : c ≠ 0) : (direction c : ℂ) = c / (‖c‖ : ℂ) := by
  rw [coe_direction h, Complex.real_smul, Complex.ofReal_inv, ← div_eq_inv_mul]

theorem direction_mul {r : ℝ} (hr : 0 < r) (a : Circle) : direction ((r : ℂ) * a) = a := by
  refine Circle.ext ?_
  rw [coe_direction_eq_div (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero a)),
    norm_mul, Complex.norm_real, Circle.norm_coe, Real.norm_of_nonneg hr.le, mul_one,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]

theorem continuousOn_direction : ContinuousOn direction {c | c ≠ 0} :=
  contMDiffOn_direction.continuousOn

end Canon.CraneYetter

end
