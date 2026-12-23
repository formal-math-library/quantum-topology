/-
A closed part put between the strands of a drawing.
-/
import Canon.Lemmas.PlaneMaps.Deform.Slack
import Canon.Lemmas.PlaneMaps.Webs.Figure
import Canon.Lemmas.PlaneMaps.Webs.Insert
import Canon.Lemmas.PlaneMaps.Webs.Regions

/-!
# Closed parts between the strands of a drawing

A drawing is deformed to itself with room between two ends of a row, where a closed part may stand.

## Main results

* `GraphMarks.exists_insert`
-/

open CategoryTheory MonoidalCategory StringDiagram Filter Set Topology

universe t v u

namespace CategoryTheory.PivotalCategoryB.GraphMarks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} (K : Empty → SignedCoupon obj)

/-- The figure of a drawing that begins with nothing lies above its first row. -/
theorem im_pos_of_mem_picture : ∀ {b : Drawings K} (d : drawingRow K [] ⟶ b) {z : ℂ},
    z ∈ picture K d → 0 < z.im
  | _, .nil, _, hz => absurd hz (notMem_empty _)
  | _, .cons .nil l, z, hz => by
    obtain hz | (rfl | hz) | hz := hz
    · exact absurd hz (notMem_empty _)
    · exact show (0 : ℝ) < (0 : ℕ) + 1 / 2 by norm_num
    · obtain ⟨i, hi, -⟩ := mem_iUnion₂.1 hz
      exact absurd hi (Nat.not_lt_zero i)
    · obtain ⟨i, -, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨r, hr, rfl⟩ := mem_upper_iff.1 hz
      exact show (0 : ℝ) < (0 : ℕ) + 1 - r / 2 by push_cast; linarith [hr.2]
  | _, .cons (.cons d l) l', z, hz => by
    obtain hz | hz := hz
    · exact im_pos_of_mem_picture (.cons d l) hz
    · exact (Nat.cast_pos.2 (Nat.succ_pos d.length)).trans_le (im_of_mem_layerPicture hz).1

variable [PivotalCategoryB C]

/-- Where the figure of a closed drawing lies. -/
theorem mem_of_mem_picture (M : drawingRow K [] ⟶ drawingRow K []) {z : ℂ} (hz : z ∈ picture K M) :
    0 ≤ z.re ∧ z.re ≤ width K M z.im - 1 ∧ 0 < z.im ∧ z.im < M.length := by
  let U : Set ℂ := {z | z.re < 0} ∪ {z | width K M z.im - 1 < z.re}
  have hU : IsOpen U := (isOpen_lt Complex.continuous_re continuous_const).union
    (isOpen_lt (((continuous_width K M).comp Complex.continuous_im).sub continuous_const)
      Complex.continuous_re)
  have h₁ : (↑) '' picture K M ⊆ ((↑) '' U : Set (OnePoint ℂ))ᶜ := by
    rw [← figure_marks]
    refine figure_subset (OnePoint.isOpenEmbedding_coe.isOpenMap _ hU).isClosed_compl fun m hm =>
      (in_of_mem_marks K M hm).mono ?_
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw' | hw', e⟩ <;> obtain rfl := OnePoint.coe_injective e
    · exact hw.1.not_gt hw'
    · exact hw.2.1.not_gt hw'
  have h₂ : z ∉ U := fun h => h₁ (mem_image_of_mem _ hz) (mem_image_of_mem _ h)
  refine ⟨not_lt.1 fun h => h₂ (.inl h), not_lt.1 fun h => h₂ (.inr h),
    im_pos_of_mem_picture K M hz, (im_le_of_mem_picture M hz).lt_of_ne fun h => ?_⟩
  obtain ⟨i, hi, -⟩ := exists_eq_of_mem_picture M hz h
  exact absurd hi (Nat.not_lt_zero i)

/-- The marks of a closed drawing between two ends of a row. -/
theorem marks_putBetween (p q : List (L × Bool)) (M : drawingRow K [] ⟶ drawingRow K []) :
    marks K (putBetween p q M) = upright p 0 M.length ∪ shift ⟨p.length, 0⟩ (marks K M ∪
      rowMarks q (fun j => graph fun y => width K M y + j) 0 M.length) := by
  have h := marks_left K p ((rightStrands q).map M)
  rw [length_right, marks_right] at h
  exact h

/-- **A closed part is put between two ends of a row**: the drawing is deformed, and makes room for
the part in a region that belongs to the place between the ends. -/
theorem exists_insert (p q : List (L × Bool)) (A : drawingRow K [] ⟶ drawingRow K (p ++ q))
    (B : drawingRow K (p ++ q) ⟶ drawingRow K []) (M : drawingRow K [] ⟶ drawingRow K [])
    (hM : 0 < M.length) : ∃ (φ : OnePoint ℂ ≃ₜ OnePoint ℂ) (S : Set (OnePoint ℂ)),
      (Homeomorph.refl _).IsotopicB φ ∧ IsOpen S ∧ _root_.IsPreconnected S ∧
      marks K (A ≫ putBetween p q M ≫ B) =
        Mark.map φ '' marks K (A ≫ B) ∪ shift ⟨p.length, A.length⟩ (marks K M) ∧
      (∀ m ∈ Mark.map φ '' marks K (A ≫ B), m.In Sᶜ) ∧
      (∀ z ∈ picture K M, ((z + ⟨p.length, A.length⟩ : ℂ) : OnePoint ℂ) ∈ S) ∧
      φ (⟨p.length - 1 / 2, A.length⟩ : ℂ) ∈ closure S := by
  obtain ⟨φ₁, hφ₁, h₁, h₂⟩ := exists_slack K rfl A (Nat.cast_nonneg M.length)
  obtain ⟨N, hN⟩ := exists_width_le K M
  have hramp : Monotone ramp := fun x y h => max_le_max le_rfl (min_le_min le_rfl h)
  obtain ⟨φ₂, hφ₂, h₃⟩ := Homeomorph.exists_horizontal
    (f := fun y x => x + width K M (y - A.length) * ramp (x - p.length + 1)) (C := N) (by
      have := continuous_width K M
      have := continuous_ramp
      fun_prop) (fun y => strictMono_id.add_monotone fun x x' h =>
        mul_le_mul_of_nonneg_left (hramp (by linarith)) (width_nonneg K M _)) fun y x => by
        rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg (width_nonneg K M _) (ramp_mem _).1)]
        exact (mul_le_of_le_one_right (width_nonneg K M _) (ramp_mem _).2).trans (hN _)
  -- the drawing with room
  have h₄ : Mark.map φ₁ '' marks K (A ≫ B) =
      marks K A ∪ upright (p ++ q) A.length (A.length + M.length) ∪
        shift ⟨0, A.length + M.length⟩ (marks K B) := by
    rw [marks_comp, image_union]
    refine congrArg₂ (· ∪ ·) h₁ ((image_eq_shift (S := above A.length) (z := ⟨0, M.length⟩)
      (fun m hm => ?_) ?_).trans ((shift_shift _ _ _).trans ?_))
    · simpa using in_above_of_mem_shift (fun m hm => in_above_of_mem_marks K B hm) hm
    · rintro _ ⟨z, hz, rfl⟩
      exact (h₂ z.re z.im hz).trans (congrArg ((↑) : ℂ → OnePoint ℂ)
        (Complex.ext (by simp) rfl))
    · exact congrArg (shift · _) (Complex.ext (by simp) rfl)
  have h₅ : ∀ x y : ℝ, y ≤ A.length ∨ A.length + M.length ≤ y → φ₂ (⟨x, y⟩ : ℂ) = (⟨x, y⟩ : ℂ) := by
    intro x y hy
    have : width K M (y - A.length) = 0 := by
      obtain hy | hy := hy
      · exact (width_of_nonpos K M (by linarith)).trans Nat.cast_zero
      · exact (width_of_ge K M (by linarith)).trans Nat.cast_zero
    rw [h₃, this, zero_mul, add_zero]
  -- the marks between the heights of the closed part
  have h₆ : Mark.map φ₂ '' upright (obj := obj) (p ++ q) A.length (A.length + M.length) =
      upright p A.length (A.length + M.length) ∪ shift ⟨p.length, A.length⟩
        (rowMarks q (fun j => graph fun y => width K M y + j) 0 M.length) := by
    rw [upright, rowMarks_append, image_union, shift_graph]
    refine congrArg₂ (· ∪ ·) (image_rowMarks (OrderIso.refl ℝ) fun i hi s _ => ?_)
      ((image_rowMarks (OrderIso.refl ℝ)
        (γ' := fun j => graph fun y => width K M (y - A.length) + j + p.length)
          fun i hi s _ => ?_).trans ?_)
    · refine (h₃ i s).trans ?_
      have : (i : ℝ) + 1 ≤ p.length := by exact_mod_cast hi
      rw [ramp_of_nonpos (by linarith), mul_zero, add_zero]
      rfl
    · refine (h₃ _ s).trans (congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.ext ?_ rfl))
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      simp only [OrderIso.refl_apply]
      push_cast
      rw [ramp_of_one_le (by linarith)]
      ring
    · simp only [OrderIso.refl_apply, zero_add, add_comm]
  have h₇ : Mark.map φ₂ '' (Mark.map φ₁ '' marks K (A ≫ B)) = marks K A ∪
      (upright p A.length (A.length + M.length) ∪ shift ⟨p.length, A.length⟩
        (rowMarks q (fun j => graph fun y => width K M y + j) 0 M.length)) ∪
          shift ⟨0, A.length + M.length⟩ (marks K B) := by
    rw [h₄, image_union, image_union, h₆, image_eq_self (S := (↑) '' {z : ℂ | z.im ≤ A.length}),
      image_eq_self (S := above (A.length + M.length))]
    · exact fun m hm => by
        simpa using in_above_of_mem_shift (fun m hm => in_above_of_mem_marks K B hm) hm
    · rintro _ ⟨z, hz, rfl⟩
      exact h₅ z.re z.im (.inr hz)
    · exact fun m hm => (in_of_mem_marks K A hm).mono (image_mono fun z hz => hz.2.2.2)
    · rintro _ ⟨z, hz, rfl⟩
      exact h₅ z.re z.im (.inl hz)
  let S₀ : Set ℂ := {z | p.length - 1 < z.re ∧ z.re < p.length ∧ A.length < z.im ∧
    z.im < A.length + M.length}
  refine ⟨φ₁.trans φ₂, φ₂ '' ((↑) '' S₀), hφ₁.trans_homeomorph hφ₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine φ₂.isOpenMap _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_)
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  · refine IsPreconnected.image (IsPreconnected.image ?_ _ OnePoint.continuous_coe.continuousOn) _
      φ₂.continuous.continuousOn
    exact ((convex_halfSpace_re_gt _).inter ((convex_halfSpace_re_lt _).inter
      ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)))).isPreconnected
  · have hlen : (putBetween p q M).length = M.length :=
      (length_left K p _).trans (length_right K q M)
    have e₁ : (⟨p.length, 0⟩ + ⟨0, A.length⟩ : ℂ) = ⟨p.length, A.length⟩ :=
      Complex.ext (by simp) (by simp)
    have e₂ : (⟨0, M.length⟩ + ⟨0, A.length⟩ : ℂ) = ⟨0, A.length + M.length⟩ :=
      Complex.ext (by simp) (by simp [add_comm])
    rw [image_trans, h₇, marks_comp, marks_comp, marks_putBetween, hlen]
    simp only [shift_union, shift_shift, shift_upright, e₁, e₂, zero_add,
      add_comm (M.length : ℝ) A.length]
    ext m
    simp only [mem_union]
    tauto
  · rw [image_trans, h₄]
    rintro _ ⟨m, hm, rfl⟩
    have hS : φ₂ ⁻¹' (φ₂ '' ((↑) '' S₀))ᶜ = ((↑) '' S₀)ᶜ := by
      rw [preimage_compl, preimage_image_eq _ φ₂.injective]
    rw [Mark.in_map, hS]
    obtain (hm | ⟨i, e, he, hm⟩) | hm := hm
    · refine (in_of_mem_marks K A hm).mono ?_
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
      obtain rfl := OnePoint.coe_injective e
      exact hw.2.2.1.not_ge hz.2.2.2
    · refine in_of_mem_pathMarks (fun r _ => ?_) hm
      rintro ⟨w, hw, e⟩
      obtain rfl := OnePoint.coe_injective e
      have h₁ : (p.length : ℝ) < i + 1 := sub_lt_iff_lt_add.1 hw.1
      have h₂ : (i : ℝ) < p.length := hw.2.1
      norm_cast at h₁ h₂
      omega
    · refine Mark.In.mono ?_ (in_above_of_mem_shift (fun m hm => in_above_of_mem_marks K B hm) hm)
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
      obtain rfl := OnePoint.coe_injective e
      exact hw.2.2.2.not_ge (by simpa using hz)
  · intro z hz
    obtain ⟨hz₀, hz₁, hz₂, hz₃⟩ := mem_of_mem_picture K M hz
    have hw : 0 < 1 + width K M z.im := by linarith
    have hr₀ : 0 < (z.re + 1) / (1 + width K M z.im) := by positivity
    have hr₁ : (z.re + 1) / (1 + width K M z.im) < 1 := (div_lt_one hw).2 (by linarith)
    have hr₂ := div_mul_cancel₀ (z.re + 1) hw.ne'
    generalize (z.re + 1) / (1 + width K M z.im) = r at hr₀ hr₁ hr₂
    refine ⟨_, ⟨⟨p.length - 1 + r, A.length + z.im⟩, ⟨?_, ?_, ?_, ?_⟩, rfl⟩,
      (h₃ _ _).trans (congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.ext ?_ (add_comm _ _)))⟩
    · exact lt_add_of_pos_right _ hr₀
    · exact show (p.length : ℝ) - 1 + r < p.length by linarith
    · exact lt_add_of_pos_right _ hz₂
    · exact add_lt_add_right hz₃ _
    · have e₁ : (p.length : ℝ) - 1 + r - p.length + 1 = r := by ring
      have e₂ : (A.length : ℝ) + z.im - A.length = z.im := add_sub_cancel_left _ _
      simp only [e₁, e₂, ramp_of_mem ⟨hr₀.le, hr₁.le⟩, Complex.add_re]
      linarith
  · have hp : (⟨p.length - 1 / 2, A.length + M.length⟩ : ℂ) ∈ closure S₀ := by
      refine closure_mono ?_ (closure_openSegment (𝕜 := ℝ)
        (⟨p.length - 1 / 2, A.length⟩ : ℂ) _ ▸ right_mem_segment ℝ _ _)
      rw [openSegment_eq_image]
      rintro _ ⟨r, hr, rfl⟩
      have hM' : (0 : ℝ) < M.length := Nat.cast_pos.2 hM
      have h₁ := mul_pos hr.1 hM'
      have h₂ := mul_lt_mul_of_pos_right hr.2 hM'
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
    exact mem_of_eq_of_mem (congrArg φ₂ (h₂ _ _ le_rfl)) (image_closure_subset_closure_image
      φ₂.continuous (mem_image_of_mem _ (image_closure_subset_closure_image
        OnePoint.continuous_coe (mem_image_of_mem _ hp))))

end CategoryTheory.PivotalCategoryB.GraphMarks
