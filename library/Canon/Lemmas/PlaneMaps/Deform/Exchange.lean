/-
Two parts of a drawing beside each other exchange their heights.
-/
import Canon.Lemmas.PlaneMaps.Deform.Context

/-!
# The exchange of heights

Two parts of a drawing beside each other exchange their heights: with room around them one is pushed
up and the other down.

## Main results

* `GraphMarks.locallyDeforms_exchange`: the exchange is a deformation.
-/

open CategoryTheory MonoidalCategory StringDiagram Filter Set Topology

universe t v u

namespace CategoryTheory.PivotalCategoryB.GraphMarks

theorem ramp_sub_le {s s' : ℝ} (h : s ≤ s') : ramp s' - ramp s ≤ s' - s := by
  unfold ramp
  rcases le_total 1 s with h₁ | h₁ <;> rcases le_total 1 s' with h₂ | h₂ <;>
    rcases le_total 0 s with h₃ | h₃ <;> rcases le_total 0 s' with h₄ | h₄ <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h₁, h₂, h₃, h₄,
      zero_le_one] <;>
    linarith

theorem ramp_mono {s s' : ℝ} (h : s ≤ s') : ramp s ≤ ramp s' :=
  max_le_max le_rfl (min_le_min le_rfl h)

theorem ramp_add_ramp (s : ℝ) : ramp s + ramp (1 - s) = 1 := by
  rcases le_total s 0 with h | h
  · rw [ramp_of_nonpos h, ramp_of_one_le (by linarith), zero_add]
  rcases le_total s 1 with h' | h'
  · rw [ramp_of_mem ⟨h, h'⟩, ramp_of_mem ⟨by linarith, by linarith⟩]
    ring
  · rw [ramp_of_one_le h', ramp_of_nonpos (by linarith), add_zero]

theorem exists_orderIso {g : ℝ → ℝ} (hg : Continuous g) (hm : StrictMono g) {C : ℝ}
    (hC : ∀ y, |g y - y| ≤ C) : ∃ e : ℝ ≃o ℝ, ∀ y, e y = g y := by
  have h₁ : Tendsto g atTop atTop := tendsto_atTop_mono (f := fun y => y + -C)
    (fun y => by linarith [(abs_le.1 (hC y)).1]) (tendsto_atTop_add_const_right _ _ tendsto_id)
  have h₂ : Tendsto g atBot atBot := by
    refine tendsto_atBot_mono (fun y => ?_) (tendsto_atBot_add_const_right atBot C tendsto_id)
    simp only [id]
    linarith [(abs_le.1 (hC y)).2]
  exact ⟨hm.orderIsoOfSurjective g (hg.surjective h₁ h₂), fun y => rfl⟩

/-- A vertical push that exchanges the heights of two parts of a strip. -/
theorem exists_shear {m n N E : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hN : 0 ≤ N) (hE : 0 ≤ E) :
    ∃ (φ : OnePoint ℂ ≃ₜ OnePoint ℂ) (f g : ℝ ≃o ℝ), (Homeomorph.refl _).IsotopicB φ ∧
      (∀ x y : ℝ, x ≤ -1 ∨ N + E + 1 ≤ x ∨ y ≤ 1 ∨ m + n + 3 ≤ y → φ (⟨x, y⟩ : ℂ) = (⟨x, y⟩ : ℂ)) ∧
      (∀ x y : ℝ, 0 ≤ x → x ≤ N - 1 → φ (⟨x, y⟩ : ℂ) = (⟨x, f y⟩ : ℂ)) ∧
      (∀ x y : ℝ, N ≤ x → x ≤ N + E → φ (⟨x, y⟩ : ℂ) = (⟨x, g y⟩ : ℂ)) ∧
      (∀ y, y ≤ 1 ∨ m + n + 3 ≤ y → f y = y ∧ g y = y) ∧
      (∀ y ∈ Icc 2 (2 + m), f y = y + n) ∧ ∀ y ∈ Icc (2 + m) (2 + m + n), g y = y - m := by
  have hr := continuous_ramp
  have hn' : 0 < n + 1 := by linarith
  have hm' : 0 < m + 1 := by linarith
  let F : ℝ → ℝ := fun y => min (ramp (y - 1)) (ramp ((m + n + 3 - y) / (n + 1)))
  let G : ℝ → ℝ := fun y => min (ramp ((y - 1) / (m + 1))) (ramp (m + n + 3 - y))
  have hF : ∀ y, F y ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨le_min (ramp_mem _).1 (ramp_mem _).1, (min_le_left _ _).trans (ramp_mem _).2⟩
  have hG : ∀ y, G y ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨le_min (ramp_mem _).1 (ramp_mem _).1, (min_le_left _ _).trans (ramp_mem _).2⟩
  have hf : StrictMono fun y => y + n * F y := fun y y' h => by
    have h₁ : F y - (y' - y) / (n + 1) ≤ F y' := by
      have h₂ : 0 ≤ (y' - y) / (n + 1) := div_nonneg (by linarith) hn'.le
      refine le_min ?_ ?_
      · linarith [min_le_left (ramp (y - 1)) (ramp ((m + n + 3 - y) / (n + 1))),
          ramp_mono (show y - 1 ≤ y' - 1 by linarith)]
      · have h₃ := ramp_sub_le (show (m + n + 3 - y') / (n + 1) ≤ (m + n + 3 - y) / (n + 1) by
          gcongr)
        rw [← sub_div, show m + n + 3 - y - (m + n + 3 - y') = y' - y by ring] at h₃
        linarith [min_le_right (ramp (y - 1)) (ramp ((m + n + 3 - y) / (n + 1)))]
    have h₂ := mul_le_mul_of_nonneg_left h₁ hn
    have h₃ : n * ((y' - y) / (n + 1)) < y' - y := by
      rw [← mul_div_assoc, div_lt_iff₀ hn']
      linarith
    dsimp only
    linarith
  have hg : StrictMono fun y => y - m * G y := fun y y' h => by
    have h₁ : G y' - (y' - y) / (m + 1) ≤ G y := by
      have h₂ : 0 ≤ (y' - y) / (m + 1) := div_nonneg (by linarith) hm'.le
      refine le_min ?_ ?_
      · have h₃ := ramp_sub_le (show (y - 1) / (m + 1) ≤ (y' - 1) / (m + 1) by gcongr)
        rw [← sub_div, show y' - 1 - (y - 1) = y' - y by ring] at h₃
        linarith [min_le_left (ramp ((y' - 1) / (m + 1))) (ramp (m + n + 3 - y'))]
      · linarith [min_le_right (ramp ((y' - 1) / (m + 1))) (ramp (m + n + 3 - y')),
          ramp_mono (show m + n + 3 - y' ≤ m + n + 3 - y by linarith)]
    have h₂ := mul_le_mul_of_nonneg_left h₁ hm
    have h₃ : m * ((y' - y) / (m + 1)) < y' - y := by
      rw [← mul_div_assoc, div_lt_iff₀ hm']
      linarith
    dsimp only
    linarith
  have hF' : ∀ y, y ≤ 1 ∨ m + n + 3 ≤ y → F y = 0 ∧ G y = 0 := fun y h => by
    rcases h with h | h
    · have h₁ : (y - 1) / (m + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hm'.le
      exact ⟨le_antisymm ((min_le_left _ _).trans_eq (ramp_of_nonpos (by linarith))) (hF y).1,
        le_antisymm ((min_le_left _ _).trans_eq (ramp_of_nonpos h₁)) (hG y).1⟩
    · have h₁ : (m + n + 3 - y) / (n + 1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hn'.le
      exact ⟨le_antisymm ((min_le_right _ _).trans_eq (ramp_of_nonpos h₁)) (hF y).1,
        le_antisymm ((min_le_right _ _).trans_eq (ramp_of_nonpos (by linarith))) (hG y).1⟩
  have hFc : Continuous F := by fun_prop
  have hGc : Continuous G := by fun_prop
  obtain ⟨f, hf'⟩ := exists_orderIso (by fun_prop) hf (C := n) fun y => by
    rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg hn (hF y).1)]
    exact mul_le_of_le_one_right hn (hF y).2
  obtain ⟨g, hg'⟩ := exists_orderIso (by fun_prop) hg (C := m) fun y => by
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (mul_nonneg hm (hG y).1)]
    exact mul_le_of_le_one_right hm (hG y).2
  let lam : ℝ → ℝ := fun x => ramp (x + 1) * ramp (N - x)
  let mu : ℝ → ℝ := fun x => ramp (1 - (N - x)) * ramp (N + E + 1 - x)
  have hlam : ∀ x, 0 ≤ lam x := fun x => mul_nonneg (ramp_mem _).1 (ramp_mem _).1
  have hmu : ∀ x, 0 ≤ mu x := fun x => mul_nonneg (ramp_mem _).1 (ramp_mem _).1
  have hsum : ∀ x, lam x + mu x ≤ 1 := fun x => by
    rw [← ramp_add_ramp (N - x)]
    exact add_le_add (mul_le_of_le_one_left (ramp_mem _).1 (ramp_mem _).2)
      (mul_le_of_le_one_right (ramp_mem _).1 (ramp_mem _).2)
  obtain ⟨φ, hφ, hφ'⟩ := Homeomorph.exists_vertical (C := n + m)
    (f := fun x y => y + lam x * (n * F y) - mu x * (m * G y)) (by fun_prop) (fun x y y' h => by
      have h₁ := hf h
      have h₂ := hg h
      have h₃ : 0 < min (y' - y)
          (min (y' + n * F y' - (y + n * F y)) (y' - m * G y' - (y - m * G y))) :=
        lt_min (sub_pos.2 h) (lt_min (sub_pos.2 h₁) (sub_pos.2 h₂))
      have h₄ := mul_le_mul_of_nonneg_left (min_le_left (y' - y)
        (min (y' + n * F y' - (y + n * F y)) (y' - m * G y' - (y - m * G y))))
        (sub_nonneg.2 (hsum x))
      have h₅ := mul_le_mul_of_nonneg_left ((min_le_right (y' - y)
        (min (y' + n * F y' - (y + n * F y)) (y' - m * G y' - (y - m * G y)))).trans
          (min_le_left _ _)) (hlam x)
      have h₆ := mul_le_mul_of_nonneg_left ((min_le_right (y' - y)
        (min (y' + n * F y' - (y + n * F y)) (y' - m * G y' - (y - m * G y)))).trans
          (min_le_right _ _)) (hmu x)
      dsimp only
      linarith) fun x y => by
      have h₁ := mul_nonneg hn (hF y).1
      have h₂ := mul_nonneg hm (hG y).1
      have h₃ := mul_le_of_le_one_right hn (hF y).2
      have h₄ := mul_le_of_le_one_right hm (hG y).2
      have h₅ := mul_nonneg (hlam x) h₁
      have h₆ := mul_nonneg (hmu x) h₂
      have h₇ := mul_le_of_le_one_left h₁ ((le_add_of_nonneg_right (hmu x)).trans (hsum x))
      have h₈ := mul_le_of_le_one_left h₂ ((le_add_of_nonneg_left (hlam x)).trans (hsum x))
      exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨φ, f, g, hφ, fun x y h => (hφ' x y).trans (congrArg _ (Complex.ext rfl ?_)),
    fun x y h h' => (hφ' x y).trans (congrArg _ (Complex.ext rfl ?_)),
    fun x y h h' => (hφ' x y).trans (congrArg _ (Complex.ext rfl ?_)), fun y h => ?_, fun y h => ?_,
    fun y h => ?_⟩
  · have h₁ : x ≤ -1 ∨ N + E + 1 ≤ x → lam x = 0 ∧ mu x = 0 := fun h => by
      rcases h with h | h
      · simp only [lam, mu, ramp_of_nonpos (show x + 1 ≤ 0 by linarith),
          ramp_of_nonpos (show 1 - (N - x) ≤ 0 by linarith), zero_mul, and_self]
      · simp only [lam, mu, ramp_of_nonpos (show N - x ≤ 0 by linarith),
          ramp_of_nonpos (show N + E + 1 - x ≤ 0 by linarith), mul_zero, and_self]
    rcases or_assoc.2 h with h | h
    · simp [(h₁ h).1, (h₁ h).2]
    · simp [(hF' y h).1, (hF' y h).2]
  · have h₁ : lam x = 1 := by
      simp only [lam, ramp_of_one_le (show 1 ≤ x + 1 by linarith),
        ramp_of_one_le (show 1 ≤ N - x by linarith), mul_one]
    have h₂ : mu x = 0 := le_antisymm (by linarith [hsum x]) (hmu x)
    simp [h₁, h₂, hf']
  · have h₁ : mu x = 1 := by
      simp only [mu, ramp_of_one_le (show 1 ≤ 1 - (N - x) by linarith),
        ramp_of_one_le (show 1 ≤ N + E + 1 - x by linarith), mul_one]
    have h₂ : lam x = 0 := le_antisymm (by linarith [hsum x]) (hlam x)
    simp [h₁, h₂, hg']
  · rw [hf', hg', (hF' y h).1, (hF' y h).2]
    simp
  · have h₁ : 1 ≤ (m + n + 3 - y) / (n + 1) := (one_le_div hn').2 (by linarith [h.2])
    have h₂ : F y = 1 := by
      simp only [F, ramp_of_one_le (show 1 ≤ y - 1 by linarith [h.1]), ramp_of_one_le h₁, min_self]
    rw [hf', h₂, mul_one]
  · have h₁ : 1 ≤ (y - 1) / (m + 1) := (one_le_div hm').2 (by linarith [h.1])
    have h₂ : G y = 1 := by
      simp only [G, ramp_of_one_le (show 1 ≤ m + n + 3 - y by linarith [h.2]), ramp_of_one_le h₁,
        min_self]
    rw [hg', h₂, mul_one]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} (K : Empty → SignedCoupon obj) [PivotalCategoryB C] {a a' c c' : List (L × Bool)}
  (d : drawingRow K a ⟶ drawingRow K a') (e : drawingRow K c ⟶ drawingRow K c')

omit [PivotalCategoryB C] in
theorem upright_append_right (a q : List (L × Bool)) (y y' : ℝ) :
    upright (obj := obj) (a ++ q) y y' =
      upright a y y' ∪ rowMarks q (fun j => graph fun _ => a.length + j) y y' := by
  simp only [upright]
  rw [rowMarks_append]
  simp

/-- The marks of two parts of a drawing beside each other, the first one below. -/
theorem roomMarks_lower :
    roomMarks K ((rightStrands c).map d ≫ (leftStrands a').map e :
        drawingRow K (a ++ c) ⟶ drawingRow K (a' ++ c')) 2 2 =
      roomMarks K d 2 (e.length + 2) ∪ sideMarks K e (fun y => width K d (y - 2)) a'.length
        (2 + d.length) (2 + d.length + (e.length + 2)) := by
  have hl : ((rightStrands c).map d ≫ (leftStrands a').map e :
      drawingRow K (a ++ c) ⟶ drawingRow K (a' ++ c')).length = d.length + e.length :=
    (Quiver.Path.length_comp _ _).trans (congrArg₂ _ (length_right K c d) (length_left K a' e))
  have hl' : (((rightStrands c).map d ≫ (leftStrands a').map e :
      drawingRow K (a ++ c) ⟶ drawingRow K (a' ++ c')).length : ℝ) = d.length + e.length := by
    rw [hl, Nat.cast_add]
  have h₁ : marks K ((rightStrands c).map d ≫ (leftStrands a').map e :
      drawingRow K (a ++ c) ⟶ drawingRow K (a' ++ c')) =
        marks K d ∪ rowMarks c (fun j => graph fun y => width K d y + j) 0 d.length ∪
          shift ⟨0, d.length⟩ (upright a' 0 e.length ∪ shift ⟨a'.length, 0⟩ (marks K e)) :=
    (marks_comp K _ _).trans (congrArg₂ (· ∪ ·) (marks_right K c d)
      (congrArg₂ (fun (n : ℕ) M => shift ⟨0, n⟩ M) (length_right K c d) (marks_left K a' e)))
  have h₂ : upright (obj := obj) (ends K (drawingRow K (a ++ c))) 0 2 = _ :=
    upright_append_right a c 0 2
  have h₃ : ∀ y y', upright (obj := obj) (ends K (drawingRow K (a' ++ c'))) y y' = _ :=
    upright_append_right a' c'
  have hd : (0 : ℝ) ≤ d.length := Nat.cast_nonneg _
  have he : (0 : ℝ) ≤ e.length := Nat.cast_nonneg _
  have h₄ : rowMarks (obj := obj) c (fun j => graph fun _ => a.length + j) 0 2 =
      rowMarks c (fun j => graph fun y => width K d (y - 2) + j) 0 2 :=
    rowMarks_congr fun i _ y hy => by
      simp only [graph, width_of_nonpos K d (sub_nonpos.2 hy.2)]
      rfl
  have h₅ : shift ⟨0, 2⟩ (rowMarks (obj := obj) c (fun j => graph fun y => width K d y + j) 0
      d.length) = rowMarks c (fun j => graph fun y => width K d (y - 2) + j) 2 (2 + d.length) := by
    rw [shift_graph]
    simp [add_comm]
  have h₆ : rowMarks (obj := obj) c' (fun j => graph fun _ => a'.length + j)
      (2 + (d.length + e.length)) (2 + (d.length + e.length) + 2) =
        rowMarks c' (fun j => graph fun y => width K d (y - 2) + j) (2 + d.length + e.length)
          (2 + d.length + (e.length + 2)) := by
    rw [← add_assoc, ← add_assoc (2 + (d.length : ℝ))]
    refine rowMarks_congr fun i _ y hy => ?_
    simp only [graph, width_of_ge K d (show (d.length : ℝ) ≤ y - 2 by linarith [hy.1])]
    rfl
  have h₇ : shift ⟨0, 2⟩ (shift ⟨0, d.length⟩ (upright (obj := obj) a' 0 e.length)) =
      upright a' (2 + d.length) (2 + d.length + e.length) := by
    rw [shift_upright, shift_upright]
    exact congrArg₂ _ (by ring) (by ring)
  have h₈ : shift ⟨0, 2⟩ (shift ⟨0, d.length⟩ (shift ⟨a'.length, 0⟩ (marks K e))) =
      shift ⟨a'.length, 2 + d.length⟩ (marks K e) := by
    rw [shift_shift, shift_shift]
    exact congrArg (shift · _) (Complex.ext (by simp) (by simp [add_comm]))
  have h₉ := rowMarks_union (obj := obj) c (fun j => graph fun y => width K d (y - 2) + j)
    zero_le_two (le_add_of_nonneg_right hd)
  have h₀ := upright_union (obj := obj) a' (y := 2 + d.length) (y' := 2 + d.length + e.length)
    (y'' := 2 + d.length + (e.length + 2)) (by linarith) (by linarith)
  rw [roomMarks, h₁, h₂, h₃, hl', h₄, h₆]
  simp only [shift_union]
  have h : roomMarks K d 2 (e.length + 2) ∪ sideMarks K e (fun y => width K d (y - 2)) a'.length
        (2 + d.length) (2 + d.length + (e.length + 2)) =
      upright a 0 2 ∪ shift ⟨0, 2⟩ (marks K d) ∪ upright a' (2 + d.length)
        (2 + d.length + (e.length + 2)) ∪
          (rowMarks c (fun j => graph fun y => width K d (y - 2) + j) 0 (2 + d.length) ∪
            shift ⟨a'.length, 2 + d.length⟩ (marks K e) ∪
            rowMarks c' (fun j => graph fun y => width K d (y - 2) + j) (2 + d.length + e.length)
              (2 + d.length + (e.length + 2))) := rfl
  rw [h₅, h₇, h₈, h, ← h₉, ← h₀, show 2 + ((d.length : ℝ) + e.length) = 2 + d.length + e.length by
    ring, show 2 + (d.length : ℝ) + e.length + 2 = 2 + d.length + (e.length + 2) by ring]
  ac_rfl

/-- The marks of two parts of a drawing beside each other, the first one above. -/
theorem roomMarks_upper :
    roomMarks K ((leftStrands a).map e ≫ (rightStrands c').map d :
        drawingRow K (a ++ c) ⟶ drawingRow K (a' ++ c')) 2 2 =
      roomMarks K d (2 + e.length) 2 ∪ sideMarks K e (fun y => width K d (y - (2 + e.length)))
        a.length 2 (2 + e.length + d.length + 2) := by
  have hl : (((leftStrands a).map e ≫ (rightStrands c').map d :
      drawingRow K (a ++ c) ⟶ drawingRow K (a' ++ c')).length : ℝ) = e.length + d.length := by
    rw [← Nat.cast_add]
    exact congrArg Nat.cast ((Quiver.Path.length_comp _ _).trans
      (congrArg₂ _ (length_left K a e) (length_right K c' d)))
  have h₁ : marks K ((leftStrands a).map e ≫ (rightStrands c').map d :
      drawingRow K (a ++ c) ⟶ drawingRow K (a' ++ c')) =
        upright a 0 e.length ∪ shift ⟨a.length, 0⟩ (marks K e) ∪ shift ⟨0, e.length⟩
          (marks K d ∪ rowMarks c' (fun j => graph fun y => width K d y + j) 0 d.length) :=
    (marks_comp K _ _).trans (congrArg₂ (· ∪ ·) (marks_left K a e)
      (congrArg₂ (fun (n : ℕ) M => shift ⟨0, n⟩ M) (length_left K a e) (marks_right K c' d)))
  have h₂ : upright (obj := obj) (ends K (drawingRow K (a ++ c))) 0 2 = _ :=
    upright_append_right a c 0 2
  have h₃ : ∀ y y', upright (obj := obj) (ends K (drawingRow K (a' ++ c'))) y y' = _ :=
    upright_append_right a' c'
  have hd : (0 : ℝ) ≤ d.length := Nat.cast_nonneg _
  have he : (0 : ℝ) ≤ e.length := Nat.cast_nonneg _
  have h₄ : rowMarks (obj := obj) c (fun j => graph fun _ => a.length + j) 0 2 =
      rowMarks c (fun j => graph fun y => width K d (y - (2 + e.length)) + j) 0 2 :=
    rowMarks_congr fun i _ y hy => by
      simp only [graph, width_of_nonpos K d (show y - (2 + e.length) ≤ 0 by linarith [hy.2])]
      rfl
  have h₅ : shift ⟨0, 2⟩ (shift ⟨0, e.length⟩ (rowMarks (obj := obj) c'
      (fun j => graph fun y => width K d y + j) 0 d.length)) =
        rowMarks c' (fun j => graph fun y => width K d (y - (2 + e.length)) + j) (2 + e.length)
          (2 + e.length + d.length) := by
    rw [shift_shift, shift_graph]
    simp [add_comm]
  have h₆ : rowMarks (obj := obj) c' (fun j => graph fun _ => a'.length + j)
      (2 + e.length + d.length) (2 + e.length + d.length + 2) =
        rowMarks c' (fun j => graph fun y => width K d (y - (2 + e.length)) + j)
          (2 + e.length + d.length) (2 + e.length + d.length + 2) := by
    refine rowMarks_congr fun i _ y hy => ?_
    simp only [graph,
      width_of_ge K d (show (d.length : ℝ) ≤ y - (2 + e.length) by linarith [hy.1])]
    rfl
  have h₇ : shift ⟨0, 2⟩ (upright (obj := obj) a 0 e.length) = upright a 2 (2 + e.length) := by
    rw [shift_upright]
    exact congrArg₂ _ (by ring) (by ring)
  have h₈ : shift ⟨0, 2⟩ (shift ⟨a.length, 0⟩ (marks K e)) = shift ⟨a.length, 2⟩ (marks K e) := by
    rw [shift_shift]
    exact congrArg (shift · _) (Complex.ext (by simp) (by simp))
  have h₈' : shift ⟨0, 2⟩ (shift ⟨0, e.length⟩ (marks K d)) = shift ⟨0, 2 + e.length⟩
    (marks K d) := by
    rw [shift_shift]
    exact congrArg (shift · _) (Complex.ext (by simp) (by simp [add_comm]))
  have h₉ := rowMarks_union (obj := obj) c'
    (fun j => graph fun y => width K d (y - (2 + e.length)) + j) (y := 2 + e.length)
    (y' := 2 + e.length + d.length) (y'' := 2 + e.length + d.length + 2) (by linarith) (by linarith)
  have h₀ := upright_union (obj := obj) a zero_le_two (le_add_of_nonneg_right he)
  have h : roomMarks K d (2 + e.length) 2 ∪ sideMarks K e (fun y => width K d (y - (2 + e.length)))
        a.length 2 (2 + e.length + d.length + 2) =
      upright a 0 (2 + e.length) ∪ shift ⟨0, 2 + e.length⟩ (marks K d) ∪
        upright a' (2 + e.length + d.length) (2 + e.length + d.length + 2) ∪
          (rowMarks c (fun j => graph fun y => width K d (y - (2 + e.length)) + j) 0 2 ∪
            shift ⟨a.length, 2⟩ (marks K e) ∪
              rowMarks c' (fun j => graph fun y => width K d (y - (2 + e.length)) + j)
                (2 + e.length) (2 + e.length + d.length + 2)) := rfl
  rw [roomMarks, h₁, h₂, h₃, hl, show 2 + ((e.length : ℝ) + d.length) = 2 + e.length + d.length by
    ring, h₄, h₆]
  simp only [shift_union]
  rw [h₅, h₇, h₈, h₈', h, ← h₉, ← h₀]
  ac_rfl

/-- **Two parts of a drawing beside each other exchange their heights.** -/
theorem locallyDeforms_exchange :
    LocallyDeforms K ((rightStrands c).map d ≫ (leftStrands a').map e :
        drawingRow K (a ++ c) ⟶ drawingRow K (a' ++ c'))
      ((leftStrands a).map e ≫ (rightStrands c').map d) := by
  obtain ⟨N, hN⟩ := exists_width_le K d
  obtain ⟨E, hE⟩ := exists_width_le K e
  have hd : (0 : ℝ) ≤ d.length := Nat.cast_nonneg _
  have he : (0 : ℝ) ≤ e.length := Nat.cast_nonneg _
  obtain ⟨ψ, f, g, hψ, hψ₁, hψ₂, hψ₃, hfg, hf, hg⟩ := exists_shear hd he
    ((width_nonneg K d 0).trans (hN 0)) ((width_nonneg K e 0).trans (hE 0))
  have hl : (((rightStrands c).map d ≫ (leftStrands a').map e :
      drawingRow K (a ++ c) ⟶ drawingRow K (a' ++ c')).length : ℝ) = d.length + e.length := by
    rw [← Nat.cast_add]
    exact congrArg Nat.cast ((Quiver.Path.length_comp _ _).trans
      (congrArg₂ _ (length_right K c d) (length_left K a' e)))
  have hl' : (((leftStrands a).map e ≫ (rightStrands c').map d :
      drawingRow K (a ++ c) ⟶ drawingRow K (a' ++ c')).length : ℝ) = e.length + d.length := by
    rw [← Nat.cast_add]
    exact congrArg Nat.cast ((Quiver.Path.length_comp _ _).trans
      (congrArg₂ _ (length_left K a e) (length_right K c' d)))
  have hr := continuous_ramp
  let t : ℝ → ℝ := fun y => ramp y * ramp (d.length + e.length + 4 - y)
  have ht : Continuous t := by fun_prop
  have ht' : ∀ y, t y ∈ Icc (0 : ℝ) 1 := fun y => ⟨mul_nonneg (ramp_mem _).1 (ramp_mem _).1,
    mul_le_one₀ (ramp_mem _).2 (ramp_mem _).1 (ramp_mem _).2⟩
  have ht₀ : ∀ y : ℝ, y ≤ 0 ∨ d.length + e.length + 4 ≤ y → t y = 0 := fun y hy => by
    rcases hy with hy | hy
    · simp only [t, ramp_of_nonpos hy, zero_mul]
    · simp only [t, ramp_of_nonpos (sub_nonpos.2 hy), mul_zero]
  have ht₁ : ∀ y : ℝ, 1 ≤ y → y ≤ d.length + e.length + 3 → t y = 1 := fun y hy hy' => by
    simp only [t, ramp_of_one_le hy, ramp_of_one_le (by linarith : 1 ≤ d.length + e.length + 4 - y),
      mul_one]
  obtain ⟨σ, hσ, hσ₁, hσ₂⟩ := exists_clear K d e (c := 2) (c' := e.length + 2) (h := 2 + d.length)
    (w := a'.length) zero_le_two (by linarith) hN hE ht ht' fun y hy =>
      ⟨width_of_ge K d (by linarith [hy.1]), ht₁ y (by linarith [hy.1]) (by linarith [hy.2])⟩
  obtain ⟨σ', hσ', hσ₁', hσ₂'⟩ := exists_clear K d e (c := 2 + e.length) (c' := 2) (h := 2)
    (w := a.length) (by linarith) zero_le_two hN hE ht ht' fun y hy =>
      ⟨width_of_nonpos K d (by linarith [hy.2]), ht₁ y (by linarith [hy.1]) (by linarith [hy.2])⟩
  have hf₀ : f 0 = 0 ∧ g 0 = 0 := hfg 0 (.inl zero_le_one)
  have hf₁ : f 2 = 2 + e.length := hf 2 ⟨le_rfl, by linarith⟩
  have hf₂ : f (2 + d.length) = 2 + e.length + d.length := (hf _ ⟨by linarith, le_rfl⟩).trans
    (by ring)
  have hf₃ : f (2 + d.length + (e.length + 2)) = 2 + e.length + d.length + 2 ∧
      g (2 + d.length + (e.length + 2)) = 2 + e.length + d.length + 2 := by
    have h := hfg (2 + d.length + (e.length + 2)) (.inr (by linarith))
    exact ⟨h.1.trans (by ring), h.2.trans (by ring)⟩
  have hg₁ : g (2 + d.length) = 2 := (hg _ ⟨le_rfl, by linarith⟩).trans (by ring)
  have hg₂ : g (2 + d.length + e.length) = 2 + e.length :=
    (hg _ ⟨by linarith, le_rfl⟩).trans (by ring)
  have e₁ : Mark.map ψ '' roomMarks K d 2 (e.length + 2) = roomMarks K d (2 + e.length) 2 := by
    have h₁ : ∀ (a : List (L × Bool)) (y y' : ℝ), (a.length : ℝ) ≤ N →
        Mark.map ψ '' upright (obj := obj) a y y' = upright a (f y) (f y') := fun a y y' ha =>
      image_rowMarks f fun i hi s _ => hψ₂ i s (Nat.cast_nonneg i) (by
        have : (i : ℝ) + 1 ≤ a.length := by exact_mod_cast hi
        linarith)
    have h₂ : Mark.map ψ '' shift ⟨0, 2⟩ (marks K d) = shift ⟨0, 2 + e.length⟩ (marks K d) := by
      have h₃ : (⟨0, 2 + e.length⟩ : ℂ) = ⟨0, 2⟩ + ⟨0, e.length⟩ := Complex.ext (by simp) (by simp)
      rw [h₃, ← shift_shift]
      refine image_eq_shift (S := (↑) '' {z : ℂ | 0 ≤ z.re ∧ z.re ≤ N - 1 ∧
        z.im ∈ Icc (2 : ℝ) (2 + d.length)}) ?_ ?_
      · rintro _ ⟨m, hm, rfl⟩
        refine Mark.in_map.2 ((in_of_mem_marks K d hm).mono ?_)
        rintro _ ⟨z, ⟨hz₁, hz₂, hz₃, hz₄⟩, rfl⟩
        refine ⟨z + ⟨0, 2⟩, ⟨?_, ?_, ?_, ?_⟩, rfl⟩ <;>
          simp only [Complex.add_re, Complex.add_im] <;> linarith [hN z.im]
      · rintro _ ⟨z, ⟨hz₁, hz₂, hz₃⟩, rfl⟩
        refine (hψ₂ z.re z.im hz₁ hz₂).trans (congrArg _ (Complex.ext ?_ ?_)) <;>
          simp [hf _ hz₃]
    rw [roomMarks, image_union, image_union, h₂, h₁ _ _ _ ((width_of_nonpos K d le_rfl).ge.trans
      (hN 0)), h₁ _ _ _ ((width_of_ge K d le_rfl).ge.trans (hN _)), hf₀.1, hf₁, hf₂, hf₃.1]
    rfl
  have e₂ : Mark.map ψ '' sideMarks K e (fun y => (1 - t y) * width K d (y - 2) + t y * N) N
      (2 + d.length) (2 + d.length + (e.length + 2)) =
        sideMarks K e (fun y => (1 - t y) * width K d (y - (2 + e.length)) + t y * N) N 2
          (2 + e.length + d.length + 2) := by
    have h₁ : ∀ (a : List (L × Bool)) (y y' : ℝ), (a.length : ℝ) ≤ E →
        Mark.map ψ '' rowMarks (obj := obj) a (fun j => graph fun y =>
          (1 - t y) * width K d (y - 2) + t y * N + j) y y' = rowMarks a (fun j => graph fun y =>
            (1 - t y) * width K d (y - (2 + e.length)) + t y * N + j) (g y) (g y') :=
      fun a y y' ha => image_rowMarks g fun j hj s _ => by
        have hj' : (j : ℝ) + 1 ≤ a.length := by exact_mod_cast hj
        have hj'' : (0 : ℝ) ≤ j := Nat.cast_nonneg _
        by_cases hs : s ≤ 1 ∨ d.length + e.length + 3 ≤ s
        · have h₂ : width K d (s - 2) = width K d (s - (2 + e.length)) := by
            rcases hs with hs | hs
            · rw [width_of_nonpos K d (by linarith), width_of_nonpos K d (by linarith)]
            · rw [width_of_ge K d (by linarith), width_of_ge K d (by linarith)]
          rw [(hfg s hs).2, graph, hψ₁ _ _ (.inr (.inr hs)), h₂]
          rfl
        · obtain ⟨hs₁, hs₂⟩ := not_or.1 hs
          have h₂ : t (g s) = 1 := by
            refine ht₁ _ ?_ ?_
            · exact (hfg 1 (.inl le_rfl)).2.symm.trans_le (g.monotone (not_le.1 hs₁).le)
            · exact (g.monotone (not_le.1 hs₂).le).trans_eq (hfg _ (.inr le_rfl)).2
          have h₃ := ht₁ s (not_le.1 hs₁).le (not_le.1 hs₂).le
          simp only [graph, h₂, h₃, sub_self, zero_mul, one_mul, zero_add]
          exact hψ₃ _ s (by linarith) (by linarith)
    have h₂ : Mark.map ψ '' shift ⟨N, 2 + d.length⟩ (marks K e) = shift ⟨N, 2⟩ (marks K e) := by
      have h₃ : (⟨N, 2⟩ : ℂ) = ⟨N, 2 + d.length⟩ + ⟨0, -d.length⟩ :=
        Complex.ext (by simp) (by simp)
      rw [h₃, ← shift_shift]
      refine image_eq_shift (S := (↑) '' {z : ℂ | N ≤ z.re ∧ z.re ≤ N + E ∧
        z.im ∈ Icc (2 + d.length : ℝ) (2 + d.length + e.length)}) ?_ ?_
      · rintro _ ⟨m, hm, rfl⟩
        refine Mark.in_map.2 ((in_of_mem_marks K e hm).mono ?_)
        rintro _ ⟨z, ⟨hz₁, hz₂, hz₃, hz₄⟩, rfl⟩
        refine ⟨z + ⟨N, 2 + d.length⟩, ⟨?_, ?_, ?_, ?_⟩, rfl⟩ <;>
          simp only [Complex.add_re, Complex.add_im] <;> linarith [hE z.im]
      · rintro _ ⟨z, ⟨hz₁, hz₂, hz₃⟩, rfl⟩
        refine (hψ₃ z.re z.im hz₁ hz₂).trans (congrArg _ (Complex.ext ?_ ?_)) <;>
          simp [hg _ hz₃, sub_eq_add_neg]
    rw [sideMarks, image_union, image_union, h₂, h₁ _ _ _ ((width_of_nonpos K e le_rfl).ge.trans
      (hE 0)), h₁ _ _ _ ((width_of_ge K e le_rfl).ge.trans (hE _)), hf₀.2, hg₁, hg₂, hf₃.2]
    rfl
  refine ⟨2, 2, 2, 2, N + E + 1, σ.trans (ψ.trans σ'.symm), zero_le_two, zero_le_two, zero_le_two,
    zero_le_two, by rw [hl, hl', add_comm (d.length : ℝ)],
    hσ.trans_homeomorph (hψ.trans_homeomorph hσ'.refl_symm), fun x y h => ?_, ?_⟩
  · rw [hl] at h
    have h₃ : x ≤ -1 ∨ N + E + 1 ≤ x ∨ t y = 0 :=
      h.imp_right (Or.imp_right fun h => ht₀ y (h.imp_right fun h => by linarith))
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hσ₁ x y h₃, hψ₁ x y, σ'.symm_apply_eq,
      hσ₁' x y h₃]
    exact h.imp_right (Or.imp_right (Or.imp (fun h => by linarith) fun h => by linarith))
  · rw [roomMarks_lower, roomMarks_upper, image_trans, image_trans, hσ₂, image_union, e₁, e₂,
      image_symm hσ₂']

end CategoryTheory.PivotalCategoryB.GraphMarks
