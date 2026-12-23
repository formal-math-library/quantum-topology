import Canon.Lemmas.Tangle.Box
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Two tangles side by side

For two parametrised tangles `T₁` and `T₂` of the same height, `TangleB.tensor T₁ T₂ h` is the
parametrised tangle whose components are those of `T₁` followed by those of `T₂` translated to
the right by the width of `T₁`.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a₁ c₁ a₂ c₂ : ℕ}

/-- The tangle `T₁` with the tangle `T₂` of the same height placed to its right: its box has
the width `T₁.width + T₂.width`, its first `a₁` arcs and `c₁` closed curves are those of `T₁`,
and the others are those of `T₂` translated by `(T₁.width, 0, 0)`. -/
def tensor (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂) (h : T₁.height = T₂.height) :
    TangleB (a₁ + a₂) (c₁ + c₂) where
  width := T₁.width + T₂.width
  height := T₁.height
  width_pos := add_pos T₁.width_pos T₂.width_pos
  height_pos := T₁.height_pos
  arc := Fin.append T₁.arc fun i t => T₂.arc i t + (T₁.width, 0, 0)
  circle := Fin.append T₁.circle fun j t => T₂.circle j t + (T₁.width, 0, 0)
  arc_contDiff := fun i => by
    induction i using Fin.addCases with
    | left i => simpa using T₁.arc_contDiff i
    | right i => simpa using ContDiff.add (T₂.arc_contDiff i) contDiff_const
  circle_contDiff := fun j => by
    induction j using Fin.addCases with
    | left j => simpa using T₁.circle_contDiff j
    | right j => simpa using ContDiff.add (T₂.circle_contDiff j) contDiff_const
  circle_periodic := fun j => by
    induction j using Fin.addCases with
    | left j => simpa using T₁.circle_periodic j
    | right j =>
      intro t
      simp [T₂.circle_periodic j t]
  arc_deriv_ne_zero := fun i t ht => by
    induction i using Fin.addCases with
    | left i => simpa using T₁.arc_deriv_ne_zero i t ht
    | right i =>
      simp only [Fin.append_right]
      rw [deriv_add_const]
      exact T₂.arc_deriv_ne_zero i t ht
  circle_deriv_ne_zero := fun j t => by
    induction j using Fin.addCases with
    | left j => simpa using T₁.circle_deriv_ne_zero j t
    | right j =>
      simp only [Fin.append_right]
      rw [deriv_add_const]
      exact T₂.circle_deriv_ne_zero j t
  arc_injective := fun i i' t ht t' ht' e => by
    induction i using Fin.addCases with
    | left i =>
      induction i' using Fin.addCases with
      | left i' =>
        simp only [Fin.append_left] at e
        obtain ⟨h1, h2⟩ := T₁.arc_injective i i' t ht t' ht' e
        exact ⟨by rw [h1], h2⟩
      | right i' =>
        simp only [Fin.append_left, Fin.append_right] at e
        have h1 := (T₁.arc_fst_mem_Ioo i ht).2
        have h2 := (T₂.arc_fst_mem_Ioo i' ht').1
        have h3 : (T₁.arc i t).1 = (T₂.arc i' t').1 + T₁.width := by rw [e]; rfl
        linarith
    | right i =>
      induction i' using Fin.addCases with
      | left i' =>
        simp only [Fin.append_left, Fin.append_right] at e
        have h1 := (T₁.arc_fst_mem_Ioo i' ht').2
        have h2 := (T₂.arc_fst_mem_Ioo i ht).1
        have h3 : (T₂.arc i t).1 + T₁.width = (T₁.arc i' t').1 := by rw [← e]; rfl
        linarith
      | right i' =>
        simp only [Fin.append_right] at e
        obtain ⟨h1, h2⟩ := T₂.arc_injective i i' t ht t' ht' (add_right_cancel e)
        exact ⟨by rw [h1], h2⟩
  circle_injective := fun j j' t ht t' ht' e => by
    induction j using Fin.addCases with
    | left j =>
      induction j' using Fin.addCases with
      | left j' =>
        simp only [Fin.append_left] at e
        obtain ⟨h1, h2⟩ := T₁.circle_injective j j' t ht t' ht' e
        exact ⟨by rw [h1], h2⟩
      | right j' =>
        simp only [Fin.append_left, Fin.append_right] at e
        have h1 := (T₁.circle_fst_mem_Ioo j t).2
        have h2 := (T₂.circle_fst_mem_Ioo j' t').1
        have h3 : (T₁.circle j t).1 = (T₂.circle j' t').1 + T₁.width := by rw [e]; rfl
        linarith
    | right j =>
      induction j' using Fin.addCases with
      | left j' =>
        simp only [Fin.append_left, Fin.append_right] at e
        have h1 := (T₁.circle_fst_mem_Ioo j' t').2
        have h2 := (T₂.circle_fst_mem_Ioo j t).1
        have h3 : (T₂.circle j t).1 + T₁.width = (T₁.circle j' t').1 := by rw [← e]; rfl
        linarith
      | right j' =>
        simp only [Fin.append_right] at e
        obtain ⟨h1, h2⟩ := T₂.circle_injective j j' t ht t' ht' (add_right_cancel e)
        exact ⟨by rw [h1], h2⟩
  arc_ne_circle := fun i j t ht t' e => by
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left] at e
        exact T₁.arc_ne_circle i j t ht t' e
      | right j =>
        simp only [Fin.append_left, Fin.append_right] at e
        have h1 := (T₁.arc_fst_mem_Ioo i ht).2
        have h2 := (T₂.circle_fst_mem_Ioo j t').1
        have h3 : (T₁.arc i t).1 = (T₂.circle j t').1 + T₁.width := by rw [e]; rfl
        linarith
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left, Fin.append_right] at e
        have h1 := (T₁.circle_fst_mem_Ioo j t').2
        have h2 := (T₂.arc_fst_mem_Ioo i ht).1
        have h3 : (T₂.arc i t).1 + T₁.width = (T₁.circle j t').1 := by rw [← e]; rfl
        linarith
      | right j =>
        simp only [Fin.append_right] at e
        exact T₂.arc_ne_circle i j t ht t' (add_right_cancel e)
  arc_mem_openBox := fun i t ht => by
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := T₁.arc_mem_openBox i t ht
      have := T₂.width_pos
      simp only [Fin.append_left]
      exact ⟨h1, by linarith, h3, h4, h5, h6⟩
    | right i =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := T₂.arc_mem_openBox i t ht
      have := T₁.width_pos
      simp only [Fin.append_right]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Prod.fst_add, Prod.snd_add, add_zero] <;> linarith
  circle_mem_openBox := fun j t => by
    induction j using Fin.addCases with
    | left j =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := T₁.circle_mem_openBox j t
      have := T₂.width_pos
      simp only [Fin.append_left]
      exact ⟨h1, by linarith, h3, h4, h5, h6⟩
    | right j =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := T₂.circle_mem_openBox j t
      have := T₁.width_pos
      simp only [Fin.append_right]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Prod.fst_add, Prod.snd_add, add_zero] <;> linarith
  arc_zero_mem := fun i => by
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨h1, h2, h3, h4⟩ := T₁.arc_zero_mem i
      have := T₂.width_pos
      simp only [Fin.append_left]
      exact ⟨h1, by linarith, h3, h4⟩
    | right i =>
      obtain ⟨h1, h2, h3, h4⟩ := T₂.arc_zero_mem i
      have := T₁.width_pos
      simp only [Fin.append_right]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, add_zero]
      · linarith
      · linarith
      · exact h3
      · rw [h]
        exact h4
  arc_one_mem := fun i => by
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨h1, h2, h3, h4⟩ := T₁.arc_one_mem i
      have := T₂.width_pos
      simp only [Fin.append_left]
      exact ⟨h1, by linarith, h3, h4⟩
    | right i =>
      obtain ⟨h1, h2, h3, h4⟩ := T₂.arc_one_mem i
      have := T₁.width_pos
      simp only [Fin.append_right]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, add_zero]
      · linarith
      · linarith
      · exact h3
      · rw [h]
        exact h4

/-- The width of two tangles side by side. -/
@[simp] theorem tensor_width (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂) (h : T₁.height = T₂.height) :
    (tensor T₁ T₂ h).width = T₁.width + T₂.width := rfl

/-- The height of two tangles side by side. -/
@[simp] theorem tensor_height (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂) (h : T₁.height = T₂.height) :
    (tensor T₁ T₂ h).height = T₁.height := rfl

/-- The first arcs of two tangles side by side are those of the left tangle. -/
@[simp] theorem tensor_arc_castAdd (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂)
    (h : T₁.height = T₂.height) (i : Fin a₁) :
    (tensor T₁ T₂ h).arc (Fin.castAdd a₂ i) = T₁.arc i := by
  simp [tensor]

/-- The last arcs of two tangles side by side are those of the right tangle, translated. -/
@[simp] theorem tensor_arc_natAdd (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂)
    (h : T₁.height = T₂.height) (i : Fin a₂) :
    (tensor T₁ T₂ h).arc (Fin.natAdd a₁ i) = fun t => T₂.arc i t + (T₁.width, 0, 0) := by
  simp [tensor]

/-- The first closed curves of two tangles side by side are those of the left tangle. -/
@[simp] theorem tensor_circle_castAdd (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂)
    (h : T₁.height = T₂.height) (j : Fin c₁) :
    (tensor T₁ T₂ h).circle (Fin.castAdd c₂ j) = T₁.circle j := by
  simp [tensor]

/-- The last closed curves of two tangles side by side are those of the right tangle,
translated. -/
@[simp] theorem tensor_circle_natAdd (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂)
    (h : T₁.height = T₂.height) (j : Fin c₂) :
    (tensor T₁ T₂ h).circle (Fin.natAdd c₁ j) = fun t => T₂.circle j t + (T₁.width, 0, 0) := by
  simp [tensor]

end TangleB
