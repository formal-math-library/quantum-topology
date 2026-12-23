/-
Colourings of a free group that change finitely often.
-/
import Canon.Lemmas.NormalSurfaces.SeifertBase.FreeTree
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
# Colourings of a free group that change finitely often

In the tree of a free group the cone beyond the edge from `h` to `h a`, the elements `g` with
`h⁻¹ g` starting with `a`, has only that edge on its boundary.  So a colouring by two colours
that changes across finitely many edges is, up to a constant, the sum of the cones beyond them.

## Main results

* `LowDimensionalTopology.cone_mul_of`: a cone changes across one edge only.
* `LowDimensionalTopology.exists_eq_add_sum_cone`: colourings are constants plus sums of cones.
-/

open FreeGroup NormalSurfaces.SeifertBase

namespace LowDimensionalTopology

variable {α : Type*} [DecidableEq α]

/-- The cone beyond the edge from `e.1` to `e.1 * of e.2`, as a colouring. -/
def cone (e : FreeGroup α × α) (g : FreeGroup α) : ZMod 2 :=
  if (e.1⁻¹ * g).toWord.head? = some (e.2, true) then 1 else 0

theorem cone_self (e : FreeGroup α × α) : cone e e.1 = 0 := by simp [cone]

theorem cone_self_mul_of (e : FreeGroup α × α) : cone e (e.1 * of e.2) = 1 := by simp [cone]

/-- A cone changes across one edge only. -/
theorem cone_mul_of {e : FreeGroup α × α} {g : FreeGroup α} {a : α} (h : e ≠ (g, a)) :
    cone e (g * of a) = cone e g := by
  have : e.1⁻¹ * g ≠ 1 ∨ e.2 ≠ a := by
    by_contra hc
    push Not at hc
    exact h (Prod.ext (inv_mul_eq_one.1 hc.1) hc.2)
  simp only [cone, ← mul_assoc, head?_toWord_mul_of this]

/-- A cone translated is the cone beyond the translated edge. -/
theorem cone_mul_left (h : FreeGroup α) (e : FreeGroup α × α) (g : FreeGroup α) :
    cone (h * e.1, e.2) (h * g) = cone e g := by simp [cone, mul_assoc]

omit [DecidableEq α] in
/-- A colouring that changes across no edge is constant. -/
theorem eq_apply_one_of_forall_mul_of {β : Type*} {f : FreeGroup α → β}
    (hf : ∀ g a, f (g * of a) = f g) (g : FreeGroup α) : f g = f 1 := by
  suffices ∀ x y, f (y * x) = f y by simpa using this g 1
  intro x
  induction x using FreeGroup.induction_on with
  | C1 => simp
  | of a => intro y; exact hf y a
  | inv_of a _ => intro y; simpa using (hf (y * (of a)⁻¹) a).symm
  | mul x z hx hz => intro y; rw [← mul_assoc, hz, hx]

/-- **Colourings that change finitely often** are constants plus sums of the cones beyond the
edges where they change. -/
theorem exists_eq_add_sum_cone {f : FreeGroup α → ZMod 2}
    (hf : {e : FreeGroup α × α | f (e.1 * of e.2) ≠ f e.1}.Finite) :
    ∃ c : ZMod 2, ∀ g, f g = c + ∑ e ∈ hf.toFinset, cone e g := by
  refine ⟨f 1 + ∑ e ∈ hf.toFinset, cone e 1, fun g => ?_⟩
  have hconst : ∀ g a, (fun x => f x + ∑ e ∈ hf.toFinset, cone e x) (g * of a) =
      (fun x => f x + ∑ e ∈ hf.toFinset, cone e x) g := fun g a => by
    by_cases hmem : (g, a) ∈ hf.toFinset
    · have hne : f (g * of a) = f g + 1 := by
        have := hf.mem_toFinset.1 hmem
        revert this
        change f (g * of a) ≠ f g → _
        generalize f (g * of a) = x
        generalize f g = y
        revert x y
        decide
      dsimp only
      rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ (cone · g) hmem,
        Finset.sum_congr rfl fun e he => cone_mul_of (Finset.ne_of_mem_erase he), hne,
        cone_self (g, a), cone_self_mul_of (g, a)]
      generalize ∑ e ∈ hf.toFinset.erase (g, a), cone e g = s
      generalize f g = y
      revert s y
      decide
    · dsimp only
      have heq : f (g * of a) = f g := of_not_not fun h => hmem (hf.mem_toFinset.2 h)
      rw [heq, Finset.sum_congr rfl fun e he =>
        cone_mul_of (g := g) (a := a) fun h => hmem (h ▸ he)]
  have h1 := eq_apply_one_of_forall_mul_of
      (f := fun x => f x + ∑ e ∈ hf.toFinset, cone e x) hconst g
  rw [← h1, add_assoc, CharTwo.add_self_eq_zero, add_zero]

end LowDimensionalTopology
