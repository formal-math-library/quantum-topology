/-
Iterated derivatives along the boundary and the bound of a remainder at a simple pole.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Remainders at a pole with all their tangential derivatives

A remainder at a pole is smooth for `t > 0` and is `O(t ^ (ε - 1))` with each of its derivatives
along the boundary.  The class is closed under bounded linear maps, sums and these derivatives.

## Main definitions

* `NahmPole.tangentialDeriv v l f`: the iterated derivative along the vectors `v j`, `j ∈ l`.
* `NahmPole.IsPoleBound t v ε W f`: the class.
-/

open Filter Topology Set
open scoped ContDiff

noncomputable section

namespace NahmPole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ι : Type*}

/-- The iterated derivative along the vectors of a list, the last one first. -/
def tangentialDeriv (v : ι → E) : List ι → (E → X) → E → X
  | [], f => f
  | j :: l, f => fun x => fderiv ℝ (tangentialDeriv v l f) x (v j)

/-- A derivative taken first goes to the end of the list. -/
theorem tangentialDeriv_append (v : ι → E) (l : List ι) (j : ι) (f : E → X) :
    tangentialDeriv v (l ++ [j]) f = tangentialDeriv v l fun x => fderiv ℝ f x (v j) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append, tangentialDeriv, ih]

/-- Iterated derivatives of a function that is smooth on a set are smooth there. -/
theorem contDiffAt_tangentialDeriv {v : ι → E} {f : E → X} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    (l : List ι) : ContDiffAt ℝ ∞ (tangentialDeriv v l f) x := by
  induction l with
  | nil => exact hf
  | cons j l ih => exact (ih.fderiv_right le_rfl).clm_apply contDiffAt_const

variable {v : ι → E} {S : Set E}

/-- Iterated derivatives of functions that agree on an open set agree there. -/
theorem tangentialDeriv_congr (hS : IsOpen S) {f g : E → X} (h : EqOn f g S) (l : List ι) :
    EqOn (tangentialDeriv v l f) (tangentialDeriv v l g) S := by
  induction l with
  | nil => exact h
  | cons j l ih =>
    intro x hx
    simp only [tangentialDeriv, (ih.eventuallyEq_of_mem (hS.mem_nhds hx)).fderiv_eq]

/-- Iterated derivatives commute with a bounded linear map. -/
theorem tangentialDeriv_comp (hS : IsOpen S) {f : E → X} (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ f x)
    (L : X →L[ℝ] Y) (l : List ι) :
    EqOn (tangentialDeriv v l fun x => L (f x)) (fun x => L (tangentialDeriv v l f x)) S := by
  induction l with
  | nil => exact fun x _ => rfl
  | cons j l ih =>
    intro x hx
    have hd : HasFDerivAt (fun y => L (tangentialDeriv v l f y))
        (L.comp (fderiv ℝ (tangentialDeriv v l f) x)) x :=
      L.hasFDerivAt.comp x
        ((contDiffAt_tangentialDeriv (hf x hx) l).differentiableAt (by simp)).hasFDerivAt
    simp only [tangentialDeriv, (ih.eventuallyEq_of_mem (hS.mem_nhds hx)).fderiv_eq, hd.fderiv]
    rfl

/-- Iterated derivatives are additive. -/
theorem tangentialDeriv_add (hS : IsOpen S) {f g : E → X} (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ f x)
    (hg : ∀ x ∈ S, ContDiffAt ℝ ∞ g x) (l : List ι) :
    EqOn (tangentialDeriv v l fun x => f x + g x)
      (fun x => tangentialDeriv v l f x + tangentialDeriv v l g x) S := by
  induction l with
  | nil => exact fun x _ => rfl
  | cons j l ih =>
    intro x hx
    simp only [tangentialDeriv, (ih.eventuallyEq_of_mem (hS.mem_nhds hx)).fderiv_eq]
    rw [fderiv_fun_add ((contDiffAt_tangentialDeriv (hf x hx) l).differentiableAt (by simp))
      ((contDiffAt_tangentialDeriv (hg x hx) l).differentiableAt (by simp))]
    rfl

/-- A bounded linear map with values in operators keeps smoothness. -/
theorem contDiff_comp_op {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : WithTop ℕ∞}
    (L : X →L[ℝ] Y →L[ℝ] Z) {f : E → X} (hf : ContDiff ℝ n f) : ContDiff ℝ n fun x => L (f x) :=
  L.contDiff.comp hf

/-- Iterated derivatives of zero vanish. -/
theorem tangentialDeriv_zero (v : ι → E) (l : List ι) :
    tangentialDeriv v l (fun _ : E => (0 : X)) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons j l ih => funext y; simp [tangentialDeriv, ih]

/-- A remainder at a pole: smooth for `t > 0` in `W` and `O(t ^ (ε - 1))` there with each of its
derivatives along the boundary. -/
def IsPoleBound (t : E →L[ℝ] ℝ) (v : ι → E) (ε : ℝ) (W : Set E) (f : E → X) : Prop :=
  (∀ x ∈ W, 0 < t x → ContDiffAt ℝ ∞ f x) ∧
    ∀ l : List ι, ∃ C, ∀ x ∈ W, 0 < t x → ‖tangentialDeriv v l f x‖ ≤ C * t x ^ (ε - 1)

namespace IsPoleBound

variable {t : E →L[ℝ] ℝ} {ε : ℝ} {W : Set E} {f g : E → X}

/-- The bound of a remainder itself. -/
theorem exists_norm_le (hf : IsPoleBound t v ε W f) :
    ∃ C, ∀ x ∈ W, 0 < t x → ‖f x‖ ≤ C * t x ^ (ε - 1) :=
  hf.2 []

/-- The derivative of a remainder along the boundary is one. -/
theorem fderiv (hf : IsPoleBound t v ε W f) (j : ι) :
    IsPoleBound t v ε W fun x => fderiv ℝ f x (v j) :=
  ⟨fun x hx hx' => ((hf.1 x hx hx').fderiv_right le_rfl).clm_apply contDiffAt_const,
    fun l => by simpa only [tangentialDeriv_append] using hf.2 (l ++ [j])⟩

/-- A bounded linear map of a remainder is one. -/
theorem comp (hW : IsOpen W) (hf : IsPoleBound t v ε W f) (L : X →L[ℝ] Y) :
    IsPoleBound t v ε W fun x => L (f x) := by
  refine ⟨fun x hx hx' => L.contDiff.contDiffAt.comp x (hf.1 x hx hx'), fun l => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 l
  refine ⟨‖L‖ * C, fun x hx hx' => ?_⟩
  rw [tangentialDeriv_comp (hW.inter (isOpen_lt continuous_const t.continuous))
    (fun y hy => hf.1 y hy.1 hy.2) L l (show x ∈ W ∩ {y | 0 < t y} from ⟨hx, hx'⟩), mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC x hx hx') (norm_nonneg L))

/-- A bounded linear map with values in operators, of a remainder, gives one.  This is
`NahmPole.IsPoleBound.comp` with the target in a form that unifies with spaces of operators. -/
theorem comp_op {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (hW : IsOpen W)
    (hf : IsPoleBound t v ε W f) (L : X →L[ℝ] Y →L[ℝ] Z) :
    IsPoleBound t v ε W fun x => L (f x) :=
  hf.comp hW L

/-- A sum of remainders is one. -/
theorem add (hW : IsOpen W) (hf : IsPoleBound t v ε W f) (hg : IsPoleBound t v ε W g) :
    IsPoleBound t v ε W fun x => f x + g x := by
  refine ⟨fun x hx hx' => (hf.1 x hx hx').add (hg.1 x hx hx'), fun l => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 l
  obtain ⟨C', hC'⟩ := hg.2 l
  refine ⟨C + C', fun x hx hx' => ?_⟩
  rw [tangentialDeriv_add (hW.inter (isOpen_lt continuous_const t.continuous))
    (fun y hy => hf.1 y hy.1 hy.2) (fun y hy => hg.1 y hy.1 hy.2) l
    (show x ∈ W ∩ {y | 0 < t y} from ⟨hx, hx'⟩), add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC x hx hx') (hC' x hx hx'))

/-- The zero function is a remainder. -/
protected theorem zero : IsPoleBound t v ε W (fun _ => (0 : X)) := by
  exact ⟨fun _ _ _ => contDiffAt_const, fun l => ⟨0, fun x _ _ => by simp [tangentialDeriv_zero]⟩⟩

/-- A finite sum of remainders is one. -/
theorem sum (hW : IsOpen W) {κ : Type*} (s : Finset κ) {h : κ → E → X}
    (hh : ∀ k ∈ s, IsPoleBound t v ε W (h k)) : IsPoleBound t v ε W fun x => ∑ k ∈ s, h k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsPoleBound.zero
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hh k (Finset.mem_insert_self _ _)).add hW
      (ih fun i hi => hh i (Finset.mem_insert_of_mem hi))

end IsPoleBound

end NahmPole
