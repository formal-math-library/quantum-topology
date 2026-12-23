import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.IntegralRoots
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Basic

/-!
# Roots of the derivation of functions of several variables

An operator on the values and an operator on the variables make the derivation
`g ↦ T ∘ g - ∑ i, g (.., D x i, ..)` of functions of several variables.  On a function that is
additive in each variable its roots are the differences of roots of `T` on the values and sums of
roots of `D` on the variables.

## Main definitions

* `SatakeTheory.CoarseFunctor.Point.slotOperator D i`
* `SatakeTheory.CoarseFunctor.Point.slotDerivation T D`

## Main results

* `SatakeTheory.CoarseFunctor.Point.hasRoots_slotDerivation`
-/

namespace SatakeTheory.CoarseFunctor.Point

variable {ι X N : Type*} [AddCommGroup X] [AddCommGroup N] [DecidableEq ι]

/-- Apply `D` to the variable `i` of a function. -/
def slotOperator (D : X →+ X) (i : ι) : ((ι → X) → N) →+ ((ι → X) → N) where
  toFun g x := g (Function.update x i (D (x i)))
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem slotOperator_apply (D : X →+ X) (i : ι) (g : (ι → X) → N) (x : ι → X) :
    slotOperator D i g x = g (Function.update x i (D (x i))) := rfl

/-- The operators on the variables commute. -/
theorem slotOperator_comm (D : X →+ X) (i j : ι) (g : (ι → X) → N) :
    slotOperator D i (slotOperator D j g) = slotOperator D j (slotOperator D i g) := by
  ext x
  rcases eq_or_ne i j with rfl | h
  · rfl
  · simp only [slotOperator_apply, Function.update_of_ne h.symm, Function.update_of_ne h]
    rw [Function.update_comm h.symm]

/-- The derivation of functions of several variables given by an operator on the values and an
operator on the variables. -/
def slotDerivation [Fintype ι] (T : N →+ N) (D : X →+ X) : ((ι → X) → N) →+ ((ι → X) → N) :=
  T.compLeft (ι → X) - ∑ i, slotOperator D i

theorem slotDerivation_apply [Fintype ι] (T : N →+ N) (D : X →+ X) (g : (ι → X) → N) (x : ι → X) :
    slotDerivation T D g x = T (g x) - ∑ i, g (Function.update x i (D (x i))) := by
  simp [slotDerivation]

/-- On a function that is additive in the variable `i`, operators `D - a` on the variable become
operators on the function. -/
theorem applyRoots_slotOperator (D : X →+ X) (i : ι) (l : List ℤ) {g : (ι → X) → N}
    (hg : ∀ x y z, g (Function.update x i (y + z)) =
      g (Function.update x i y) + g (Function.update x i z)) (x : ι → X) :
    applyRoots (slotOperator D i) l g x = g (Function.update x i (applyRoots D l (x i))) := by
  induction l generalizing g with
  | nil => simp [applyRoots]
  | cons a l ih =>
    let φ (x : ι → X) : X →+ N := AddMonoidHom.mk' (fun y => g (Function.update x i y)) (hg x)
    have hcomm : ∀ (l : List ℤ) (y : X), applyRoots D l (D y - a • y) =
        D (applyRoots D l y) - a • applyRoots D l y := fun l => by
      induction l with
      | nil => exact fun y => rfl
      | cons b l ih =>
        intro y
        simp only [applyRoots]
        rw [← ih]
        congr 1
        simp only [map_sub, map_zsmul, smul_sub, smul_comm a b]
        abel
    rw [applyRoots, ih, applyRoots, hcomm]
    · change g _ - a • g _ = _
      simp only [Function.update_idem, Function.update_self]
      exact ((φ x).map_sub _ _ |>.trans (by rw [map_zsmul]; rfl)).symm
    · intro x y z
      simp only [Pi.sub_apply, Pi.smul_apply, slotOperator_apply, Function.update_idem,
        Function.update_self, map_add, hg, smul_add]
      abel

/-- Operators on the values are applied value by value. -/
theorem applyRoots_compLeft {Y : Type*} (T : N →+ N) (l : List ℤ) (g : Y → N) (x : Y) :
    applyRoots (T.compLeft Y) l g x = applyRoots T l (g x) := by
  induction l generalizing g with
  | nil => rfl
  | cons a l ih => exact ih _

open scoped Pointwise in
/-- **Roots of the derivation of functions of several variables**: differences of roots on the
values and roots on the variables. -/
theorem hasRoots_slotDerivation [Fintype ι] {T : N →+ N} {D : X →+ X} {W : AddSubgroup N}
    (hT : ∀ n ∈ W, T n ∈ W) {S₀ S₁ : Set ℤ} (hS : ∀ a ∈ S₀, ∀ b ∈ S₁, a - b ∈ S₀)
    {l₀ l₁ : List ℤ} (hl₀ : ∀ a ∈ l₀, a ∈ S₀) (hl₁ : ∀ a ∈ l₁, a ∈ S₁) {g : (ι → X) → N}
    (hg : ∀ i x y z, g (Function.update x i (y + z)) =
      g (Function.update x i y) + g (Function.update x i z))
    (h₀ : ∀ x, applyRoots T l₀ (g x) ∈ W)
    (h₁ : ∀ i x, g (Function.update x i (applyRoots D l₁ (x i))) ∈ W) :
    HasRoots (AddSubgroup.pi Set.univ fun _ => W) S₀ (slotDerivation T D) g := by
  have hslot : ∀ i, ∀ f ∈ AddSubgroup.pi Set.univ (fun _ : ι → X => W),
      slotOperator D i f ∈ AddSubgroup.pi Set.univ (fun _ : ι → X => W) := fun i f hf x _ =>
    hf _ trivial
  have hcomp : ∀ f ∈ AddSubgroup.pi Set.univ (fun _ : ι → X => W),
      T.compLeft (ι → X) f ∈ AddSubgroup.pi Set.univ (fun _ : ι → X => W) := fun f hf x _ =>
    hT _ (hf x trivial)
  let E (s : Finset ι) : ((ι → X) → N) →+ ((ι → X) → N) :=
    T.compLeft (ι → X) - ∑ i ∈ s, slotOperator D i
  have key : ∀ s : Finset ι, (∀ f ∈ AddSubgroup.pi Set.univ (fun _ : ι → X => W),
        E s f ∈ AddSubgroup.pi Set.univ (fun _ : ι → X => W)) ∧
      HasRoots (AddSubgroup.pi Set.univ fun _ => W) S₀ (E s) g := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      simp only [E, Finset.sum_empty, sub_zero]
      exact ⟨hcomp, hasRoots_of_applyRoots_mem hl₀ fun x _ => by
        rw [applyRoots_compLeft]; exact h₀ x⟩
    | insert i s hi ih =>
      have hsum : E (insert i s) = E s + -slotOperator D i := by
        simp only [E]
        rw [Finset.sum_insert hi]
        abel
      have hneg : ∀ f ∈ AddSubgroup.pi Set.univ (fun _ : ι → X => W),
          (-slotOperator (N := N) D i) f ∈ AddSubgroup.pi Set.univ (fun _ : ι → X => W) :=
        fun f hf => neg_mem (hslot i f hf)
      rw [hsum]
      refine ⟨fun f hf => add_mem (ih.1 f hf) (hneg f hf), ?_⟩
      have hr : HasRoots (AddSubgroup.pi Set.univ fun _ => W) S₁ (slotOperator D i) g :=
        hasRoots_of_applyRoots_mem hl₁ fun x _ => by
          rw [applyRoots_slotOperator D i l₁ (hg i)]
          exact h₁ i x
      refine (ih.2.add_of_commute ih.1 hneg (fun f => ?_) hr.neg).mono ?_
      · have h1 : T.compLeft (ι → X) (slotOperator D i f) =
            slotOperator D i (T.compLeft (ι → X) f) := rfl
        simp only [E, AddMonoidHom.sub_apply, AddMonoidHom.neg_apply, map_neg, map_sub,
          AddMonoidHom.finsetSum_apply, map_sum, h1, slotOperator_comm D _ i,
          Finset.sum_neg_distrib]
        abel
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        simpa using hS a ha (-b) hb
  exact (key Finset.univ).2

/-- **One list of roots for all functions** with the same roots on values and variables. -/
theorem exists_applyRoots_slotDerivation [Fintype ι] {T : N →+ N} (D : X →+ X) {W : AddSubgroup N}
    (hT : ∀ n ∈ W, T n ∈ W) {S₀ S₁ : Set ℤ} (hS : ∀ a ∈ S₀, ∀ b ∈ S₁, a - b ∈ S₀)
    {l₀ l₁ : List ℤ} (hl₀ : ∀ a ∈ l₀, a ∈ S₀) (hl₁ : ∀ a ∈ l₁, a ∈ S₁) :
    ∃ l : List ℤ, (∀ a ∈ l, a ∈ S₀) ∧ ∀ g : (ι → X) → N,
      (∀ i x y z, g (Function.update x i (y + z)) =
        g (Function.update x i y) + g (Function.update x i z)) →
      (∀ x, applyRoots T l₀ (g x) ∈ W) →
      (∀ i x, g (Function.update x i (applyRoots D l₁ (x i))) ∈ W) →
      ∀ x, applyRoots (slotDerivation T D) l g x ∈ W := by
  let G := {g : (ι → X) → N // (∀ i x y z, g (Function.update x i (y + z)) =
      g (Function.update x i y) + g (Function.update x i z)) ∧
    (∀ x, applyRoots T l₀ (g x) ∈ W) ∧
    ∀ i x, g (Function.update x i (applyRoots D l₁ (x i))) ∈ W}
  have h := hasRoots_slotDerivation (ι := ι) (T := T.compLeft G) (D := D)
    (W := AddSubgroup.pi Set.univ fun _ => W) (fun f hf g _ => hT _ (hf g trivial)) hS hl₀ hl₁
    (g := fun x g => g.1 x) (fun i x y z => funext fun g => g.2.1 i x y z)
    (fun x g _ => by rw [applyRoots_compLeft]; exact g.2.2.1 x) fun i x g _ => g.2.2.2 i x
  obtain ⟨l, hl, h⟩ := h.exists_applyRoots_mem
  refine ⟨l, hl, fun g h₁ h₂ h₃ x => ?_⟩
  let ev : ((ι → X) → G → N) →+ ((ι → X) → N) :=
    { toFun := fun f x => f x ⟨g, h₁, h₂, h₃⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hev := map_applyRoots (T := slotDerivation (T.compLeft G) D) (T' := slotDerivation T D)
    (f := ev) (fun f => funext fun x => by
      simp only [ev, AddMonoidHom.coe_mk, ZeroHom.coe_mk, slotDerivation_apply]
      simp) l fun x g => g.1 x
  have := h x trivial ⟨g, h₁, h₂, h₃⟩ trivial
  exact (congrFun hev x) ▸ this

end SatakeTheory.CoarseFunctor.Point
