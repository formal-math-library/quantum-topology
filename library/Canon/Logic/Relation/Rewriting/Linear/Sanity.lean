import Canon.Logic.Relation.Rewriting.Linear
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Algebra.Ring.PUnit

namespace LinearReductionRule.RewritingLinearSanity

/-- On `V = {0, 1}` over `ℤ`, the single rule `0 → 0` (the empty sum) applies to `0`, so
`V_irr = {1}`: the element `0` has no edge `0 → v'` to any `v' ∈ V`, and still it is not
irreducible. -/
theorem irreducibles_fin_two_zero_rhs :
    irreducibles (fun _ : Unit => (⟨0, 0⟩ : LinearReductionRule ℤ (Fin 2))) = {1} := by
  apply Set.ext
  intro X
  show (∀ _ : Unit, X ≠ 0) ↔ X = 1
  revert X
  decide

/-- On `V = {v, w} = {0, 1}` over `ℤ`, the single rule `v → 2w` gives `V_irr = {w}`. -/
theorem irreducibles_fin_two_two_smul :
    irreducibles (fun _ : Unit => (⟨0, Finsupp.single 1 2⟩ : LinearReductionRule ℤ (Fin 2))) =
      {1} := by
  apply Set.ext
  intro X
  show (∀ _ : Unit, X ≠ 0) ↔ X = 1
  revert X
  decide

/-- Over the zero ring no step of `RV` exists, yet `V_irr` is still `V` without the left-hand
sides: on `V = {0, 1}` with the rule `0 → 0` over `PUnit`, `V_irr = {1}`. -/
theorem irreducibles_punit :
    irreducibles (fun _ : Unit => (⟨0, 0⟩ : LinearReductionRule PUnit.{1} (Fin 2))) = {1} := by
  apply Set.ext
  intro X
  show (∀ _ : Unit, X ≠ 0) ↔ X = 1
  revert X
  decide

/-- A left-hand side is never irreducible, over any ring. -/
theorem lhs_not_mem_irreducibles {R V I : Type*} [Ring R] (S : I → LinearReductionRule R V)
    (i : I) : (S i).lhs ∉ irreducibles S :=
  fun h => h i rfl

/-- For the empty family of rules every element of `V` is irreducible. -/
theorem irreducibles_empty_family :
    irreducibles (fun i : Empty => (i.elim : LinearReductionRule ℤ ℕ)) = Set.univ := by
  apply Set.ext
  intro X
  exact iff_of_true (fun i => i.elim) (Set.mem_univ X)

/-- An element `Y` of `RV` is irreducible for the one-step reduction iff no left-hand side
appears in `Y` with a non-zero coefficient. -/
theorem mem_normalForms_reduces_iff {R V I : Type*} [Ring R] (S : I → LinearReductionRule R V)
    (Y : V →₀ R) : Y ∈ Relation.normalForms (Reduces S) ↔ ∀ i, Y (S i).lhs = 0 := by
  constructor
  · intro h i
    by_contra hne
    exact h _ ⟨i, hne, rfl⟩
  · rintro h Z ⟨i, hi, -⟩
    exact hi (h i)

/-- The first bridge: for `R` nontrivial, `X ∈ V_irr` iff its basis vector `X ∈ RV` is a normal
form for the reduction relation `Reduces S` on `RV`. -/
theorem mem_irreducibles_iff_single_mem_normalForms {R V I : Type*} [Ring R] [Nontrivial R]
    (S : I → LinearReductionRule R V) (X : V) :
    X ∈ irreducibles S ↔ Finsupp.single X (1 : R) ∈ Relation.normalForms (Reduces S) := by
  rw [LinearReductionRule.RewritingLinearSanity.mem_normalForms_reduces_iff]
  refine forall_congr' fun i => ?_
  constructor
  · intro h
    exact Finsupp.single_eq_of_ne' h
  · intro h hX
    rw [hX, Finsupp.single_eq_same] at h
    exact one_ne_zero h

/-- The second bridge: the irreducible elements of `RV` for the one-step reduction are the
elements of `RV_irr`, the `R`-span of `V_irr` (the elements supported on `V_irr`). -/
theorem normalForms_reduces_eq_supported {R V I : Type*} [Ring R]
    (S : I → LinearReductionRule R V) :
    Relation.normalForms (Reduces S) =
      (Finsupp.supported R R (irreducibles S) : Set (V →₀ R)) := by
  apply Set.ext
  intro Y
  rw [LinearReductionRule.RewritingLinearSanity.mem_normalForms_reduces_iff, SetLike.mem_coe,
    Finsupp.mem_supported]
  constructor
  · intro h v hv i hvi
    exact (Finsupp.mem_support_iff.1 hv) (hvi ▸ h i)
  · intro h i
    by_contra hne
    exact h (Finsupp.mem_support_iff.2 hne) i rfl

/-- Over the zero ring the first bridge fails: every basis vector of `RV` is irreducible for the
one-step reduction, while `0 ∉ V_irr` for the rule `0 → 0` on `V = {0, 1}`. -/
theorem single_mem_normalForms_punit_not_mem_irreducibles :
    Finsupp.single (0 : Fin 2) (1 : PUnit.{1}) ∈ Relation.normalForms
        (Reduces (fun _ : Unit => (⟨0, 0⟩ : LinearReductionRule PUnit.{1} (Fin 2)))) ∧
      (0 : Fin 2) ∉
        irreducibles (fun _ : Unit => (⟨0, 0⟩ : LinearReductionRule PUnit.{1} (Fin 2))) :=
  ⟨(LinearReductionRule.RewritingLinearSanity.mem_normalForms_reduces_iff _ _).2
      fun _ => Subsingleton.elim _ _,
    fun h => h () rfl⟩

end LinearReductionRule.RewritingLinearSanity
