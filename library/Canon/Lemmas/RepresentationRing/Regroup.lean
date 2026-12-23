/-
Direct sums of members of a family of modules, with multiplicities.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Direct sums with multiplicities

Let `V k`, `k : ℕ`, be modules over a ring `A`.  A finite direct sum of members of the family can be
written as a product over a finite index set `ι` of the modules `V (m i)`, or as the direct sum of
the modules `V k ^ c k` with multiplicities `c k`.  Here we pass between the two forms.

## Main results

* `ComparisonTheorems.RepresentationRing.directSumEquivPi`: a sum with multiplicities as a finite product.
* `ComparisonTheorems.RepresentationRing.exists_pi_equiv_directSum`: a finite product as a sum with
  multiplicities.
-/

open scoped DirectSum

noncomputable section

namespace ComparisonTheorems.RepresentationRing

variable (A : Type*) [Ring A] (V : ℕ → Type*) [∀ k, AddCommGroup (V k)] [∀ k, Module A (V k)]

/-- The coordinates of an element of the direct sum of the modules `V k ^ c k`. -/
def directSumToPi (c : ℕ →₀ ℕ) :
    (⨁ k, (Fin (c k) → V k)) →ₗ[A] ((i : Σ k : c.support, Fin (c k)) → V i.1) where
  toFun x i := x i.1 i.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coordinates determine an element, and they are arbitrary. -/
theorem directSumToPi_bijective (c : ℕ →₀ ℕ) : Function.Bijective (directSumToPi A V c) := by
  refine ⟨fun x y hxy => DFinsupp.ext fun k => funext fun j => ?_, fun y => ?_⟩
  · exact congrFun hxy ⟨⟨k, Finsupp.mem_support_iff.2 fun h => (Fin.cast h j).elim0⟩, j⟩
  · refine ⟨DirectSum.mk (fun k => Fin (c k) → V k) c.support fun k j => y ⟨k, j⟩,
      funext fun i => ?_⟩
    change DirectSum.mk (fun k => Fin (c k) → V k) c.support (fun k j => y ⟨k, j⟩) i.1 i.2 = y i
    rw [DirectSum.mk_apply_of_mem i.1.2]
    rfl

/-- The direct sum of the modules `V k ^ c k` as a finite product. -/
def directSumEquivPi (c : ℕ →₀ ℕ) :
    (⨁ k, (Fin (c k) → V k)) ≃ₗ[A] ((i : Σ k : c.support, Fin (c k)) → V i.1) :=
  LinearEquiv.ofBijective (directSumToPi A V c) (directSumToPi_bijective A V c)

/-- The number of factors `V k` in the finite product is the multiplicity `c k`. -/
theorem card_factors (c : ℕ →₀ ℕ) (k : ℕ) :
    Nat.card {i : Σ k : c.support, Fin (c k) // (i.1 : ℕ) = k} = c k := by
  have hk : ∀ _ : Fin (c k), k ∈ c.support := fun j =>
    Finsupp.mem_support_iff.2 fun h => (Fin.cast h j).elim0
  let F : Fin (c k) → {i : Σ k : c.support, Fin (c k) // (i.1 : ℕ) = k} := fun j =>
    ⟨⟨⟨k, hk j⟩, j⟩, rfl⟩
  refine (Nat.card_eq_of_bijective F ⟨?_, ?_⟩).symm.trans (Nat.card_fin _)
  · intro j j' h
    simpa [F] using h
  · rintro ⟨⟨⟨k', hk'⟩, j⟩, rfl⟩
    exact ⟨j, rfl⟩

/-- A finite family of natural numbers is given by its multiplicities up to a bijection of the
indices. -/
theorem exists_multiplicities {ι : Type*} [Finite ι] (m : ι → ℕ) :
    ∃ (c : ℕ →₀ ℕ) (σ : ι ≃ Σ k : c.support, Fin (c k)),
      (∀ k, c k = Nat.card {i // m i = k}) ∧ m = fun i => ((σ i).1 : ℕ) := by
  let c : ℕ →₀ ℕ := Finsupp.ofSupportFinite (fun k => Nat.card {i // m i = k})
    ((Set.finite_range m).subset fun k hk => by
      by_contra h
      have : IsEmpty {i // m i = k} := ⟨fun i => h ⟨i.1, i.2⟩⟩
      exact hk Nat.card_of_isEmpty)
  have hc : ∀ k, c k = Nat.card {i // m i = k} := fun _ => rfl
  let m' : ι → c.support := fun i => ⟨m i, Finsupp.mem_support_iff.2 (by
    have : Nonempty {j // m j = m i} := ⟨⟨i, rfl⟩⟩
    rw [hc]
    exact Nat.card_pos.ne')⟩
  have hm' : ∀ k : c.support, Nat.card {i // m' i = k} = c k := fun k =>
    (Nat.card_congr (Equiv.subtypeEquivRight fun i => Subtype.ext_iff)).trans (hc k).symm
  exact ⟨c, (Equiv.sigmaFiberEquiv m').symm.trans
    (Equiv.sigmaCongrRight fun k => Finite.equivFinOfCardEq (hm' k)), hc, rfl⟩

/-- **A finite product of members of the family** is a direct sum of the modules `V k ^ c k`, where
`c k` is the number of indices of the factors `V k`. -/
theorem exists_pi_equiv_directSum {ι : Type*} [Finite ι] (m : ι → ℕ) :
    ∃ c : ℕ →₀ ℕ, (∀ k, c k = Nat.card {i // m i = k}) ∧
      Nonempty (((i : ι) → V (m i)) ≃ₗ[A] ⨁ k, (Fin (c k) → V k)) := by
  obtain ⟨c, σ, hc, hm⟩ := exists_multiplicities m
  refine ⟨c, hc, ?_⟩
  subst hm
  exact ⟨(LinearEquiv.piCongrLeft A (fun s : Σ k : c.support, Fin (c k) => V s.1) σ).trans
    (directSumEquivPi A V c).symm⟩

end ComparisonTheorems.RepresentationRing

end
