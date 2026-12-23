/-
Isomorphisms of λ-lattices of commuting squares are recognised on their first two rows.
-/
import Canon.Lemmas.LambdaLattice.CommutingSquaresModulus

/-!
# Lattices of commuting squares are determined by two rows

An isomorphism of star-algebras that carries the algebras `A 0 j` and `A 1 j` of one λ-lattice of
commuting squares onto those of another, the Jones projections to the Jones projections, and the
vertical expectation of the first row to that of the other, is an isomorphism of the lattices:
`e i` implements the expectation of `A i j` onto `A (i + 1) j`.

## Main results

* `FarTopology.Subfactor.FreeComposition.mem_alg_of_rows`
* `FarTopology.Subfactor.FreeComposition.isomorphic_of_rows`
-/

namespace FarTopology.Subfactor.FreeComposition

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : CommutingSquareLattice 𝔄} {L' : CommutingSquareLattice 𝔅}

/-- A map that keeps the first two rows and the Jones projections keeps all rows. -/
theorem mem_alg_of_rows (φ : 𝔄 ≃⋆ₐ[ℂ] 𝔅) (h0 : ∀ j, ∀ x ∈ L.alg 0 j, φ x ∈ L'.alg 0 j)
    (h1 : ∀ j, ∀ x ∈ L.alg 1 j, φ x ∈ L'.alg 1 j) (he : ∀ j, φ (L.e j) = L'.e j) :
    ∀ i j, ∀ x ∈ L.alg i j, φ x ∈ L'.alg i j := by
  intro i
  induction i with
  | zero => exact h0
  | succ i ih =>
    intro j x hx
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact h1 j x hx
    rcases Nat.lt_or_ge i j with hij | hji
    · have hx' := L.alg_succ_le i j hx
      have h := L.e_mul_mul_e_eq' hi hij hx'
      rw [L.el_of_mem hx] at h
      have h' := L'.e_mul_mul_e_eq' hi hij (ih j x hx')
      have hsub : (φ x - L'.el i j (φ x)) * L'.e i = 0 := by
        rw [sub_mul, ← h', ← he, ← map_mul, ← map_mul, ← map_mul, h, sub_self]
      rw [sub_eq_zero.1 (L'.eq_zero_of_mul_e_eq_zero' hi
        (sub_mem (ih j x hx') (L'.alg_succ_le i j (L'.el_mem i j _))) hsub)]
      exact L'.el_mem i j _
    · rw [L.alg_eq_bot (i + 1) j (by omega), StarSubalgebra.mem_bot] at hx
      obtain ⟨c, rfl⟩ := hx
      rw [AlgHomClass.commutes φ c]
      exact algebraMap_mem _ c

/-- **Two rows determine the lattice.** -/
theorem isomorphic_of_rows (φ : 𝔄 ≃⋆ₐ[ℂ] 𝔅) (h0 : ∀ j x, x ∈ L.alg 0 j ↔ φ x ∈ L'.alg 0 j)
    (h1 : ∀ j x, x ∈ L.alg 1 j ↔ φ x ∈ L'.alg 1 j) (he : ∀ j, φ (L.e j) = L'.e j)
    (hel : ∀ j x, x ∈ L.alg 0 j → φ (L.el 0 j x) = L'.el 0 j (φ x)) : L.Isomorphic L' := by
  refine CommutingSquareLattice.isomorphic_of_forall_mem_iff φ (fun i j x => ⟨?_, fun hx => ?_⟩)
    he hel
  · exact mem_alg_of_rows φ (fun j x hx => (h0 j x).1 hx) (fun j x hx => (h1 j x).1 hx) he i j x
  · rw [← φ.symm_apply_apply x]
    exact mem_alg_of_rows φ.symm (fun j y hy => (h0 j _).2 (by rwa [φ.apply_symm_apply]))
      (fun j y hy => (h1 j _).2 (by rwa [φ.apply_symm_apply]))
      (fun j => by rw [← he j, φ.symm_apply_apply]) i j _ hx

end FarTopology.Subfactor.FreeComposition
