import Canon.QuantumGroup.SymmetricPair

/-!
# Diagram automorphisms preserve the symmetrizers

An automorphism of a Dynkin diagram preserves the Cartan matrix.  If the diagram is connected it
preserves the symmetrizers as well.

## Main results

* `QuantumGroup.CartanDatum.IsDiagramAutomorphism.d_apply_eq`
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} {C : CartanDatum I} {σ : Equiv.Perm I}

/-- **An automorphism of a connected Dynkin diagram preserves the symmetrizers**: any two nodes are
joined by a chain along which the entries `a i j` are not zero. -/
theorem IsDiagramAutomorphism.d_apply_eq (hσ : C.IsDiagramAutomorphism σ)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => C.cartan i j ≠ 0) i j) (i : I) :
    C.d (σ i) = C.d i := by
  -- the symmetrizers of the images are proportional to the symmetrizers
  have hall (i j : I) : C.d (σ i) * C.d j = C.d (σ j) * C.d i := by
    induction hconn i j with
    | refl => rfl
    | @tail k l _ hkl ih =>
      have h1 := C.symm k l
      have h2 := C.symm (σ k) (σ l)
      rw [hσ.cartan_apply, hσ.cartan_apply] at h2
      have h3 : (C.d (σ k) : ℤ) * C.d l = C.d (σ l) * C.d k :=
        mul_right_cancel₀ hkl (by linear_combination (C.d l : ℤ) * h2 - (C.d (σ l) : ℤ) * h1)
      have h4 : C.d (σ k) * C.d l = C.d (σ l) * C.d k := by exact_mod_cast h3
      refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (C.d_pos (σ k)) (C.d_pos k)) ?_
      linear_combination (C.d (σ k) * C.d l) * ih + (C.d (σ k) * C.d i) * h4
  -- a node with the least symmetrizer keeps it
  obtain ⟨j, -, hj⟩ := WellFounded.has_min (InvImage.wf C.d Nat.lt_wfRel.wf) Set.univ ⟨i, trivial⟩
  have h1 : C.d j ≤ C.d (σ j) := not_lt.1 (hj _ trivial)
  have h2 : C.d j ≤ C.d (σ.symm j) := not_lt.1 (hj _ trivial)
  have h3 := hall (σ.symm j) j
  rw [σ.apply_symm_apply] at h3
  have h4 : C.d (σ j) = C.d j := by
    refine le_antisymm (Nat.le_of_mul_le_mul_right ?_ (C.d_pos j)) h1
    exact (Nat.mul_le_mul_left _ h2).trans h3.ge
  have h5 := hall i j
  rw [h4, mul_comm (C.d j)] at h5
  exact Nat.eq_of_mul_eq_mul_right (C.d_pos j) h5

end QuantumGroup.CartanDatum
