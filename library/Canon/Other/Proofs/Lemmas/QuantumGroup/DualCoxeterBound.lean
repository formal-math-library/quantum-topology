import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Bounds

/-!
# The dual Coxeter number, the Coxeter number and the lacing number

The highest root of a simple Cartan datum is at most the lacing number times the highest short
root, and longer by exactly that factor, so the dual Coxeter number is at most the Coxeter number.
A lacing number other than one is minus an entry of the Cartan matrix.

## Main results

* `Canon.CartanDatum.IsSimple.two_le_coxeterNumber`
* `Canon.CartanDatum.IsSimple.dualCoxeterNumber_le_coxeterNumber`
* `Canon.CartanDatum.IsSimple.exists_a_eq_neg_lacingNumber`
-/

noncomputable section

namespace Canon.CartanDatum

variable {I : Type*} [Fintype I] {D : CartanDatum I}

omit [Fintype I] in
/-- The Coxeter number of a simple datum is at least two. -/
theorem IsSimple.two_le_coxeterNumber (h : D.IsSimple) : 2 ≤ D.coxeterNumber := by
  obtain ⟨φ, hφ⟩ := h.exists_isHighestShortRoot
  have e := h.two_mul_weightPairing_weylVector_highestShortRoot hφ
  have hp := weightPairing_pos (D := D) (μ := D.weylVector) (fun i => by simp [weylVector])
    hφ.mem_positiveRoots.2 (ne_zero_of_mem_positiveRoots hφ.mem_positiveRoots)
  have hf := h.1.form_self_pos hφ.mem_positiveRoots
  by_contra hlt
  have : (D.coxeterNumber : ℤ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 (Nat.lt_of_not_le hlt)
  nlinarith

/-- The dual Coxeter number of a simple datum is at most its Coxeter number. -/
theorem IsSimple.dualCoxeterNumber_le_coxeterNumber (h : D.IsSimple) :
    D.dualCoxeterNumber ≤ D.coxeterNumber := by
  obtain ⟨θ, hθ⟩ := h.exists_isHighestRoot
  obtain ⟨φ, hφ⟩ := h.exists_isHighestShortRoot
  have e₁ := IsHighestRoot.two_mul_weightPairing_weylVector hθ
  rw [h.form_highestRoot hθ hφ] at e₁
  have e₂ := h.two_mul_weightPairing_weylVector_highestShortRoot hφ
  have hle := weightPairing_mono (D := D) (x := D.weylVector) (fun i => by simp [weylVector])
    (h.highestRoot_le_lacingNumber_smul hθ hφ)
  rw [map_smul, smul_eq_mul] at hle
  have hpos := h.1.form_self_pos hφ.mem_positiveRoots
  have hθpos := h.1.form_self_pos hθ.1
  rw [h.form_highestRoot hθ hφ] at hθpos
  by_contra hlt
  have : (D.coxeterNumber : ℤ) + 1 ≤ D.dualCoxeterNumber := by exact_mod_cast Nat.lt_of_not_le hlt
  nlinarith

/-- A lacing number of a simple datum other than one is minus an entry of its Cartan matrix. -/
theorem IsSimple.exists_a_eq_neg_lacingNumber (h : D.IsSimple) (h1 : D.lacingNumber ≠ 1) :
    ∃ i j, D.a i j = -(D.lacingNumber : ℤ) := by
  have := h.2.1
  set S : Set ℕ := insert 1 {n | ∃ i j, i ≠ j ∧ (D.a i j).natAbs = n}
  have hfin : S.Finite := by
    refine Set.Finite.insert 1 ((Set.finite_range fun p : I × I => (D.a p.1 p.2).natAbs).subset ?_)
    rintro n ⟨i, j, -, e⟩
    exact ⟨(i, j), e⟩
  rcases Nat.sSup_mem (Set.insert_nonempty _ _) hfin.bddAbove with e | ⟨i, j, hij, e⟩
  · exact absurd e h1
  · refine ⟨i, j, ?_⟩
    have := D.a_nonpos hij
    rw [lacingNumber, ← e]
    omega

end Canon.CartanDatum

end
