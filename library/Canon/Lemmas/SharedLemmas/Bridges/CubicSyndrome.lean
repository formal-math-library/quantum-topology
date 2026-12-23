import Canon.Lemmas.CubicCode.LatticeExcitation

/-!
# The syndrome of two patterns and the excitations of the cubic code

The proof that the cubic code has no strings works with `CubicCode.syndrome p q`, the syndrome of
two patterns of flips `p` and `q` on `ℤ³`.  The official notion is `Quantum.CubicCode.excitation P`,
the set of the generators that anticommute with a Pauli operator `P` on finitely many qubits.

The excitations of an operator are two syndromes, that of its bit flips at the `Z`-type generators
and that of its phase flips, inverted about the origin, at the `X`-type ones.  Conversely the
syndrome of two patterns with finite support is the excitation set of the operator of these bit
flips.  The syndrome is also defined for patterns with infinite support, where the official notion
is not; there it agrees on every finite set of sites with the excitations of an operator.

## Main results

* `SharedLemmas.CubicSyndrome.mem_excitation_iff`: the excitations as syndromes.
* `SharedLemmas.CubicSyndrome.exists_excitation_eq`: the syndromes as excitations.
* `SharedLemmas.CubicSyndrome.exists_excitation_iff`: the same on a finite set of sites, for any
  patterns.
-/

open CubicCode Quantum.CubicCode

namespace SharedLemmas.CubicSyndrome

/-- The generators excited by a Pauli operator are those at which the syndrome of its phase flips,
for the `X`-type, or of its bit flips, for the `Z`-type, is not zero. -/
theorem mem_excitation_iff (P : Qubit ℤ →₀ ZMod 2 × ZMod 2) (t : (Fin 3 → ℤ) ⊕ (Fin 3 → ℤ)) :
    t ∈ excitation P ↔
      Sum.elim (fun v => syndrome (fun u => (P (-u, 1)).2) (fun u => (P (-u, 0)).2) (-v))
        (syndrome (fun u => (P (u, 0)).1) fun u => (P (u, 1)).1) t = 1 := by
  rcases t with v | v
  · rw [Sum.elim_inl, ← pauliForm_generator_inl]
    rfl
  · rw [Sum.elim_inr, ← pauliForm_generator_inr]
    rfl

/-- The operator that flips the qubits of a finite set of sites in two given patterns. -/
theorem exists_bitFlips (p q : (Fin 3 → ℤ) → ZMod 2) (T : Finset (Fin 3 → ℤ)) :
    ∃ P : Qubit ℤ →₀ ZMod 2 × ZMod 2, (∀ r, (P r).2 = 0) ∧
      (∀ u ∈ T, (P (u, 0)).1 = p u ∧ (P (u, 1)).1 = q u) ∧ ∀ u ∉ T, ∀ j, P (u, j) = 0 := by
  classical
  refine ⟨Finsupp.onFinset (T ×ˢ Finset.univ)
    (fun r => if r.1 ∈ T then (![p r.1, q r.1] r.2, 0) else 0) fun r hr => ?_, fun r => ?_,
    fun u hu => ?_, fun u hu j => ?_⟩
  · by_contra h
    exact hr (if_neg fun h' => h (Finset.mem_product.2 ⟨h', Finset.mem_univ _⟩))
  · rw [Finsupp.onFinset_apply]
    split_ifs <;> rfl
  · simp [hu]
  · simp [hu]

/-- The syndrome of two patterns of flips with finite support is the excitation set of a Pauli
operator: the one that flips the first qubits in the first pattern and the second in the second. -/
theorem exists_excitation_eq {p q : (Fin 3 → ℤ) → ZMod 2} (hp : p.support.Finite)
    (hq : q.support.Finite) :
    ∃ P : Qubit ℤ →₀ ZMod 2 × ZMod 2, (∀ u, P (u, 0) = (p u, 0) ∧ P (u, 1) = (q u, 0)) ∧
      excitation P = Sum.inr '' {v | syndrome p q v = 1} := by
  obtain ⟨P, h2, hT, hT'⟩ := exists_bitFlips p q (hp.union hq).toFinset
  have hP : ∀ u, P (u, 0) = (p u, 0) ∧ P (u, 1) = (q u, 0) := fun u => by
    by_cases hu : u ∈ (hp.union hq).toFinset
    · exact ⟨Prod.ext (hT u hu).1 (h2 _), Prod.ext (hT u hu).2 (h2 _)⟩
    · have hu' : p u = 0 ∧ q u = 0 := by simpa using hu
      rw [hT' u hu, hT' u hu, hu'.1, hu'.2]
      exact ⟨rfl, rfl⟩
  refine ⟨P, hP, Set.ext fun t => ?_⟩
  rw [mem_excitation_iff]
  rcases t with v | v
  · simp [hP, syndrome]
  · simp [hP]

/-- The syndrome of any two patterns of flips agrees on a finite set of sites with the excitations
of a Pauli operator. -/
theorem exists_excitation_iff (p q : (Fin 3 → ℤ) → ZMod 2) (S : Finset (Fin 3 → ℤ)) :
    ∃ P : Qubit ℤ →₀ ZMod 2 × ZMod 2,
      ∀ v ∈ S, Sum.inr v ∈ excitation P ↔ syndrome p q v = 1 := by
  classical
  obtain ⟨P, -, hT, -⟩ := exists_bitFlips p q (S.biUnion fun v =>
    {v, v - Pi.single 0 1, v - Pi.single 1 1, v - Pi.single 2 1,
      v - (Pi.single 0 1 + Pi.single 1 1), v - (Pi.single 1 1 + Pi.single 2 1),
      v - (Pi.single 2 1 + Pi.single 0 1)})
  refine ⟨P, fun v hv => ?_⟩
  have h := fun u hu => hT u (Finset.mem_biUnion.2 ⟨v, hv, hu⟩)
  rw [mem_excitation_iff, Sum.elim_inr, syndrome, syndrome]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at h
  simp only [h]

end SharedLemmas.CubicSyndrome
