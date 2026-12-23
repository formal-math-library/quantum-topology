/-
The Weyl alcoves of a Cartan datum are finite sets.
-/
import Canon.Lemmas.RootSystem.CorootMarks
import Canon.Lemmas.RootSystem.LevelWeights

/-!
# Finiteness of the Weyl alcoves

For a Cartan datum `C` on a finite index type and a natural number `m`, the alcoves
`C.alcoveOf C.highestRoot m` and `C.alcoveOf C.highestShortRoot m` are finite, and so is the
Weyl alcove `C.alcove ℓ` of a quantum group at a root of unity (`CartanDatum.finite_alcove`).
The alcoves are empty unless the datum is indecomposable of finite type; then the coroot of the
highest root and that of the highest short root are combinations of the simple coroots with
positive coefficients, so that the inequality `⟨x + ρ, β^∨⟩ < m` bounds every coordinate of a
dominant weight `x`.  A Weyl alcove that is not empty contains the weight `0`
(`CartanDatum.zero_mem_alcove_of_mem`).
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The alcove bounded by an element of the root lattice grows with the bound. -/
theorem alcoveOf_mono (β : I → ℤ) {m n : ℕ} (h : m ≤ n) : C.alcoveOf β m ⊆ C.alcoveOf β n :=
  fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.trans_le (by exact_mod_cast h)⟩

/-- The alcove of the highest root is finite. -/
theorem finite_alcoveOf_highestRoot (m : ℕ) : (C.alcoveOf C.highestRoot m).Finite := by
  by_cases h : ∃ θ, IsGreatest C.roots θ
  · refine (C.finite_levelWeights h m).subset ?_
    rw [levelWeights_eq_alcoveLong, alcoveLong]
    exact C.alcoveOf_mono _ (Nat.le_add_right _ _)
  · convert Set.finite_empty
    refine Set.eq_empty_of_forall_notMem fun x hx => h ?_
    exact hx.1.exists_isGreatest_roots hx.2.1

/-- The alcove of the highest short root is finite: the marks of the coroot of the highest
short root are positive. -/
theorem finite_alcoveOf_highestShortRoot (m : ℕ) :
    (C.alcoveOf C.highestShortRoot m).Finite := by
  classical
  refine (Set.Finite.pi' fun _ : I => Set.finite_Icc (0 : ℤ) m).subset fun x hx j => ?_
  obtain ⟨hC, hI, hdom, hlt⟩ := hx
  rw [hC.corootPairing_highestShortRoot_add_rho C hI] at hlt
  have hmark := fun i => hC.one_le_corootPairing_highestShortRoot_single C hI i
  have hterm : ∀ i, 0 ≤ x i * C.corootPairing C.highestShortRoot (Pi.single i 1) := fun i =>
    mul_nonneg (hdom i) (le_trans zero_le_one (hmark i))
  have hj : x j ≤ x j * C.corootPairing C.highestShortRoot (Pi.single j 1) :=
    le_mul_of_one_le_right (hdom j) (hmark j)
  have hsum : x j ≤ ∑ i, x i * C.corootPairing C.highestShortRoot (Pi.single i 1) :=
    hj.trans (Finset.single_le_sum
      (f := fun i => x i * C.corootPairing C.highestShortRoot (Pi.single i 1))
      (fun i _ => hterm i) (Finset.mem_univ j))
  have hh : (1 : ℤ) ≤ C.coxeterNumber := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  exact ⟨hdom j, by linarith⟩

/-- The Weyl alcove of a quantum group at a root of unity is a finite set of weights. -/
theorem finite_alcove (ℓ : ℕ) : (C.alcove ℓ).Finite := by
  rw [alcove]
  split_ifs
  · exact C.finite_alcoveOf_highestRoot _
  · exact C.finite_alcoveOf_highestShortRoot _

/-- If the Weyl alcove of a quantum group contains a weight, it contains the weight `0`. -/
theorem zero_mem_alcove_of_mem {ℓ : ℕ} {x : I → ℤ} (hx : x ∈ C.alcove ℓ) :
    (0 : I → ℤ) ∈ C.alcove ℓ := by
  classical
  have h {β : I → ℤ} (hβ : β ∈ C.positiveRoots) {m : ℕ} (hx : x ∈ C.alcoveOf β m) :
      0 ∈ C.alcoveOf β m := by
    refine ⟨hx.1, hx.2.1, fun _ => le_rfl, lt_of_le_of_lt ?_ hx.2.2.2⟩
    refine Int.ediv_le_ediv (C.rootNorm_pos_of_mem_roots hβ.1) ?_
    rw [zero_add, form_add_right]
    linarith [C.form_nonneg hβ.2 hx.2.2.1]
  rw [alcove] at hx ⊢
  split_ifs at hx ⊢
  · exact h ⟨(hx.1.isGreatest_highestRoot hx.2.1).1, C.highestRoot_nonneg⟩ hx
  · exact h ⟨(hx.1.isGreatest_highestShortRoot hx.2.1).1.1,
      fun i => (hx.1.highestShortRoot_pos C hx.2.1 i).le⟩ hx

end CartanDatum

end QuantumGroup
