import Canon.Lemmas.Lie.ReductiveDecomposition

/-!
# Invariants and coinvariants of reductive Lie algebras

Over a field of characteristic zero the invariants of a locally finite representation of a reductive
Lie algebra meet the values of the derived algebra in zero only.

## Main result

* `StatementNotions.CommutingPairs.eq_zero_of_mem_iSup_range`
-/

noncomputable section

namespace StatementNotions.CommutingPairs

/-- **Invariants inject into coinvariants**: an invariant vector of a locally finite representation
of a reductive Lie algebra that is a sum of values of elements of the derived algebra is zero. -/
theorem eq_zero_of_mem_iSup_range {K L M : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L]
    (hL : LieAlgebra.radical K L = LieAlgebra.center K L) [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M]
    (hM : ∀ m : M, ∃ N : LieSubmodule K L M, FiniteDimensional K N ∧ m ∈ N) {m : M}
    (hm : ∀ x : L, ⁅x, m⁆ = 0)
    (hm' : m ∈ ⨆ x : LieAlgebra.derivedSeries K L 1,
      LinearMap.range (LieModule.toEnd K L M (x : L))) : m = 0 := by
  have := LieAlgebra.hasTrivialRadical_derivedSeries_of_radical_eq_center hL
  let D := LieAlgebra.derivedSeries K L 1
  obtain ⟨N, hN, hm₁⟩ : ∃ N : LieSubmodule K L M, FiniteDimensional K N ∧ m ∈ ⁅D, N⁆ := by
    clear hm
    induction hm' using Submodule.iSup_induction' with
    | mem x m h =>
      obtain ⟨n, rfl⟩ := h
      obtain ⟨N, hN, hn⟩ := hM n
      exact ⟨N, hN, LieSubmodule.lie_mem_lie x.2 hn⟩
    | zero => exact ⟨⊥, inferInstance, zero_mem _⟩
    | add m m' _ _ h h' =>
      obtain ⟨N, hN, h⟩ := h
      obtain ⟨N', hN', h'⟩ := h'
      exact ⟨N ⊔ N', inferInstanceAs (FiniteDimensional K ↥(N.toSubmodule ⊔ N'.toSubmodule)),
        add_mem (LieSubmodule.mono_lie_right D le_sup_left h)
          (LieSubmodule.mono_lie_right D le_sup_right h')⟩
  obtain ⟨C, hC⟩ := LieAlgebra.IsKilling.exists_isCompl_lieSubmodule K D
    (LieModule.maxTrivSubmodule K D N)
  obtain ⟨c, hc, rfl⟩ : m ∈ C.toSubmodule.map (N.incl : N →ₗ[K] M) := by
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hm₁
    refine Submodule.span_le.2 ?_ hm₁
    rintro _ ⟨x, hx, n, hn, rfl⟩
    obtain ⟨w, hw, c, hc, h⟩ := (LieSubmodule.mem_sup _ _ _).1
      (hC.sup_eq_top ▸ LieSubmodule.mem_top (⟨n, hn⟩ : N))
    refine ⟨⁅(⟨x, hx⟩ : D), c⁆, C.lie_mem hc, ?_⟩
    have h' : (w : M) + c = n := congrArg Subtype.val h
    have hw' : ⁅x, (w : M)⁆ = 0 := congrArg Subtype.val (hw ⟨x, hx⟩)
    change ⁅x, (c : M)⁆ = ⁅x, n⁆
    rw [← h', lie_add, hw', zero_add]
  have : c ∈ LieModule.maxTrivSubmodule K D N ⊓ C := ⟨fun x => Subtype.ext (hm x), hc⟩
  rw [hC.inf_eq_bot] at this
  exact congrArg Subtype.val ((LieSubmodule.mem_bot _).1 this)

end StatementNotions.CommutingPairs

end
