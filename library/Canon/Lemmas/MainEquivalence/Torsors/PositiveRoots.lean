import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# The sum of the positive roots

## Main results

* `RootPairing.Base.exists_sum_isPos_eq`: the sum of the positive roots is a sum of simple roots.
-/

namespace RootPairing.Base

variable {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic]

/-- **The sum of the positive roots** is a sum of simple roots. -/
theorem exists_sum_isPos_eq (b : P.Base) :
    ∃ n : b.support → ℕ, ∑ᶠ (i) (_ : b.IsPos i), P.root i = ∑ i, n i • P.root i := by
  suffices h : ∑ᶠ (i) (_ : b.IsPos i), P.root i ∈
      Submodule.span ℕ (Set.range fun i : b.support => P.root i) by
    obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℕ).1 h
    exact ⟨n, hn.symm⟩
  have hs {i : ι} (hi : i ∈ b.support) :
      P.root i ∈ Submodule.span ℕ (Set.range fun i : b.support => P.root i) :=
    Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  exact finsum_mem_induction (· ∈ Submodule.span ℕ _) (zero_mem _) (fun _ _ => add_mem) fun i hi =>
    IsPos.induction_on_add hi (fun i hi => hs hi) fun i j k hk hi hj => hk ▸ add_mem hi (hs hj)

end RootPairing.Base
