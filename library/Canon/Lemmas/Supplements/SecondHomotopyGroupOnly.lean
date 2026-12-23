import Canon.Lemmas.FoundationalLemmas.EilenbergMacLaneSpectrum.ZModTwo

/-!
# A space with no homotopy group but the second

The level two of the Eilenberg–MacLane spectrum of `ℤ/2` is path connected and simply connected,
its second homotopy group has two elements, and all higher ones are trivial.

## Main result

* `Supplements.exists_second_homotopyGroup_only`
-/

open FoundationalLemmas.EilenbergMacLaneSpectrum
open scoped Topology

namespace Supplements

/-- **A space with no homotopy group but the second:** it is path connected, and at every point the
fundamental group is trivial, the second homotopy group is not, and all higher ones are. -/
theorem exists_second_homotopyGroup_only :
    ∃ (X : Type) (_ : TopologicalSpace X), PathConnectedSpace X ∧
      ∀ x : X, Subsingleton (FundamentalGroup X x) ∧ Nontrivial (π_ 2 X x) ∧
        ∀ n ≥ 3, Subsingleton (π_ n X x) := by
  let S := spectrumOf (ZMod 2)
  have hS : PathConnectedSpace (S.space 2) := pathConnectedSpace_succ (ZMod 2) 1
  have key {n : ℕ} [Nonempty (Fin n)] {x y : S.space 2} (h : Subsingleton (π_ n (S.space 2) x)) :
      Subsingleton (π_ n (S.space 2) y) :=
    HomotopyGroup.subsingleton_of_joined (PathConnectedSpace.joined x y) h
  refine ⟨S.space 2, inferInstance, hS, fun x => ⟨?_, ?_, fun n hn => ?_⟩⟩
  · have := key (n := 1) (y := x) (subsingleton_level (ZMod 2) le_rfl (by decide))
    exact HomotopyGroup.pi1EquivFundamentalGroup.symm.subsingleton
  · refine not_subsingleton_iff_nontrivial.1 fun h => ?_
    have h2 : Subsingleton (π_ 2 (S.space 2) (S.base 2)) := key h
    have hc := (natCard_level (ZMod 2) 2).trans (Nat.card_zmod 2)
    exact absurd (hc.symm.trans_le (Finite.card_le_one_iff_subsingleton.2 h2)) (by decide)
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact key (subsingleton_level (ZMod 2) (by omega) (by omega))

end Supplements
