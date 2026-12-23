import Canon.Lemmas.Links3.Proofs.QuantumGroup.RankOneWeylModule
import Canon.Published3.QuantumGroup.WeylDividedVector

/-!
# The basis of a Weyl module of quantum `sl₂`

`Canon.LusztigSpecialisation.rankOneBasis` is the basis `v, F v, …, F^(j) v` of the Weyl module of
quantum `sl₂` with highest weight `j`.  The isomorphism of Weyl modules carries the official vectors
`Published3.QuantumGroup.weylDividedVector` to it.

## Main result

* `Published3.Links.RankOneBasis.existsUnique_weylDividedVector_eq_rankOneBasis`
-/

noncomputable section

open Canon.LusztigSpecialisation QuantumGroup

namespace Published3.Links.RankOneBasis

open Published3.QuantumGroup (weylDividedVector)

variable {k : Type} [Field k] [CharZero k] (ζ : kˣ) (j : ℕ)

/-- **The bases agree.**  There is exactly one linear bijection from the official Weyl module of
highest weight `j` onto that of the proofs that takes the official vectors `F^(r) v` to the basis of
the proofs and respects the action of the quantum group. -/
theorem existsUnique_weylDividedVector_eq_rankOneBasis :
    ∃! e : Tilting.WeylModule (CartanDatum.typeA 1) k ζ (fun _ => (j : ℤ)) ≃ₗ[k] rankOneWeyl ζ j,
      (∀ r : Fin (j + 1), e (weylDividedVector (CartanDatum.typeA 1) k ζ (fun _ => (j : ℤ)) 0 r) =
        rankOneBasis ζ j r) ∧
      ∀ u w, e (u • w) =
        (rankOneWeyl ζ j).action (RestrictedUq.otherEquiv (CartanDatum.typeA 1) k ζ u) (e w) := by
  obtain ⟨e, ⟨he, hu⟩, huniq⟩ := existsUnique_weylModule_equiv_rankOneWeyl ζ j
  refine ⟨e, ⟨fun r => ?_, hu⟩, fun e' ⟨he', hu'⟩ => huniq e' ⟨?_, hu'⟩⟩
  · rw [rankOneBasis_apply, weylDividedVector, hu, he, RestrictedUq.otherEquiv_F]
    rfl
  · have h := he' 0
    rw [rankOneBasis_apply, weylDividedVector, Fin.val_zero, RestrictedUq.F_zero, one_smul] at h
    rw [h, Canon.lusztigForm.dividedF_zero, map_one, one_smul]

end Published3.Links.RankOneBasis
