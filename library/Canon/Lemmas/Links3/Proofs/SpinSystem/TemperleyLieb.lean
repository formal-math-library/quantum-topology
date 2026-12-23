import Canon.Lemmas.Links3.Proofs.SpinSystem.IntervalAlgebras
import Canon.Lemmas.TensorTower.TemperleyLieb
import Canon.Published3.SpinSystem.TemperleyLieb

/-!
# Temperley–Lieb algebras in the infinite tensor power

Under the isomorphism of the two versions of the infinite tensor power of the algebra of `n × n`
matrices, the Temperley–Lieb algebras of the intervals and of all sites are the official ones. The
proofs number the projection of the sites `k` and `k + 1` by `k + 1`, and the official number is
`k`.

## Main results

* `Published3.Links.SpinSystem.towerEquiv_mem_temperleyLieb_iff`,
  `Published3.Links.SpinSystem.towerEquiv_mem_temperleyLieb_univ_iff`
-/

open TensorTower

namespace Published3.Links.SpinSystem

variable {n : ℕ}

/-- **Temperley–Lieb algebras of the intervals.** -/
theorem towerEquiv_mem_temperleyLieb_iff (i j : ℕ) (a : TensorTower n) :
    towerEquiv n a ∈ TensorPower.temperleyLieb n (Set.Ico i j) ↔ a ∈ tl n i j := by
  have h : TensorPower.temperleyLieb n (Set.Ico i j) =
      (tl n i j).map (towerEquiv n : TensorTower n →⋆ₐ[ℂ] TensorPower n) := by
    rw [TensorPower.temperleyLieb, tl, StarAlgHom.map_adjoin]
    refine congrArg (StarAlgebra.adjoin ℂ) (Set.ext fun e => ?_)
    constructor
    · rintro ⟨k, hk, hk', rfl⟩
      exact ⟨_, ⟨k + 1, Nat.succ_le_succ hk.1, hk'.2, rfl⟩, towerEquiv_jonesAt k _⟩
    · rintro ⟨_, ⟨m, hi, hj, rfl⟩, rfl⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ((Nat.le_add_left 1 i).trans hi)
      exact ⟨k, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, towerEquiv_jonesAt k _⟩
  rw [h]
  exact (towerEquiv n).injective.mem_set_image

/-- **The infinite Temperley–Lieb algebra.** -/
theorem towerEquiv_mem_temperleyLieb_univ_iff (a : TensorTower n) :
    towerEquiv n a ∈ TensorPower.temperleyLieb n Set.univ ↔ a ∈ tlTop n := by
  have h : TensorPower.temperleyLieb n Set.univ =
      (tlTop n).map (towerEquiv n : TensorTower n →⋆ₐ[ℂ] TensorPower n) := by
    refine le_antisymm (StarAlgebra.adjoin_le ?_) ?_
    · rintro _ ⟨k, -, -, rfl⟩
      exact ⟨_, jones_mem_tlTop (k + 1), towerEquiv_jonesAt k _⟩
    · rintro _ ⟨x, ⟨k, hx⟩, rfl⟩
      refine StarAlgebra.adjoin_mono ?_ ((towerEquiv_mem_temperleyLieb_iff 0 k x).2 hx)
      rintro e ⟨m, -, -, he⟩
      exact ⟨m, trivial, trivial, he⟩
  rw [h]
  exact (towerEquiv n).injective.mem_set_image

end Published3.Links.SpinSystem
