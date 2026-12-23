import Canon.Lemmas.Braid.Dehornoy.Arena
import Canon.Lemmas.Braid.Garside
import Canon.Lemmas.Garside.PermBraid

/-!
# The half twist of the positive braid monoid and the Garside element

The half twist `Braid.PositiveBraidMonoid.delta` lies in the monoid of positive braids, the
Garside element `Braid.garside` in the braid group. The map from the monoid to the group, which is
injective, sends the first to the second and no other element of the monoid.
-/

namespace SharedLemmasB

open Braid PositiveBraidMonoid

variable {n : ℕ}

/-- The half twist of the positive braid monoid represents the Garside element of the braid
group. -/
theorem toBraidGroup_delta (n : ℕ) : toBraidGroup n (delta n) = garside n := by
  refine (Garside.Perm.map_halfTwist (toBraidGroup n) _ _).trans ?_
  rw [garside_eq_halfTwist]
  congr 1
  funext i
  by_cases h : i < n - 1
  · rw [BraidGroup.σNat_of_lt h, ← toBraidGroup_σ]
    exact congrArg _ (gen_val ⟨i, h⟩)
  · rw [BraidGroup.σNat_of_le (not_lt.1 h)]
    exact (congrArg _ (dif_neg h)).trans (map_one (toBraidGroup n))

/-- The half twist is the only element of the positive braid monoid that represents the Garside
element. -/
theorem toBraidGroup_eq_garside_iff {x : PositiveBraidMonoid n} :
    toBraidGroup n x = garside n ↔ x = delta n := by
  rw [← toBraidGroup_delta]
  exact (injective_of_map_σ (toBraidGroup n) toBraidGroup_σ).eq_iff

end SharedLemmasB
