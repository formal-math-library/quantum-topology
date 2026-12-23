import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.Koszul
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Monotone.Basic

/-!
# Restricting a Koszul factorization to some of its rows

An additive map that kills the multiples of the second entries of the other rows reads the
differential at the sets of the given rows as a sum over these rows alone, the signs being theirs
when the rows are placed increasingly.
-/

namespace Canon.LinkHomology.KhovanovRozansky

/-- The differential at a set of the rows in the image, after a map that kills the multiples of the
second entries of the other rows. -/
theorem map_koszulDifferential_map {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N]
    {m m' : ℕ} {a b : Fin m → R} (f : R →+ N) (ι : Fin m' ↪ Fin m) (hι : StrictMono ι)
    (h0 : ∀ r, r ∉ Set.range ι → ∀ x, f (b r * x) = 0) (v : Finset (Fin m) → R)
    (S : Finset (Fin m')) :
    f (koszulDifferential a b v (S.map ι)) =
      (∑ i ∈ S, ((-1 : ℤ) ^ ((S.erase i).filter fun r => i < r).card) •
          f (a (ι i) * v ((S.erase i).map ι))) +
        ∑ i ∈ Sᶜ, ((-1 : ℤ) ^ (S.filter fun r => i < r).card) •
          f (b (ι i) * v ((insert i S).map ι)) := by
  have hsign : ∀ (T : Finset (Fin m')) (i : Fin m') (x : R),
      f (koszulSign (T.map ι) (ι i) * x) = ((-1 : ℤ) ^ (T.filter fun r => i < r).card) • f x := by
    intro T i x
    rw [← map_zsmul, zsmul_eq_mul]
    refine congrArg f (congrArg (· * x) ?_)
    rw [koszulSign, Finset.filter_map, Finset.card_map]
    push_cast
    congr 2
    exact Finset.filter_congr fun r _ => hι.lt_iff_lt
  have he : ∀ i : Fin m', (S.map ι).erase (ι i) = (S.erase i).map ι := fun i =>
    (Finset.map_erase ι S i).symm
  change f ((∑ r ∈ S.map ι, _) + ∑ r ∈ (S.map ι)ᶜ, _) = _
  rw [map_add, map_sum, map_sum, Finset.sum_map]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_
  · rw [he, mul_assoc, hsign]
  · rw [← Finset.sum_subset (s₁ := Sᶜ.map ι)]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.map_insert, mul_assoc, hsign]
    · intro r hr
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hr
      simpa using hi
    · intro r hr hr'
      rw [show koszulSign (S.map ι) r * b r * v (insert r (S.map ι)) =
        b r * (koszulSign (S.map ι) r * v (insert r (S.map ι))) by ring]
      refine h0 r (fun ⟨i, hi⟩ => ?_) _
      subst hi
      exact hr' (Finset.mem_map_of_mem ι (by simpa using hr))

end Canon.LinkHomology.KhovanovRozansky
