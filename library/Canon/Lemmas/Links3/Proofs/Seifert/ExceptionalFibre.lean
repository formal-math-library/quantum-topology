/-
Exceptional fibres and the Euler number.
-/
import Canon.Lemmas.Links3.Seifert.EulerNumberMod
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.Roots
import Canon.Published3.Seifert.ExceptionalFibre

/-!
# Exceptional fibres of bordered Seifert groups

In a bordered Seifert group the exceptional fibre of a cone is that of the loop round the cone and
the regular fibre, and the sum of the fractions `β / α` modulo `N` is an Euler number.

## Main results

* `Published3.Links.isConeRoot_iff`: `UniversalPairing.IsConeRoot` is
  `Published3.Seifert.IsExceptionalFibre` for the generator of the cone and the fibre.
* `Published3.Links.universalPairing_eulerSum_eq`: `UniversalPairing.eulerSum` is up to sign
  `Published3.Seifert.eulerNumberMod`.
-/

namespace Published3.Links

open LowDimensionalTopology.SeifertBordered

variable {ε : Bool} {g q n : ℕ} {α : Fin q → ℕ} {β : Fin q → ℤ}

/-- The exceptional fibre of a cone of a bordered Seifert group is the one that belongs to the
generator of the cone and to the regular fibre. -/
theorem isConeRoot_iff {i : Fin q} {x : BorderedGroup ε g n α β} :
    UniversalPairing.IsConeRoot i x ↔
      Seifert.IsExceptionalFibre (α i) (β i) (UniversalPairing.coneElement i) fibre x :=
  ⟨fun h => ⟨h.pow_eq, h.zpow_eq⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The sum of the fractions `β / α` modulo `N` is up to sign the Euler number modulo `N` of the
closed Seifert fibred space with these invariants and `b = 0`. -/
theorem universalPairing_eulerSum_eq {N : ℕ} (hN : ∀ i, (α i).Coprime N) (β : Fin q → ℤ) (o : Bool)
    (g : ℕ) : UniversalPairing.eulerSum N α β =
      -Seifert.eulerNumberMod N ⟨0, o, g, Finset.univ.val.map fun i => (α i, β i)⟩ := by
  rw [Seifert.eulerNumberMod_eq fun x hx => ?_, Multiset.map_map, neg_neg, Int.cast_zero, zero_add]
  · rfl
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1
      (show x ∈ Finset.univ.val.map fun i => (α i, β i) from hx)
    exact hN i

end Published3.Links
