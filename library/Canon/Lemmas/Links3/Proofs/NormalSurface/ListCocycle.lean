import Canon.Lemmas.NormalSurfaces.Haken.CoverList
import Canon.Lemmas.FurtherNotions.SimplicialCocycle

/-!
# Cocycles on a listed complex

A proof about normal surfaces gives a simplicial complex by a list of its members, and the value
mod 2 of every pair of labels by a list of zeros and ones.  Its test
`NormalSurfaces.Haken.isCocycleList` finds out whether the values are an official 1-cocycle with
values in the group of order two.

## Main definitions

* `Published3.Links.ListCocycle.memberComplex`: the complex that the members span.

## Main results

* `Published3.Links.ListCocycle.isCocycleList_iff`
-/

open NormalSurfaces.Haken Published2

namespace Published3.Links.ListCocycle

/-- The simplicial complex whose vertices are the labels that occur in the members of a list and
whose simplices are the sets of labels of one member. -/
def memberComplex (L : List (List ℕ)) : AbstractSimplicialComplex {v : ℕ // ∃ l ∈ L, v ∈ l} where
  faces := {s | s.Nonempty ∧ ∃ l ∈ L, ∀ v ∈ s, v.1 ∈ l}
  isRelLowerSet_faces s hs := ⟨hs.1, fun _ ht ht' => ⟨ht', hs.2.imp fun _ h => ⟨h.1, fun v hv =>
    h.2 v (ht hv)⟩⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, v.2.imp fun _ h => ⟨h.1, by simpa using h.2⟩⟩

/-- **The test for cocycles** recognises the 1-cocycles with values in the group of order two. -/
theorem isCocycleList_iff (c : ℕ × List (List ℕ)) (s : List ℕ) :
    isCocycleList c s = true ↔
      ∃! z : SimplicialCocycle (memberComplex c.2) (Multiplicative (ZMod 2)),
        ∀ u v, {u, v} ∈ memberComplex c.2 →
          z u v = Multiplicative.ofAdd (edgeBit (c.1 + 1) s u v : ZMod 2) := by
  have key : ∀ u v w : ℕ, (edgeBit (c.1 + 1) s u v + edgeBit (c.1 + 1) s v w) % 2 =
      edgeBit (c.1 + 1) s u w ↔ (edgeBit (c.1 + 1) s u v : ZMod 2) + edgeBit (c.1 + 1) s v w =
        edgeBit (c.1 + 1) s u w := fun u v w => by
    rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', edgeBit, edgeBit, edgeBit, Nat.mod_mod]
  simp only [isCocycleList, List.all_eq_true, beq_iff_eq, key]
  have hmul : ∀ x y z : ZMod 2, (Multiplicative.ofAdd x * .ofAdd y = .ofAdd z) ↔ x + y = z :=
    fun x y z => by rw [← ofAdd_add, Multiplicative.ofAdd.injective.eq_iff]
  simp only [SimplicialCocycle.existsUnique_iff, hmul]
  constructor
  · rintro h σ ⟨-, l, hl, hσ⟩ u hu v hv w hw
    exact h l hl u (hσ u hu) v (hσ v hv) w (hσ w hw)
  · intro h l hl u hu v hv w hw
    have hσ : {⟨u, l, hl, hu⟩, ⟨v, l, hl, hv⟩, ⟨w, l, hl, hw⟩} ∈ memberComplex c.2 :=
      ⟨Finset.insert_nonempty _ _, l, hl, by simp [hu, hv, hw]⟩
    exact h _ hσ ⟨u, l, hl, hu⟩ (by simp) ⟨v, l, hl, hv⟩ (by simp) ⟨w, l, hl, hw⟩ (by simp)

end Published3.Links.ListCocycle
