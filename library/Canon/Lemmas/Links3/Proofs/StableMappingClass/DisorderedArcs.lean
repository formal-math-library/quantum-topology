import Canon.Lemmas.Links3.Proofs.Surface.SymplecticAction
import Canon.Lemmas.StableMappingClass.Tower.StandardChain
import Canon.Published3.Surface.DisorderedArc

/-!
# The standard chain of loops

The loops `StableMappingClass.Tower.chainLoop` on a surface of genus `g` with one boundary circle
are the official loops that close up the standard disordered arcs, after the generators of the free
group are renamed.

## Main results

* `Published3.Links.DisorderedArcs.relabel_chainLoop`
-/

namespace Published3.Links.DisorderedArcs

open StableMappingClass.Tower SymplecticAction

variable {g : ℕ}

/-- The tails of the chain. -/
theorem relabel_chainTail (m : ℕ) : relabel g (chainTail g m) = (((List.finRange g).drop m).map
    fun k => .of (k, 0) * .of (k, 1) * (.of (k, 0))⁻¹).prod := by
  rw [chainTail, map_list_prod, List.map_drop, List.map_drop, List.map_ofFn, ← List.ofFn_eq_map]
  rfl

/-- **The standard chain.** The loops of the proof are the official ones. -/
theorem relabel_chainLoop (i : Fin (2 * g)) :
    relabel g (chainLoop g i) = disorderedArc g (i.cast (mul_comm 2 g)) := by
  have h1 : (i.cast (mul_comm 2 g)).divNat = ⟨i / 2, by omega⟩ := rfl
  have h2 : (i.cast (mul_comm 2 g)).modNat = 0 ↔ i.1 % 2 = 0 := Fin.ext_iff
  rw [chainLoop, disorderedArc, h1, ← relabel_chainTail]
  by_cases h : i.1 % 2 = 0
  · rw [if_pos h, if_pos (h2.2 h), map_mul, map_mul]
    rfl
  · rw [if_neg h, if_neg (mt h2.1 h), map_mul, mul_one]
    rfl

end Published3.Links.DisorderedArcs
