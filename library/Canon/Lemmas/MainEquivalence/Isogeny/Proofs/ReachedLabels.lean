import Canon.Lemmas.MainEquivalence.Isogeny.LastParts
import Canon.Lemmas.SatakeTheory.ModuleFibre.ColourActions
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.Relabelling

/-!
# The labels at which a colour acts

A colour with several labels acts on a module at the labels of the module to which its labels go.  A
number for each label of the colour gives one for each label of the module, the sum over the labels
that go there.

## Main results

* `MainEquivalence.finsum_reachedNode_colourAction`: their sum over the labels at which the colour
  acts.
-/

universe u

open LanglandsStatement SatakeTheory.ModuleFibre

namespace MainEquivalence

/-- **The numbers of the labels at which a colour acts** have the sum of those of its labels. -/
theorem finsum_reachedNode_colourAction {n s : ℕ} {e : Fin (n + 1) → Fin s} {ν : Fin (n + 1) → ℤ}
    {p : Fin s → ℤ} (hp : ∀ j, p j = ∑ i with e i = j, ν i) :
    ∑ᶠ t ∈ (reachedNode (mapOperation (colourAction.{u + 1} n e))).punctured, p t = ∑ i, ν i := by
  have key : ∀ S : Set (Fin s), S = Finset.univ.image e → ∑ᶠ t ∈ S, p t = ∑ i, ν i := by
    rintro _ rfl
    rw [finsum_mem_coe_finset, Finset.sum_congr rfl fun j _ => hp j]
    exact Finset.sum_fiberwise_of_maps_to
      (fun i _ => Finset.mem_image_of_mem e (Finset.mem_univ i)) ν
  refine key _ ?_
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  refine Set.ext fun j => ⟨?_, fun ⟨i, hi⟩ => ⟨(0 : Fin 1), ⟨rfl, rfl⟩, e, rfl, i, hi⟩⟩
  rintro ⟨a, -, l, hl, i, rfl⟩
  obtain rfl : e = l := Option.some.inj hl
  exact ⟨i, rfl⟩

end MainEquivalence
