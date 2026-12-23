/-
Every regular weight is linked to a weight of the Weyl alcove.
-/
import Canon.Lemmas.RootSystem.Walls.Alcove
import Canon.Lemmas.RootSystem.Walls.Descent

/-!
# The descent into the Weyl alcove

Let `C` be the Cartan datum of a simple Lie algebra and `ℓ` a natural number.  The Weyl alcove
at `ℓ` is cut out by the walls `⟨v, α_i^∨⟩ = 0` of the simple roots and by its upper wall; a
regular weight that no wall separates strictly from a weight of the alcove lies in the alcove
(`QuantumGroup.CartanDatum.IsSimple.mem_alcove_of_notSeparatedAt`).

* `QuantumGroup.CartanDatum.IsSimple.exists_mem_alcove_isLinkedAt`: every regular weight is
  linked to a weight of the alcove, when the alcove contains `0`: the descent towards `0` ends
  at a regular weight that no wall separates from `0`.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- (G2.1) Every regular weight is linked to a weight of the Weyl alcove, when the alcove
contains `0`. -/
theorem IsSimple.exists_mem_alcove_isLinkedAt [DecidableEq I] (hC : C.IsSimple) {ℓ : ℕ}
    (h0 : (0 : I → ℤ) ∈ C.alcove ℓ) {x : I → ℤ} (hx : C.IsRegularAt ℓ x) :
    ∃ z ∈ C.alcove ℓ, C.IsLinkedAt ℓ x z := by
  obtain ⟨g, hg, hsep, -⟩ := exists_mem_linkageMaps_notSeparatedAt hC.1 ℓ 0 x
  exact ⟨_, hC.mem_alcove_of_notSeparatedAt h0 hsep (hx.dotAction hC.1 hg),
    isLinkedAt_iff_exists_mem_linkageMaps.2 ⟨g, hg, rfl⟩⟩

end QuantumGroup.CartanDatum
