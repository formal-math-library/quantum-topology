/-
The weights of the Weyl alcove lie on no wall of the linkage relation.
-/
import Canon.Lemmas.RootSystem.AlcoveWalls
import Canon.Lemmas.RootSystem.Walls.Maps
import Canon.Lemmas.RootSystem.Walls.Reflection

/-!
# The weights of the Weyl alcove are regular

Let `C` be a Cartan datum and `ℓ` a natural number, with the walls `⟨v, β^∨⟩ = n` of the
linkage relation at `ℓ` (`QuantumGroup.CartanDatum.IsWallAt`).  A weight `x` is regular at `ℓ`
when the point `x + ρ` lies on no wall.

* `QuantumGroup.CartanDatum.IsSimple.isRegularAt_of_mem_alcove`: the weights of the Weyl alcove
  of the Cartan datum of a simple Lie algebra are regular, in both cases of the alcove.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The weights of the Weyl alcove at `ℓ` are regular at `ℓ`: for a weight `x` of the alcove
the number `ℓ` divides none of the integers `(β, x + ρ)`, `β` a positive root, so that the
point `x + ρ` lies on no wall. -/
theorem IsSimple.isRegularAt_of_mem_alcove (hC : C.IsSimple) {ℓ : ℕ} {x : I → ℤ}
    (hx : x ∈ C.alcove ℓ) : C.IsRegularAt ℓ x :=
  C.isRegularAt_iff_forall_not_dvd_form.2 fun _ hβ => hC.not_dvd_form_of_mem_alcove hx hβ

end QuantumGroup.CartanDatum
