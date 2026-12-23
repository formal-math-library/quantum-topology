/-
The Weyl group of the root datum of `GL₃` acting on the six roots.
-/
import Canon.Lemmas.RootSystem.IntegralExamples
import Mathlib.LinearAlgebra.RootSystem.Reduced
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.Tactic

/-!
# The roots of `GL₃` under its Weyl group

Facts about the root pairing `RootPairingExamples.gl3` of type `A₂` with its base `gl3Base`,
whose simple roots `α = e₁ - e₂` and `β = e₂ - e₃` have the indices `0` and `1`, while `α + β`
has the index `2` and the negatives of these roots the indices `3`, `4`, `5`: the reflections in
coordinates, the positive roots, reducedness, and the permutation of the roots given by a product
of three reflections.
-/

open RootPairing

namespace RootPairingExamples

/-- The roots of `gl3` are the vectors `gl3Root`. -/
theorem gl3_root_apply (i : Fin 6) : gl3.root i = gl3Root i := rfl

/-- The reflection in the `i`-th root of `GL₃` in coordinates. -/
theorem gl3_reflection_apply (i : Fin 6) (x : ℤ × ℤ × ℤ) :
    gl3.reflection i x = x - (x.1 * (gl3Root i).1 + x.2.1 * (gl3Root i).2.1 +
      x.2.2 * (gl3Root i).2.2) • gl3Root i := rfl

/-- The positive roots of `GL₃` for the base `{α, β}` are `α`, `β` and `α + β`. -/
theorem gl3_isPos_iff (i : Fin 6) : gl3Base.IsPos i ↔ i ∈ ({0, 1, 2} : Finset (Fin 6)) := by
  rw [Base.isPos_iff, gl3_height]
  revert i
  decide

/-- The root datum of `GL₃` is reduced. -/
theorem gl3_isReduced : gl3.IsReduced := ⟨fun i j h => by
  by_contra hne
  refine h (LinearIndependent.pair_iff.2 fun s t hst => ?_)
  revert hne hst
  fin_cases i <;> fin_cases j <;> simp [gl3, gl3Root, Prod.ext_iff] <;> omega⟩

/-- The reflection in the `k`-th root permutes the indices of the roots of `GL₃` by `gl3Perm k`. -/
theorem gl3_weylGroupToPerm_ofIdx (k j : Fin 6) :
    gl3.weylGroupToPerm (weylGroup.ofIdx gl3 k) j = gl3Perm k j := by
  simp only [MonoidHom.domRestrict_apply, Equiv.indexHom_apply, weylGroup.ofIdx,
    Equiv.reflection_indexEquiv]
  rfl

/-- The product of a word of three reflections permutes the indices of the roots of `GL₃` by the
composite of the three permutations, the last letter acting first. -/
theorem gl3_weylGroupToPerm_three (a b c j : Fin 6) :
    gl3.weylGroupToPerm ([a, b, c].map (weylGroup.ofIdx gl3)).prod j =
      gl3Perm a (gl3Perm b (gl3Perm c j)) := by
  rw [List.map_cons, List.map_cons, List.map_singleton, List.prod_cons, List.prod_cons,
    List.prod_singleton, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    gl3_weylGroupToPerm_ofIdx, gl3_weylGroupToPerm_ofIdx, gl3_weylGroupToPerm_ofIdx]

/-- The root datum of `GL₃` has three positive roots. -/
theorem gl3_card_isPos : Nat.card {i // gl3Base.IsPos i} = 3 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight gl3_isPos_iff), Nat.card_eq_fintype_card,
    Fintype.card_coe]
  rfl

end RootPairingExamples
