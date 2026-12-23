/-
The two conjugates of a cochain on a subgroup.
-/
import Canon.Lemmas.TensorCat.GroupTheoretical.TwistedAlgebraModules
import Canon.TensorCat.VecG.ConjugateCochain

/-!
# The two conjugates of a cochain on a subgroup

Let `ω` be a 3-cocycle on a group `G` and `ψ` a 2-cochain on a subgroup `L`. The proof of the
criterion for equivalent module categories of `Vec_G^ω` conjugates `ψ` by an element `g` as
`TensorCat.RightAction.IsTwistedGroupAlgebra.conjCochain`, a cochain on `g⁻¹ L g`, the preimage of
`L` under conjugation. The official notion `TensorCat.VecG.conjugateCochain` is a cochain on any
subgroup of `g⁻¹ L g`, the image of `L` under the inverse conjugation. The first is the second on
the whole of `g⁻¹ L g`, and the second is always a restriction of the first.

## Main results

* `SharedLemmas.conjCochain_eq_conjugateCochain`: the two cochains on `g⁻¹ L g` are equal.
* `SharedLemmas.conjugateCochain_eq_conjCochain_inclusion`: on a smaller subgroup the official
  cochain is the restriction of the other.
-/

namespace SharedLemmas

open TensorCat RightAction.IsTwistedGroupAlgebra VecG

variable {k : Type*} [Field k] {G : Type} [Group G] (ω : groupCohomology.mulCocycles₃ G kˣ)
  {L L' : Subgroup G} (ψ : L → L → kˣ) (g : G)

/-- The preimage of a subgroup under conjugation is its image under the inverse conjugation. -/
theorem comap_conj_eq_map_conj_inv (L : Subgroup G) (g : G) :
    L.comap (MulAut.conj g : G →* G) = L.map (MulAut.conj g⁻¹).toMonoidHom := by
  rw [map_inv]
  exact Subgroup.comap_equiv_eq_map_symm (MulAut.conj g) L

/-- **The two conjugates of a cochain are equal** on the conjugate subgroup `g⁻¹ L g`. -/
theorem conjCochain_eq_conjugateCochain :
    conjCochain ω ψ g = conjugateCochain ω g ψ (comap_conj_eq_map_conj_inv L g).le := by
  funext x y
  simp only [conjCochain, conjElem, conjugateCochain]
  rw [mul_comm (ω.1 _ _ _) (ψ _ _), mul_assoc]

/-- On any subgroup of `g⁻¹ L g` the official conjugate of a cochain is the restriction of the
other one. -/
theorem conjugateCochain_eq_conjCochain_inclusion
    (hL : L' ≤ L.map (MulAut.conj g⁻¹).toMonoidHom) (x y : L') :
    conjugateCochain ω g ψ hL x y =
      conjCochain ω ψ g (Subgroup.inclusion (hL.trans (comap_conj_eq_map_conj_inv L g).ge) x)
        (Subgroup.inclusion (hL.trans (comap_conj_eq_map_conj_inv L g).ge) y) := by
  rw [conjCochain_eq_conjugateCochain]
  rfl

end SharedLemmas
