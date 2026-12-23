import Canon.Other.Proofs.Lemmas.Manifold.Link.LinkingCocycle
import Canon.Other.Proofs.Lemmas.Manifold.LinkingClass

/-!
# Combinations of linking numbers as classes

Given coefficients at the components of a link, the linking numbers weighted by them are a
homomorphism on the first homology of the complement.

## Main definitions

* `Canon.Link.linkingHom`

## Main results

* `Canon.Link.linkingHom_loopHomologyClass`
-/

noncomputable section

open Set
open scoped Manifold Real

namespace Canon.Link

variable (L : Link) {A : Type*} [AddCommGroup A]

/-- The linking numbers with the components weighted by `a` on the first homology. -/
def linkingHom (a : Fin L.numComponents → A) : singularHomology 1 ↥L.complement →+ A :=
  ∑ i, (zmultiplesHom A (a i)).comp ((Pi.evalAddMonoidHom (fun _ : Fin L.numComponents => ℤ) i).comp
    (L.linkingEquiv.toAddMonoidHom.comp (singularHomologyMap 1 L.complementMap)))

/-- On the class of a smooth loop it is the weighted sum of its linking numbers. -/
theorem linkingHom_loopHomologyClass (a : Fin L.numComponents → A) (c : C(Circle, ↥L.complement))
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ∀ i, AreDisjointLoops γ (L.curve i))
    (hc : ∀ t : ℝ, (c (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 3)) = γ t) :
    L.linkingHom a (loopHomologyClass c) = ∑ i, Canon.linkingNumber (hγ i) • a i := by
  simp only [linkingHom, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zmultiplesHom_apply, singularHomologyMap_loopHomologyClass]
  show L.linkingEquiv (loopHomologyClass (L.complementMap.comp c)) i • a i = _
  rw [L.linkingEquiv_loopHomologyClass i c (hγ i) hc]

end Canon.Link

end
