import Canon.Lemmas.Links3.Proofs.PlanarAlgebra.NetworkValue

/-!
# The value of a tangle in a planar algebra

A tangle whose boxes are labelled through a labelling `x` by boxes of a subfactor calculus has a
value.  When it has as many end points above as below and an unshaded region on its left, so that it
lies in the domain of a planar algebra, the value is the image of the tangle in the planar algebra
of the calculus, presented by the boxes themselves.

## Main results

* `Published3.Links.PlanarAlgebra.tangleVal_eq_toFun`: the value is the image.
-/

namespace Published3.Links.PlanarAlgebra

open PlanarAlgebraB (TangleB)
open PlanarEmbedding SubfactorCalculus

universe u

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
  (K : SubfactorCalculus W) {L : ℕ → Type u} {x : ∀ k, L k → W false}
  (hx : ∀ k l, x k l ∈ K.gr false (k + k))

/-- **The value of a tangle** is its image under the official presentation of the planar algebra,
each label being replaced by the box it stands for. -/
theorem tangleVal_eq_toFun {k : ℕ} (T : TangleB L false k k) :
    K.tangleVal hx T = EndBox.val (K.presentation.toFun k (MonoidAlgebra.of ℂ _
      (relabel (fun k l => (EndBox.of (x k l) (hx k l) : K.EndBox k)) T))) := by
  rw [K.presentation_of, K.val_valHom, tangleVal_relabel K hx]

end Published3.Links.PlanarAlgebra
