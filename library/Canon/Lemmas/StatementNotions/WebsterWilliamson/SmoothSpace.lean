import Canon.Lemmas.StatementNotions.WebsterWilliamson.AlgebraicQuotient
import Canon.StatementNotions.WebsterWilliamson.WeightsSystem.SmoothSpace

/-!
# The space of a closed braid is smooth

## Main results

* `WebsterWilliamson.braidStack.hasSmoothSpace`
-/

open AlgebraicGeometry CategoryTheory

namespace WebsterWilliamson.braidStack

variable {k : Type} [Field k] {n : ℕ} (w : List (Fin (n - 1) × Bool))

instance : Algebra.Smooth k (CoordinateRing w k) :=
  have : Algebra.Smooth k (MvPolynomial (Place w) k) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth (MvPolynomial (Place w) k) (CoordinateRing w k) :=
    .of_isLocalization_Away (determinant w k)
  .comp k (MvPolynomial (Place w) k) _

instance hasSmoothSpace : Fact (braidStack w k).HasSmoothSpace :=
  ⟨_, smooth_algSpec (.of k (CoordinateRing w k)), ⟨isoAlgSpec
    (corepresentableByOfExistsUnique (universalPoint w k) fun B y ↦
      let ⟨f, hf, hf'⟩ := existsUnique_mapPoint (B := B) y
      ⟨CommAlgCat.ofHom f, hf, fun g hg ↦ CommAlgCat.hom_ext (hf' g.hom hg)⟩)⟩⟩

end WebsterWilliamson.braidStack
