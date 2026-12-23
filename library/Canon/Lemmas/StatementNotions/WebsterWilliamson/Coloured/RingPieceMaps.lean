import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.RingPiece
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebRingMaps
import Canon.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Degrees of products and images in the ring of a web

## Main results

* `WebsterWilliamson.Web.mul_mem_ringPiece`: products.
* `WebsterWilliamson.Web.edgeClass_mem_ringPiece`: the classes of an edge.
* `WebsterWilliamson.Web.Hom.ringMap_mem_ringPiece`: the homomorphism of a map of webs.
-/

open MvPolynomial Soergel

noncomputable section

namespace WebsterWilliamson.Web

variable {N : ℕ} {V W : Web N} {R : Type} [CommRing R] {p q : ℤ}

theorem mul_mem_ringPiece {y z : W.ring R} (hy : y ∈ W.ringPiece R p) (hz : z ∈ W.ringPiece R q) :
    y * z ∈ W.ringPiece R (p + q) := by
  obtain ⟨f, hf, rfl⟩ := hy
  obtain ⟨g, hg, rfl⟩ := hz
  exact ⟨f * g, IsWeightedHomogeneous.mul hf hg, map_mul (Ideal.Quotient.mkₐ R _) f g⟩

theorem edgeClass_mem_ringPiece {x : W.Edge} {f : blockInvariants R (W.edge x)}
    (hf : IsWeightedHomogeneous (fun _ ↦ (2 : ℤ)) f.1 p) : W.edgeClass R x f ∈ W.ringPiece R p :=
  ⟨_, isWeightedHomogeneous_rename hf, rfl⟩

theorem Hom.ringMap_mem_ringPiece [IsDomain R] [Fintype W.Edge] (f : V.Hom W) {y : W.ring R}
    (hy : y ∈ W.ringPiece R p) : f.ringMap R y ∈ V.ringPiece R p := by
  obtain ⟨g, hg, rfl⟩ := hy
  exact ⟨_, isWeightedHomogeneous_rename hg, (f.ringMap_toRing g).symm⟩

end WebsterWilliamson.Web
