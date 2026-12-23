import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.BunG.Isom.Chart

/-!
# Affine torsors over complete bases

Let `G` be smooth and linearly reductive.  A torsor over `Spec B` is the inverse image of that of
frames along a map from a smooth algebra `C`.  When `B` is complete for an ideal `J`, two torsors
with one reduction modulo `J` are isomorphic, as the scheme of isomorphisms is smooth.  So a
torsor over `B` comes from a complete algebra `B₀` as soon as the map of `C` modulo `J` does.
-/

noncomputable section

universe u

open TensorProduct RightComodule HopfAlgebra AffineTorsor
  SatakeTheory.RankOne.HopfAlgebra.AffineTorsor

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  [CommRing B] [Algebra k B]

/-- The algebra of isomorphisms of two torsors under a smooth group is smooth. -/
theorem smooth_isom (P Q : AffineTorsor k H B) : Algebra.Smooth B (isom P Q) :=
  have := P.isTorsor.faithfullyFlat
  have := Q.isTorsor.smooth
  have : Algebra.Smooth P.A (P.A ⊗[B] isom P Q) :=
    .of_equiv (P.isTorsor.isomTrivialization Q.isTorsor).symm
  .of_smooth_tensorProduct_of_faithfullyFlat P.A

end SatakeTheory.RankOne.LanglandsSpectral
