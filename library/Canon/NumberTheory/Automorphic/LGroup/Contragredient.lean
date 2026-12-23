import Canon.AlgebraicGeometry.Group.Reductive.Pinning
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.RingTheory.Bialgebra.Equiv

noncomputable section

namespace HopfAlgebra.SplitReductiveGroup

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] {G : SplitReductiveGroup k H ι X Y}

namespace Pinning

/-- The comorphism `k[x] → k[x]`, `x ↦ -x`, of the negation `x ↦ -x` of the additive group
`𝔾_a = Spec k[x]`: precomposing a root homomorphism `u : 𝔾_a → G` with negation is
`neg^* ∘ u^*` on comorphisms.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.3.2, unnumbered, p. 30.
Catalogue: rt-def-duality-involution. -/
def gaNeg (k : Type*) [CommRing k] : Polynomial k →ₐ[k] Polynomial k :=
  Polynomial.aeval (-Polynomial.X)

/-- `gaNeg` sends the coordinate `x` to `-x`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.3.2, unnumbered, p. 30.
Catalogue: rt-def-duality-involution. -/
@[simp] lemma gaNeg_X : gaNeg k (Polynomial.X : Polynomial k) = -Polynomial.X :=
  Polynomial.aeval_X _

/-- Prasad's duality involution of the pinned split reductive group `(G, P)`: a group-scheme
automorphism `θ` of `G` (a bialgebra automorphism of `H = k[G]`) which
* acts on the maximal torus by `t ↦ w(t⁻¹)` for an element `w` of the Weyl group, i.e.
  `T ↪ G ∘ θ = (χ ↦ -(w • χ)) ∘ (T ↪ G)` on comorphisms (the source's `w` is `w₀`, forced by
  the second law), and
* negates the pinning: for every simple root `α_i` there is a simple root `α_j` with
  `θ(u_i(x)) = u_j(-x)`.
The source's `d = c ∘ Ad(ρ̌(-1))` is the unique such automorphism (a theorem, not part of the
definition); it is an involution.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.3.2, unnumbered, p. 30.
Catalogue: rt-def-duality-involution. -/
structure IsDualityInvolution (P : G.Pinning) (θ : H ≃ₐc[k] H) : Prop where
  /-- On `T`, `θ` is `t ↦ w(t⁻¹)` for some `w ∈ W`: `χ ↦ -(w • χ)` on `k[X]`. -/
  exists_weyl_torus_comp : ∃ w ∈ G.rootDatum.weylGroup,
    (G.torus : H →ₐ[k] AddMonoidAlgebra k X).comp (θ : H →ₐ[k] H) =
      (AddMonoidAlgebra.mapDomainBialgHom k (-DistribSMul.toAddMonoidHom X w) :
        AddMonoidAlgebra k X →ₐ[k] AddMonoidAlgebra k X).comp (G.torus : H →ₐ[k] _)
  /-- `θ` negates the pinning: `θ ∘ u_i = u_j ∘ (x ↦ -x)` for a simple `j`. -/
  negates_pinning : ∀ i : P.base.support, ∃ j : P.base.support,
    (P.rootHom i).comp (θ : H →ₐ[k] H) = (gaNeg k).comp (P.rootHom j)

end Pinning

end HopfAlgebra.SplitReductiveGroup
