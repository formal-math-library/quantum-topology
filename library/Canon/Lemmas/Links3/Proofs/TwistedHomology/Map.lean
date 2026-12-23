/-
The map of twisted chains of the proofs is the official one.
-/
import Canon.Lemmas.TwistedAlexander.ChangeOfGroup
import Canon.Published3.TwistedHomology.Map

/-!
# Functoriality of the chains with twisted coefficients

Let `e : G → H` be a homomorphism of groups, `θ : L → M` a map of simplicial sets and `φ : A → B`
a map of representations, both compatible with the actions along `e`.  The proofs and the official
definition each have a map from the chains of `L` twisted by `A` to the chains of `M` twisted by
`B`.  Both complexes are the coinvariants of the same complex of representations, and the two maps
are equal.
-/

universe u

open CategoryTheory Opposite Simplicial Published3.TwistedHomology

namespace Published3.Links

/-- The official map of twisted chains is the map `Rep.twistedChainsMap` of the proofs. -/
theorem twistedChainsMap_eq {k G H : Type u} [CommRing k] [Group G] [Group H]
    {A : Rep.{u} k G} {B : Rep.{u} k H} {L : SimplicialObject (Action (Type u) G)}
    {M : SimplicialObject (Action (Type u) H)} (e : G →* H)
    (θ : L ⟶ M ⋙ Action.res (Type u) e) (φ : A ⟶ Rep.res e B) :
    Published3.twistedChainsMap e θ φ = Rep.twistedChainsMap e φ θ := by
  ext n : 1
  refine twistedChains_hom_ext fun x a => ?_
  have h : (Published3.twistedChainsMap e θ φ).f n (twistedChain A L n x a) =
      twistedChain B M n ((θ.app (op ⦋n⦌)).hom x) (φ.hom a) :=
    twistedChainsDesc_f_twistedChain _ _ _ n x a
  have h' := ConcreteCategory.congr_hom (Rep.twistedChainsι_twistedChainsMapF e φ θ n x) a
  exact h.trans h'.symm

end Published3.Links
