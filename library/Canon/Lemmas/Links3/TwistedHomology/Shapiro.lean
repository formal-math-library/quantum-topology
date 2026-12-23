/-
Shapiro's lemma for chains with twisted coefficients.
-/
import Canon.Published3.TwistedHomology.Map
import Mathlib.RepresentationTheory.Induced

/-!
# Shapiro's lemma for the chains with twisted coefficients

Let `e : G → H` be a homomorphism of groups, `A` a representation of `G` and `M` a simplicial set
with an action of `H`.  The map from the chains of `M`, with the action of `G` through `e`, twisted
by `A` to the chains of `M` twisted by the induced representation that sends the class of `x ⊗ a` to
the class of `x ⊗ ⟦1 ⊗ a⟧` is an isomorphism.
-/

universe u

open CategoryTheory Opposite Simplicial

noncomputable section

namespace Published3.TwistedHomology

variable {k G H : Type u} [CommRing k] [Group G] [Group H] (e : G →* H)

/-- The map of twisted chains `twistedChainsMap` sends the class of `x ⊗ a` to the class of
`θ x ⊗ φ a`. -/
theorem twistedChainsMap_f_twistedChain {A : Rep.{u} k G} {B : Rep.{u} k H}
    {L : SimplicialObject (Action (Type u) G)} {M : SimplicialObject (Action (Type u) H)}
    (θ : L ⟶ M ⋙ Action.res (Type u) e) (φ : A ⟶ Rep.res e B) (n : ℕ)
    (x : (L.obj (op ⦋n⦌)).V) (a : A.V) :
    (twistedChainsMap e θ φ).f n (twistedChain A L n x a) =
      twistedChain B M n ((θ.app (op ⦋n⦌)).hom x) (φ.hom a) :=
  twistedChainsDesc_f_twistedChain _ _ _ n x a

/-- The map from a representation to the representation that it induces, `a ↦ ⟦1 ⊗ a⟧`. -/
def indUnit (A : Rep.{u} k G) : A ⟶ Rep.res e (Rep.ind e A) :=
  Rep.indResHomEquiv e A (Rep.ind e A) (𝟙 _)

/-- The value of the unit `indUnit`. -/
theorem indUnit_apply (A : Rep.{u} k G) (a : A.V) :
    (indUnit e A).hom a = Representation.IndV.mk e A.ρ 1 a :=
  rfl

/-- **Shapiro's lemma** for twisted chains: the map from the chains of `M` twisted by `A` to the
chains of `M` twisted by the representation that `A` induces is an isomorphism. -/
theorem isIso_twistedChainsMap_indUnit (A : Rep.{u} k G)
    (M : SimplicialObject (Action (Type u) H)) :
    IsIso (twistedChainsMap (B := Rep.ind e A) e (𝟙 (M ⋙ Action.res (Type u) e))
      (indUnit e A)) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n => ?_
  have h : (twistedChainsMap (B := Rep.ind e A) e (𝟙 (M ⋙ Action.res (Type u) e))
      (indUnit e A)).f n =
      (Rep.coinvariantsTensorIndIso e A ((M ⋙ Rep.linearization k H).obj (op ⦋n⦌))).inv := by
    refine twistedChains_hom_ext fun x a => ?_
    refine (twistedChainsMap_f_twistedChain e _ _ n x a).trans ?_
    refine Eq.trans ?_ (Rep.coinvariantsTensorIndInv_mk_tmul_indMk e a _).symm
    rfl
  rw [h]
  exact Iso.isIso_inv _

end Published3.TwistedHomology

end
