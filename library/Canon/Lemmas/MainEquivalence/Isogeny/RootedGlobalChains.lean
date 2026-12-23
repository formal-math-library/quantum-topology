import Canon.LanglandsStatement.RootedCrossChain
import Canon.Lemmas.MainEquivalence.Isogeny.CutBundles

/-!
# Chains of modifications on the curve with roots along a map of groups

Let a line on the stack of bundles of a group be the inverse image of one for a second group, along
a homomorphism.  Then a chain of modifications on the curve with square roots of the first line at
the cuts gives one for the second group with roots of the second line: the bundles are the induced
ones, and the roots are kept.

## Main definitions

* `MainEquivalence.rootedGlobalChain`: the induced chain with the same roots.
* `MainEquivalence.rootedGlobalFunctor`: the functor of chains with roots.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral SatakeTheory.Tori

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ)))

/-- The square of a root at a cut, for the induced chain. -/
def InducedGlobalBundles.square {A : GlobalChain.{u, w} X (hopfGroup k H₁)}
    (T : InducedGlobalBundles φ A) {c : GlobalCut A.operation} {M : ModuleCat.{u} A.algebra}
    (sq : M →ₗ[A.algebra] M →ₗ[A.algebra] bunLine L₁ (A.cutBundle c.1 c.2)) :
    M →ₗ[A.algebra] M →ₗ[A.algebra] bunLine L₂ (T.chain.cutBundle c.1 c.2) :=
  sq.compr₂ (T.cutLine i c).toLinearMap

theorem InducedGlobalBundles.surjective_lift_square {A : GlobalChain.{u, w} X (hopfGroup k H₁)}
    (T : InducedGlobalBundles φ A) {c : GlobalCut A.operation} {M : ModuleCat.{u} A.algebra}
    {sq : M →ₗ[A.algebra] M →ₗ[A.algebra] bunLine L₁ (A.cutBundle c.1 c.2)}
    (h : Function.Surjective (TensorProduct.lift sq)) :
    Function.Surjective (TensorProduct.lift (T.square i sq)) := by
  rw [InducedGlobalBundles.square, TensorProduct.lift_compr₂]
  exact (T.cutLine i c).surjective.comp h

section Chains

variable {A B C : RootedGlobalChain.{u, w} L₁} (T : InducedGlobalBundles φ A.chain)
  (S : InducedGlobalBundles φ B.chain) (U : InducedGlobalBundles φ C.chain)

/-- The induced chain with the same roots. -/
@[reducible] def rootedGlobalChain : RootedGlobalChain.{u, w} L₂ where
  chain := T.chain
  root := A.root
  invertible := A.invertible
  square c := T.square i (A.square c)
  square_surjective c := T.surjective_lift_square i (A.square_surjective c)

theorem rootCast_rootedGlobalChain {c c' : GlobalCut A.chain.operation} (e : c = c')
    (x : A.rootModule c) : (rootedGlobalChain i T).rootCast e x = A.rootCast e x := by
  subst e
  rfl

/-- The map of induced chains over a map of chains with roots. -/
@[reducible] def rootedGlobalMap (f : RootedGlobalChain.Hom A B) :
    RootedGlobalChain.Hom (rootedGlobalChain i T) (rootedGlobalChain i S) where
  chain := T.map S f.chain
  root {_ c} h :=
    { point := GlobalChain.cutMap (T.map S f.chain) (congrArg Subtype.val h).le
      root := (f.root h).root
      root_smul := fun r x => (f.rootMap h).map_smulₛₗ r x
      span_range_root := (f.root h).span_range_root
      map_square := fun x y => (T.map_cutLine S i f.chain (congrArg Subtype.val h).le _).trans
        (congrArg (S.cutLine i c) (f.square_rootMap h (congrArg Subtype.val h).le x y)) }
  root_point _ := rfl

theorem rootMap_rootedGlobalMap (f : RootedGlobalChain.Hom A B) {D : GlobalCut A.chain.operation}
    {c : GlobalCut B.chain.operation} (e : D = c.lift f.chain.operation) (x : A.rootModule D) :
    (rootedGlobalMap i T S f).rootMap e x = f.rootMap e x :=
  rfl

theorem rootedGlobalMap_id : rootedGlobalMap i T T (RootedGlobalChain.Hom.id A) =
    RootedGlobalChain.Hom.id (rootedGlobalChain i T) :=
  RootedGlobalChain.Hom.ext' T.map_id fun h h' => AddMonoidHom.ext fun x =>
    (rootMap_rootedGlobalMap i T T (RootedGlobalChain.Hom.id A) h x).trans
      ((RootedGlobalChain.rootMap_id (A := A) h x).trans
        ((rootCast_rootedGlobalChain i T (RootedGlobalChain.eq_of_eq_lift_id h) x).symm.trans
          (RootedGlobalChain.rootMap_id (A := rootedGlobalChain i T) h' x).symm))

theorem rootedGlobalMap_comp (f : RootedGlobalChain.Hom A B) (g : RootedGlobalChain.Hom B C) :
    rootedGlobalMap i T U (f.comp g) = (rootedGlobalMap i T S f).comp (rootedGlobalMap i S U g) :=
  RootedGlobalChain.Hom.ext' (T.map_comp S U f.chain g.chain) fun {D c} h h' =>
    AddMonoidHom.ext fun x =>
      have e : D = (c.lift g.chain.operation).lift f.chain.operation :=
        h.trans (Subtype.ext (c.1.lift_comp f.chain.operation g.chain.operation))
      (rootMap_rootedGlobalMap i T U (f.comp g) h x).trans
        ((RootedGlobalChain.rootMap_comp f g h e rfl x).trans (RootedGlobalChain.rootMap_comp
          (rootedGlobalMap i T S f) (rootedGlobalMap i S U g) h' e rfl x).symm)

end Chains

variable (X) in
/-- **Chains of modifications on the curve with roots along a map of groups.** -/
def rootedGlobalFunctor : RootedGlobalChain.{u, w} L₁ ⥤ RootedGlobalChain.{u, w} L₂ where
  obj A := rootedGlobalChain i (inducedGlobal φ A.chain)
  map f := rootedGlobalMap i (inducedGlobal φ _) (inducedGlobal φ _) f
  map_id A := rootedGlobalMap_id i (inducedGlobal φ A.chain)
  map_comp f g := rootedGlobalMap_comp i (inducedGlobal φ _) (inducedGlobal φ _)
    (inducedGlobal φ _) f g

end MainEquivalence
