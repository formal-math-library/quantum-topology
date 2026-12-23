import Canon.LanglandsStatement.RootedCrossChain
import Canon.Lemmas.MainEquivalence.Kunneth.BundleExtensions

/-!
# Chains of modifications on the curve with roots for a second group

Let the values of a line at the cuts of chains of modifications on the curve be those of a second
line at the bundles of a second group that belong to them.  Then square roots of the first line are
square roots of the second, so chains with roots, and maps of these, extend to the second group.

## Main definitions

* `MainEquivalence.CurveBundles.rootedChain`: the chain of the bundles, with the same roots.
* `MainEquivalence.CurveBundles.rootedMap`: the maps of these chains.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral SatakeTheory.Tori

namespace MainEquivalence

variable {k : Type u} [Field k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {R : CommAlgCat.{u} k} {𝓔 : TorsorTransfer (hopfGroup k H₁) (hopfGroup k H₂) (X ⊗ testScheme R)}
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (ℓ : LineExtension 𝓔 L₁ L₂)

namespace CurveBundles

section Squares

variable {A : GlobalChain.{u, w} X (hopfGroup k H₁)} {a : R ⟶ A.algebra} (T : CurveBundles 𝓔 A a)
  {c : GlobalCut A.operation} {M : ModuleCat.{u} A.algebra}
  (sq : M →ₗ[A.algebra] M →ₗ[A.algebra] bunLine L₁ (A.cutBundle c.1 c.2))

/-- The square of a root at a cut, for the second group. -/
def square : M →ₗ[A.algebra] M →ₗ[A.algebra] bunLine L₂ (T.chain.cutBundle c.1 c.2) :=
  sq.compr₂ (ℓ.cutLine T c).toLinearMap

variable {sq} in
theorem surjective_lift_square (h : Function.Surjective (TensorProduct.lift sq)) :
    Function.Surjective (TensorProduct.lift (T.square ℓ sq)) := by
  rw [square, TensorProduct.lift_compr₂]
  exact (ℓ.cutLine T c).surjective.comp h

end Squares

variable {A B C : RootedGlobalChain.{u, w} L₁} {a : R ⟶ A.chain.algebra} {b : R ⟶ B.chain.algebra}
  {c : R ⟶ C.chain.algebra} (T : CurveBundles 𝓔 A.chain a) (S : CurveBundles 𝓔 B.chain b)
  (U : CurveBundles 𝓔 C.chain c)

/-- **The chain of the bundles**, with the same roots. -/
@[reducible] def rootedChain : RootedGlobalChain.{u, w} L₂ where
  chain := T.chain
  root := A.root
  invertible := A.invertible
  square c := T.square ℓ (A.square c)
  square_surjective c := T.surjective_lift_square ℓ (A.square_surjective c)

theorem rootCast_rootedChain {c c' : GlobalCut A.chain.operation} (e : c = c')
    (x : A.rootModule c) : (T.rootedChain ℓ).rootCast e x = A.rootCast e x := by
  subst e
  rfl

/-- **The map of chains of the bundles** over a map of chains with roots. -/
@[reducible] def rootedMap (f : RootedGlobalChain.Hom A B) (hf : a ≫ f.chain.map = b) :
    RootedGlobalChain.Hom (T.rootedChain ℓ) (S.rootedChain ℓ) where
  chain := T.map S f.chain hf
  root {_ c} h :=
    { point := GlobalChain.cutMap (T.map S f.chain hf) (congrArg Subtype.val h).le
      root := (f.root h).root
      root_smul := fun r x => (f.rootMap h).map_smulₛₗ r x
      span_range_root := (f.root h).span_range_root
      map_square := fun x y => (ℓ.map_cutLine T S f.chain hf (congrArg Subtype.val h).le _).trans
        (congrArg (ℓ.cutLine S c) (f.square_rootMap h (congrArg Subtype.val h).le x y)) }
  root_point _ := rfl

theorem rootMap_rootedMap (f : RootedGlobalChain.Hom A B) (hf : a ≫ f.chain.map = b)
    {D : GlobalCut A.chain.operation} {c : GlobalCut B.chain.operation}
    (e : D = c.lift f.chain.operation) (x : A.rootModule D) :
    (T.rootedMap ℓ S f hf).rootMap e x = f.rootMap e x :=
  rfl

theorem rootedMap_id (h : a ≫ (RootedGlobalChain.Hom.id A).chain.map = a) :
    T.rootedMap ℓ T (RootedGlobalChain.Hom.id A) h =
      RootedGlobalChain.Hom.id (T.rootedChain ℓ) :=
  RootedGlobalChain.Hom.ext' (T.map_id h) fun e e' => AddMonoidHom.ext fun x =>
    (rootMap_rootedMap ℓ T T (RootedGlobalChain.Hom.id A) h e x).trans
      ((RootedGlobalChain.rootMap_id (A := A) e x).trans
        ((rootCast_rootedChain ℓ T (RootedGlobalChain.eq_of_eq_lift_id e) x).symm.trans
          (RootedGlobalChain.rootMap_id (A := T.rootedChain ℓ) e' x).symm))

theorem rootedMap_comp (f : RootedGlobalChain.Hom A B) (g : RootedGlobalChain.Hom B C)
    (hf : a ≫ f.chain.map = b) (hg : b ≫ g.chain.map = c) (h : a ≫ (f.comp g).chain.map = c) :
    T.rootedMap ℓ U (f.comp g) h = (T.rootedMap ℓ S f hf).comp (S.rootedMap ℓ U g hg) :=
  RootedGlobalChain.Hom.ext' (T.map_comp S U f.chain g.chain hf hg h) fun {D c} e e' =>
    AddMonoidHom.ext fun x =>
      have h' : D = (c.lift g.chain.operation).lift f.chain.operation :=
        e.trans (Subtype.ext (c.1.lift_comp f.chain.operation g.chain.operation))
      (rootMap_rootedMap ℓ T U (f.comp g) h e x).trans
        ((RootedGlobalChain.rootMap_comp f g e h' rfl x).trans (RootedGlobalChain.rootMap_comp
          (T.rootedMap ℓ S f hf) (S.rootedMap ℓ U g hg) e' h' rfl x).symm)

end CurveBundles

end MainEquivalence
