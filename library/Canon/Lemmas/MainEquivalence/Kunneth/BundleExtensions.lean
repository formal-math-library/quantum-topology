import Canon.LanglandsStatement.DetRatio
import Canon.LanglandsStatement.GlobalCut
import Canon.Lemmas.MainEquivalence.Isogeny.BundleMaps
import Canon.Lemmas.MainEquivalence.Kunneth.CrossBundles

/-!
# Relative determinants and lines for bundles of a second group

Bundles of a second group that belong to those of a chain of modifications may have the same
relative determinants and the same values of a line on the stack of bundles, as the products with a
fixed bundle of another group.

## Main definitions

* `MainEquivalence.DetExtension`: isomorphisms of the relative determinants on discs.
* `MainEquivalence.LineExtension`: isomorphisms of the lines at the cuts of chains on the curve.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral SatakeTheory.Tori FactorisationOperation

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k}
  (𝓔 : TorsorTransfer (hopfGroup k H₁) (hopfGroup k H₂) (X ⊗ testScheme R))

/-- Isomorphisms of the relative determinants of the runs of chains on discs with those of the
bundles that belong to them, compatible with maps of chains and with composites of runs. -/
structure DetExtension where
  /-- The isomorphism for one run. -/
  runDet {A : ChainPoint.{u, w} X (hopfGroup k H₁)} {a : R ⟶ A.algebra} (T : ChainBundles 𝓔 A a)
    (D : RootSet A.operation) : A.RunDet D ≃ₗ[A.algebra] T.chain.RunDet D
  isRunPushed_iff {A B : ChainPoint.{u, w} X (hopfGroup k H₁)} {a : R ⟶ A.algebra}
    {b : R ⟶ B.algebra} (T : ChainBundles 𝓔 A a) (S : ChainBundles 𝓔 B b) (f : ChainPoint.Hom A B)
    (hf : a ≫ f.map = b) {D : RootSet A.operation} {D' : RootSet B.operation}
    (h : RootSet.IsComap f.operation D D') {ω : A.RunDet D} {ω' : B.RunDet D'} :
    ChainPoint.IsRunPushed (T.map S f hf) h (runDet T D ω) (runDet S D' ω') ↔
      ChainPoint.IsRunPushed f h ω ω'
  isRunComposite_iff {A : ChainPoint.{u, w} X (hopfGroup k H₁)} {a : R ⟶ A.algebra}
    (T : ChainBundles 𝓔 A a) {D₁ D₂ D₃ : RootSet A.operation} (h : RootSet.IsSplit D₁ D₂ D₃)
    {ω₁ : A.RunDet D₁} {ω₂ : A.RunDet D₂} {ω₃ : A.RunDet D₃} :
    T.chain.IsRunComposite h (runDet T D₁ ω₁) (runDet T D₂ ω₂) (runDet T D₃ ω₃) ↔
      A.IsRunComposite h ω₁ ω₂ ω₃

/-- Isomorphisms of the values of a line at the cuts of chains on the curve with those of a second
line at the bundles that belong to them, compatible with maps of chains. -/
structure LineExtension (L₁ : StackLine (bunStack X (hopfGroup k H₁)))
    (L₂ : StackLine (bunStack X (hopfGroup k H₂))) where
  /-- The isomorphism at one cut. -/
  cutLine {A : GlobalChain.{u, w} X (hopfGroup k H₁)} {a : R ⟶ A.algebra} (T : CurveBundles 𝓔 A a)
    (c : GlobalCut A.operation) :
    bunLine L₁ (A.cutBundle c.1 c.2) ≃ₗ[A.algebra] bunLine L₂ (T.chain.cutBundle c.1 c.2)
  map_cutLine {A B : GlobalChain.{u, w} X (hopfGroup k H₁)} {a : R ⟶ A.algebra} {b : R ⟶ B.algebra}
    (T : CurveBundles 𝓔 A a) (S : CurveBundles 𝓔 B b) (f : GlobalChain.Hom A B)
    (hf : a ≫ f.map = b) {D : GlobalCut A.operation} {c : GlobalCut B.operation}
    (h : D.1 ≤ c.1.lift f.operation) (x : bunLine L₁ (A.cutBundle D.1 D.2)) :
    L₂.map (GlobalChain.cutMap (T.map S f hf) h) (cutLine T D x) =
      cutLine S c (L₁.map (GlobalChain.cutMap f h) x)

end MainEquivalence
