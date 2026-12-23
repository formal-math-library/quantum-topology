import Canon.LanglandsStatement.RootedCrossChain
import Canon.Lemmas.MainEquivalence.Isogeny.ChainPoints
import Canon.Lemmas.SatakeTheory.Existence.Spinor.Proofs.SpinorRoot

/-!
# The canonical roots of a chain and of the induced chain

Along a homomorphism `M → G` a chain of `M`-bundles on discs at one point has two canonical roots:
that of its own relative determinants and that of the induced chain.

## Main definitions

* `MainEquivalence.hasSpinorCharts`: the chains for which both are given.
* `MainEquivalence.chartedRoot`, `MainEquivalence.inducedRoot`: the chains with these roots.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement SatakeTheory

namespace MainEquivalence

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')] (hH : IsReductive k H)
  (hH' : IsReductive k H') (π : H →ₐc[k] H') {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  (F' : AdjointForm k H')

/-- The chains that have a chart with spinors, as have the induced chains. -/
def hasSpinorCharts : ObjectProperty (ChainPoint.{u, w} X (hopfGroup k H')) := fun B =>
  hasSpinorChart 𝒜 F' B ∧ hasSpinorChart 𝒜 F ((chainFunctor π X).obj B)

/-- The chains with their canonical roots. -/
def chartedRoot :
    (hasSpinorCharts.{u, w} π 𝒜 F F').FullSubcategory ⥤ RootedChainPoint.{u, w} k H' X :=
  ObjectProperty.ιOfLE (fun _ h => h.1) ⋙ spinorRoot hH' 𝒜 F'

/-- The induced chains with their canonical roots. -/
def inducedRoot :
    (hasSpinorCharts.{u, w} π 𝒜 F F').FullSubcategory ⥤ RootedChainPoint.{u, w} k H X :=
  (hasSpinorChart 𝒜 F).lift (ObjectProperty.ι _ ⋙ chainFunctor π X) (fun B => B.property.2) ⋙
    spinorRoot hH 𝒜 F

variable {π 𝒜 F F'} {B B' : ColourChain.{u, w} X (hopfGroup k H')}
  (hB : hasSpinorCharts π 𝒜 F F' B.chain) (hB' : hasSpinorCharts π 𝒜 F F' B'.chain) (h : B ⟶ B')

/-- A chain over an operation with a colour as output, with its canonical root. -/
@[reducible] def chartedColour : RootedColourChain.{u, w} k H' X :=
  ⟨B.operation, (chartedRoot hH' π 𝒜 F F').obj ⟨B.chain, hB⟩, B.operation_eq⟩

/-- The induced chain with its canonical root. -/
@[reducible] def inducedRootColour : RootedColourChain.{u, w} k H X :=
  ⟨B.operation, (inducedRoot hH π 𝒜 F F').obj ⟨B.chain, hB⟩, B.operation_eq⟩

/-- The canonical root of a run. -/
abbrev chartedLine (D : RootSet B.chain.operation) : ModuleCat.{u} B.chain.algebra :=
  (chartedColour hH' hB).rootModule D

/-- The canonical root of a run, for the induced chain. -/
abbrev inducedLine (D : RootSet B.chain.operation) : ModuleCat.{u} B.chain.algebra :=
  (inducedRootColour hH hB).rootModule D

/-- The map of canonical roots of a map of chains. -/
def chartedColourMap : chartedColour hH' hB ⟶ chartedColour hH' hB' :=
  ⟨ColourChain.Hom.operation h,
    (chartedRoot hH' π 𝒜 F F').map (ObjectProperty.homMk (ColourChain.Hom.chain h)),
    ColourChain.Hom.operation_eq h⟩

/-- The map of canonical roots of the induced chains. -/
def inducedRootColourMap : inducedRootColour hH hB ⟶ inducedRootColour hH hB' :=
  ⟨ColourChain.Hom.operation h,
    (inducedRoot hH π 𝒜 F F').map (ObjectProperty.homMk (ColourChain.Hom.chain h)),
    ColourChain.Hom.operation_eq h⟩

end MainEquivalence
