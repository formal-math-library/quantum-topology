import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.RootedPoints
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.GrassmannianLoops
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.SliceValue
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.SliceWindow
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.LocalColour

/-!
# Modifications with the canonical root

The chains by which a colour acts with a given last bundle have canonical roots, where they have
charts with spinors.  Such a chain with an isomorphism from the canonical root to its root is
determined by its parameters and its lattice.

## Main definitions

* `SatakeTheory.HeckeSlices.canonicalSlice`: the chains of a level with such an isomorphism.
* `SatakeTheory.HeckeSlices.canonicalWindow`: their parameters and lattices.
* `SatakeTheory.HeckeSlices.canonicalResult`: their first bundles with the roots.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  HopfAlgebra SSet InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory DerivedGeometry
open DerivedGeometry.ClassicalPrestack
open SatakeTheory.CoarseFunctor SatakeTheory.OpenWindow SatakeTheory.Tori SatakeTheory.Transforms
open SatakeTheory.OneLabel (IsLoopClass)

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

section Disc

variable (e : (squareRootGerbe L).obj)
  (x : specOver (BunPoint.algebra ((squareRootGerbeProj L).obj e)) ⟶ X)

/-- The chains on the disc at the point of the curve. -/
abbrev chainsDisc : (chainsTo e x).toBasedCategory ⥤ᵇ (discFibre hL).toBasedCategory :=
  (chainsToι e x).comp ((chainColour hG (id : Fin (0 + 1) → Fin (0 + 1))).comp (discChain hL hG _))

end Disc

variable (hH : IsReductive k H) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
  {e : (squareRootGerbe L).obj}
  {x : specOver (BunPoint.algebra ((squareRootGerbeProj L).obj e)) ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  (σ : DiscFrame hV hs hx (bundleAt e).torsor) (ρ : MatrixRealisation k H) (N : ℕ)

/-- The chain has a chart with spinors and a lattice of the level. -/
def IsCharted (z : (chainsTo e x).obj) : Prop :=
  hasSpinorChart 𝒜 F ((chainsDisc hG hL e x).obj z).1.chain ∧
    (sliceClass σ).level ρ N ((chainsToSlice e x).obj z)

include hH in
variable {hG hL 𝒜 F σ ρ N} in
theorem IsCharted.map {z z' : (chainsTo e x).obj} (φ : z ⟶ z') (h : IsCharted hG hL 𝒜 F σ ρ N z) :
    IsCharted hG hL 𝒜 F σ ρ N z' :=
  ⟨hasSpinorChart_of_hom hH hasOneLabel_identity
    (RootedChainPoint.Hom.chain ((chainsDisc hG hL e x).map φ).1)
      (.inl ((chainsDisc hG hL e x).obj z').2) h.1,
    (sliceClass σ).level_of_hom ((chainsToSlice e x).map φ) h.2⟩

/-- The chains with a chart with spinors and a lattice of the level. -/
abbrev chartedChains : ClassicalPrestack k :=
  restrictPoints (chainsTo e x) (IsCharted hG hL 𝒜 F σ ρ N) (IsCharted.map hH)

/-- They are chains. -/
abbrev chartedChainsι : (chartedChains hG hL hH 𝒜 F σ ρ N).toBasedCategory ⥤ᵇ
    (chainsTo e x).toBasedCategory :=
  restrictPointsι _ _ _

/-- **The chains with an isomorphism from the canonical root.** -/
abbrev canonicalSlice : ClassicalPrestack k :=
  elementsPrestack (chartedChains hG hL hH 𝒜 F σ ρ N) (spinorFamilyRoots hH 𝒜 F hL
    ((chartedChainsι hG hL hH 𝒜 F σ ρ N).comp (chainsDisc hG hL e x)) fun z => z.property.1)

/-- They are chains. -/
abbrev canonicalSliceι : (canonicalSlice hG hL hH 𝒜 F σ ρ N).toBasedCategory ⥤ᵇ
    (chainsTo e x).toBasedCategory :=
  (elementsProj _ _).comp (chartedChainsι hG hL hH 𝒜 F σ ρ N)

/-- **Their parameters and lattices.** -/
def canonicalWindow : (canonicalSlice hG hL hH 𝒜 F σ ρ N).toBasedCategory ⥤ᵇ
    (schemePoints (sliceAmbient (bundleAt e) ρ N)).toBasedCategory :=
  (restrictPointsLift (X := loopSlice σ) (P := (loopSliceClass σ).level ρ N)
    (hP := (loopSliceClass σ).level_of_hom)
      (restrictPointsLift ((canonicalSliceι hG hL hH 𝒜 F σ ρ N).comp (chainsToSlice e x))
        fun z => z.1.property.2.imp fun _ h => h.2)
    fun z => z.1.property.2).comp (sliceWindow σ ρ N)

/-- **Their first bundles**, with the roots. -/
abbrev canonicalResult : (canonicalSlice hG hL hH 𝒜 F σ ρ N).toBasedCategory ⥤ᵇ
    (squareRootGerbe L).toBasedCategory :=
  (canonicalSliceι hG hL hH 𝒜 F σ ρ N).comp ((chainsToι e x).comp (firstRoot L))

end SatakeTheory.HeckeSlices

end
