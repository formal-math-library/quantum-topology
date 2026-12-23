import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.CanonicalRoots
import Canon.Lemmas.MainEquivalence.Isogeny.LineRatios
import Canon.MainEquivalence.InducedRoots

/-!
# Products of canonical roots with ratios of a line

## Main definitions

* `MainEquivalence.RootProduct`: products of the canonical roots of chains of `M`-bundles with the
  ratios of a line, with values in the canonical roots of the induced chains of `G`-bundles.
* `MainEquivalence.IsSquareUnit`: the unit that compares their squares with a ratio of lines.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement SatakeTheory
open SatakeTheory.Tori (bunHopfMap)
open scoped TensorProduct

namespace MainEquivalence

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')] (hH : IsReductive k H)
  (hH' : IsReductive k H') {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X} {F : AdjointForm k H}
  {F' : AdjointForm k H'} (R : StackLine (bunStack X (hopfGroup k H')))
  {P : ObjectProperty (ChainPoint.{u, w} X (hopfGroup k H'))}

/-- **Products of canonical roots with ratios of a line**: over a map from a chain on the curve to
one on discs, the maps between the values of the line at the cuts of a run take the canonical root
of the run to that of the induced chain, naturally. -/
structure RootProduct (hP : ∀ B, P B → hasSpinorCharts π 𝒜 F F' B) where
  /-- The product. -/
  mul {A : GlobalChain.{u, w} X (hopfGroup k H')} {B : ColourChain.{u, w} X (hopfGroup k H')}
    (f : CrossChain A B) (hB : P B.chain) (D : RootSet B.chain.operation) :
    f.LineRatio R D.before D.after rfl rfl →ₛₗ[f.map.hom.toRingHom]
      chartedLine hH' (hP _ hB) D →ₗ[B.chain.algebra] inducedLine hH (hP _ hB) D
  span_mul {A : GlobalChain.{u, w} X (hopfGroup k H')}
    {B : ColourChain.{u, w} X (hopfGroup k H')} (f : CrossChain A B) (hB : P B.chain)
    (D : RootSet B.chain.operation) :
    Submodule.span B.chain.algebra {z | ∃ r x, mul f hB D r x = z} = ⊤
  mul_natural {A A' : GlobalChain.{u, w} X (hopfGroup k H')}
    {B B' : ColourChain.{u, w} X (hopfGroup k H')} {f : CrossChain A B} {f' : CrossChain A' B'}
    {a : A ⟶ A'} {h : B ⟶ B'} (e : f.postcomp h = f'.precomp a) (hB : P B.chain)
    (hB' : P B'.chain) {D : RootSet B.chain.operation} {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D')
    (h₀ : (f.cut D.before rfl).1 ≤ (f'.cut D'.before rfl).1.lift (GlobalChain.Hom.operation a))
    (h₁ : (f.cut D.after rfl).1 ≤ (f'.cut D'.after rfl).1.lift (GlobalChain.Hom.operation a))
    {r : f.LineRatio R D.before D.after rfl rfl} {r' : f'.LineRatio R D'.before D'.after rfl rfl}
    (hr : R.Carries (GlobalChain.cutMap a h₀) (GlobalChain.cutMap a h₁) r r')
    (x : chartedLine hH' (hP _ hB) D) :
    RootedChainPoint.Hom.root (inducedRootColourMap hH (hP _ hB) (hP _ hB') h).point hD
        (mul f hB D r x) =
      mul f' hB' D' r'
        (RootedChainPoint.Hom.root (chartedColourMap hH' (hP _ hB) (hP _ hB') h).point hD x)

variable {R hH hH'} {L : StackLine (bunStack X (hopfGroup k H))}
  {L' : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))

/-- A unit compares the squares of products of canonical roots with the ratios of lines. -/
structure IsSquareUnit {hP : ∀ B, P B → hasSpinorCharts π 𝒜 F F' B} (M : RootProduct hH hH' R hP)
    (χ : RatioFamily.{u, w} L) (χ' : RatioFamily.{u, w} L')
    {A : GlobalChain.{u, w} X (hopfGroup k H')} {B : ColourChain.{u, w} X (hopfGroup k H')}
    (f : CrossChain A B) (hB : P B.chain) (v : (B.chain.algebra)ˣ) : Prop where
  square_eq (D : RootSet B.chain.operation) (c : f.LineRatio L' D.before D.after rfl rfl)
    (r r' : f.LineRatio R D.before D.after rfl rfl)
    (t : chartedLine hH' (hP _ hB) D ⊗[B.chain.algebra] chartedLine hH' (hP _ hB) D)
    (ht : (chartedColour hH' (hP _ hB)).square D t = χ' f D c) :
    (inducedRootColour hH (hP _ hB)).square D
        (TensorProduct.map (M.mul f hB D r) (M.mul f hB D r') t) =
      (v : B.chain.algebra) • χ (crossMap (inducedGlobal π A) (induced π B.chain) f) D
        (lineRatio i (inducedGlobal π A) (induced π B.chain) f D.before D.after rfl rfl
          (tensorRatio f c (tensorRatio f r r')))

end MainEquivalence
