import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedCrossMaps
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.NaturalSquareUnits
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.NaturalUnits
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.SquareUnits

/-!
# Canonical roots of induced chains

Over reduced algebras the units that compare the squares of products of canonical roots with the
ratios of lines have natural square roots at chains at one point.  So maps to chains on discs with
their canonical roots give maps of the induced chains, naturally.

## Main results

* `MainEquivalence.exists_inducedCross`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement SatakeTheory
open SatakeTheory.OneLabel (HoldsSmoothLocally chainsOver)
open SatakeTheory.Tori (bunHopfMap)

namespace MainEquivalence

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')] {hH : IsReductive k H}
  {hH' : IsReductive k H'} {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X} {F : AdjointForm k H}
  {F' : AdjointForm k H'} {R L' : StackLine (bunStack X (hopfGroup k H'))}
  {L : StackLine (bunStack X (hopfGroup k H))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {ρ : FactorisationOperation.{u + 1}} [Subsingleton (RootSet ρ)] [Nonempty (RootSet ρ)]
  (hρ : (FactorisationOperation.colour ρ).isHecke = true)
  {P : ObjectProperty (ChainPoint.{u, u + 1} X (hopfGroup k H'))}
  (hP₀ : ∀ B, P B → B.operation = ρ) (hP₁ : ∀ {B B'}, (B ⟶ B') → B'.operation = ρ → P B → P B')
  (hP₂ : HoldsSmoothLocally (X := chainsOver k H' X ρ) fun B => P B.1)
  {hP : ∀ B, P B → hasSpinorCharts π 𝒜 F F' B} (M : RootProduct hH hH' R hP)
  {χ : RatioFamily.{u, u + 1} L} {χ' : RatioFamily.{u, u + 1} L'} (hχ : IsDetRatio χ)
  (hχ' : IsDetRatio χ')

include hρ hP₀ hP₁ hP₂ M hχ hχ' in
/-- The units that compare squares have natural square roots. -/
theorem exists_natural_squareRoot :
    ∃ w : ∀ {A : GlobalChain.{u, u + 1} X (hopfGroup k H')}
      {B : ColourChain.{u, u + 1} X (hopfGroup k H')}, CrossChain A B →
        A.operation.src.points.index.card ≤ 1 → P B.chain →
          IsReduced B.chain.algebra → (B.chain.algebra)ˣ,
    (∀ {A : GlobalChain.{u, u + 1} X (hopfGroup k H')}
      {B : ColourChain.{u, u + 1} X (hopfGroup k H')} (f : CrossChain A B) hA hB hR,
        IsSquareUnit i M χ χ' f hB (w f hA hB hR * w f hA hB hR)) ∧
    ∀ {A A' : GlobalChain.{u, u + 1} X (hopfGroup k H')}
      {B B' : ColourChain.{u, u + 1} X (hopfGroup k H')} {f : CrossChain A B}
      {f' : CrossChain A' B'} {a : A ⟶ A'} {h : B ⟶ B'}, f.postcomp h = f'.precomp a →
        ∀ hA hA' hB hB' hR hR',
        (ChainPoint.Hom.map (ColourChain.Hom.chain h)).hom (w f hA hB hR : B.chain.algebra) =
          w f' hA' hB' hR' := by
  have hs {B : ChainPoint.{u, u + 1} X (hopfGroup k H')} (hB : P B) :
      Subsingleton (RootSet B.operation) := hP₀ B hB ▸ inferInstance
  have hn {B : ChainPoint.{u, u + 1} X (hopfGroup k H')} (hB : P B) :
      Nonempty (RootSet B.operation) := hP₀ B hB ▸ inferInstance
  have hv {A : GlobalChain.{u, u + 1} X (hopfGroup k H')}
      {B : ColourChain.{u, u + 1} X (hopfGroup k H')} (f : CrossChain A B) (hB : P B.chain) :=
    have := hs hB
    have := hn hB
    existsUnique_isSquareUnit i (M := M) hχ hχ' f hB
  obtain ⟨w, hw, hw'⟩ := SatakeTheory.MainEquivalence.exists_natural_root hH' (P := P)
    (fun {B} hB ↦ by rw [hP₀ B hB]; exact ⟨hρ, hP₂⟩) (fun m e hB ↦ hP₁ m (e.trans (hP₀ _ hB)) hB)
    (v := fun f _ hB ↦ (hv f hB).choose) fun e _ _ hB hB' ↦
      have := hs hB
      have := hs hB'
      have := hn hB'
      (hv _ hB).choose_spec.1.map_eq i hχ hχ' e (hv _ hB').choose_spec.1
  refine ⟨w, fun f hA hB hR ↦ ?_, hw'⟩
  rw [hw]
  exact (hv f hB).choose_spec.1

include hρ hP₀ hP₁ hP₂ M in
/-- **Canonical roots of induced chains**: over reduced algebras a map of a chain on the curve with
roots to a chain on discs with its canonical root gives one of the induced chain with roots to the
induced chain on discs with its canonical root, naturally. -/
theorem exists_inducedCross :
    ∃ Y : ∀ {A : RootedGlobalChain.{u, u + 1} L'} {B : ColourChain.{u, u + 1} X (hopfGroup k H')}
      (hB : P B.chain), A.chain.operation.src.points.index.card ≤ 1 → IsReduced B.chain.algebra →
        RootedCrossChain χ' A (chartedColour hH' (hP _ hB)) →
          RootedCrossChain χ ((inducedRoots i).obj A) (inducedRootColour hH (hP _ hB)),
      (∀ {A : RootedGlobalChain.{u, u + 1} L'} {B : ColourChain.{u, u + 1} X (hopfGroup k H')}
        hB hA hR (y : RootedCrossChain χ' A (chartedColour hH' (hP B.chain hB))),
        (Y hB hA hR y).chain = crossMap (inducedGlobal π A.chain) (induced π B.chain) y.chain) ∧
      ∀ {A A' : RootedGlobalChain.{u, u + 1} L'}
        {B B' : ColourChain.{u, u + 1} X (hopfGroup k H')} (a : A ⟶ A') (h : B ⟶ B') hB hB' hA hA'
        hR hR' (y : RootedCrossChain χ' A (chartedColour hH' (hP B.chain hB)))
        (y' : RootedCrossChain χ' A' (chartedColour hH' (hP B'.chain hB'))),
        y.postcomp hχ' (chartedColourMap hH' (hP _ hB) (hP _ hB') h) = y'.precomp a hχ' →
          (Y hB hA hR y).postcomp hχ (inducedRootColourMap hH (hP _ hB) (hP _ hB') h) =
            (Y hB' hA' hR' y').precomp ((inducedRoots i).map a) hχ := by
  have hs {B : ChainPoint.{u, u + 1} X (hopfGroup k H')} (hB : P B) :
      Subsingleton (RootSet B.operation) := hP₀ B hB ▸ inferInstance
  obtain ⟨w, hw, hw'⟩ := exists_natural_squareRoot i hρ hP₀ hP₁ hP₂ M hχ hχ'
  refine ⟨fun {A B} hB hA hR y ↦
    have := hs hB
    inducedCross M (inducedProduct i A) hB y (w (baseCross hB y) hA hB hR) hχ (hw _ hA hB hR),
    fun hB hA hR y ↦ rfl, fun a h hB hB' hA hA' hR hR' y y' hy ↦ ?_⟩
  have := hs hB
  have := hs hB'
  exact inducedCross_natural hχ hχ' hy (hw' (baseCross_postcomp hχ' hy) hA hA' hB hB' hR hR')
    (hw _ hA hB hR) (hw _ hA' hB' hR') (isProductMap_inducedRoots a)

end MainEquivalence
