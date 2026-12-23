import Canon.Lemmas.MainEquivalence.Families.Proofs.ActedEdges
import Canon.Lemmas.MainEquivalence.Families.Proofs.CoverTransports
import Canon.Lemmas.MainEquivalence.Families.Proofs.OutputTransports

/-!
# The action of a colour on the pairs over a cover

The automorphic family is read at the chains of the pairs of bundles over a cover.  The action of a
Hecke colour on a module is read there as an arrow from the module and the colour, as crystals on
the pairs, that is universal for inverse images along the second bundle.

## Main definitions and results

* `SatakeTheory.MainEquivalence.coverReading`: the readings at the pairs over the cover.
* `SatakeTheory.MainEquivalence.isUniversalOver_coverReading`
-/

universe u

open CategoryTheory Limits Simplicial Opposite CartesianMonoidalCategory SSet InfinityCat
  LanglandsSpectral LanglandsTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  SatakeTheory.ModuleFibre
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProduct)
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)
open LanglandsStatement.HeckeActionOperad (toFinPtd)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {n : ℕ} {S R : CommAlgCat.{u} k} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X} [Mono (lift v p)]
  {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  {hq : IsPullback q p' p ((algSpec (.of k)).map (affineMap φ).op)}
  {z : Fin (n + 1) → ((algSpec (.of k)).obj (op R) ⟶ X)}
  {d : graphsComplement (fun i : ULift.{u} (Fin (n + 1)) => z i.down) ≅ U'}
  {hd : d.hom ≫ lift (q ≫ v) p' = graphsComplementι _}
  {b : Equiv.Perm (Fin (n + 1)) →
    ((affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)}
  {hb : ∀ σ τ, (b σ).comp (b τ) = b (σ * τ)} {hφ : ∀ σ, (b σ).comp φ = φ}
  {hz : ∀ σ j, (algSpec (.of k)).map (affineMap (b σ)).op ≫ z j = z (σ j)}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hp : ∀ {a b : HeckeChain χ hχ} (φ : a ⟶ b),
    (HeckeChain.toBase χ hχ).IsStronglyCocartesian ((HeckeChain.toBase χ hχ).map φ) φ)
  (E : Deck.BaseImages (coverChains χ hχ hq d.hom hd hb hφ hz))

/-- **The readings of the automorphic family at the pairs over the cover.** -/
@[reducible] def coverReading : pullback (nerveMap (Deck.functor (labelsAction.{u + 1} n)))
      (globalProjection χ hχ) ⟶
    (valueTensor (fiberProduct φ (pairsToBase (p := p) (v := v) L)).deRham).total :=
  chainReading (isPullback_globalChains χ hχ)
    (E.acted.functor_comp hp (coverChains χ hχ hq d.hom hd hb hφ hz).chain_comp)

include hH hG in
/-- **Universal edges over the action of the colour are read as universal arrows** over the bundles
with the points of the cover. -/
theorem isUniversalOver_coverReading {D : Type (u + 1)} [Category.{0} D]
    {T : D ⥤ Deck.{u + 1} (Equiv.Perm (Fin (n + 1))) × Ends.{u + 1}}
    {Φ' : Operation ((T ⋙ Deck.functor (labelsAction.{u + 1} n)) ⋙ toFinPtd) ×
      (fiberProduct φ (rootBase L S)).obj ⥤ HeckeChain χ hχ}
    (hΦ' : Φ' ⋙ HeckeChain.toBase χ hχ = (Operation.along (T ⋙ Deck.functor (labelsAction n))
      toFinPtd).prod (fiberProduct φ (rootBase L S)).p)
    (hT : (Operation.along T (Deck.functor (labelsAction n) ⋙ toFinPtd)).prod (𝟭 _) ⋙
      E.acted.functor hp (coverChains χ hχ hq d.hom hd hb hφ hz).chain_comp =
        (𝟭 _).prod (coverSecond L φ).toFunctor ⋙ Φ')
    {x y : (pullback (nerveMap (Deck.functor (labelsAction.{u + 1} n)))
      (globalProjection χ hχ) : SSet.{u + 1}) _⦋0⦌} (e : Edge x y)
    (he : (pullback.fst _ (globalProjection χ hχ)).app _ e.edge =
      Deck.wholeArrow _ Ends.isInitial ⟨1⟩)
    (hu : IsUniversalGlobalEdge χ hχ ((pullback.snd _ (globalProjection χ hχ)).app _ e.edge))
    {w : (pullback (nerveMap (T ⋙ Deck.functor (labelsAction.{u + 1} n)))
      (globalProjection χ hχ) : SSet.{u + 1}) _⦋0⦌}
    (hw : (alongOperators _ _ T).app _ w = y)
    {x' : ((truncation 2).obj (valueTensor
      (fiberProduct φ (pairsToBase (p := p) (v := v) L)).deRham).total).HomotopyCategory}
    {y' : ((truncation 2).obj
      (valueTensor (fiberProduct φ (rootBase L S)).deRham).total).HomotopyCategory}
    (hx' : x' = HomotopyCategory.mk ((coverReading hp E).app _ x))
    (hy' : y' = HomotopyCategory.mk ((chainReading (isPullback_globalChains χ hχ) hΦ').app _ w))
    {t : x' ⟶ (mapHo (pullValues (deRhamMap (coverSecond L φ)))).obj y'}
    (ht : t ≍ HomotopyCategory.homMk (e.map (coverReading hp E)).toTruncated) :
    LanglandsSpectral.IsUniversalOver
      (valuePositions (fiberProduct φ (pairsToBase (p := p) (v := v) L)).deRham)
      (valuePositions (fiberProduct φ (rootBase L S)).deRham)
      (mapHo (pullValues (deRhamMap (coverSecond L φ)))) (toFinPtd.map (colourAction.{u + 1} n id))
        (𝟙 _) t := by
  have h : ((labelsAction.{u + 1} n).act 1).app ⟨0⟩ ≫
      (Ends.arrow (colourAction n id)).map (Ends.isInitial.to ⟨1⟩) = colourAction n id := by
    rw [(labelsAction n).act_one]
    exact Category.id_comp _
  exact Deck.isUniversalOver_wholeArrow (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
    (leftFibrations_globalPoints hG)
    (E.acted.functor_comp hp (coverChains χ hχ hq d.hom hd hb hφ hz).chain_comp) hΦ' hT
    (fun _ _ => isPointEquivalence_pairLift_acted hG hq hd hb hφ hz E hp _ rfl rfl rfl rfl _)
    (isUniversallyLeftAdjointable_toOutput hH hG (Deck.isInitialWhole (labelsAction n)
      Ends.isInitial Ends.isTerminal positionMap_labelsAction))
    (ComposableArrows.ext₁ rfl rfl ((congrArg (fun f => toFinPtd.map f) h).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)) e he hu hw hx' hy' ht

end SatakeTheory.MainEquivalence

end
