/-
Change of colours of loose data along pairs of maps with scalar composites.
-/
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Coherent
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Reduction.Reduce
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Tubes

/-!
# Change of colours

An invariant of ribbon graphs sees a change of the colours of all ribbons along pairs of maps
with scalar composites only through these scalars: coherent data have systems of tubes up to
isotopy, and all loose data reduce to coherent data.

## Main results

* `StandardForms.SkeinBaseChange.prod_smul_eq_of_coherent`: the change for coherent data.
* `StandardForms.SkeinBaseChange.prod_smul_eq_recolour`: the change for all loose data.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open LatticeConjectures.Skein RibbonSkein
open scoped ContDiff Manifold

universe v u w v' u'

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] {k : Type w} [CommRing k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {W : Type*} [AddCommGroup W] [Module k W] {f : InManifold C o → W}
  {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)}

/-- **Change of colours of coherent data.** The graph of coherent loose data with scaled coupons
has in the first colours, times the scalars of the top bases, the value that it has in the second
colours times the scalars of the coupons. -/
theorem prod_smul_eq_of_coherent (hθ : TensorCat.IsRibbon θ) (hf : IsRegionInvariant k θ univ f)
    (hψ : IsSpaceChart o ψ N) {S : Shape (ColourPair C k)} (hloose : S.IsLoose)
    (hN : shapePoints S ⊆ N) (hS : IsCoherent S)
    (hsc : ∀ c, ColourPair.IsScaled (Arrow.mk (S.colouring.coupon c)))
    {T : InManifold (ColourPair C k) o}
    (hT : T.figure = RibbonGraphB.Figure.image I ψ (shapeFigure S)) :
    (∏ c, (Arrow.mk (S.colouring.coupon c)).right.scalar) •
        f (mapGraph ColourPair.isStrictOnObjects_fst T) =
      (∏ c, (Arrow.mk (S.colouring.coupon c)).hom.weight) •
        f (mapGraph ColourPair.isStrictOnObjects_snd T) := by
  obtain ⟨g, ν, κ, hS', hN', ⟨Q⟩, hiso⟩ := exists_tubeSystem hψ hloose hN hS
  obtain ⟨T', hT'⟩ := exists_looseGraph hψ hS' hN'
  exact prod_smul_eq_of_isotopic (S := ⟨S.graph, S.colouring, g, ν, κ⟩) hθ hf hψ hS' hN'
    hS Q hsc hT' (hiso T T' hT hT')

/-- **Change of colours along pairs of maps.** Let maps `u r`, `v r` in both directions between
two colours of every ribbon of loose data have composites `s r`, acting injectively on the values,
and let them carry the first colours of the coupons to the multiples `a c` of the second. Then
the product of the scalars of the ribbons with ends times the first value is the product of the
`a c` times the second. -/
theorem prod_smul_eq_recolour (hθ : TensorCat.IsRibbon θ) (hf : IsRegionInvariant k θ univ f)
    (hψ : IsSpaceChart o ψ N) {S : Shape C} (hS : S.IsLoose) (hN : shapePoints S ⊆ N)
    (K : S.graph.Colouring C) (u : ∀ r, S.colouring.ribbon r ⟶ K.ribbon r)
    (v : ∀ r, K.ribbon r ⟶ S.colouring.ribbon r) (s : Fin S.graph.ribbons → k)
    (huv : ∀ r, u r ≫ v r = s r • 𝟙 _) (hvu : ∀ r, v r ≫ u r = s r • 𝟙 _)
    (hs : ∀ r, Function.Injective fun x : W => s r • x) (a : Fin S.graph.coupons → k)
    (ha : ∀ c, baseMap S.graph v u c false ≫ S.colouring.coupon c ≫ baseMap S.graph u v c true =
      a c • K.coupon c)
    {T T' : InManifold C o} (hT : T.figure = RibbonGraphB.Figure.image I ψ (shapeFigure S))
    (hT' : T'.figure = RibbonGraphB.Figure.image I ψ
      (shapeFigure (Shape.mk S.graph K S.strand S.framing S.plaque))) :
    (∏ r with S.graph.annular r = false, s r) • f T = (∏ c, a c) • f T' :=
  prod_smul_eq_recolour_of_coherent
    (fun h₁ h₂ h₃ h₄ _ h => prod_smul_eq_of_coherent hθ hf hψ h₁ h₂ h₃ h₄ h)
    hθ hf hψ hS hN K u v s huv hvu hs a ha hT hT'

end StandardForms.SkeinBaseChange
