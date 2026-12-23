/-
The change of colours of data isotopic to coherent data with a system of tubes.
-/
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.CouponStep

/-!
# Change of colours up to isotopy

Carrying the colours along keeps isotopies, so the change of colours holds for every graph that
is isotopic to one of data with a system of tubes.

## Main results

* `StandardForms.SkeinBaseChange.isLooseIsotopic_mapGraph`: carried isotopic graphs are isotopic.
* `StandardForms.SkeinBaseChange.prod_smul_eq_of_isotopic`: the change of colours up to isotopy.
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

/-- Graphs in carried colours are joined by loose moves when the graphs are. -/
theorem isLooseIsotopic_mapGraph {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {V : Type u'} [Category.{v'} V] [MonoidalCategory V]
    [RightRigidCategory V] {F : C ⥤ V} (hF : IsStrictOnObjects F) {U : Set M}
    {T T' : InManifold C o} (h : IsLooseIsotopic U T T') :
    IsLooseIsotopic U (mapGraph hF T) (mapGraph hF T') := by
  induction h with
  | rel _ _ h => exact .rel _ _ (h.mapGraph hF)
  | refl _ => exact .refl _
  | symm _ _ _ h => exact .symm _ _ h
  | trans _ _ _ _ _ h h' => exact .trans _ _ _ h h'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] {k : Type w} [CommRing k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {W : Type*} [AddCommGroup W] [Module k W] {f : InManifold C o → W}
  {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)}

/-- **Change of colours up to isotopy.** A graph that is isotopic to the graph of coherent data
with a system of tubes and scaled coupons has in the first colours, times the scalars of the top
bases, the value that it has in the second colours times the scalars of the coupons. -/
theorem prod_smul_eq_of_isotopic (hθ : TensorCat.IsRibbon θ) (hf : IsRegionInvariant k θ univ f)
    (hψ : IsSpaceChart o ψ N) {S : Shape (ColourPair C k)} (hloose : S.IsLoose)
    (hN : shapePoints S ⊆ N) (hS : IsCoherent S) (Q : TubeSystem S N)
    (hsc : ∀ c, ColourPair.IsScaled (Arrow.mk (S.colouring.coupon c)))
    {T T' : InManifold (ColourPair C k) o}
    (hT' : T'.figure = RibbonGraphB.Figure.image I ψ (shapeFigure S))
    (h : IsLooseIsotopic univ T T') :
    (∏ c, (Arrow.mk (S.colouring.coupon c)).right.scalar) •
        f (mapGraph ColourPair.isStrictOnObjects_fst T) =
      (∏ c, (Arrow.mk (S.colouring.coupon c)).hom.weight) •
        f (mapGraph ColourPair.isStrictOnObjects_snd T) := by
  rw [hf.map_isotopic (isLooseIsotopic_mapGraph _ h),
    hf.map_isotopic (isLooseIsotopic_mapGraph _ h)]
  exact prod_smul_eq_of_tubeSystem hθ hf hψ hloose hN hS Q hsc hT'

end StandardForms.SkeinBaseChange

end
