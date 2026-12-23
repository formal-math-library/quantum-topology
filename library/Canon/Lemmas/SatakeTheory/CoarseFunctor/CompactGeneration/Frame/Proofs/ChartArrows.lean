import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Frame.Proofs.ChartShriek
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Frame.Proofs.SmoothBaseChange

/-!
# Universal arrows to restriction from universal arrows on single charts

Let `w` be a point of a prestack in groupoids, smooth over the field.  Smooth changes of base keep
universal arrows between crystals.  So a crystal on the scheme of `w` has a universal arrow to
restriction from the prestack as soon as, for each chart, its inverse image on the coproduct with
the chart has one to inverse image from the chart.

## Main results

* `SatakeTheory.CoarseFunctor.Frame.exists_isUniversalArrow_pointRestriction`
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh underlyingPullback)
open DerivedGeometry.ReductionPoint (schemeDeRhamPrestackMap)
open LanglandsStatement (schemeDeRham)

namespace SatakeTheory.CoarseFunctor.Frame

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- **The shriek image along the map of a point**, from universal arrows on single charts: a crystal
on the scheme of a point `w` smooth over the field has a universal arrow to restriction from the
prestack if its inverse image on the coproduct with each chart has one to inverse image from the
chart. -/
theorem exists_isUniversalArrow_pointRestriction {Λ : Type (u + 1)} (a : Λ → X.obj)
    (ha : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
      ∃ (i : Λ) (b : X.obj) (m : x ⟶ b), Nonempty (a i ⟶ b) ∧
        (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    (hsmooth : ∀ i, Algebra.Smooth k (X.p.obj (a i)))
    (hpair : ∀ (i : Λ) (b : X.obj), Algebra.Smooth k (X.p.obj b) →
      ∃ (c : X.obj) (m : a i ⟶ c) (n : b ⟶ c), Algebra.Smooth k (X.p.obj c) ∧
        (X.p.map n).hom.toRingHom.Smooth ∧
        ∀ {y : X.obj} (f : a i ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    {w : X.obj} (hw : Algebra.Smooth k (X.p.obj w))
    (M : (QCoh (schemeDeRham (pointSpec w)) : SSet.{u + 1}) _⦋0⦌)
    (harrow : ∀ (i : Λ) ⦃c : X.obj⦄ (m₀ : w ⟶ c) (m₁ : a i ⟶ c), Algebra.Smooth k (X.p.obj c) →
      (∀ {y : X.obj} (f₀ : w ⟶ y) (f₁ : a i ⟶ y), ∃! t : c ⟶ y, m₀ ≫ t = f₀ ∧ m₁ ≫ t = f₁) →
      ∃ (B : (QCoh (schemeDeRham (pointSpec (a i))) : SSet.{u + 1}) _⦋0⦌)
        (u : Edge ((underlyingPullback (pointMap m₀)).app _ M)
          ((underlyingPullback (pointMap m₁)).app _ B)),
        IsUniversalArrow (underlyingPullback (pointMap m₁)) u) :
    ∃ (B : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌)
      (u : Edge M ((underlyingPullback (deRhamMap (pointFunctor X (𝟙 (pointSpec w))))).app _ B)),
      IsUniversalArrow (underlyingPullback (deRhamMap (pointFunctor X (𝟙 (pointSpec w))))) u := by
  refine exists_isUniversalArrow_pointFunctor X (𝟙 (pointSpec w)) M a
    (fun b => Algebra.Smooth k (X.p.obj b)) ha hsmooth hw hpair fun i c m₀ m₁ hc => ?_
  have hM : pointCrystal X (𝟙 (pointSpec w)) M m₀ = (underlyingPullback (pointMap m₀)).app _ M :=
    congrArg (fun f => (underlyingPullback (schemeDeRhamPrestackMap f)).app _ M)
      (Category.comp_id _)
  have hs : Algebra.Smooth k (X.p.obj c) := by
    obtain ⟨d, m, n, hd, -, huniv⟩ := hpair i w hw
    obtain ⟨t, ⟨ht₁, ht₀⟩, -⟩ := huniv m₁ m₀
    obtain ⟨s, ⟨hs₀, hs₁⟩, -⟩ := hc n m
    let j : d ≅ c := ⟨t, s, (huniv m n).unique ⟨by rw [← Category.assoc, ht₁, hs₁],
      by rw [← Category.assoc, ht₀, hs₀]⟩ ⟨Category.comp_id _, Category.comp_id _⟩,
      (hc m₀ m₁).unique ⟨by rw [← Category.assoc, hs₀, ht₀], by rw [← Category.assoc, hs₁, ht₁]⟩
        ⟨Category.comp_id _, Category.comp_id _⟩⟩
    exact Algebra.Smooth.of_equiv (CommAlgCat.algEquivOfIso (X.p.mapIso j))
  rw [hM]
  exact ⟨harrow i m₀ m₁ hs hc, fun _ _ _ _ t t₀ hc' h₀ h₁ ht =>
    keepsUniversalArrows_pointMap t t₀ hc hc' h₀ h₁ ht _⟩

end SatakeTheory.CoarseFunctor.Frame

end
