import Canon.Lemmas.InfinityCat.Proofs.ClosurePresentable
import Canon.Lemmas.InfinityCat.Stable.OrthogonalDetects
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses
import Canon.Lemmas.InfinityCat.UniversalArrowRestriction
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.HalfTwistedUniversal

/-!
# Compact generation from universal arrows that detect zero objects

A small family of compact objects `s` with universal arrows to functors `G` out of a stable
infinity-category gives compact objects there, and these generate it if an object `x` is zero as
soon as there are no maps from the `s` to the images of `x`.  The `s` need not detect the zero
objects of the targets of the functors, only those that come from the source.

See more: Drinfeld and Gaitsgory's paper on compact generators for D-modules on `Bun_G`,
Section 1.3.

## Main results

* `SatakeTheory.CoarseFunctor.Frame.isCompactlyGenerated_of_universalArrows`
* `SatakeTheory.CoarseFunctor.Frame.isCompactlyGenerated_halfTwisted_of_universalArrows`
-/

universe w u

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace SatakeTheory.CoarseFunctor.Frame

section Stable

variable {C : SSet.{u}} [Quasicategory C] {ι : Type*} [Small.{w} ι] {D : ι → SSet.{u}}
  [∀ i, Quasicategory (D i)]

/-- **Compact generation from universal arrows that detect zero objects.** -/
theorem isCompactlyGenerated_of_universalArrows (hC : IsStableCategory C)
    (hcoc : SSet.IsCocomplete.{w} C)
    (hloc : ∀ a b : C _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ SSet.homSpace C a b), SSet.IsWeakEquivalence f)
    (G : ∀ i, C ⟶ D i) (hG : ∀ i, InfinityCat.PreservesFilteredColimits.{w} (G i))
    {s : ∀ i, (D i) _⦋0⦌} (hs : ∀ i, SSet.IsCardinalCompact.{w} Cardinal.aleph0 (s i))
    (harr : ∀ i, ∃ (a : C _⦋0⦌) (η : Edge (s i) ((G i).app _ a)), IsUniversalArrow (G i) η)
    (hdet : ∀ x : C _⦋0⦌, (∀ i, Subsingleton (hoObj (s i) ⟶ hoObj ((G i).app _ x))) →
      IsZeroVertex C x) : InfinityCat.IsCompactlyGenerated.{w} C := by
  choose a η hη using harr
  have : Small.{w} (Set.range a) :=
    small_of_surjective (Set.rangeFactorization_surjective (f := a))
  refine isCompactlyGenerated_of_detecting hcoc hloc (Set.range a) ?_
    (detectsInvertible_of_orthogonal hC _ fun x hx => hdet x fun i => ?_)
  · rintro _ ⟨i, rfl⟩
    exact IsUniversalArrow.isCardinalCompact (hη i) (hG i) (hs i)
  · exact @Function.Surjective.subsingleton _ _ _ (hx _ ⟨i, rfl⟩)
      (IsUniversalArrow.bijective_homMk (hη i) x).2

end Stable

open DerivedGeometry LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} (L : StackLine X)

/-- **Compact generation of half-twisted crystals** from compact objects with universal arrows to
pullback that detect the zero crystals on the gerbe. -/
theorem isCompactlyGenerated_halfTwisted_of_universalArrows
    (hQ : ∃ h : Quasicategory (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}),
      @InfinityCat.IsPresentable.{u}
        (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) h)
    {ι : Type*} [Small.{u} ι] {Z : ι → Prestack k} (f : ∀ i, Z i ⟶ (squareRootGerbe L).deRham)
    {s : ∀ i, (Prestack.QCoh (Z i) : SSet.{u + 1}) _⦋0⦌}
    (hs : ∀ i, SSet.IsCardinalCompact.{u} Cardinal.aleph0 (s i))
    (harr : ∀ i, ∃ (B : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌)
      (e : Edge (s i) ((Prestack.underlyingPullback (f i)).app _ B)),
      IsUniversalArrow (Prestack.underlyingPullback (f i)) e)
    (hdet : ∀ x : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌,
      x ∈ (halfTwisted L).obj (op ⦋0⦌) →
      (∀ i, Subsingleton (hoObj (s i) ⟶ hoObj ((Prestack.underlyingPullback (f i)).app _ x))) →
      IsZeroVertex (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) x) :
    InfinityCat.IsCompactlyGenerated.{u} (halfTwisted L : SSet.{u + 1}) := by
  obtain ⟨_, hP⟩ := exists_isPresentable_halfTwisted L hQ
  have := fun i => (Prestack.isStableCategory_qcoh (Z i)).quasicategory
  have := (Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham).quasicategory
  refine isCompactlyGenerated_of_universalArrows (isStableCategory_halfTwisted L)
    (isCocomplete_halfTwisted L) hP.2.1
    (fun i => (halfTwisted L).ι ≫ Prestack.underlyingPullback (f i))
    (fun i K hK p c _ hc => (preservesSmallColimits_halfTwisted_ι L K hK p c hc).comp fun c' hc' =>
      Prestack.preservesSmallColimits_underlyingPullback_field _ K hK _ c' hc')
    hs (fun i => ?_) fun x hx =>
      (isFullInclusion_infinityCat_fullSubcomplex _).isZeroVertex_of_app (hdet x.1 x.2 hx)
  obtain ⟨B, e, he⟩ := harr i
  obtain ⟨A, η, hη, -⟩ := exists_isUniversalArrow_halfTwisted L (f i) he
  exact ⟨A, η, hη⟩

end SatakeTheory.CoarseFunctor.Frame

end
