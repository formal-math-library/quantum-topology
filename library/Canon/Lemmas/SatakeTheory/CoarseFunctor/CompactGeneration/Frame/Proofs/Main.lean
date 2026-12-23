import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Bun
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.GerbeBunPresentable
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Frame.Proofs.ChartArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Frame.Proofs.Criterion
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Frame.Proofs.Restriction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.CompactCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.OperatorArrows

/-!
# Universal arrows to restriction from complexes on charts

Take compact complexes of modules over the operators on smooth points of the gerbe of square roots
on the stack of bundles whose inverse images on the coproducts with the charts of an atlas have
universal arrows to inverse image from the charts, and which detect the zero crystals on the gerbe.
Their crystals have universal arrows to restriction from the gerbe.

## Main results

* `SatakeTheory.CoarseFunctor.Frame.exists_universalArrows_of_complexes`
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet AlgebraicGeometry ClassicalLanglands InfinityCat
open CategoryTheory.Triangulated (CompactThick.factorsFiniteSums)
open DerivedGeometry LanglandsStatement SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.CoarseFunctor.Frame

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
  (L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))

include hG

/-- **Universal arrows from complexes on charts** with universal arrows on single charts that detect
the zero crystals on the gerbe. -/
theorem exists_universalArrows_of_complexes {Λ : Type (u + 1)}
    (a : Λ → (squareRootGerbe L).obj)
    [∀ l, Algebra.Smooth k ((squareRootGerbe L).p.obj (a l))]
    (hlift : ∀ l, (squareRootGerbe L).HasInfinitesimalLifting (a l))
    (ha : ∀ x, (squareRootGerbe L).IsLocallyReached RingHom.Smooth a x)
    {ι : Type*} [Small.{u} ι] (w : ι → (squareRootGerbe L).obj)
    [∀ i, Algebra.Smooth k ((squareRootGerbe L).p.obj (w i))]
    (K : ∀ i, DerivedCategory
      (ModuleCat.{u} (differentialOperators k ((squareRootGerbe L).p.obj (w i)))))
    (hK : ∀ i, CompactThick.factorsFiniteSums.{u} _ (K i))
    (harrow : ∀ (i : ι) (l : Λ) {c : (squareRootGerbe L).obj} (m₀ : w i ⟶ c) (m₁ : a l ⟶ c),
      Algebra.Smooth k ((squareRootGerbe L).p.obj c) →
      (∀ {y : (squareRootGerbe L).obj} (f₀ : w i ⟶ y) (f₁ : a l ⟶ y),
        ∃! t : c ⟶ y, m₀ ≫ t = f₀ ∧ m₁ ≫ t = f₁) →
      ∃ (N : DerivedCategory
          (ModuleCat.{u} (differentialOperators k ((squareRootGerbe L).p.obj (a l)))))
        (η : (derivedPullback ((squareRootGerbe L).p.map m₀).hom).obj (K i) ⟶
          (derivedPullback ((squareRootGerbe L).p.map m₁).hom).obj N),
        (derivedPullback ((squareRootGerbe L).p.map m₁).hom).IsUniversalArrowTo η)
    (hdet : ∀ x : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌,
      (∀ i, Subsingleton ((crystal k ((squareRootGerbe L).p.obj (w i))).obj (K i) ⟶
        SSet.hoObj ((pointRestriction (squareRootGerbe L) (w i)).app _ x))) →
      IsZeroVertex (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) x) :
    ∃ M : ∀ i, (Prestack.QCoh (LanglandsStatement.schemeDeRham
        (ClassicalPrestack.pointSpec (w i))) : SSet.{u + 1}) _⦋0⦌,
      (∀ i, SSet.IsCardinalCompact.{u} Cardinal.aleph0 (M i)) ∧
        (∀ i, ∃ (B : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌)
          (e : Edge (M i) ((pointRestriction (squareRootGerbe L) (w i)).app _ B)),
          IsUniversalArrow (pointRestriction (squareRootGerbe L) (w i)) e) ∧
        ∀ x : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌,
          (∀ i, Subsingleton (hoObj (M i) ⟶
            hoObj ((pointRestriction (squareRootGerbe L) (w i)).app _ x))) →
          IsZeroVertex (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) x := by
  -- the crystals of the complexes
  choose M hM using fun i => show ∃ x : (Prestack.QCoh (LanglandsStatement.schemeDeRham
      (ClassicalPrestack.pointSpec (w i))) : SSet.{u + 1}) _⦋0⦌,
      Nonempty ((crystal k ((squareRootGerbe L).p.obj (w i))).obj (K i) ≅ SSet.hoObj x) from
    ⟨((crystal k ((squareRootGerbe L).p.obj (w i))).obj (K i)).as.as, ⟨Iso.refl _⟩⟩
  have := quasicategory_dgAlgebra k
  refine ⟨M, fun i => isCardinalCompact_of_crystal (hK i) (hM i), fun i => ?_, fun x hx =>
    hdet x fun i => ?_⟩
  · refine exists_isUniversalArrow_pointRestriction a (fun x _ p => ?_) inferInstance
      (fun l b hb => ?_) inferInstance (M i) fun l c m₀ m₁ hs hc => ?_
    · obtain ⟨b, m, hm, hp, l, hl⟩ := ha x p
      exact ⟨l, b, m, hl, hm, hp⟩
    · obtain ⟨c, m, n, huniv, hn, hc⟩ := exists_smooth_coproduct_squareRootGerbe_bunStack L
        (hlift l) b
      exact ⟨c, m, n, hc, hn, huniv⟩
    · obtain ⟨N, η, hη⟩ := harrow i l m₀ m₁ hs hc
      exact exists_isUniversalArrow_pointMap m₀ m₁ hη (hM i)
  · obtain ⟨e⟩ := hM i
    exact (e.symm.homCongr (Iso.refl _)).subsingleton_congr.1 (hx i)

end SatakeTheory.CoarseFunctor.Frame

end
