import Canon.Lemmas.ClassicalLanglands.BunG.PointsDescend.Stack
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Bundles
import Canon.Lemmas.MainEquivalence.Torus.Reductive
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ChartPush
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SmoothCoproducts
import Canon.MainEquivalence.LinePush

/-!
# Smooth coproducts with charts of the stack of bundles

Let `G` be a connected reductive group.  Points of the stack of `G`-bundles on a curve that lift
along square-zero thickenings are charts: they have a coproduct with every point, which is smooth
over it.  So crystals on a chart have direct images that commute with base change.

See more: J. Heinloth, *Uniformization of 𝒢-bundles*, Math. Ann. **347** (2010), Proposition 1.

## Main results

* `MainEquivalence.exists_smooth_coproduct_bunStack`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
open LanglandsSpectral DerivedGeometry DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Charts have smooth coproducts with all points** of the stack of bundles. -/
theorem exists_smooth_coproduct_bunStack (hH : HopfAlgebra.IsReductive k H)
    {t : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).obj}
    (ht : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).HasInfinitesimalLifting t)
    [Algebra.Smooth k ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj t)]
    (q : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).obj) :
    ∃ (c : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).obj) (m : q ⟶ c) (n : t ⟶ c),
      ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.map m).hom.toRingHom.Smooth ∧
      ∀ {y : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).obj} (f : q ⟶ y) (g : t ⟶ y),
        ∃! s : c ⟶ y, m ≫ s = f ∧ n ≫ s = g := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  obtain ⟨q', φ, hq', -⟩ := BunG.exists_descend_bunStack X hH q
  obtain ⟨c, n, m, huniv, hft⟩ := BunPoint.exists_coproduct t q'
  have : Algebra.FiniteType k (BunPoint.algebra t) := inferInstanceAs
    (Algebra.FiniteType k ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj t))
  have : Algebra.FiniteType k (BunPoint.algebra q') := hq'
  have h₀ : Algebra.FiniteType k
      ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj c) :=
    BunPoint.finiteType_of_productMap hft
  have huniv' {y : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).obj} (f : q' ⟶ y)
      (g : t ⟶ y) : ∃! s : c ⟶ y, m ≫ s = f ∧ n ≫ s = g := by
    simpa only [and_comm] using huniv g f
  exact exists_smooth_coproduct_of_hom φ (smooth_of_coproduct ht huniv') huniv'

/-- **Crystals on charts of the stack of lines have pointwise direct images.** -/
theorem hasPointwisePushforward_lines [SSet.Quasicategory (DGAlgebra k)]
    {ℓ : (bunStack X (lineUnits k)).obj} (hℓ : (bunStack X (lineUnits k)).HasInfinitesimalLifting ℓ)
    [Algebra.Smooth k ((bunStack X (lineUnits k)).p.obj ℓ)] :
    Prestack.HasPointwisePushforward (deRhamMap (elementsProj
      (bunStack X (lineUnits k)) (coyoneda.obj (.op ℓ)))) := by
  have : Algebra.FiniteType k (AddMonoidAlgebra k ℤ) := AddMonoidAlgebra.finiteType_of_fg k ℤ
  have : IsDomain (AddMonoidAlgebra k ℤ) := NoZeroDivisors.to_isDomain _
  have : ConnectedSpace (PrimeSpectrum (AddMonoidAlgebra k ℤ)) := inferInstance
  exact hasPointwisePushforward_elementsProj _
    (exists_smooth_coproduct_bunStack (isReductive_addMonoidAlgebra k ℤ) hℓ)

end MainEquivalence
