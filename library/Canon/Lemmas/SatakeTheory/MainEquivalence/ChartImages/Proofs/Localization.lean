import Canon.Lemmas.CategoryTheory.Triangulated.LocalEmbedding
import Canon.Lemmas.SatakeTheory.MainEquivalence.ChartImages.Proofs.ChartAdjoints
import Canon.Lemmas.SatakeTheory.MainEquivalence.ChartImages.Proofs.SupportIdeal
import Canon.Lemmas.SatakeTheory.MainEquivalence.ChartImages.Proofs.TorsionImages

/-!
# Localisation of direct images

The direct image of an injective module from a chart of the gerbe of square roots is an extension of
an object that is local for finitely many charts by an object that is zero on these charts.

## Main result

* `SatakeTheory.MainEquivalence.exists_localization`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
open Limits Triangulated Pretriangulated SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {Λ : Type (u + 1)} (a : Λ → (squareRootGerbe L).obj)
  [∀ i, Algebra.Smooth k ((squareRootGerbe L).p.obj (a i))]

/-- **Localisation of direct images.**  The direct image of an injective module from a chart is an
extension of an object that receives no maps from the half-twisted crystals that are zero on
finitely many charts by such a crystal. -/
theorem exists_localization (hH : HopfAlgebra.IsReductive k H)
    (ha : ∀ i, (squareRootGerbe L).HasInfinitesimalLifting (a i)) (l : Finset Λ) {d : ℤ} {i : Λ}
    (hd : HasBoundedImages (a i) d) {t : TStructure (HoHalfTwisted L)}
    (ht : ∀ n N, t.le n N ↔ ∀ (w : (squareRootGerbe L).obj)
      [Algebra.Smooth k ((squareRootGerbe L).p.obj w)],
        (squareRootGerbe L).HasInfinitesimalLifting w →
          ∀ m > n, IsZero ((chartCohomology w m).obj ((onGerbe L).obj N)))
    {g : PointCrystals (a i) ⥤ HoHalfTwisted L} (adj : onChart L (a i) ⊣ g)
    {E : PointCrystals (a i)} (hE : IsInjectiveCrystal (a i) E) :
    ∃ (K F : HoHalfTwisted L) (f : K ⟶ g.obj E) (p : g.obj E ⟶ F) (q : F ⟶ K⟦(1 : ℤ)⟧),
      jointKernel (fun j => onChart L (a j)) l K ∧
        (jointKernel (fun j => onChart L (a j)) l).rightOrthogonal F ∧ t.le d F ∧
          Triangle.mk f p q ∈ distTriang (HoHalfTwisted L) := by
  obtain ⟨I, hI, hI₁, hI₂⟩ := exists_supportIdeal a ha l i
  choose h₁ h₂ using fun j => exists_isTriangulated_onChart L (a j)
  obtain ⟨K, F, f, p, q, hK, hF⟩ := exists_triangle_directImage hH (ha i) hd ht adj hE hI hI₂
  exact ⟨K, F, f, p, q, fun j hj => hK _ (hI₁ j hj), hF⟩

end SatakeTheory.MainEquivalence

end
