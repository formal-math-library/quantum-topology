import Canon.Lemmas.CategoryTheory.Triangulated.NegatedTStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartTStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.BunHomology
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.Crystals

/-!
# The t-structure of half-twisted crystals

Half-twisted crystals on the stack of bundles have a t-structure: a crystal is in degrees at most or
at least `n` if its cohomology modules on the smooth charts of the gerbe of square roots are.

## Main result

* `SatakeTheory.MainEquivalence.exists_tStructure_halfTwisted`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
open Limits Triangulated SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **The t-structure of half-twisted crystals**, read on the charts of the gerbe. -/
theorem exists_tStructure_halfTwisted (hH : HopfAlgebra.IsReductive k H)
    (L : StackLine (bunStack X (hopfGroup k H))) :
    ∃ t : TStructure (HoHalfTwisted L), ∀ n N,
      (t.le n N ↔ ∀ (w : (squareRootGerbe L).obj) [Algebra.Smooth k ((squareRootGerbe L).p.obj w)],
        (squareRootGerbe L).HasInfinitesimalLifting w →
          ∀ m > n, IsZero ((chartCohomology w m).obj ((onGerbe L).obj N))) ∧
      (t.ge n N ↔ ∀ (w : (squareRootGerbe L).obj) [Algebra.Smooth k ((squareRootGerbe L).p.obj w)],
        (squareRootGerbe L).HasInfinitesimalLifting w →
          ∀ m < n, IsZero ((chartCohomology w m).obj ((onGerbe L).obj N))) := by
  have hA := isStableCategory_halfTwisted L
  have hB := Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham
  have := hA.quasicategory
  have := hB.quasicategory
  obtain ⟨Λ, a, h, ha⟩ := Vanishing.exists_coordinateAtlas hH L
  have (l : Λ) := (h l).2.1
  obtain ⟨t, ht⟩ := exists_tStructure_chartCohomology a (fun x _ p => by
    obtain ⟨b, m, hm, hp, l, hl⟩ := ha x p
    exact ⟨l, b, m, hl, hm, hp⟩)
    (ClassicalPrestack.hasFibreProducts_squareRootGerbe_bunStack L) fun l => (h l).1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hA) (hD := hB)
    (preservesSmallColimits_halfTwisted_ι L)
  obtain ⟨_, _⟩ : (onGerbe L).Full ∧ (onGerbe L).Faithful :=
    OneLabel.full_faithful_fullSubcomplex_ι _
  let c : CatCenter (StableHomotopy hB) := (squareRootGerbe L).hoCentre (gerbeCentre L)
  have h₁ (A : HoHalfTwisted L) : c.app ((onGerbe L).obj A) = -𝟙 _ := by
    obtain ⟨x, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective A
    let _ := InfinityCat.hoPreadditive hB
    exact (mem_halfTwisted_iff_involution L x.1).1 x.2
  have h₂ (N : StableHomotopy hB) (hN : c.app N = -𝟙 N) :
      ∃ A, Nonempty ((onGerbe L).obj A ≅ N) := by
    obtain ⟨x, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective N
    let _ := InfinityCat.hoPreadditive hB
    exact ⟨SSet.hoObj ⟨x, (mem_halfTwisted_iff_involution L x).2 hN⟩, ⟨Iso.refl _⟩⟩
  obtain ⟨t', ht'⟩ := t.exists_of_negated c (onGerbe L) h₁ h₂
  exact ⟨t', fun n N => ⟨(ht' n N).1.trans (ht n _).1, (ht' n N).2.trans (ht n _).2⟩⟩

end SatakeTheory.MainEquivalence

end
