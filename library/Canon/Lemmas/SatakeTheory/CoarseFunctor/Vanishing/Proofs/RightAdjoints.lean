import Canon.Bridge.Proofs.InfinityCat.PerfectPushforward
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Main
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.TwoVariables

/-!
# Right adjoints on half-twisted crystals

Half-twisted crystals on the stack of bundles are compactly generated.  So functors of two variables
to them that preserve small colimits in each variable have right adjoints in the second one.

## Main results

* `SatakeTheory.CoarseFunctor.exists_rightAdjoint_map₂_obj`
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory DerivedGeometry InfinityCat
  LanglandsStatement SSet ClassicalLanglands CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- **Functors to half-twisted crystals have right adjoints** in the second variable. -/
theorem exists_rightAdjoint_map₂_obj (hH : HopfAlgebra.IsReductive k H) (hL : IsDetLine L)
    {C : SSet.{u + 1}} (hC : IsStableCategory C)
    {T : C ⊗ (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted L}
    (hT : PreservesColimitsInEachVariable.{u} T) (A : StableHomotopy hC) :
    ∃ R, Nonempty ((StableHomotopy.map₂ hC (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwisted L) T).obj A ⊣ R) := by
  obtain ⟨a, rfl⟩ : ∃ a, hoObj a = A := ⟨A.as.as, rfl⟩
  let K : QCat.{u + 1} := ⟨halfTwisted L, (isStableCategory_halfTwisted L).quasicategory⟩
  have hK := Joint.isCompactlyGenerated_halfTwisted hH L hL
  obtain ⟨G, ⟨adj⟩⟩ := IsCompactlyGenerated.exists_adjunction (K := K) (L := K) hK hK
    ⟨lift (SSet.const a) (𝟙 _) ≫ T⟩ (hT.2 a)
  rw [StableHomotopy.map₂_obj]
  exact ⟨_, ⟨adj.homotopyCategoryAdjunction⟩⟩

end SatakeTheory.CoarseFunctor

end
