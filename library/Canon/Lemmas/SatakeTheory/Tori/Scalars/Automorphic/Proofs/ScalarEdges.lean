import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.ReductiveValues
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.UniversalEdges
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.ScalarPoints
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ScalarFibration

/-!
# Restriction to scalars keeps coCartesian edges

CoCartesian edges of the automorphic family have universal values, also at scalar outputs, where
the points are those of the scalars.  So restriction to the scalars keeps coCartesian edges.

## Main results

* `SatakeTheory.isCoCartesianEdge_keepScalars`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hH : HopfAlgebra.IsReductive k H)
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

include hH in
/-- **Restriction to scalars keeps coCartesian edges.** -/
theorem isCoCartesianEdge_keepScalars {e : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) _⦋1⦌}
    (he : IsCoCartesianEdge (globalAutomorphicFamily.proj χ hχ) e) :
    IsCoCartesianEdge (scalarFamily.proj k)
      ((globalAutomorphicFamily.keepScalars χ hχ).app _ e) := by
  have := mono_of_scalarPoints _ (keptScalarDgPoints_operations χ hχ) (pullback.lift_snd _ _ _)
  have hG := (leftFibrations_chains hH).2 L χ hχ
  have hu : IsUniversalGlobalEdge χ hχ e.1 := isUniversalGlobalEdge_of_isCoCartesianEdge χ hχ hG
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ)
    (isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG) he
  have hf : FillsHornsOverEdge (globalProjection χ hχ) e.1 :=
    fillsHornsOverEdge_of_isUniversalEdge (leftFibrations_globalOperations χ hχ hG) hu
  let A := InfinityCat.fullSubcomplex (globalHeckeSheaves χ hχ) Set.univ
  let B := InfinityCat.fullSubcomplex (scalarFamily k) Set.univ
  let κ : globalHeckeSheaves χ hχ ⟶ scalarFamily k :=
    correspondenceFamily.keep HeckeActionOperad.scalarEmbedding (moduleFamilyProj k)
      (keptScalarDgPoints χ hχ) (keptScalarDgPoints_operations χ hχ) (pullback.lift_snd _ _ _)
  let K : (A : SSet.{u + 1}) ⟶ B :=
    Subcomplex.lift (A.ι ≫ κ) (range_le_fullSubcomplex _ fun _ => trivial)
  have h := fillsHornsOverEdge_keep scalarEmbedding (moduleFamilyProj k)
    (keptScalarDgPoints χ hχ) (keptScalarDgPoints_operations χ hχ) (pullback.lift_snd _ _ _)
    (exists_keptScalarDgPoints_eq χ hχ) K (Subcomplex.lift_ι _ _) (fun _ _ _ _ _ => trivial)
    (e := ⟨e.1, fun _ => trivial⟩) (fillsHornsOverEdge_fullSubcomplex hf)
  refine (isCoCartesianEdge_iff_isLocallyCoCartesianEdge (isCoCartesianFibration_scalarFamily k)
    _).2 (isLocallyCoCartesianEdge_of_fillsHornsOverEdge fun n σ₀ hσ₀ hd => ?_)
  have h₀ : Subcomplex.lift σ₀ (range_le_fullSubcomplex (P := Set.univ) σ₀ fun _ => trivial) ≫
    B.ι = σ₀ := Subcomplex.lift_ι _ _
  obtain ⟨σ, h₁, h₂⟩ := h n (Subcomplex.lift σ₀ (range_le_fullSubcomplex _ fun _ => trivial))
    ((Category.assoc _ _ _).symm.trans ((h₀ =≫ _).trans hσ₀)) (Subtype.ext hd)
  exact ⟨σ ≫ B.ι, (Category.assoc _ _ _).symm.trans ((h₁ =≫ _).trans h₀), h₂⟩

end SatakeTheory
