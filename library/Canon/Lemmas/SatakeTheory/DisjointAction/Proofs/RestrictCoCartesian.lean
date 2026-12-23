import Canon.Lemmas.SatakeTheory.DisjointAction.AnimatedLocus
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.ReductiveValues
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.RestrictedSection
import Canon.Lemmas.SatakeTheory.DisjointAction.TriangleCriterion

/-!
# Restriction to the disjoint locus keeps coCartesian edges

For a connected reductive group, restriction to the disjoint locus carries the coCartesian edges of
a family over the automorphic family to coCartesian edges, as soon as they have universal values:
whether a value is universal is decided on the points over the output, and the points over the
disjoint locus are the preimage of a part of these.

## Main results

* `SatakeTheory.isCoCartesianEdge_restrict`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement LanglandsSpectral
  LanglandsTheory LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) (P : HeckeActionOperad.{u + 1})
  {Z : SSet.{u + 1}} {f : Z ⟶ globalAutomorphicFamily χ hχ}

include hH in
/-- **Restriction to the disjoint locus carries coCartesian edges with universal values to
coCartesian edges.** -/
theorem isCoCartesianEdge_restrict
    (hZ : IsCoCartesianFibration (f ≫ globalAutomorphicFamily.proj χ hχ))
    (hf : ∀ e, IsCoCartesianEdge (f ≫ globalAutomorphicFamily.proj χ hχ) e →
      IsUniversalGlobalEdge χ hχ (f.app _ e).1)
    {e : (pullback (f ≫ globalAutomorphicFamily.proj χ hχ) (nerveMap (Under.forget P)) :
      SSet.{u + 1}) _⦋1⦌} (he : IsCoCartesianEdge (pullback.snd _ _) e) :
    IsCoCartesianEdge (disjointFamily.proj χ hχ P)
      ((disjointFamily.restrict χ hχ P f).app _ e) := by
  have hG := (leftFibrations_chains hH).2 L χ hχ
  have := innerFibration_disjointFamily_proj (P := P) hG
  have := quasicategory_dgAlgebra k
  have hp : IsCoCartesianFibration (moduleFamilyProj k) := isCoCartesianFibration_moduleFamilyProj k
  have hpart := hasPartitionExtensions_moduleFamilyProj k
  have hW := leftFibrations_disjointLocus (P := P) hG
  let ℓ : pullback (f ≫ globalAutomorphicFamily.proj χ hχ) (nerveMap (Under.forget P)) ⟶
      pullback (correspondenceFamily.proj (globalOperations χ hχ) (pullback.snd
        (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k))
        (nerveMap (Under.forget P)) :=
    pullback.lift (pullback.fst _ _ ≫ f ≫ (globalAutomorphicFamily χ hχ).ι) (pullback.snd _ _)
      (by simpa using pullback.condition)
  have hℓ₁ : ℓ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f ≫ (globalAutomorphicFamily χ hχ).ι :=
    pullback.lift_fst _ _ _
  refine DisjointAction.isCoCartesianEdge_app (hZ.of_isPullback (IsPullback.of_hasPullback _ _))
    (disjointFamily.restrict_proj χ hχ P f) (fun e he => ?_) he
  have hu := hf _ (hZ.isCoCartesianEdge_app_of_isPullback (IsPullback.of_hasPullback _ _) he)
  have hu' : IsUniversalEdge (disjointLocus.toOperation χ hχ P)
      (disjointLocus.toPoint χ hχ P ≫ pullback.snd _ _) (moduleFamilyProj k)
      ((disjointFamily.restrict χ hχ P f).app _ e) := by
    have hx : IsUniversalGlobalEdge χ hχ ((ℓ ≫ pullback.fst _ _).app _ e) := by
      rw [hℓ₁]
      exact hu
    let τ : ComposableArrows (Under P) 1 :=
      (pullback.snd (correspondenceFamily.proj _ _ _) (nerveMap _)).app _ (ℓ.app _ e)
    refine DisjointAction.isUniversalEdge_restrictSimplex (τ := τ)
      (fun v => (mem_animatedLocus_iff v).symm) (fun x y e h => animatedLocus.mem_of_edge e h) ?_
      (leftFibrations_animatedLocus hG)
      (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG)
      (isPullback_globalChains χ hχ) ?_ ?_ _ (pulledBack_condition _ (ℓ.app _ e)) hx
    · exact Hecke.leftFibrations_toOperation χ hχ (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG)
    · exact fun i e' he' => animatedLocus.mem_of_push _
        (inferInstanceAs (IsIso (τ.map (𝟙 (1 : Fin 2))))) e' he'
    · exact isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG (τ ⋙ Under.forget P)
  exact fillsHornsOverEdge_of_isInitialEdge hp (extendsFromSpines_of_leftFibration hW hp hpart)
    (isInitialEdge_of_isBoxInitial hW hp hpart _ fun c =>
      isBoxInitial_of_isUniversalValue hW _ c (hu' c))

end SatakeTheory
