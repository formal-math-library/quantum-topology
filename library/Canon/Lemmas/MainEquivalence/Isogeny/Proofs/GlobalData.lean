import Canon.Lemmas.MainEquivalence.Isogeny.AlgebraData
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.ReductiveValues
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.StepSquares
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.ConstantSquares
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.TensorEdges
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.OperationSpace

/-!
# Sheaves on the global Hecke spaces with a datum over the algebras

Let a space over the global Hecke spaces of a connected reductive group be a datum over the
algebras.  Then the sheaves on it are a coCartesian fibration over the operators of Hecke actions,
and pullback from the global Hecke spaces keeps coCartesian edges between half-twisted crystals.

## Main results

* `MainEquivalence.IsAlgebraDatum.isCoCartesianFibration`
* `MainEquivalence.IsAlgebraDatum.isUniversalEdge_fromChains`
* `MainEquivalence.IsAlgebraDatum.exists_keepsProjection`: the projection formula for the pushes.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SatakeTheory CartesianMonoidalCategory ClassicalLanglands
  LanglandsTheory LanglandsSpectral SSet LanglandsTheory.Hecke

noncomputable section

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

include hH

/-- The global Hecke spaces of a reductive group are a left fibration over operations and
algebras. -/
theorem leftFibrations_globalPoints :
    SSet.leftFibrations (lift (globalAutomorphicPoints.toOperation χ hχ)
      (globalAutomorphicPoints.toAlgebras χ hχ)) :=
  ModuleFibre.leftFibrations_globalPoints ((leftFibrations_chains hH).2 L χ hχ)

/-- **The pushes of the global Hecke spaces** of a reductive group. -/
theorem hasAdjointablePush_globalPoints (σ : ComposableArrows HeckeActionOperad.{u + 1} 1)
    (c : Fin (HeckeActionOperad.toFinPtd.obj (σ.obj 1)).card) :
    HasAdjointablePush (leftFibrations_globalPoints hH χ hχ)
      ((SubOperation.toOperation σ).map (pushHom c)) := by
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hiso : ∀ {A B : Prestack k} (e : A ≅ B), Prestack.IsPointwiseEquivalence e.hom := by
    intro A B e
    have : IsIso (Prestack.Hom.points e.hom) :=
      ⟨Prestack.Hom.points e.inv, congrArg (fun m => Prestack.Hom.points m) e.hom_inv_id,
        congrArg (fun m => Prestack.Hom.points m) e.inv_hom_id⟩
    exact Prestack.isPointwiseEquivalence_of_rlp fun _ _ _ _ => inferInstance
  have hG := (leftFibrations_chains hH).2 L χ hχ
  obtain ⟨l, hω, ha, h₀, h₁⟩ := exists_operationPrestackMap_transport
    (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG)
    (isPullback_globalChains χ hχ) (leftFibrations_globalPoints hH χ hχ)
    ((SubOperation.toOperation σ).map (pushHom c))
  exact ⟨_, l, hω, ha, h₀, h₁,
    (isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG σ c).of_square
      (hiso (operationFibreIso _ _ (isPullback_globalChains χ hχ) _ _).symm)
      (hiso (operationFibreIso _ _ (isPullback_globalChains χ hχ) _ _).symm) (by simp)⟩

variable {χ hχ} {M : SSet.{u + 1}} {g : M ⟶ (globalAutomorphicPoints χ hχ).left}
  (hg : IsAlgebraDatum g (globalAutomorphicPoints.toAlgebras χ hχ))

include hg

/-- The points of the space form a left fibration. -/
theorem IsAlgebraDatum.leftFibrations_lift :
    SSet.leftFibrations (lift (g ≫ globalAutomorphicPoints.toOperation χ hχ)
      (g ≫ globalAutomorphicPoints.toAlgebras χ hχ)) := by
  rw [← comp_lift]
  exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hg.leftFibrations
    (leftFibrations_globalPoints hH χ hχ)

/-- **The sheaves are a coCartesian fibration** over the operators. -/
theorem IsAlgebraDatum.isCoCartesianFibration :
    IsCoCartesianFibration (globalDatumSheaves.proj g) :=
  have hG := (leftFibrations_chains hH).2 L χ hχ
  isCoCartesianFibration_of_isConstantOver rfl rfl (leftFibrations_globalPoints hH χ hχ)
    (hg.leftFibrations_lift hH) hg.leftFibrations (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
    (fun f _ => hg.isConstantOver f) (hasAdjointablePush_globalPoints hH χ hχ)
    HeckeSteps.steps (fun _ _ f => HeckeSteps.multiplicativeClosure_steps f)
    fun _ hσ d => DisjointAction.hasChangedPosition_of_isStep hH χ hχ hG hσ d

/-- **Edges with universal values** are coCartesian. -/
theorem IsAlgebraDatum.isCoCartesianEdge_of_isUniversalEdge {e : (globalDatumSheaves g) _⦋1⦌}
    (he : IsUniversalEdge (globalDatumOperations g) (globalDatumAlgebras g) (moduleFamilyProj k)
      e) : IsCoCartesianEdge (globalDatumSheaves.proj g) e :=
  (isCoCartesianEdge_iff_isLocallyCoCartesianEdge (hg.isCoCartesianFibration hH) _).2
    (isLocallyCoCartesianEdge_of_fillsHornsOverEdge (fillsHornsOverEdge_of_isUniversalEdge
      (leftFibrations_dgLift (hg.leftFibrations_lift hH)) he))

/-- CoCartesian edges of half-twisted crystals have universal pullbacks. -/
theorem IsAlgebraDatum.isUniversalEdge_fromChains
    {e : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) _⦋1⦌}
    (he : IsCoCartesianEdge (globalAutomorphicFamily.proj χ hχ) e) :
    IsUniversalEdge (globalDatumOperations g) (globalDatumAlgebras g) (moduleFamilyProj k)
      ((globalDatumSheaves.fromChains g).app _ e.1) :=
  have hG := (leftFibrations_chains hH).2 L χ hχ
  isUniversalEdge_pullback rfl rfl (leftFibrations_globalPoints hH χ hχ)
    (hg.leftFibrations_lift hH) hg.leftFibrations (isPullback_dgPointsOverMap _ _).flip _
    (pullback.lift_snd _ _ _) (hasAdjointablePush_globalPoints hH χ hχ e.1.1)
    (fun _ => hg.isConstantOver _) (isUniversalGlobalEdge_of_isCoCartesianEdge χ hχ hG
      (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ)
      (isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG) he)

/-- **The projection formula** for the pushes to the outputs. -/
theorem IsAlgebraDatum.exists_keepsProjection (σ : ComposableArrows HeckeActionOperad.{u + 1} 1)
    (c : Fin (HeckeActionOperad.toFinPtd.obj (σ.obj 1)).card) :
    ∃ T : PartTransport (globalDatumOperations g) (globalDatumAlgebras g) (pushHom (σ := σ) c),
      have := quasicategory_dgAlgebra k
      have := quasicategory_tensor_NFin (DGAlgebra k)
      Hecke.KeepsProjection (isCoCartesianFamily_moduleFamilyProj k) T.target T.target_base :=
  ((hasAdjointablePush_globalPoints hH χ hχ σ c).of_isConstantOver rfl rfl
    (hg.leftFibrations_lift hH) hg.leftFibrations (hg.isConstantOver _)).exists_keepsProjection

end MainEquivalence
