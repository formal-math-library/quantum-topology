import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.DGPointTensor
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleEdges
import Canon.Lemmas.SatakeTheory.Existence.MiddleTensor
import Canon.Lemmas.SatakeTheory.Existence.TensorEdges

/-!
# Tensor products on the middle spaces of kernels

The points of the middle space move to the outputs of operations by universally left adjointable
maps, which satisfy the projection formula.  So the external product of a coCartesian edge of the
sheaves on the spaces over the tuples, which has coCartesian values, with one of the half-twisted
crystals is coCartesian.

## Main results

* `SatakeTheory.HasAdjointablePush.exists_keepsProjection`: the projection formula.
* `SatakeTheory.isCoCartesianEdge_middleTensor`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory

section Projection

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W M : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} {ω' : M ⟶ nerve (Operation π)} {a' : M ⟶ animatedAlgebras k}
  {g : M ⟶ W} (hω : g ≫ ω = ω') (ha : g ≫ a = a') {hW : SSet.leftFibrations (lift ω a)}
  (hM : SSet.leftFibrations (lift ω' a')) (hg : SSet.leftFibrations g)

include hω ha hg in
/-- A left fibration that is constant over a map of operations has universally left adjointable
pushes where the space below has. -/
theorem HasAdjointablePush.of_isConstantOver {ρ σ : Operation π} {f : ρ ⟶ σ}
    (hU : HasAdjointablePush hW f) (hc : IsConstantOver ω a g f) : HasAdjointablePush hM f := by
  obtain ⟨h, L, hLω, hLa, h₀, h₁, hadj⟩ := hU
  obtain ⟨h', L', -, e₁, e₂, e₃, e₄, sq⟩ :=
    exists_constantPrestackTransport hω ha hW hM hLω hLa h₀ h₁ (hc L _ hLω hLa)
  exact ⟨h', L', e₁, e₂, e₃, e₄, isUniversallyLeftAdjointable_of_isPullback
    (leftFibrations_operationPrestackMap hω ha hW hM hg _) sq hadj⟩

/-- **The projection formula** along a map of parts by which points move universally left
adjointably. -/
theorem HasAdjointablePush.exists_keepsProjection {n : ℕ} {σ : ComposableArrows O n}
    {x y : SubOperation π σ} {f : x ⟶ y}
    (hU : HasAdjointablePush hW ((SubOperation.toOperation σ).map f)) :
    ∃ T : PartTransport (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) f,
      have := quasicategory_dgAlgebra k
      have := quasicategory_tensor_NFin (DGAlgebra k)
      Hecke.KeepsProjection (isCoCartesianFamily_moduleFamilyProj k) T.target T.target_base := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  obtain ⟨h, L, hLω, hLa, h₀, h₁, hadj⟩ := hU
  obtain ⟨T, hT⟩ := exists_partTransport_operationPrestack hW f h L
    (hLω.trans (congrArg (snd _ _ ≫ ·) (Hecke.partEdge_toOperation _).symm)) hLa h₀ h₁
  exact ⟨T, Hecke.keepsProjection_of_iso (operationDGPointsIso hW _)
    (operationDGPointsIso_hom_base hW _) (operationDGPointsIso hW _)
    (operationDGPointsIso_hom_base hW _) (ht' := Prestack.dgPointsMap_algebra h) hT
    fun u hu B => Hecke.isUniversalArrowTo_whiskerRight_dgPointsMap _ hadj hu B⟩

end Projection

section Middle

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) (W : Prestack k)

include hH in
/-- **The projection formula on the middle spaces** for the pushes to the outputs. -/
theorem exists_keepsProjection_middleSpace (σ : ComposableArrows FactorisationOperad.{u + 1} 1)
    (c : Fin (FactorisationOperad.toFinPtd.obj (σ.obj 1)).card) :
    ∃ T : PartTransport
        (pullback.fst (middleSpace.toAlgebras k H (spectralSpace X W)) (toAnimated k) ≫
          middleSpace.toOperation k H (spectralSpace X W))
        (pullback.snd (middleSpace.toAlgebras k H (spectralSpace X W)) (toAnimated k)) (pushHom c),
      have := quasicategory_dgAlgebra k
      have := quasicategory_tensor_NFin (DGAlgebra k)
      Hecke.KeepsProjection (isCoCartesianFamily_moduleFamilyProj k) T.target T.target_base :=
  ((hasAdjointablePush_of_reductive hH σ c).of_isConstantOver rfl rfl
    (leftFibrations_middleSpace W (leftFibrations_chains hH).1) (leftFibrations_toChains k H X W)
    (isConstantOver_middleSpace W (keepsOutput_pushHom σ c))).exists_keepsProjection

include hH in
/-- **External products keep coCartesian edges** where those of the sheaves on the spaces over the
tuples have coCartesian values. -/
theorem isCoCartesianEdge_middleTensor (τ : PointwiseTensor (moduleFamilyProj k))
    (hR : IsCoCartesianFibration (spaceSheaves.proj (spectralSpace X W)))
    (hflat : ∀ e, IsCoCartesianEdge (spaceSheaves.proj (spectralSpace X W)) e →
      ∀ a, IsCoCartesianEdge (moduleFamilyProj k) (e.2.1.app (op ⦋1⦌) a))
    (hA : IsCoCartesianFibration (automorphicFamily.proj k H X))
    {e : (Limits.pullback (spaceSheaves.proj (spectralSpace X W))
      (automorphicFamily.proj k H X)) _⦋1⦌}
    (he : IsCoCartesianEdge (pullback.fst _ _ ≫ spaceSheaves.proj (spectralSpace X W)) e) :
    IsCoCartesianEdge (middleSheaves.proj k H (spectralSpace X W))
      ((middleTensor (spectralSpace X W) H τ).app _ e) := by
  have hM := leftFibrations_dgLift
    (leftFibrations_middleSpace W (leftFibrations_chains (X := X) hH).1)
  have : InnerFibration (middleSheaves.proj k H (spectralSpace X W)) :=
    innerFibration_correspondenceFamily hM
  refine DisjointAction.isCoCartesianEdge_app
    (hR.comp_of_isPullback hA (IsPullback.of_hasPullback _ _)) (middleTensor_proj _ H τ)
    (fun e he => ?_) he
  obtain ⟨h₁, h₂⟩ := he.members_of_isPullback hR hA (IsPullback.of_hasPullback _ _)
  have := quasicategory_dgAlgebra k
  refine fillsHornsOverEdge_of_isUniversalEdge hM (isUniversalEdge_tensor
    (isCoCartesianFamily_moduleFamilyProj k) τ hM ((middlePair (spectralSpace X W) H).app _ e)
    (fun c => exists_keepsProjection_middleSpace hH W _ c) ?_ ?_)
  · have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
      middlePair (spectralSpace X W) H ≫ pullback.fst _ _ = _) (op ⦋1⦌)) e
    exact Eq.mpr (congrArg (fun x => ∀ a, IsCoCartesianEdge (moduleFamilyProj k)
      (x.2.1.app (op ⦋1⦌) a)) e₁) fun a => hflat _ h₁ _
  · have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _ :
      middlePair (spectralSpace X W) H ≫ pullback.snd _ _ = _) (op ⦋1⦌)) e
    exact Eq.mpr (congrArg (IsUniversalEdge _ _ (moduleFamilyProj k)) e₂)
      (isUniversalEdge_fromChains hH W (isUniversalEdge_of_isLocallyCoCartesianEdge_of_reductive hH
        ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge hA _).1 h₂)))

end Middle

end SatakeTheory

end
