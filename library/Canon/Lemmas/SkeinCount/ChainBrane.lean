/-
Radial four-chains as branes.
-/
import Canon.Geometry.SkeinCount.Brane.Linking
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Lemmas.FurtherProofs.SkeinCount.PushedCurve
import Canon.Lemmas.SkeinCount.InducedMetric
import Canon.Lemmas.SkeinCount.NonvanishingField
import Canon.Lemmas.SkeinCount.Pushed.Chain
import Canon.Lemmas.SkeinCount.RayLaw
import Canon.Lemmas.SkeinCount.Shift.Film
import Canon.Lemmas.SkeinCount.StandardBasis
import Mathlib.Data.Finsupp.Weight

/-!
# Radial four-chains as branes

A four-chain in the sense of `SkeinCount.FourChain` meets its Lagrangian in its boundary only.  With
the metric which the symplectic form induces it is a radial brane.

## Main definitions

* `SkeinCount.FourChain.brane`: the brane.

## Main results

* `SkeinCount.FourChain.isTransverse_brane_iff`: transversality to the chain and to the brane.
* `SkeinCount.FourChain.degree_linkingNumber_brane`: the linking numbers with them.
-/

open Set Topology SkeinsOnBranes
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount.FourChain

/-- A map to a disjoint union that is the identity in the charts has the identity as derivative. -/
private theorem hasMFDerivAt_summand {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {s : M → M ⊕ M} (hs : Continuous s) (m : M)
    (h : ∀ y, chartAt (EuclideanSpace ℝ (Fin 3)) (s m) (s y) =
      chartAt (EuclideanSpace ℝ (Fin 3)) m y) :
    HasMFDerivAt (𝓡 3) (𝓡 3) s m (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) := by
  have h' (y : M) : extChartAt (𝓡 3) (s m) (s y) = extChartAt (𝓡 3) m y := by
    simp only [extChartAt_coe, Function.comp_apply, h]
  have h0 : HasFDerivWithinAt id (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
      (range (𝓡 3)) (extChartAt (𝓡 3) m m) := hasFDerivWithinAt_id _ _
  refine ⟨hs.continuousAt, h0.congr_of_eventuallyEq ?_ ?_⟩
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡 3) m] with y hy
    exact (h' ((extChartAt (𝓡 3) m).symm y)).trans ((extChartAt (𝓡 3) m).right_inv hy)
  · exact (h' ((extChartAt (𝓡 3) m).symm (extChartAt (𝓡 3) m m))).trans
      ((extChartAt (𝓡 3) m).right_inv (mem_extChartAt_target m))

private theorem hasMFDerivAt_sumInl {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (m : M) :
    HasMFDerivAt (𝓡 3) (𝓡 3) (Sum.inl : M → M ⊕ M) m
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) :=
  hasMFDerivAt_summand continuous_inl m fun _ => by
    first
    | exact sum_chartAt_inl_apply
    | (rw [ChartedSpace.sum_chartAt_inl]
       exact OpenPartialHomeomorph.lift_openEmbedding_apply _ _)
    | exact Sum.inl_injective.extend_apply _ _ _
    | simp

private theorem hasMFDerivAt_sumInr {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (m : M) :
    HasMFDerivAt (𝓡 3) (𝓡 3) (Sum.inr : M → M ⊕ M) m
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) :=
  hasMFDerivAt_summand continuous_inr m fun _ => by
    first
    | exact sum_chartAt_inr_apply
    | (rw [ChartedSpace.sum_chartAt_inr]
       exact OpenPartialHomeomorph.lift_openEmbedding_apply _ _)
    | exact Sum.inr_injective.extend_apply _ _ _
    | simp

private theorem mfderiv_comp_summand {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {s : M → M ⊕ M} {m : M}
    (hs : HasMFDerivAt (𝓡 3) (𝓡 3) s m (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))))
    {f : M ⊕ M → X} (hf : MDifferentiable (𝓡 3) 𝓘(ℝ, E) f) :
    mfderiv (𝓡 3) 𝓘(ℝ, E) (f ∘ s) m = mfderiv (𝓡 3) 𝓘(ℝ, E) f (s m) := by
  rw [mfderiv_comp m (hf (s m)) hs.mdifferentiableAt, hs.mfderiv]
  exact ContinuousLinearMap.ext fun _ => rfl

private theorem reindex_map_refl {n : ℕ} (h : n = n)
    (p : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin n)) :
    _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr h)
      (_root_.Orientation.map (Fin n) (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) p) = p := by
  simp

/-- A map with the identity as derivative preserves equal orientations. -/
private theorem preservesAt_summand {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {s : M → M ⊕ M} {m : M}
    (hs : HasMFDerivAt (𝓡 3) (𝓡 3) s m (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))))
    {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) (M ⊕ M)}
    (ho : @Eq (_root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))) (o'.toFun (s m)) (o.toFun m)) :
    o.PreservesAt o' s m := by
  have hd (a : EuclideanSpace ℝ (Fin 3)) :
      @Eq (EuclideanSpace ℝ (Fin 3)) (mfderiv (𝓡 3) (𝓡 3) s m a) a :=
    DFunLike.congr_fun hs.mfderiv a
  exact ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)), fun a => (hd a).symm,
    (reindex_map_refl rfl (o.toFun m)).trans ho.symm⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {i : M → X} {o : Manifold.Orientation (𝓡 3) M} {v : ∀ m : M, TangentSpace (𝓡 3) m}
  (C : FourChain J i o v)

include C in
/-- The Lagrangian of a chain is closed. -/
theorem isClosed_range : IsClosed (range i) := by
  have h : range i = C.toFun '' (𝓡∂ 4).boundary C.carrier := by
    rw [← C.isFourChain.isBoundary.2.2.1, ← range_comp]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨m, rfl⟩
      exact ⟨.inl m, C.isFourChain.apply_edge _⟩
    · rintro _ ⟨m, rfl⟩
      exact ⟨_, (C.isFourChain.apply_edge m).symm⟩
  rw [h]
  exact C.isFourChain.isProperMap.isClosedMap _ ((𝓡∂ 4).isClosed_boundary (n := ∞) (by simp))

/-- On the tangent vectors of its boundary the derivative of the chain is that of the Lagrangian. -/
theorem mfderiv_toFun_edge (m : M ⊕ M) (a : TangentSpace (𝓡 3) m) :
    mfderiv (𝓡∂ 4) 𝓘(ℝ, E) C.toFun (C.edge m) (mfderiv (𝓡 3) (𝓡∂ 4) C.edge m a) =
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i (Sum.elim id id m) a) := by
  have h2 := DFunLike.congr_fun (mfderiv_comp m
    (C.isFourChain.contMDiff.mdifferentiable (by simp) _)
    (C.isFourChain.isBoundary.1.mdifferentiable one_ne_zero _)) a
  have hd : MDifferentiable (𝓡 3) 𝓘(ℝ, E) (C.toFun ∘ C.edge) :=
    (C.isFourChain.contMDiff.mdifferentiable (by simp)).comp
      (C.isFourChain.isBoundary.1.mdifferentiable one_ne_zero)
  refine h2.symm.trans ?_
  rcases m with m | m
  · have h3 : (C.toFun ∘ C.edge) ∘ Sum.inl = i := funext fun m => C.isFourChain.apply_edge (.inl m)
    rw [← mfderiv_comp_summand (hasMFDerivAt_sumInl m) hd, h3]
    rfl
  · have h3 : (C.toFun ∘ C.edge) ∘ Sum.inr = i := funext fun m => C.isFourChain.apply_edge (.inr m)
    rw [← mfderiv_comp_summand (hasMFDerivAt_sumInr m) hd, h3]
    rfl

/-- A tangent vector of the chain at its boundary is the sum of a multiple of an outward vector
along the ray and a vector tangent to the boundary. -/
theorem exists_eq_smul_add (m : M ⊕ M)
    {De : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hDe : De = mfderiv (𝓡 3) (𝓡∂ 4) C.edge m) : ∃ ν₀ : EuclideanSpace ℝ (Fin 4), ν₀ 0 < 0 ∧
      mfderiv (𝓡∂ 4) 𝓘(ℝ, E) C.toFun (C.edge m) ν₀ =
        (-(sheetSign m • turnedField J i v (Sum.elim id id m)) : E) ∧
      ∀ ν : EuclideanSpace ℝ (Fin 4), ∃ a, ν = (ν 0 / ν₀ 0) • ν₀ + De a := by
  obtain ⟨(ν₀ : EuclideanSpace ℝ (Fin 4)), hν₀, h₀⟩ := C.isFourChain.exists_ray m
  have hv₀ := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hν₀).2
  refine ⟨ν₀, hv₀, h₀.trans ?_, fun ν => ?_⟩
  · rcases m with m | m <;> simp [sheetSign]
  obtain ⟨w, hw⟩ : ν - (ν 0 / ν₀ 0) • ν₀ ∈ LinearMap.range De.toLinearMap := by
    let ℓ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) 0).toLinearMap
    have h1 : LinearMap.range De.toLinearMap = LinearMap.ker ℓ := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rintro _ ⟨a, rfl⟩
        rw [hDe]
        exact C.isFourChain.isBoundary.mfderiv_apply_zero m a
      · have h2 : Function.Surjective ℓ := fun r => ⟨EuclideanSpace.single 0 r, by simp [ℓ]⟩
        have h3 := ℓ.finrank_range_add_finrank_ker
        rw [LinearMap.range_eq_top.2 h2, finrank_top, Module.finrank_self,
          finrank_euclideanSpace_fin] at h3
        have h5 : Function.Injective De.toLinearMap := hDe ▸ C.isFourChain.isBoundary.2.2.2.1 m
        rw [LinearMap.finrank_range_of_inj h5, finrank_euclideanSpace_fin]
        omega
    rw [h1, LinearMap.mem_ker]
    simp [ℓ, div_mul_cancel₀ _ hv₀.ne]
  exact ⟨w, (sub_eq_iff_eq_add'.1 hw.symm)⟩

/-- The chain leaves its Lagrangian along the rays `±Jv`. -/
theorem startsAlongRays : StartsAlongRays i v C.toFun C.edge J := by
  intro m (ν : EuclideanSpace ℝ (Fin 4)) hν
  let DC : EuclideanSpace ℝ (Fin 4) →L[ℝ] E := mfderiv (𝓡∂ 4) 𝓘(ℝ, E) C.toFun (C.edge m)
  let De : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv (𝓡 3) (𝓡∂ 4) C.edge m
  obtain ⟨ν₀, hν₀, h₀, h⟩ := C.exists_eq_smul_add m (De := De) rfl
  obtain ⟨a, ha⟩ := h ν
  let DL : EuclideanSpace ℝ (Fin 3) →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i (Sum.elim id id m)
  have hν' := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hν).2
  have hD : DC (De a) = DL a := C.mfderiv_toFun_edge m a
  refine ⟨ν 0 / ν₀ 0, -a, div_pos_of_neg_of_neg hν' hν₀, ?_⟩
  change -DC ν = (sheetSign m * (ν 0 / ν₀ 0)) • turnedField J i v (Sum.elim id id m) + DL (-a)
  rw [congrArg DC ha, map_add, map_smul, hD, show DC ν₀ = _ from h₀, neg_add, smul_neg, neg_neg,
    smul_smul, map_neg, mul_comm]

/-- The chain is an immersion along its boundary. -/
theorem injective_mfderiv_toFun (hJ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (m : M ⊕ M) : Function.Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) C.toFun (C.edge m)) := by
  refine (injective_iff_map_eq_zero _).2 fun (ν : EuclideanSpace ℝ (Fin 4)) hν => ?_
  let DC : EuclideanSpace ℝ (Fin 4) →L[ℝ] E := mfderiv (𝓡∂ 4) 𝓘(ℝ, E) C.toFun (C.edge m)
  let De : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv (𝓡 3) (𝓡∂ 4) C.edge m
  obtain ⟨ν₀, hν₀, h₀, h⟩ := C.exists_eq_smul_add m (De := De) rfl
  obtain ⟨a, ha⟩ := h ν
  let DL : EuclideanSpace ℝ (Fin 3) →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i (Sum.elim id id m)
  have hD : DC (De a) = DL a := C.mfderiv_toFun_edge m a
  have h1 : DC ν = 0 := hν
  rw [congrArg DC ha, map_add, map_smul, hD, show DC ν₀ = _ from h₀, smul_neg, smul_smul,
    neg_add_eq_zero] at h1
  have h2 : J (i (Sum.elim id id m)) (DL ((ν 0 / ν₀ 0 * sheetSign m) • v (Sum.elim id id m))) =
      DL a := by
    rw [← h1]
    exact (congrArg (J _) (map_smul DL _ _)).trans (map_smul (J _) _ _)
  have h3 := (smul_eq_zero.1 (eq_zero_of_isLagrangianEmbedding hJ hi _ _ a h2)).resolve_right
    (C.isFourChain.field_ne_zero _)
  have h4 : ν 0 / ν₀ 0 = 0 := (mul_eq_zero.1 h3).resolve_right (by
    rcases m with m | m <;> simp [sheetSign])
  have h5 : a = 0 := hi.1.injective_mfderiv (Sum.elim id id m) (by
    refine (h1.symm.trans ?_).trans (map_zero DL).symm
    rw [h4, zero_mul, zero_smul])
  rw [ha, h4, h5, zero_smul, zero_add]
  exact map_zero De

/-- The parametrisation of the boundary is smooth. -/
theorem contMDiff_edge [T2Space X] (hJ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i) :
    ContMDiff (𝓡 3) (𝓡∂ 4) ∞ C.edge := by
  intro m
  obtain ⟨b⟩ : Nonempty (SmoothBumpFunction 𝓘(ℝ, E) (C.toFun (C.edge m))) := inferInstance
  set e : X → E := fun x => b x • extChartAt 𝓘(ℝ, E) (C.toFun (C.edge m)) x with he
  have hes : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e := b.contMDiff_smul contMDiffOn_extChartAt
  refine Manifold.contMDiffAt_of_comp_eq_of_injective_mfderiv (j' := e ∘ C.toFun)
    (g := e ∘ (i ∘ Sum.elim id id)) (hes.comp C.isFourChain.contMDiff)
    (hes.comp (hi.1.contMDiff.comp (contMDiff_id.sumElim contMDiff_id)))
    C.isFourChain.isBoundary.2.1.continuous (fun m => congrArg e (C.isFourChain.apply_edge m)) ?_
  have hev : e =ᶠ[𝓝 (C.toFun (C.edge m))] extChartAt 𝓘(ℝ, E) (C.toFun (C.edge m)) :=
    b.eventuallyEq_one.mono fun x hx => by simp [he, hx]
  rw [mfderiv_comp _ (hes.mdifferentiableAt (by simp))
    (C.isFourChain.contMDiff.mdifferentiableAt (by simp)), hev.mfderiv_eq]
  exact (isInvertible_mfderiv_extChartAt (mem_extChartAt_source _)).injective.comp
    (C.injective_mfderiv_toFun hJ hi m)

variable [ConnectedSpace M] [T2Space X] (hJ : σ.IsTamed J)
  (hσ : ∀ x v w, σ.toFun x ![J x v, J x w] = σ.toFun x ![v, w])
  (hi : σ.IsLagrangianEmbedding (𝓡 3) i)

/-- **The brane of a radial four-chain.** -/
def brane : RadialBraneFamily (fun _ : Unit => σ) (𝓡 3) M where
  contDiffAt_form _ x := by
    have h := σ.contDiffWithinAt x
    rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h
    exact h.comp ((), extChartAt 𝓘(ℝ, E) x x) contDiffAt_snd
  ambientOrientation := almostComplexOrientation hJ.toIsAlmostComplexStructure
  isPositive_ambientOrientation _ := hJ.isPositiveOrientation
  map _ := i
  contMDiff_map := hi.1.contMDiff.comp contMDiff_snd
  isClosedEmbedding_map := IsClosedEmbedding.id.prodMap ⟨hi.1.isEmbedding, C.isClosed_range⟩
  isLagrangian _ := hi
  orientation := o
  metric _ := hJ.inducedMetric hσ hi.1.contMDiff hi.1.injective_mfderiv
  contMDiff_metric := (hJ.inducedMetric hσ hi.1.contMDiff hi.1.injective_mfderiv).contMDiff.comp
    contMDiff_snd
  vectorField _ := v
  contMDiff_vectorField := C.isFourChain.contMDiff_field.comp contMDiff_snd
  transverse_vectorField _ m h := absurd h (C.isFourChain.field_ne_zero m)
  Chain := C.carrier
  chainOrientation := C.orientation
  chainWeight := LocallyConstant.const _ 1
  chainMap _ := C.toFun
  contMDiff_chainMap := C.isFourChain.contMDiff.comp contMDiff_snd
  isProperMap_chainMap := isProperMap_id.prodMap C.isFourChain.isProperMap
  boundaryParam := C.edge
  boundaryOrientation := o.sum o
  preserves_inl m := preservesAt_summand (hasMFDerivAt_sumInl m) rfl
  preserves_inr m := preservesAt_summand (hasMFDerivAt_sumInr m) rfl
  contMDiff_boundaryParam := C.contMDiff_edge hJ hi
  isBoundary := C.isFourChain.isBoundary
  chainWeight_boundaryParam _ := rfl
  chainMap_boundaryParam _ := C.isFourChain.apply_edge
  chainMap_notMem _ w hw h := hw (C.isFourChain.mem_range w h)
  startsAlongCovectors _ := C.startsAlongRays.startsAlongCovectors hi fun m w =>
    (σ.inducedForm_apply (I := 𝓡 3) J i m w (v m)).symm.trans
      ((hJ.inducedMetric hσ hi.1.contMDiff hi.1.injective_mfderiv).symm m w (v m))
  isTransverse _ w hw m hm := absurd (C.isFourChain.mem_range w ⟨m, hm.symm⟩) hw
  eventually_vectorField_eq_zero _ _ := .of_forall fun w hw m hm =>
    absurd (C.isFourChain.mem_range w ⟨m, hm.symm⟩) hw
  chainComponent := LocallyConstant.const _ (Classical.arbitrary M)
  chainComponent_boundaryParam _ := Subsingleton.elim _ _

section Curve

variable {u : NodalMap E X} (hu : u.IsHolomorphicOn J ((𝓡∂ 2).boundary u.carrier))

include hu in
/-- **Transversality** to the brane is transversality to the chain, for curves with boundary on the
Lagrangian that are holomorphic along it. -/
theorem isTransverse_brane_iff : (C.brane hJ hσ hi).IsTransverse () u ↔ C.IsTransverse u.toFun := by
  have hc (w : C.carrier) (m : M) : (w, m) ∉ (C.brane hJ hσ hi).crossing () := by
    rw [(C.brane hJ hσ hi).crossing_eq_empty]
    exact notMem_empty _
  constructor
  · intro ht
    exact ⟨u.contMDiff_toFun, fun p hp => by
      obtain ⟨m, hm⟩ := ht.1 hp
      exact ⟨m, hm, ((ht.2.1 p hp).2 m hm).1⟩, fun p hp => (ht.2.2 p hp).1,
      fun p hp w hw => (ht.2.2 p hp).2 w hw⟩
  · intro ht
    refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp =>
      ⟨ht.notMem_range p hp, ht.surjective_sumDeriv p hp⟩⟩
    · obtain ⟨m, hm, -⟩ := ht.exists_linearIndependent p hp
      exact ⟨m, hm⟩
    obtain ⟨m, hm, hl⟩ := ht.exists_linearIndependent p hp
    refine ⟨?_, fun m' hm' => ⟨?_, fun w => hc w m'⟩⟩
    · exact (hJ (u.toFun p) _ (hl.ne_zero 0)).trans_eq (congrArg (fun a : E =>
        (σ.toFun (u.toFun p) : E [⋀^Fin 2]→L[ℝ] ℝ) ![_, a]) (hu p hp).symm)
    · obtain rfl := hi.1.isEmbedding.injective (hm'.trans hm.symm)
      exact hl

include hu in
/-- **The linking number** with the brane is that with the chain, for transverse curves that are
holomorphic along the boundary. -/
theorem degree_linkingNumber_brane (ht : C.IsTransverse u.toFun) :
    Finsupp.degree ((C.brane hJ hσ hi).film.linkingNumber () u) =
      C.linkingNumber hJ.toIsAlmostComplexStructure u.toFun := by
  classical
  let B := C.brane hJ hσ hi
  have h0 : (if hN : ∃ N, B.film.IsBoundaryNumber () u N then hN.choose else 0) = 0 := by
    split_ifs with hN
    · obtain ⟨n, c, g, -, -, -, h1⟩ := hN.choose_spec
      have : IsEmpty (ℝ × B.film.carrier) := ⟨fun q => Empty.elim q.2⟩
      rw [h1]
      exact Finset.sum_eq_zero fun k _ => finsum_of_isEmpty _
    · rfl
  have ho : u.orientation = BorderedRiemannSurface.orientation u.carrier :=
    Manifold.Orientation.ext u.orientation_eq
  have h1 (p) (hp : p ∈ (𝓡∂ 2).boundary u.carrier) (w : C.carrier) :
      Manifold.intersectionSign (BorderedRiemannSurface.orientation u.carrier) C.orientation
        (almostComplexOrientation hJ.toIsAlmostComplexStructure) u.toFun C.toFun p w = 0 :=
    ht.intersectionSign_eq_zero hi.1.isEmbedding hi.1.injective_mfderiv _ _ hp w
  have hL := ((C.isTransverse_brane_iff hJ hσ hi hu).2 ht).leavesChain ⟨hJ, C.startsAlongRays⟩ hu
  refine (congrArg Finsupp.degree (congrArg₂ (· + ·) (hL.shiftNumber_eq _) h0)).trans ?_
  unfold NodalMap.chainCount
  rw [add_zero, AddMonoidHom.map_finsum, ho]
  · refine finsum_congr fun q => ?_
    split_ifs with hq
    · exact (Finsupp.degree_single _ _).trans (one_mul _)
    · exact (h1 q.1 (((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint q.1).resolve_left hq) q.2).symm
  · refine (ht.finite_setOf_eq hi.1.isEmbedding (eq_zero_of_isLagrangianEmbedding hJ hi)
      (hi.2.1.trans (by simp)) hu).subset fun q hq => ?_
    by_contra hq'
    refine hq (ite_eq_right_iff.2 fun hp => ?_)
    have h2 : Manifold.intersectionSign u.orientation C.orientation
        (almostComplexOrientation hJ.toIsAlmostComplexStructure) u.toFun C.toFun q.1 q.2 = 0 :=
      Manifold.intersectionSign_of_ne fun h => hq' ⟨hp, h⟩
    exact (congrArg (Finsupp.single _) ((congrArg _ h2).trans (mul_zero _))).trans
      (Finsupp.single_zero _)

end Curve

end SkeinCount.FourChain
