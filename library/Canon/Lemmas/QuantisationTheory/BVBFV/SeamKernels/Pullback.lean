/-
Integrals over configurations on a boundary pulled back along a map onto an open part of it.
-/
import Canon.FieldTheory.BVBFV.RegularFunctional
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationChange
import Canon.Lemmas.Manifold.Integral.Properties

/-!
# Configuration integrals pulled back along an open embedding

A smooth injective open map `σ : S → N` with invertible differentials, which changes the signs of
frames by the constant `ε`, identifies forms on configurations of points of `N` living over its
image with forms on configurations of points of `S`.  The integrals agree up to `ε ^ m`.

## Main definitions

* `QuantisationTheory.BVBFV.IsSeamMap`: these maps.
* `QuantisationTheory.BVBFV.powerPullback`: the form pulled back.

## Main results

* `QuantisationTheory.BVBFV.IsSeamMap.powerPullback_integral`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function Filter Manifold
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (n + 1)) M']
  [IsManifold (𝓡∂ (n + 1)) ∞ M']
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- A smooth injective open map with invertible differentials which multiplies the signs of
coordinate frames by `ε`. -/
structure IsSeamMap (oS : Manifold.Orientation (𝓡 n) S) (oN : Manifold.Orientation (𝓡 n) N)
    (σ : S → N) (ε : ℝ) : Prop where
  /-- The map is smooth. -/
  smooth : ContMDiff (𝓡 n) (𝓡 n) ∞ σ
  /-- The map is injective. -/
  injective : Injective σ
  /-- The map is open. -/
  isOpenMap : IsOpenMap σ
  /-- The differentials are invertible. -/
  bijective : ∀ s, Bijective (mfderiv (𝓡 n) (𝓡 n) σ s)
  /-- The constant is a sign. -/
  mul_self : ε * ε = 1
  /-- The signs of coordinate frames change by the constant. -/
  frameSign : ∀ c, ∀ s ∈ (extChartAt (𝓡 n) c).source,
    Manifold.frameSign (oN.toFun (σ s)) (fun a => mfderiv (𝓡 n) (𝓡 n) σ s
        (tangentCoordChange (𝓡 n) c s s
          (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1))) =
      ε * Manifold.frameSign (oS.toFun s) fun a => tangentCoordChange (𝓡 n) c s s
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)

/-- The differential of the map of `m`-tuples of points. -/
def powerDeriv (σ : S → N) (y : Fin m → S) : PowerVector n m →L[ℝ] PowerVector n m :=
  ContinuousLinearMap.pi fun r =>
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
      mfderiv (𝓡 n) (𝓡 n) σ (y r)).comp (ContinuousLinearMap.proj r)

/-- A form on configurations of points of `N` pulled back to configurations of points of `S`. -/
def powerPullback (σ : S → N)
    (F : (Fin 0 → M') → (Fin m → N) →
      (Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) → ℂ) :
    (Fin 0 → M) → (Fin m → S) → (Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) → ℂ :=
  fun _ y w => F Fin.elim0 (σ ∘ y) fun a => ((w a).1, powerDeriv σ y (w a).2)

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (n + 1)) M']
  [IsManifold (𝓡∂ (n + 1)) ∞ M'] [IsManifold (𝓡 n) ∞ S] [IsManifold (𝓡 n) ∞ N] in
/-- A form pulled back is a form. -/
theorem isTopForm_powerPullback {σ : S → N} {F : (Fin 0 → M') → (Fin m → N) →
      (Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) → ℂ} (hF : IsTopForm F) :
    IsTopForm (powerPullback (M := M) σ F) := fun _ y => by
  obtain ⟨Ω, hΩ⟩ := hF Fin.elim0 (σ ∘ y)
  exact ⟨Ω.compLinearMap (LinearMap.id.prodMap (powerDeriv σ y).toLinearMap), fun _ => hΩ _⟩

variable {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oM' : Manifold.Orientation (𝓡∂ (n + 1)) M'}
  {oS : Manifold.Orientation (𝓡 n) S} {oN : Manifold.Orientation (𝓡 n) N} {σ : S → N} {ε : ℝ}

/-- The map between two charts. -/
def seamTransition (σ : S → N) (a : S) (b : N) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  extChartAt (𝓡 n) b (σ ((extChartAt (𝓡 n) a).symm z))

/-- The differential of the map between two charts. -/
def seamTransitionDeriv (σ : S → N) (a : S) (b : N) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let s := (extChartAt (𝓡 n) a).symm z
  (tangentCoordChange (𝓡 n) (σ s) b (σ s)).comp
    ((show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
      mfderiv (𝓡 n) (𝓡 n) σ s).comp (tangentCoordChange (𝓡 n) a s s))

variable {a : S} {b : N} {z : EuclideanSpace ℝ (Fin n)}

/-- The differential of the map between two charts carries frames to frames. -/
theorem tangentCoordChange_seamTransitionDeriv
    (hb : σ ((extChartAt (𝓡 n) a).symm z) ∈ (extChartAt (𝓡 n) b).source)
    (w : EuclideanSpace ℝ (Fin n)) :
    tangentCoordChange (𝓡 n) b (σ ((extChartAt (𝓡 n) a).symm z))
        (σ ((extChartAt (𝓡 n) a).symm z)) (seamTransitionDeriv σ a b z w) =
      mfderiv (𝓡 n) (𝓡 n) σ ((extChartAt (𝓡 n) a).symm z)
        (tangentCoordChange (𝓡 n) a ((extChartAt (𝓡 n) a).symm z)
          ((extChartAt (𝓡 n) a).symm z) w) := by
  set s := (extChartAt (𝓡 n) a).symm z
  exact (tangentCoordChange_comp (I := 𝓡 n)
    ⟨⟨mem_extChartAt_source (I := 𝓡 n) (σ s), hb⟩, mem_extChartAt_source (I := 𝓡 n) (σ s)⟩).trans
      (tangentCoordChange_self (I := 𝓡 n) (mem_extChartAt_source (I := 𝓡 n) (σ s)))

/-- The differential of the map between two charts. -/
theorem IsSeamMap.hasFDerivAt_seamTransition (h : IsSeamMap oS oN σ ε)
    (hz : z ∈ (extChartAt (𝓡 n) a).target)
    (hb : σ ((extChartAt (𝓡 n) a).symm z) ∈ (extChartAt (𝓡 n) b).source) :
    HasFDerivAt (seamTransition σ a b) (seamTransitionDeriv σ a b z) z := by
  set s := (extChartAt (𝓡 n) a).symm z with hs
  have hsrc : s ∈ (chartAt (EuclideanSpace ℝ (Fin n)) a).source := by
    rw [← extChartAt_source (I := 𝓡 n)]
    exact (extChartAt (𝓡 n) a).map_target hz
  have h1 := (mdifferentiableWithinAt_extChartAt_symm
    (I := 𝓡 n) (x := a) hz).hasMFDerivWithinAt.hasMFDerivAt
      (by rw [(𝓡 n).range_eq_univ]; exact univ_mem)
  have e1 := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 n) hsrc
  rw [hs, (extChartAt (𝓡 n) a).right_inv hz] at e1
  replace h1 := h1.congr_mfderiv e1
  have h2 := (h.smooth.mdifferentiableAt (x := s) (by simp)).hasMFDerivAt
  have hbc : σ s ∈ (chartAt (EuclideanSpace ℝ (Fin n)) b).source := by
    rwa [← extChartAt_source (I := 𝓡 n)]
  have h3 := ((contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞) (x := b) hbc).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have e3 : mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡 n) b) (σ s) =
      tangentCoordChange (𝓡 n) (σ s) b (σ s) := by
    rw [show ⇑(extChartAt (𝓡 n) b) = ⇑(chartAt (EuclideanSpace ℝ (Fin n)) b) from by simp]
    exact mfderiv_chartAt_eq_tangentCoordChange hbc
  replace h3 := h3.congr_mfderiv e3
  exact (h3.comp z (h2.comp z h1)).hasFDerivAt

/-- The differential of the map between two charts is invertible. -/
theorem IsSeamMap.det_seamTransitionDeriv_ne_zero (h : IsSeamMap oS oN σ ε)
    (hz : z ∈ (extChartAt (𝓡 n) a).target)
    (hb : σ ((extChartAt (𝓡 n) a).symm z) ∈ (extChartAt (𝓡 n) b).source) :
    (seamTransitionDeriv σ a b z).det ≠ 0 := by
  set s := (extChartAt (𝓡 n) a).symm z
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) σ s
  have hL : LinearMap.det L.toLinearMap ≠ 0 := by
    have := (LinearEquiv.ofBijective L.toLinearMap (h.bijective s)).isUnit_det'
    exact this.ne_zero
  show LinearMap.det ((tangentCoordChange (𝓡 n) (σ s) b (σ s)).toLinearMap ∘ₗ
    (L.toLinearMap ∘ₗ (tangentCoordChange (𝓡 n) a s s).toLinearMap)) ≠ 0
  rw [LinearMap.det_comp, LinearMap.det_comp]
  exact mul_ne_zero (Manifold.det_tangentCoordChange_ne_zero' _ (mem_extChartAt_source _) hb)
    (mul_ne_zero hL (Manifold.det_tangentCoordChange_ne_zero' _
      ((extChartAt (𝓡 n) a).map_target hz) (mem_extChartAt_source _)))

/-- The frame sign changes by `ε` and the sign of the Jacobian. -/
theorem IsSeamMap.frameSign_seamTransition (h : IsSeamMap oS oN σ ε)
    (hz : z ∈ (extChartAt (𝓡 n) a).target)
    (hb : σ ((extChartAt (𝓡 n) a).symm z) ∈ (extChartAt (𝓡 n) b).source) :
    Manifold.frameSign (oS.toFun ((extChartAt (𝓡 n) a).symm z)) (fun i => tangentCoordChange (𝓡 n)
        a ((extChartAt (𝓡 n) a).symm z) ((extChartAt (𝓡 n) a).symm z)
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1)) =
      ε * SignType.sign (seamTransitionDeriv σ a b z).det *
        Manifold.frameSign (oN.toFun (σ ((extChartAt (𝓡 n) a).symm z))) fun i =>
          tangentCoordChange (𝓡 n) b (σ ((extChartAt (𝓡 n) a).symm z))
            (σ ((extChartAt (𝓡 n) a).symm z))
            (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1) := by
  set s := (extChartAt (𝓡 n) a).symm z
  let bE := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)
  have hbE : ∀ i, bE i = EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1 :=
    fun i => by simp [bE]
  set T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (tangentCoordChange (𝓡 n) b (σ s) (σ s)).toLinearMap
  set J : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (seamTransitionDeriv σ a b z).toLinearMap
  have hT : LinearMap.det T ≠ 0 :=
    Manifold.det_tangentCoordChange_ne_zero' _ hb (mem_extChartAt_source _)
  have hJ : LinearMap.det J ≠ 0 := h.det_seamTransitionDeriv_ne_zero hz hb
  have hTJ : LinearMap.det (T ∘ₗ J) ≠ 0 := by
    rw [LinearMap.det_comp]
    exact mul_ne_zero hT hJ
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) (σ s)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have h1 := Manifold.frameSign_comp_basis (V := TangentSpace (𝓡 n) (σ s)) (oN.toFun (σ s)) bE
    (T ∘ₗ J) hTJ
  have h2 := Manifold.frameSign_comp_basis (V := TangentSpace (𝓡 n) (σ s)) (oN.toFun (σ s)) bE T hT
  have hsign := h.frameSign a s ((extChartAt (𝓡 n) a).map_target hz)
  have e1 : (fun i => mfderiv (𝓡 n) (𝓡 n) σ s (tangentCoordChange (𝓡 n) a s s
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1))) =
      (⇑(T ∘ₗ J) ∘ ⇑bE : _ → TangentSpace (𝓡 n) (σ s)) := funext fun i => by
    show _ = T (J (bE i))
    rw [hbE i]
    exact (tangentCoordChange_seamTransitionDeriv hb _).symm
  have e2 : (fun i => tangentCoordChange (𝓡 n) b (σ s) (σ s)
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1)) =
      (⇑T ∘ ⇑bE : _ → TangentSpace (𝓡 n) (σ s)) := funext fun i => by
    show _ = T (bE i)
    rw [hbE i]
    rfl
  have hsq := h.mul_self
  have key : ε * Manifold.frameSign (oN.toFun (σ s)) (fun i => mfderiv (𝓡 n) (𝓡 n) σ s
      (tangentCoordChange (𝓡 n) a s s
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1))) = _ :=
    (congrArg (ε * ·) hsign).trans (by rw [← mul_assoc, hsq, one_mul])
  refine key.symm.trans ?_
  rw [e1, e2]
  refine (congrArg (ε * ·) h1).trans (Eq.trans ?_ (congrArg (_ * ·) h2).symm)
  have hdet := LinearMap.det_comp T J
  have hcoe : ((SignType.sign (LinearMap.det (T ∘ₗ J)) : SignType) : ℝ) =
      (SignType.sign (LinearMap.det T) : ℝ) * (SignType.sign (LinearMap.det J) : ℝ) :=
    (congrArg (fun d : ℝ => ((SignType.sign d : SignType) : ℝ)) hdet).trans
      (by rw [sign_mul, SignType.coe_mul])
  refine (congrArg (fun d : ℝ => ε * (d * _)) hcoe).trans ?_
  show ε * ((SignType.sign (LinearMap.det T) : ℝ) * SignType.sign (LinearMap.det J) * _) =
    ε * SignType.sign (LinearMap.det J) * (SignType.sign (LinearMap.det T) * _)
  simp only [mul_assoc, mul_left_comm]

variable {c : Fin 0 → M} {c' : Fin 0 → M'} {e : Fin m → S} {e' : Fin m → N}

/-- The change from coordinates at `e` to coordinates at `e'`. -/
def powerTransition (σ : S → N) (e : Fin m → S) (e' : Fin m → N)
    (u : ConfigurationVector n 0 m) : ConfigurationVector n 0 m :=
  (u.1, fun r => seamTransition σ (e r) (e' r) (u.2 r))

/-- Its differential. -/
def powerTransitionDeriv (σ : S → N) (e : Fin m → S) (e' : Fin m → N)
    (u : ConfigurationVector n 0 m) : ConfigurationVector n 0 m →L[ℝ] ConfigurationVector n 0 m :=
  (ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.pi fun r =>
    (seamTransitionDeriv σ (e r) (e' r) (u.2 r)).comp
      ((ContinuousLinearMap.proj r).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- The coordinates at `e` of configurations whose images lie in the charts at `e'`. -/
def powerOverlap (σ : S → N) (c : Fin 0 → M) (e : Fin m → S) (e' : Fin m → N) :
    Set (ConfigurationVector n 0 m) :=
  {u | u ∈ configurationTarget c e ∧
    ∀ r, σ (configurationBoundaryPoint e u r) ∈ (extChartAt (𝓡 n) (e' r)).source}

/-- The Jacobian is the product over the points. -/
theorem det_powerTransitionDeriv (u : ConfigurationVector n 0 m) :
    (powerTransitionDeriv σ e e' u).det =
      ∏ r, (seamTransitionDeriv σ (e r) (e' r) (u.2 r)).det := by
  show LinearMap.det (LinearMap.prodMap
    (LinearMap.id : (Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) →ₗ[ℝ] _)
    (LinearMap.pi fun r => (seamTransitionDeriv σ (e r) (e' r) (u.2 r)).toLinearMap.comp
      (LinearMap.proj r))) = _
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_pi]

variable [T2Space M] [CompactSpace M] [T2Space M'] [CompactSpace M'] [T2Space S] [CompactSpace S]
  [T2Space N] [CompactSpace N]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M'] [IsManifold (𝓡 n) ∞ S]
  [IsManifold (𝓡 n) ∞ N] [T2Space M] [CompactSpace M] [T2Space M'] [CompactSpace M'] [T2Space S]
  [CompactSpace S] [T2Space N] [CompactSpace N] in
/-- The points of the transformed coordinates are the images. -/
theorem configurationBoundaryPoint_powerTransition {u : ConfigurationVector n 0 m}
    (hu : u ∈ powerOverlap σ c e e') :
    configurationBoundaryPoint e' (powerTransition σ e e' u) =
      σ ∘ configurationBoundaryPoint e u :=
  funext fun r => (extChartAt (𝓡 n) (e' r)).left_inv (hu.2 r)

omit [CompactSpace M] [CompactSpace M'] [T2Space M'] [CompactSpace S] [T2Space N] [CompactSpace N]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M'] in
/-- The overlap is measurable. -/
theorem IsSeamMap.measurableSet_powerOverlap (h : IsSeamMap oS oN σ ε) :
    MeasurableSet (powerOverlap (n := n) σ c e e') := by
  have hT : MeasurableSet (configurationTarget (n := n) c e) := measurableSet_target
  have h1 : powerOverlap (n := n) σ c e e' = configurationTarget c e ∩
      ⋂ r, (configurationTarget c e)ᶜ ∪ (configurationTarget c e ∩
        (fun u => σ (configurationBoundaryPoint e u r)) ⁻¹'
          (extChartAt (𝓡 n) (e' r)).source) := by
    ext u
    simp only [powerOverlap, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff,
      mem_preimage]
    exact ⟨fun hu => ⟨hu.1, fun r => Or.inr ⟨hu.1, hu.2 r⟩⟩, fun hu => ⟨hu.1, fun r =>
      (hu.2 r).elim (fun h => absurd hu.1 h) And.right⟩⟩
  rw [h1]
  exact hT.inter (MeasurableSet.iInter fun r => hT.compl.union (measurableSet_inter_preimage hT
    (h.smooth.continuous.comp_continuousOn
      ((continuousOn_configurationBoundaryPoint r).mono fun u hu => ⟨hu.1, hu.2.1⟩))
    (isOpen_extChartAt_source (I := 𝓡 n) (e' r))))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M'] [IsManifold (𝓡 n) ∞ S]
  [IsManifold (𝓡 n) ∞ N] [T2Space M] [CompactSpace M] [T2Space M'] [CompactSpace M'] [T2Space S]
  [CompactSpace S] [T2Space N] [CompactSpace N] in
/-- The pairs of coordinates of the overlap are distinct points of the overlap of the images. -/
theorem powerTransition_injOn (hσ : Injective σ) :
    InjOn (powerTransition σ e e') (powerOverlap (n := n) σ c e e') := by
  intro u hu u' hu' heq
  have hb := congrArg (configurationBoundaryPoint e') heq
  rw [configurationBoundaryPoint_powerTransition hu,
    configurationBoundaryPoint_powerTransition hu'] at hb
  refine Prod.ext (funext fun v => v.elim0) (funext fun r => ?_)
  refine (extChartAt (𝓡 n) (e r)).symm.injOn (hu.1.2.1 r) (hu'.1.2.1 r) ?_
  exact hσ (congrFun hb r)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M'] [IsManifold (𝓡 n) ∞ S]
  [IsManifold (𝓡 n) ∞ N] [T2Space M] [CompactSpace M] [T2Space M'] [CompactSpace M'] [T2Space S]
  [CompactSpace S] [T2Space N] [CompactSpace N] in
/-- The transformed coordinates are those at `e'` of tuples in the image of the chart at `e`. -/
theorem image_powerTransition (hσ : Injective σ) :
    powerTransition σ e e' '' powerOverlap (n := n) σ c e e' =
      configurationTarget (n := n) c' e' ∩ {w | ∀ r, configurationBoundaryPoint e' w r ∈
        σ '' (extChartAt (𝓡 n) (e r)).source} := by
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨u, hu, rfl⟩
    have hb := configurationBoundaryPoint_powerTransition hu
    refine ⟨⟨fun v => v.elim0, fun r => (extChartAt (𝓡 n) (e' r)).map_source (hu.2 r),
      fun v => v.elim0, ?_⟩, fun r => ?_⟩
    · show Injective (configurationBoundaryPoint e' (powerTransition σ e e' u))
      rw [hb]
      exact hσ.comp hu.1.2.2.2
    · rw [hb]
      exact mem_image_of_mem σ ((extChartAt (𝓡 n) (e r)).map_target (hu.1.2.1 r))
  · choose s hs hσs using hw.2
    let u : ConfigurationVector n 0 m := (w.1, fun r => extChartAt (𝓡 n) (e r) (s r))
    have hpt : configurationBoundaryPoint e u = s :=
      funext fun r => (extChartAt (𝓡 n) (e r)).left_inv (hs r)
    have hu : u ∈ powerOverlap σ c e e' := by
      refine ⟨⟨fun v => v.elim0, fun r => (extChartAt (𝓡 n) (e r)).map_source (hs r),
        fun v => v.elim0, ?_⟩, fun r => ?_⟩
      · show Injective (configurationBoundaryPoint e u)
        rw [hpt]
        intro r r' hrr
        exact hw.1.2.2.2 ((hσs r).symm.trans ((congrArg σ hrr).trans (hσs r')))
      · rw [hpt, hσs]
        exact (extChartAt (𝓡 n) (e' r)).map_target (hw.1.2.1 r)
    refine ⟨u, hu, Prod.ext rfl (funext fun r => ?_)⟩
    show extChartAt (𝓡 n) (e' r) (σ (configurationBoundaryPoint e u r)) = w.2 r
    rw [hpt, hσs]
    exact (extChartAt (𝓡 n) (e' r)).right_inv (hw.1.2.1 r)

omit [T2Space M] [CompactSpace M] [T2Space M'] [CompactSpace M'] [T2Space S] [CompactSpace S]
  [T2Space N] [CompactSpace N] in
/-- The pulled back form on the frames, through the other chart. -/
theorem IsSeamMap.chartCoefficient_powerPullback (h : IsSeamMap oS oN σ ε)
    {F : (Fin 0 → M') → (Fin m → N) →
      (Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) → ℂ}
    (hF : IsTopForm F) {u : ConfigurationVector n 0 m} (hu : u ∈ powerOverlap σ c e e') :
    chartCoefficient oM oS (powerPullback σ F) c e u =
      |(powerTransitionDeriv σ e e' u).det| • ((ε ^ m : ℝ) •
        chartCoefficient oM' oN F c' e' (powerTransition σ e e' u)) := by
  set T := powerTransition σ e e' u
  have hpt := configurationBoundaryPoint_powerTransition hu
  have hx : configurationBulkPoint c' T = Fin.elim0 := funext fun v => v.elim0
  obtain ⟨Ω, hΩ⟩ := hF Fin.elim0 (σ ∘ configurationBoundaryPoint e u)
  have hframe : (fun a => ((configurationFrame c (configurationBulkPoint c u) e
        (configurationBoundaryPoint e u) a).1,
      powerDeriv σ (configurationBoundaryPoint e u) (configurationFrame c
        (configurationBulkPoint c u) e (configurationBoundaryPoint e u) a).2)) =
      ⇑(chartTangent c' e' T) ∘ (⇑(powerTransitionDeriv σ e e' u) ∘
        ⇑(configurationBasis n 0 m)) := by
    funext a
    rw [configurationFrame_eq_chartTangent, Function.comp_apply, Function.comp_apply,
      configurationBasis_apply]
    refine Prod.ext (funext fun v => v.elim0) (funext fun r => ?_)
    simp only [chartTangent, powerTransitionDeriv, powerDeriv, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply]
    rw [show configurationBoundaryPoint e' T r = σ (configurationBoundaryPoint e u r) from
      congrFun hpt r]
    exact (tangentCoordChange_seamTransitionDeriv (hu.2 r) _).symm
  have hframe' : ⇑(chartTangent c' e' T) ∘ ⇑(configurationBasis n 0 m) =
      configurationFrame c' (configurationBulkPoint c' T) e' (configurationBoundaryPoint e' T) :=
    funext fun a => by
      rw [configurationFrame_eq_chartTangent, Function.comp_apply, configurationBasis_apply]
      rcases coordinateIndex n 0 m a with ⟨v, i⟩ | ⟨v, i⟩ <;> rfl
  have hval : powerPullback (M := M) σ F (configurationBulkPoint c u)
      (configurationBoundaryPoint e u)
      (configurationFrame c (configurationBulkPoint c u) e (configurationBoundaryPoint e u)) =
      (powerTransitionDeriv σ e e' u).det • F (configurationBulkPoint c' T)
        (configurationBoundaryPoint e' T)
        (configurationFrame c' (configurationBulkPoint c' T) e'
          (configurationBoundaryPoint e' T)) := by
    rw [← hframe', hx, hpt, powerPullback, hframe, hΩ, hΩ]
    exact Manifold.alternatingMap_apply_comp_basis (configurationBasis n 0 m)
      (Ω.compLinearMap (chartTangent c' e' T).toLinearMap)
      (powerTransitionDeriv σ e e' u).toLinearMap
  have hsign : configurationSign oM oS c (configurationBulkPoint c u) e
      (configurationBoundaryPoint e u) = ε ^ m *
        SignType.sign (powerTransitionDeriv σ e e' u).det *
      configurationSign oM' oN c' (configurationBulkPoint c' T) e'
        (configurationBoundaryPoint e' T) := by
    rw [hpt, det_powerTransitionDeriv]
    simp only [configurationSign, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      ← signHom_apply, map_prod]
    rw [← SignType.castHom_apply (α := ℝ), map_prod]
    simp only [SignType.castHom_apply, signHom_apply]
    rw [show ε ^ m = ∏ _r : Fin m, ε by simp, ← Finset.prod_mul_distrib]
    refine Eq.trans ?_ Finset.prod_mul_distrib
    exact Finset.prod_congr rfl fun r _ => h.frameSign_seamTransition (hu.1.2.1 r) (hu.2 r)
  simp only [chartCoefficient]
  rw [hval, hsign, ← sign_mul_self]
  simp only [Complex.real_smul]
  push_cast
  ring

omit [CompactSpace M] [T2Space M'] [CompactSpace M'] [CompactSpace S] [T2Space N]
  [CompactSpace N] in
/-- **The change of coordinates** for a form which lives in the domains of the charts at `e'`. -/
theorem IsSeamMap.setIntegral_powerPullback (h : IsSeamMap oS oN σ ε)
    {F : (Fin 0 → M') → (Fin m → N) →
      (Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) → ℂ}
    (hF : IsTopForm F)
    (hsupp : ∀ x y, (∃ r, y r ∉ (extChartAt (𝓡 n) (e' r)).source) → ∀ w, F x y w = 0) :
    (IntegrableOn (chartCoefficient oM oS (powerPullback σ F) c e) (configurationTarget c e) ↔
      IntegrableOn (chartCoefficient oM' oN F c' e')
        (powerTransition σ e e' '' powerOverlap σ c e e')) ∧
    ∫ u in configurationTarget c e, chartCoefficient oM oS (powerPullback σ F) c e u =
      (ε ^ m : ℝ) • ∫ u in powerTransition σ e e' '' powerOverlap σ c e e',
        chartCoefficient oM' oN F c' e' u := by
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := 0) (m := m)
  set A := powerOverlap (n := n) σ c e e'
  have hmeas : MeasurableSet A := h.measurableSet_powerOverlap
  have hd : ∀ u ∈ A, HasFDerivWithinAt (powerTransition σ e e') (powerTransitionDeriv σ e e' u)
      A u := fun u hu => by
    show HasFDerivWithinAt
      (fun x : ConfigurationVector n 0 m => (x.1, fun r => seamTransition σ (e r) (e' r) (x.2 r)))
      _ _ _
    refine (HasFDerivAt.prodMk ((ContinuousLinearMap.fst ℝ
      (Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) (Fin m → EuclideanSpace ℝ (Fin n))).hasFDerivAt)
      (hasFDerivAt_pi.2 fun r => ?_)).hasFDerivWithinAt
    exact (h.hasFDerivAt_seamTransition (hu.1.2.1 r) (hu.2 r)).comp u
      ((ContinuousLinearMap.proj r).comp (ContinuousLinearMap.snd ℝ _ _)).hasFDerivAt
  have hinj := powerTransition_injOn (c := c) (e := e) (e' := e') (n := n) h.injective
  have hiff := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hmeas hd hinj
    ((ε ^ m : ℝ) • chartCoefficient oM' oN F c' e')
  have hint := integral_image_eq_integral_abs_det_fderiv_smul volume hmeas hd hinj
    ((ε ^ m : ℝ) • chartCoefficient oM' oN F c' e')
  have heq : EqOn (fun u => |(powerTransitionDeriv σ e e' u).det| •
      ((ε ^ m : ℝ) • chartCoefficient oM' oN F c' e') (powerTransition σ e e' u))
      (chartCoefficient oM oS (powerPullback σ F) c e) A := fun u hu =>
    (h.chartCoefficient_powerPullback hF hu).symm
  rw [integrableOn_congr_fun heq hmeas] at hiff
  rw [setIntegral_congr_fun hmeas heq] at hint
  have hε : (ε ^ m : ℝ) ≠ 0 := pow_ne_zero _ fun hz => by simpa [hz] using h.mul_self
  have hzero : ∀ u ∈ configurationTarget c e \ A,
      chartCoefficient oM oS (powerPullback σ F) c e u = 0 := fun u hu => by
    obtain ⟨r, hr⟩ : ∃ r, σ (configurationBoundaryPoint e u r) ∉
        (extChartAt (𝓡 n) (e' r)).source := by
      by_contra hne
      push Not at hne
      exact hu.2 ⟨hu.1, hne⟩
    rw [chartCoefficient, powerPullback, hsupp _ _ ⟨r, hr⟩, mul_zero]
  refine ⟨⟨fun hS => ?_, fun hN => ?_⟩, ?_⟩
  · exact (integrable_smul_iff hε _).1 (hiff.2 (hS.mono_set fun u hu => hu.1))
  · exact (hiff.1 ((integrable_smul_iff hε _).2 hN)).of_forall_sdiff_eq_zero
      measurableSet_target hzero
  · rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_target (fun u hu => hu.1)
      hzero, ← hint]
    simp only [Pi.smul_apply, integral_smul]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M'] [T2Space M'] [CompactSpace M'] [T2Space N] [CompactSpace N]
  [IsManifold (𝓡 n) ∞ N] in
/-- An integrable coefficient stays integrable with the weight of the partitions of unity. -/
theorem integrableOn_configurationIntegrand_of_chartCoefficient
    {G : (Fin 0 → M) → (Fin m → S) → (Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) → ℂ}
    {c : Fin 0 → M} {e : Fin m → S}
    (hG : IntegrableOn (chartCoefficient oM oS G c e) (configurationTarget c e)) :
    IntegrableOn (configurationIntegrand oM oS G c e) (configurationTarget c e) := by
  rw [show configurationIntegrand oM oS G c e = _ from
    configurationIntegrand_eq_chartCoefficient (F := G) (c, e)]
  have hcont : ContinuousOn (fun u : ConfigurationVector n 0 m =>
      (partitionWeight (n := n) (c, e) (configurationBulkPoint c u)
        (configurationBoundaryPoint e u) : ℂ)) (configurationTarget c e) := by
    refine Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_finsetProd _ fun v _ => v.elim0).mul
        (continuousOn_finsetProd _ fun r _ => ?_))
    exact ((Manifold.chartPartition (𝓡 n) S).1 (e r)).contMDiff.continuous.comp_continuousOn
      ((continuousOn_configurationBoundaryPoint r).mono fun u hu => ⟨hu.1, hu.2.1⟩)
  refine (hG.bdd_mul (hcont.aestronglyMeasurable measurableSet_target) (c := 1)
    (Eventually.of_forall fun u => ?_)).congr (Eventually.of_forall fun u => ?_)
  · simp only [partitionWeight, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
    refine Finset.prod_le_one (fun _ _ => abs_nonneg _) fun r _ => ?_
    rw [abs_of_nonneg (SmoothPartitionOfUnity.nonneg _ _ _)]
    exact SmoothPartitionOfUnity.le_one _ _ _
  · simp only [chartCoefficient]
    ring

/-- The weight of a product of charts of `S`, as a function on tuples of points of `N`. -/
def imageWeight (σ : S → N) (e : Fin m → S) (y : Fin m → N) : ℝ :=
  ∏ r, Function.extend σ (fun s => (Manifold.chartPartition (𝓡 n) S).1 (e r) s) 0 (y r)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M'] [T2Space M'] [CompactSpace M'] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
/-- On images of tuples it is their weight. -/
theorem imageWeight_comp (hσ : Injective σ) (y : Fin m → S) (x : Fin 0 → M) :
    imageWeight (n := n) σ e (σ ∘ y) = partitionWeight (n := n) (c, e) x y := by
  simp [imageWeight, partitionWeight, hσ.extend_apply]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M'] [T2Space M] [CompactSpace M]
  [T2Space M'] [CompactSpace M'] [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
/-- It vanishes off the image of the domains of the charts. -/
theorem imageWeight_eq_zero (hσ : Injective σ) {y : Fin m → N} {r : Fin m}
    (hr : y r ∉ σ '' (extChartAt (𝓡 n) (e r)).source) : imageWeight (n := n) σ e y = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
  by_cases hmem : y r ∈ range σ
  · obtain ⟨s, hs⟩ := hmem
    rw [← hs, hσ.extend_apply]
    by_contra hne
    refine hr ⟨s, ?_, hs⟩
    rw [extChartAt_source]
    exact (Manifold.chartPartition (𝓡 n) S).2 (e r) (subset_tsupport _ hne)
  · exact Function.extend_apply' _ _ _ hmem

omit [CompactSpace M'] [CompactSpace N] in
/-- The parts of two products of charts of the integrals agree. -/
theorem IsSeamMap.setIntegral_imageWeight (h : IsSeamMap oS oN σ ε)
    {F : (Fin 0 → M') → (Fin m → N) →
      (Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) → ℂ}
    (hF : IsTopForm F)
    (hsupp : ∀ x y, (∃ r, y r ∉ (extChartAt (𝓡 n) (e' r)).source) → ∀ w, F x y w = 0)
    (hint : IntegrableOn (chartCoefficient oM oS (powerPullback σ F) c e)
      (configurationTarget c e)) :
    IntegrableOn (chartCoefficient oM' oN
        (fun x y w => (imageWeight (n := n) σ e y : ℂ) * F x y w) c' e') (configurationTarget c' e') ∧
      IntegrableOn (configurationIntegrand oM oS (powerPullback σ F) c e)
        (configurationTarget c e) ∧
      ∫ u in configurationTarget c e, configurationIntegrand oM oS (powerPullback σ F) c e u =
        (ε ^ m : ℝ) • ∫ u in configurationTarget c' e',
          chartCoefficient oM' oN (fun x y w => (imageWeight (n := n) σ e y : ℂ) * F x y w) c' e' u := by
  set H := fun x y w => (imageWeight (n := n) σ e y : ℂ) * F x y w
  have hH : IsTopForm H := fun x y => by
    obtain ⟨Ω, hΩ⟩ := hF x y
    exact ⟨(imageWeight (n := n) σ e y : ℂ) • Ω, fun w => by simp [H, hΩ]⟩
  have heq : configurationIntegrand oM oS (powerPullback σ F) c e =
      chartCoefficient oM oS (powerPullback σ H) c e := by
    rw [show configurationIntegrand oM oS (powerPullback σ F) c e = _ from
      configurationIntegrand_eq_chartCoefficient (F := powerPullback σ F) (c, e)]
    funext u
    simp only [chartCoefficient, powerPullback, H]
    rw [imageWeight_comp (c := c) h.injective _ (configurationBulkPoint c u)]
  obtain ⟨hiff, hval⟩ := h.setIntegral_powerPullback (oM := oM) (oM' := oM') (c := c) (c' := c')
    (e := e) hH fun x y hy w => by simp [H, hsupp x y hy]
  have hS := integrableOn_configurationIntegrand_of_chartCoefficient hint
  rw [heq] at hS ⊢
  have himg : powerTransition σ e e' '' powerOverlap σ c e e' ⊆
      configurationTarget (n := n) c' e' := by
    rw [image_powerTransition (c' := c') h.injective]
    exact inter_subset_left
  have hzero : ∀ u ∈ configurationTarget c' e' \
      powerTransition σ e e' '' powerOverlap σ c e e',
      chartCoefficient oM' oN H c' e' u = 0 := fun u hu => by
    rw [image_powerTransition (c' := c') h.injective] at hu
    obtain ⟨r, hr⟩ : ∃ r, configurationBoundaryPoint e' u r ∉
        σ '' (extChartAt (𝓡 n) (e r)).source := by
      by_contra hne
      push Not at hne
      exact hu.2 ⟨hu.1, hne⟩
    simp [chartCoefficient, H, imageWeight_eq_zero h.injective hr]
  refine ⟨(hiff.1 hS).of_forall_sdiff_eq_zero measurableSet_target hzero, hS, ?_⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_target himg hzero]
  exact hval

/-- **Integrals pulled back along the map**: a form living over the image is integrable on
configurations of points of `S`, and its integral changes by `ε ^ m`. -/
theorem IsSeamMap.powerPullback_integral (h : IsSeamMap oS oN σ ε)
    {F : (Fin 0 → M') → (Fin m → N) →
      (Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) → ℂ}
    (hF : IsTopForm F) (hint : IsConfigurationIntegrable oM' oN F)
    (hsupp : ∀ x y, (∃ r, y r ∉ range σ) → ∀ w, F x y w = 0) :
    IsConfigurationIntegrable oM oS (powerPullback σ F) ∧
      configurationIntegral oM oS (powerPullback σ F) =
        (ε ^ m : ℝ) • configurationIntegral oM' oN F := by
  classical
  obtain ⟨SS, hSS, hSS1⟩ := exists_finset_partitionWeight n 0 m M S
  obtain ⟨SN, hSN, hSN1⟩ := exists_finset_partitionWeight n 0 m M' N
  let Fb : (Fin 0 → M') × (Fin m → N) → (Fin 0 → M') → (Fin m → N) →
      (Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) → ℂ :=
    fun b x y w => (partitionWeight (n := n) b x y : ℂ) * F x y w
  have hFb : ∀ b, IsTopForm (Fb b) := fun b x y => by
    obtain ⟨Ω, hΩ⟩ := hF x y
    exact ⟨(partitionWeight (n := n) b x y : ℂ) • Ω, fun w => by simp [Fb, hΩ]⟩
  have hFbsupp : ∀ b : (Fin 0 → M') × (Fin m → N), ∀ x y,
      (∃ r, y r ∉ (extChartAt (𝓡 n) (b.2 r)).source) → ∀ w, Fb b x y w = 0 :=
    fun b x y ⟨r, hr⟩ w => by
      simp only [Fb]
      rw [partitionWeight_eq_zero fun hh => hr (hh.2 r)]
      simp
  have hFbS : ∀ (a : (Fin 0 → M) × (Fin m → S)) b, IntegrableOn
      (chartCoefficient oM oS (powerPullback σ (Fb b)) a.1 a.2) (configurationTarget a.1 a.2) :=
    fun a b => by
      refine ((h.setIntegral_powerPullback (oM' := oM') (c' := b.1) (hFb b)
        (hFbsupp b)).1).2 ?_
      rw [image_powerTransition (c' := b.1) h.injective, ← configurationIntegrand_eq_chartCoefficient]
      exact (hint.2 b.1 b.2).mono_set inter_subset_left
  have hsum : ∀ a : (Fin 0 → M) × (Fin m → S), chartCoefficient oM oS (powerPullback σ F) a.1 a.2 =
      fun u => ∑ b ∈ SN, chartCoefficient oM oS (powerPullback σ (Fb b)) a.1 a.2 u := fun a =>
    funext fun u => by
      simp only [chartCoefficient, powerPullback, Fb, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Complex.ofReal_sum, hSN1, Complex.ofReal_one, one_mul]
  have hintS : IsConfigurationIntegrable oM oS (powerPullback σ F) :=
    ⟨(isTopForm_powerPullback hF).isConfigurationForm, fun c e =>
      integrableOn_configurationIntegrand_of_chartCoefficient
        (by rw [hsum (c, e)]; exact integrable_finsetSum _ fun b _ => hFbS (c, e) b)⟩
  refine ⟨hintS, ?_⟩
  have hterm := fun (a : (Fin 0 → M) × (Fin m → S)) (b : (Fin 0 → M') × (Fin m → N)) =>
    h.setIntegral_imageWeight (oM' := oM') (c' := b.1) (hFb b) (hFbsupp b) (hFbS a b)
  have hS : ∀ a : (Fin 0 → M) × (Fin m → S), ∫ u in configurationTarget a.1 a.2,
      configurationIntegrand oM oS (powerPullback σ F) a.1 a.2 u =
      ∑ b ∈ SN, ∫ u in configurationTarget a.1 a.2,
        configurationIntegrand oM oS (powerPullback σ (Fb b)) a.1 a.2 u := fun a => by
    rw [← integral_finsetSum _ fun b _ => (hterm a b).2.1]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [configurationIntegrand, powerPullback, Fb, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Complex.ofReal_sum, hSN1, Complex.ofReal_one, one_mul]
  have hN : ∀ b : (Fin 0 → M') × (Fin m → N),
      ∫ u in configurationTarget b.1 b.2, configurationIntegrand oM' oN F b.1 b.2 u =
      ∑ a ∈ SS, ∫ u in configurationTarget b.1 b.2, chartCoefficient oM' oN
        (fun x y w => (imageWeight (n := n) σ a.2 y : ℂ) * Fb b x y w) b.1 b.2 u := fun b => by
    rw [← integral_finsetSum _ fun a _ => (hterm a b).1,
      configurationIntegrand_eq_chartCoefficient]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [chartCoefficient, ← Finset.mul_sum, ← Finset.sum_mul]
    by_cases hmem : ∀ r, configurationBoundaryPoint b.2 u r ∈ range σ
    · choose s hs using hmem
      have hsum1 : ∑ a ∈ SS, (imageWeight (n := n) σ a.2 (configurationBoundaryPoint b.2 u) : ℂ) = 1 := by
        rw [← Complex.ofReal_sum, show configurationBoundaryPoint b.2 u = σ ∘ s from
          (funext hs).symm]
        rw [Finset.sum_congr rfl fun (a : (Fin 0 → M) × (Fin m → S)) _ =>
          imageWeight_comp (c := a.1) h.injective s Fin.elim0, hSS1, Complex.ofReal_one]
      rw [hsum1, one_mul]
    · push Not at hmem
      simp [Fb, hsupp _ _ hmem]
  rw [configurationIntegral_eq_sum hintS hSS, configurationIntegral_eq_sum hint hSN]
  simp only [hS, hN, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => (hterm a b).2.2

end QuantisationTheory.BVBFV
