/-
The Pontryagin form of the connection given through an immersion into a vector space.
-/
import Canon.Lemmas.Manifold.Pontryagin.ChartForm

/-!
# The Pontryagin form through an immersion

If a four-manifold is immersed in codimension zero in a vector space `V` by `ι` and a connection
read through `ι` is `d + A`, its Pontryagin form is the pull-back by `ι` of the Pontryagin
integrand of `A`.

* `Manifold.localCurvature_conj`: the curvature in affine coordinates.
* `Manifold.pontryaginForm_immersion`: the Pontryagin form through the immersion.
-/

open Set Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

section Affine

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- A one-form with values in the endomorphisms, in the affine coordinates `L (y - p) + q`. -/
def conjForm (L : V ≃L[ℝ] E) (p : V) (q : E) (A : V → V →L[ℝ] V →L[ℝ] V) (z : E) :
    E →L[ℝ] E →L[ℝ] E :=
  L.arrowCongr (L.arrowCongr L) (A (L.symm (z - q) + p))

theorem conjForm_apply (L : V ≃L[ℝ] E) (p : V) (q : E) (A : V → V →L[ℝ] V →L[ℝ] V) (z w u : E) :
    conjForm L p q A z w u = L (A (L.symm (z - q) + p) (L.symm w) (L.symm u)) := rfl

set_option maxSynthPendingDepth 3 in
theorem hasFDerivAt_conjForm (L : V ≃L[ℝ] E) (p : V) (q : E) {A : V → V →L[ℝ] V →L[ℝ] V} {z : E}
    (hA : DifferentiableAt ℝ A (L.symm (z - q) + p)) :
    HasFDerivAt (conjForm L p q A)
      ((L.arrowCongr (L.arrowCongr L) : (V →L[ℝ] V →L[ℝ] V) →L[ℝ] (E →L[ℝ] E →L[ℝ] E)).comp
        ((fderiv ℝ A (L.symm (z - q) + p)).comp (L.symm : E →L[ℝ] V))) z := by
  have h : HasFDerivAt (fun y : E => L.symm (y - q) + p) (L.symm : E →L[ℝ] V) z :=
    (((L.symm : E →L[ℝ] V).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const q)).add_const p)
  exact (L.arrowCongr (L.arrowCongr L) :
      (V →L[ℝ] V →L[ℝ] V) →L[ℝ] (E →L[ℝ] E →L[ℝ] E)).hasFDerivAt.comp z (hA.hasFDerivAt.comp z h)

/-- The curvature in affine coordinates. -/
theorem localCurvature_conj (L : V ≃L[ℝ] E) (p : V) (q : E) {A : V → V →L[ℝ] V →L[ℝ] V} {z : E}
    {S : Set E} (hS : UniqueDiffWithinAt ℝ S z)
    (hA : DifferentiableAt ℝ A (L.symm (z - q) + p)) (a c : E) :
    localCurvature (conjForm L p q A) S z a c =
      L.arrowCongr L (localCurvature A univ (L.symm (z - q) + p) (L.symm a) (L.symm c)) := by
  rw [localCurvature, localCurvature, fderivWithin_univ,
    (hasFDerivAt_conjForm L p q hA).hasFDerivWithinAt.fderivWithin hS]
  ext u
  simp [conjForm]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- The Pontryagin integrand in affine coordinates. -/
theorem pontryaginDensity_conj (L : V ≃L[ℝ] E) (p : V) (q : E) {A : V → V →L[ℝ] V →L[ℝ] V} {z : E}
    {S : Set E} (hS : UniqueDiffWithinAt ℝ S z)
    (hA : DifferentiableAt ℝ A (L.symm (z - q) + p)) (b : Fin 4 → E) :
    pontryaginDensity (clmTrace E) (conjForm L p q A) S b z =
      pontryaginDensity (clmTrace V) A univ (fun i => L.symm (b i)) (L.symm (z - q) + p) := by
  refine congrArg altSum (funext fun σ => ?_)
  rw [localCurvature_conj L p q hS hA, localCurvature_conj L p q hS hA, clmTrace_apply,
    clmTrace_apply]
  set X := localCurvature A univ (L.symm (z - q) + p) (L.symm (b (σ 0))) (L.symm (b (σ 1)))
  set Y := localCurvature A univ (L.symm (z - q) + p) (L.symm (b (σ 2))) (L.symm (b (σ 3)))
  rw [← LinearMap.trace_conj' ((X * Y : V →L[ℝ] V) : V →ₗ[ℝ] V) L.toLinearEquiv]
  congr 1
  ext u
  simp [LinearEquiv.conj_apply]

end Affine

variable {W : Type} [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanSpace ℝ (Fin 3))) W] [IsManifold boundingCorners ∞ W] [T2Space W]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ι : W → V}
  {cov : CovariantDerivative boundingCorners BoundingModel
    (fun x : W => TangentSpace boundingCorners x)}

/-- **The Pontryagin form through an immersion.**  If the smooth connection `cov`, read through
the immersion `ι`, is `d + A`, its Pontryagin form is the pull-back of that of `A`. -/
theorem pontryaginForm_immersion (hι : ContMDiff boundingCorners 𝓘(ℝ, V) ∞ ι)
    (D : W → BoundingModel ≃L[ℝ] V) (hD : ∀ x v, D x v = mvfderiv boundingCorners ι x v)
    {A : V → V →L[ℝ] V →L[ℝ] V} (hA : ContDiff ℝ ∞ A)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (h : ∀ (s : (x : W) → TangentSpace boundingCorners x) (x : W)
      (v : TangentSpace boundingCorners x),
        mvfderiv boundingCorners ι x (cov s x v) =
          mvfderiv boundingCorners (fun y => mvfderiv boundingCorners ι y (s y)) x v +
            A (ι x) (mvfderiv boundingCorners ι x v) (mvfderiv boundingCorners ι x (s x)))
    (x : W) (v : Fin 4 → BoundingModel) :
    pontryaginForm cov x v = -(1 / (32 * Real.pi ^ 2)) *
      pontryaginDensity (clmTrace V) A univ (fun i => D x (v i)) (ι x) := by
  refine (pontryaginForm_apply hcov x v).trans (congrArg _ ?_)
  set e := extChartAt boundingCorners x with he
  set R := range boundingCorners
  set G : BoundingModel → V := ι ∘ e.symm with hG
  let L : V ≃L[ℝ] BoundingModel := (D x).symm
  let q : BoundingModel := boundingBasis 0
  set Φ : BoundingModel → BoundingModel := fun z => L (G z - ι x) + q with hΦ
  have hxR : e x ∈ R := extChartAt_target_subset_range x (mem_extChartAt_target x)
  have hGon : ContDiffOn ℝ ∞ G e.target :=
    (hι.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
  have hGat : ∀ y ∈ e.target, ContDiffWithinAt ℝ ∞ G R y := fun y hy =>
    (hGon y hy).mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin_of_mem hy)
  have hdΦ : ∀ y ∈ e.target,
      fderivWithin ℝ Φ R y = (L : V →L[ℝ] BoundingModel).comp (fderivWithin ℝ G R y) :=
    fun y hy => (((L : V →L[ℝ] BoundingModel).hasFDerivAt.comp_hasFDerivWithinAt y
      (((hGat y hy).differentiableWithinAt (by simp)).hasFDerivWithinAt.sub_const (ι x))).add_const
        q).fderivWithin (boundingCorners.uniqueDiffOn y (extChartAt_target_subset_range x hy))
  have hdι : ∀ p ∈ e.source, ∀ w : BoundingModel,
      mvfderiv boundingCorners ι p (tangentCoordChange boundingCorners x p p w) =
        fderivWithin ℝ G R (e p) w := fun p hp w =>
    mvfderiv_tangentCoordChange hp ((hι p).mdifferentiableAt (by simp)) w
  have hGx : ∀ w, fderivWithin ℝ G R (e x) w = D x w := fun w => by
    rw [hD, ← hdι x (mem_extChartAt_source x), tangentCoordChange_self (mem_extChartAt_source x)]
  have hΦx : Φ (e x) = q := by
    show L (ι (e.symm (e x)) - ι x) + q = q
    rw [e.left_inv (mem_extChartAt_source x), sub_self, map_zero, zero_add]
  have hsmooth : ContDiffWithinAt ℝ 3 Φ R (e x) :=
    ((((L : V →L[ℝ] BoundingModel).contDiff.contDiffAt.comp_contDiffWithinAt (e x)
      ((hGat _ (mem_extChartAt_target x)).sub contDiffWithinAt_const)).add
        contDiffWithinAt_const).of_le (WithTop.coe_le_coe.2 le_top))
  have hq : R ∈ 𝓝 q := by
    have hR : R = range (𝓡∂ 1) ×ˢ univ := by
      simp [R, ModelWithCorners.range_prod]
    rw [hR]
    refine prod_mem_nhds ?_ univ_mem
    have h1 : q.1 0 = 1 := by
      have h : (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).symm 0 = Sum.inl 0 :=
        (Equiv.symm_apply_eq _).2 rfl
      have : q = (EuclideanSpace.single 0 1, 0) :=
        (Basis.reindex_apply _ _ _).trans (by rw [h]; simp)
      simp [this]
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact Filter.mem_of_superset ((isOpen_Ioi.preimage (EuclideanSpace.proj (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous).mem_nhds (show (0 : ℝ) < q.1 0 by rw [h1]; simp))
        fun y hy => show (0 : ℝ) ≤ y 0 from le_of_lt hy
  have hdA : ∀ y : V, DifferentiableAt ℝ A y := fun y => (hA.differentiable (by simp)) y
  have key := pontryaginDensity_transform (A' := conjForm L (ι x) q A) boundingCorners.uniqueDiffOn
    hxR (boundingCorners.range_subset_closure_interior hxR) hsmooth
    (hsmooth.continuousWithinAt.tendsto.eventually (by rw [hΦx]; exact hq))
    (differentiableWithinAt_connectionForm hcov (mem_extChartAt_source x))
    (hasFDerivAt_conjForm L (ι x) q (hdA _)).differentiableAt.differentiableWithinAt ?_
    (ContinuousLinearEquiv.refl ℝ BoundingModel)
    (fun u => by
      rw [hdΦ _ (mem_extChartAt_target x), ContinuousLinearMap.comp_apply, hGx]
      exact ((D x).symm_apply_apply u).symm) v
  · refine key.symm.trans ?_
    rw [hΦx, pontryaginDensity_conj L (ι x) q
      (boundingCorners.uniqueDiffOn _ (mem_of_mem_nhds hq)) (hdA _)]
    simp only [sub_self, map_zero, zero_add]
    rfl
  have hev : ∀ᶠ y in 𝓝[R] (e x), y ∈ e.target :=
    eventually_mem_set.2 (extChartAt_target_mem_nhdsWithin x)
  filter_upwards [hev, eventually_eventually_nhdsWithin.2 hev, self_mem_nhdsWithin]
    with y hy hy' hyR w u
  set p := e.symm y with hp_def
  have hp : p ∈ e.source := e.map_target hy
  have hep : e p = y := e.right_inv hy
  have hpp : p ∈ (extChartAt boundingCorners p).source := mem_extChartAt_source p
  have hG' : ContDiffWithinAt ℝ ∞ (fderivWithin ℝ G R) R y :=
    (hGat y hy).fderivWithin_right boundingCorners.uniqueDiffOn (by simp) hyR
  have hF : MDifferentiableAt boundingCorners 𝓘(ℝ, V)
      (fun r => mvfderiv boundingCorners ι r (coordField x u r)) p := by
    refine MDifferentiableAt.congr_of_eventuallyEq (f := fun r => fderivWithin ℝ G R (e r) u) ?_ ?_
    · have h1 : ContDiffWithinAt ℝ ∞ (fun z => fderivWithin ℝ G R z u) R (e p) := by
        rw [hep]; exact hG'.clm_apply contDiffWithinAt_const
      exact (((h1.contMDiffWithinAt).comp p
        ((contMDiffAt_extChartAt' (n := ∞) (by simpa [he, extChartAt_source] using hp)).contMDiffWithinAt
          (s := e.source))
        fun r hr => extChartAt_target_subset_range x (e.map_source hr)).contMDiffAt
          (extChartAt_source_mem_nhds' hp)).mdifferentiableAt (by simp)
    · filter_upwards [extChartAt_source_mem_nhds' hp] with r hr
      exact hdι r hr u
  have hval := h (coordField x u) p (tangentCoordChange boundingCorners x p p w)
  have hconn : connectionForm cov x y w u = tangentCoordChange boundingCorners p x p
      (cov (coordField x u) p (tangentCoordChange boundingCorners x p p w)) := by
    rw [← hep]; exact connectionForm_eq cov hp w u
  have hJ : fderivWithin ℝ G R y (connectionForm cov x y w u) = mvfderiv boundingCorners ι p
      (cov (coordField x u) p (tangentCoordChange boundingCorners x p p w)) := by
    rw [hconn, ← hep, ← hdι p hp]
    erw [tangentCoordChange_comp ⟨⟨hpp, hp⟩, hpp⟩, tangentCoordChange_self hpp]
  have hsec : mvfderiv boundingCorners (fun r => mvfderiv boundingCorners ι r (coordField x u r)) p
      (tangentCoordChange boundingCorners x p p w) =
      fderivWithin ℝ (fderivWithin ℝ G R) R y w u := by
    rw [mvfderiv_tangentCoordChange hp hF, hep]
    have heq : ((fun r => mvfderiv boundingCorners ι r (coordField x u r)) ∘ e.symm) =ᶠ[𝓝[R] y]
        fun z => fderivWithin ℝ G R z u :=
      hy'.mono fun z hz => (hdι _ (e.map_target hz) u).trans (by rw [e.right_inv hz])
    rw [heq.fderivWithin_eq_of_mem hyR, ((hG'.differentiableWithinAt (by simp)).hasFDerivWithinAt.clm_apply
      (hasFDerivWithinAt_const u y R)).fderivWithin (boundingCorners.uniqueDiffOn y hyR)]
    simp
  have hDD : fderivWithin ℝ (fderivWithin ℝ Φ R) R y w u =
      L (fderivWithin ℝ (fderivWithin ℝ G R) R y w u) := by
    have heq : fderivWithin ℝ Φ R =ᶠ[𝓝[R] y]
        fun z => (L : V →L[ℝ] BoundingModel).comp (fderivWithin ℝ G R z) :=
      hy'.mono fun z hz => hdΦ z hz
    rw [heq.fderivWithin_eq_of_mem hyR]
    exact congrArg (fun T => T w u) (((ContinuousLinearMap.compL ℝ BoundingModel V BoundingModel
      (L : V →L[ℝ] BoundingModel)).hasFDerivAt.comp_hasFDerivWithinAt y
        (hG'.differentiableWithinAt (by simp)).hasFDerivWithinAt).fderivWithin
      (boundingCorners.uniqueDiffOn y hyR))
  rw [hdΦ y hy, hDD]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjForm_apply]
  rw [hJ, hval, hsec, map_add]
  congr 1
  simp only [hΦ, add_sub_cancel_right, L.symm_apply_apply, sub_add_cancel]
  refine congrArg L ?_
  rw [hdι p hp, hep]
  show A (ι p) _ (mvfderiv boundingCorners ι p (coordField x u p)) = _
  rw [coordField, hdι p hp, hep]
  rfl

end Manifold

end
