/-
The connection of a smooth family of projections onto the tangent spaces.
-/
import Canon.Lemmas.Manifold.ImmersionConnection
import Canon.Lemmas.Manifold.Pontryagin.BundleData
import Canon.Lemmas.Manifold.Pontryagin.ChartForm

/-!
# The connection which projections induce

An injection `J` of the tangent bundle into a trivial bundle with a left inverse `L` gives the
connection `∇ s = L d(J s)`.  It is smooth, the fields whose images are locally constant are
parallel for it, and for a bounding manifold of a three-manifold its Pontryagin form is the form
`-tr (Π (dΠ)⁴) / 8π²` of the projections `Π = J L`.

## Main definitions

* `Manifold.TangentData.connection`: the connection.

## Main results

* `Manifold.TangentData.contMDiffCovariantDerivative_connection`: it is smooth.
* `Manifold.TangentData.connection_eq_zero`: fields with locally constant image are parallel.
* `Manifold.TangentData.pontryaginForm_connection`: its Pontryagin form is the form of the data.
-/

open scoped Manifold ContDiff Topology
open Filter Set Module

noncomputable section

namespace Manifold

namespace TangentData

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (D : TangentData I M F)

/-- The injection read in the chart at `c`. -/
def inclIn (c q : M) : E →L[ℝ] F := (D.incl q).comp (tangentCoordChange I c q q)

/-- The left inverse read in the chart at `c`. -/
def projIn (c q : M) : F →L[ℝ] E := (tangentCoordChange I q c q).comp (D.proj q)

/-- Changing to the chart at another point and back. -/
theorem coordChange_coordChange {c q : M} (hq : q ∈ (extChartAt I c).source) (w : E) :
    tangentCoordChange I c q q (tangentCoordChange I q c q w) = w :=
  (tangentCoordChange_comp ⟨⟨mem_extChartAt_source q, hq⟩, mem_extChartAt_source q⟩).trans
    (tangentCoordChange_self (mem_extChartAt_source q))

/-- On the chart the two readings are inverse on the tangent space. -/
theorem projIn_inclIn {c q : M} (hq : q ∈ (extChartAt I c).source) (v : E) :
    D.projIn c q (D.inclIn c q v) = v := by
  show tangentCoordChange I q c q (D.proj q (D.incl q (tangentCoordChange I c q q v))) = v
  rw [D.proj_incl, tangentCoordChange_comp ⟨⟨hq, mem_extChartAt_source q⟩, hq⟩,
    tangentCoordChange_self hq]

/-- On the chart the readings give the projection. -/
theorem inclIn_comp_projIn {c q : M} (hq : q ∈ (extChartAt I c).source) :
    (D.inclIn c q).comp (D.projIn c q) = D.projector q := by
  ext w
  exact congrArg (D.incl q) (coordChange_coordChange hq (D.proj q w))

/-- The image of a vector field. -/
def image (s : (x : M) → TangentSpace I x) (x : M) : F := D.incl x (show E from s x)

/-- The image of a differentiable vector field is differentiable. -/
theorem mdifferentiableAt_image {s : (x : M) → TangentSpace I x} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (fun y => Bundle.TotalSpace.mk' E y (s y)) x) :
    MDifferentiableAt I 𝓘(ℝ, F) (D.image s) x := by
  rw [mdifferentiableAt_section] at hs
  refine (((D.smooth_incl x).mdifferentiableAt (by simp)).clm_apply hs).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) x] with q hq
  exact congrArg (D.incl q) (coordChange_coordChange hq (show E from s q)).symm

/-- The image of a smooth vector field is smooth. -/
theorem contMDiff_image {s : (x : M) → TangentSpace I x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ fun y => Bundle.TotalSpace.mk' E y (s y)) :
    ContMDiff I 𝓘(ℝ, F) ∞ (D.image s) := fun x => by
  have h := hs x
  rw [Bundle.contMDiffAt_section] at h
  refine ((D.smooth_incl x).clm_apply h).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) x] with q hq
  exact congrArg (D.incl q) (coordChange_coordChange hq (show E from s q)).symm

/-- The covariant derivative `L d(J s)`. -/
def covariant (s : (x : M) → TangentSpace I x) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  (show E →L[ℝ] E from (D.proj x).comp (show E →L[ℝ] F from mvfderiv I (D.image s) x))

/-- It is a covariant derivative. -/
theorem isCovariantDerivativeOn_covariant : IsCovariantDerivativeOn E D.covariant univ where
  add {s s' x} hs hs' _ := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hF : D.image (s + s') = D.image s + D.image s' := funext fun y => map_add _ _ _
    show D.proj x (mvfderiv I (D.image (s + s')) x v) = _
    rw [hF, mvfderiv_add (D.mdifferentiableAt_image hs) (D.mdifferentiableAt_image hs')]
    exact map_add (D.proj x) _ _
  leibniz {s g x} hs hg _ := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hF : D.image (g • s) = g • D.image s := funext fun y => map_smul _ _ _
    show D.proj x (mvfderiv I (D.image (g • s)) x v) = _
    rw [hF, mvfderiv_smul hg (D.mdifferentiableAt_image hs)]
    show D.proj x (g x • mvfderiv I (D.image s) x v + mvfderiv I g x v • D.image s x) = _
    rw [map_add, map_smul, map_smul, image, D.proj_incl]
    rfl

/-- **The connection of the data.** -/
def connection : CovariantDerivative I E (fun x : M => TangentSpace I x) :=
  ⟨D.covariant, D.isCovariantDerivativeOn_covariant⟩

/-- The value of the connection. -/
theorem connection_apply (s : (x : M) → TangentSpace I x) (x : M) (v : TangentSpace I x) :
    D.connection s x v = D.proj x (mvfderiv I (D.image s) x v) :=
  rfl

/-- A field whose image is locally constant is parallel. -/
theorem connection_eq_zero {s : (x : M) → TangentSpace I x} {x : M}
    (h : ∀ᶠ y in 𝓝 x, D.image s y = D.image s x) : D.connection s x = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [connection_apply]
  have h' : D.image s =ᶠ[𝓝 x] fun _ => D.image s x := h
  rw [mvfderiv, h'.mfderiv_eq, mfderiv_const]
  exact map_zero _

/-- **The connection is smooth.** -/
theorem contMDiffCovariantDerivative_connection [CompleteSpace E] :
    CovariantDerivative.ContMDiffCovariantDerivative D.connection ∞ := by
  refine ⟨⟨fun {s} hs => ?_⟩⟩
  rw [contMDiffOn_univ] at hs ⊢
  have hs' : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ fun x => Bundle.TotalSpace.mk' E x (s x) :=
    hs.of_le (by simp)
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have hQ : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) ∞
      (inTangentCoordinates I 𝓘(ℝ, F) id (D.image s)
        (fun y => mfderiv I 𝓘(ℝ, F) (D.image s) y) x₀) x₀ :=
    (D.contMDiff_image hs' x₀).mfderiv_const (by simp)
  refine ((D.smooth_proj x₀).clm_comp hQ).congr_of_eventuallyEq ?_
  filter_upwards [chart_source_mem_nhds H x₀] with x hx
  refine ((tangentBundleCore I M).inCoordinates_eq (tangentBundleCore I M)
    (show E →L[ℝ] E from D.covariant s x) hx hx).trans ?_
  rw [inTangentCoordinates_mvfderiv (I := I) (D.image s) hx]
  rfl

end General

end TangentData

section Algebra

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The curvature term of the projection `J L` for two directions. -/
def projectionTerm (J : E →L[ℝ] F) (L : F →L[ℝ] E) (l : F →L[ℝ] E) (j : E →L[ℝ] F) : E →L[ℝ] E :=
  l.comp (j - J.comp (L.comp j))

/-- The projection composed with two of its derivatives. -/
theorem projector_comp_derivative_comp (J : E →L[ℝ] F) (L : F →L[ℝ] E) (hLJ : ∀ v, L (J v) = v)
    {l l' : F →L[ℝ] E} {j j' : E →L[ℝ] F} (h : ∀ v, l (J v) = -L (j v)) :
    (J.comp L).comp ((j.comp L + J.comp l).comp (j'.comp L + J.comp l')) =
      J.comp ((projectionTerm J L l j').comp L) := by
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [ContinuousLinearMap.comp_apply, add_apply, projectionTerm, sub_apply, map_add,
    map_sub, map_neg, hLJ, h]
  abel

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The trace of the projection times four of its derivatives is that of the product of two
curvature terms. -/
theorem clmTrace_projection_product (J : E →L[ℝ] F) (L : F →L[ℝ] E) (hLJ : ∀ v, L (J v) = v)
    (j : Fin 4 → E →L[ℝ] F) (l : Fin 4 → F →L[ℝ] E) (h : ∀ k v, l k (J v) = -L (j k v)) :
    clmTrace F (J.comp L * ((j 0).comp L + J.comp (l 0)) * ((j 1).comp L + J.comp (l 1)) *
        ((j 2).comp L + J.comp (l 2)) * ((j 3).comp L + J.comp (l 3))) =
      clmTrace E (projectionTerm J L (l 0) (j 1) * projectionTerm J L (l 2) (j 3)) := by
  have h01 := projector_comp_derivative_comp J L hLJ (l' := l 1) (j' := j 1) (h 0)
  have h23 := projector_comp_derivative_comp J L hLJ (l' := l 3) (j' := j 3) (h 2)
  set X := projectionTerm J L (l 0) (j 1)
  set Y := projectionTerm J L (l 2) (j 3)
  have e : J.comp L * ((j 0).comp L + J.comp (l 0)) * ((j 1).comp L + J.comp (l 1)) *
      ((j 2).comp L + J.comp (l 2)) * ((j 3).comp L + J.comp (l 3)) =
        J.comp ((X.comp Y).comp L) := by
    refine ContinuousLinearMap.ext fun w => ?_
    have a := DFunLike.congr_fun h01
      (((j 2).comp L + J.comp (l 2)) (((j 3).comp L + J.comp (l 3)) w))
    have b := DFunLike.congr_fun h23 w
    have c := congrArg L b
    simp only [ContinuousLinearMap.comp_apply, hLJ] at a b c
    simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply]
    rw [a, c]
  rw [e, clmTrace_apply, clmTrace_apply]
  refine (LinearMap.trace_comp_comm' ((X.comp Y).comp L : F →ₗ[ℝ] E) (J : E →ₗ[ℝ] F)).trans ?_
  congr 1
  refine LinearMap.ext fun v => ?_
  show X (Y (L (J v))) = X (Y v)
  rw [hLJ]

variable (L : E → F →L[ℝ] E) (J : E → E →L[ℝ] F)

/-- The one-form `L dJ`. -/
def projectionConnection (S : Set E) (z : E) : E →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ E F E (L z)).comp (fderivWithin ℝ J S z)

variable {L J} {S : Set E} {z : E}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The derivative of a left inverse. -/
theorem fderivWithin_leftInverse (hS : UniqueDiffWithinAt ℝ S z) (hz : z ∈ S)
    (hJ : DifferentiableWithinAt ℝ J S z) (hL : DifferentiableWithinAt ℝ L S z)
    (h : ∀ᶠ y in 𝓝[S] z, ∀ v, L y (J y v) = v) (a u : E) :
    fderivWithin ℝ L S z a (J z u) = -L z (fderivWithin ℝ J S z a u) := by
  have h1 := (hL.hasFDerivWithinAt.clm_comp hJ.hasFDerivWithinAt).fderivWithin hS
  have h2 : (fun y => (L y).comp (J y)) =ᶠ[𝓝[S] z] fun _ => ContinuousLinearMap.id ℝ E :=
    h.mono fun y hy => ContinuousLinearMap.ext hy
  rw [h2.fderivWithin_eq_of_mem hz, fderivWithin_const_apply] at h1
  have h3 := DFunLike.congr_fun (DFunLike.congr_fun h1 a) u
  simp only [zero_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply] at h3
  exact eq_neg_of_add_eq_zero_right h3.symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The curvature of the one-form `L dJ`. -/
theorem localCurvature_projectionConnection (hS : UniqueDiffOn ℝ S) (hz : z ∈ S)
    (hz' : z ∈ closure (interior S)) (hJ : ContDiffWithinAt ℝ 2 J S z)
    (hL : DifferentiableWithinAt ℝ L S z) (h : ∀ᶠ y in 𝓝[S] z, ∀ v, L y (J y v) = v) (a b : E) :
    localCurvature (projectionConnection L J S) S z a b =
      projectionTerm (J z) (L z) (fderivWithin ℝ L S z a) (fderivWithin ℝ J S z b) -
      projectionTerm (J z) (L z) (fderivWithin ℝ L S z b) (fderivWithin ℝ J S z a) := by
  have hd := fderivWithin_leftInverse (hS z hz) hz (hJ.differentiableWithinAt (by simp)) hL h
  have hJ2 : DifferentiableWithinAt ℝ (fderivWithin ℝ J S) S z :=
    (hJ.fderivWithin_right hS (m := 1) (by norm_num) hz).differentiableWithinAt (by simp)
  let K : (F →L[ℝ] E) →L[ℝ] (E →L[ℝ] F) →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.compL ℝ E F E
  have hK : HasFDerivWithinAt (fun y => K (L y)) (K.comp (fderivWithin ℝ L S z)) S z :=
    HasFDerivAt.comp_hasFDerivWithinAt (G := (E →L[ℝ] F) →L[ℝ] E →L[ℝ] E) z K.hasFDerivAt
      hL.hasFDerivWithinAt
  have hG := hK.clm_comp hJ2.hasFDerivWithinAt
  unfold localCurvature projectionConnection
  rw [(hG.fderivWithin (hS z hz) :)]
  refine ContinuousLinearMap.ext fun u => ?_
  have hs := DFunLike.congr_fun ((hJ.isSymmSndFDerivWithinAt (by simp) hS hz' hz).eq a b) u
  simp only [K, sub_apply, add_apply, mul_apply_eq_comp,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, projectionTerm, map_sub, hd, hs]
  abel

/-- The Pontryagin integrand of the one-form `L dJ` is the universal form of the projection
`J L`. -/
theorem pontryaginDensity_projectionConnection (hS : UniqueDiffOn ℝ S) (hz : z ∈ S)
    (hz' : z ∈ closure (interior S)) (hJ : ContDiffWithinAt ℝ 2 J S z)
    (hL : DifferentiableWithinAt ℝ L S z) (h : ∀ᶠ y in 𝓝[S] z, ∀ v, L y (J y v) = v)
    (v : Fin 4 → E) :
    pontryaginDensity (clmTrace E) (projectionConnection L J S) S v z =
      4 * idemForm (clmTrace F) ((J z).comp (L z))
        fun i => fderivWithin ℝ (fun y => (J y).comp (L y)) S z (v i) := by
  have hd := fderivWithin_leftInverse (hS z hz) hz (hJ.differentiableWithinAt (by simp)) hL h
  set X : E → E → E →L[ℝ] E := fun a b =>
    projectionTerm (J z) (L z) (fderivWithin ℝ L S z a) (fderivWithin ℝ J S z b)
  set f : Equiv.Perm (Fin 4) → ℝ := fun σ =>
    clmTrace E (X (v (σ 0)) (v (σ 1)) * X (v (σ 2)) (v (σ 3)))
  have hP : ∀ a, fderivWithin ℝ (fun y => (J y).comp (L y)) S z a =
      (fderivWithin ℝ J S z a).comp (L z) + (J z).comp (fderivWithin ℝ L S z a) := fun a => by
    rw [((hJ.differentiableWithinAt (by simp)).hasFDerivWithinAt.clm_comp
      hL.hasFDerivWithinAt).fderivWithin (hS z hz)]
    simp [add_comm]
  have hform : idemForm (clmTrace F) ((J z).comp (L z))
      (fun i => fderivWithin ℝ (fun y => (J y).comp (L y)) S z (v i)) = altSum f := by
    rw [idemForm_apply, altSum]
    refine Finset.sum_congr rfl fun σ _ => congrArg _ ?_
    simp only [hP]
    exact clmTrace_projection_product (J z) (L z) (h.self_of_nhdsWithin hz)
      (fun k => fderivWithin ℝ J S z (v (σ k))) (fun k => fderivWithin ℝ L S z (v (σ k)))
      fun k u => hd _ u
  rw [hform]
  unfold pontryaginDensity
  simp only [localCurvature_projectionConnection hS hz hz' hJ hL h, sub_mul, mul_sub, map_sub,
    altSum_sub]
  rw [altSum_eq_neg_of_odd (f := f) (τ := Equiv.swap (2 : Fin 4) 3)
      (g := fun σ => clmTrace E (X (v (σ 0)) (v (σ 1)) * X (v (σ 3)) (v (σ 2))))
      (Equiv.Perm.sign_swap (by decide)) fun σ => rfl,
    altSum_eq_neg_of_odd (f := f) (τ := Equiv.swap (0 : Fin 4) 1)
      (g := fun σ => clmTrace E (X (v (σ 1)) (v (σ 0)) * X (v (σ 2)) (v (σ 3))))
      (Equiv.Perm.sign_swap (by decide)) fun σ => rfl,
    altSum_eq_of_even (f := f) (τ := Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3)
      (g := fun σ => clmTrace E (X (v (σ 1)) (v (σ 0)) * X (v (σ 3)) (v (σ 2))))
      (by decide) fun σ => rfl]
  ring

end Algebra

namespace TangentData

section Bounding

variable {W : Type} [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanSpace ℝ (Fin 3))) W] [IsManifold boundingCorners ∞ W]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (D : TangentData boundingCorners W F)

/-- The connection form of the connection in a chart. -/
theorem connectionForm_connection {c p : W} (hp : p ∈ (extChartAt boundingCorners c).source)
    (hd : MDifferentiableAt boundingCorners 𝓘(ℝ, BoundingModel →L[ℝ] F) (D.inclIn c) p)
    (w v : BoundingModel) :
    connectionForm D.connection c (extChartAt boundingCorners c p) w v =
      D.projIn c p (fderivWithin ℝ (D.inclIn c ∘ (extChartAt boundingCorners c).symm)
        (range boundingCorners) (extChartAt boundingCorners c p) w v) := by
  rw [connectionForm_eq _ hp]
  show tangentCoordChange boundingCorners p c p (D.proj p (mvfderiv boundingCorners
    (D.image (coordField c v)) p (tangentCoordChange boundingCorners c p p w))) = _
  have hf : D.image (coordField c v) = fun q => D.inclIn c q v := rfl
  have hu := boundingCorners.uniqueDiffOn _
    (extChartAt_target_subset_range c ((extChartAt boundingCorners c).map_source hp))
  rw [hf, mvfderiv_tangentCoordChange hp (hd.clm_apply mdifferentiableAt_const)]
  have hz : DifferentiableWithinAt ℝ (D.inclIn c ∘ (extChartAt boundingCorners c).symm)
      (range boundingCorners) (extChartAt boundingCorners c p) := by
    refine (MDifferentiableAt.comp_mdifferentiableWithinAt (extChartAt boundingCorners c p) ?_
      (mdifferentiableWithinAt_extChartAt_symm
        ((extChartAt boundingCorners c).map_source hp))).differentiableWithinAt
    rwa [(extChartAt boundingCorners c).left_inv hp]
  rw [show ((fun q => D.inclIn c q v) ∘ (extChartAt boundingCorners c).symm) =
    fun z => (D.inclIn c ∘ (extChartAt boundingCorners c).symm) z v from rfl,
    fderivWithin_clm_apply hu hz (differentiableWithinAt_const v)]
  simp [projIn]

variable [FiniteDimensional ℝ F]

/-- **The Pontryagin form of the connection of the data is the form of the data.** -/
theorem pontryaginForm_connection [T2Space W] (x : W) :
    pontryaginForm D.connection x = D.form x := by
  ext v
  rw [pontryaginForm_apply D.contMDiffCovariantDerivative_connection x v]
  set e := extChartAt boundingCorners x
  set R := range boundingCorners
  set z₀ := e x
  have hx : x ∈ e.source := mem_extChartAt_source x
  have hz₀ : z₀ ∈ R := mem_range_self _
  have hx' : e.symm z₀ = x := extChartAt_to_inv x
  set J := D.inclIn x ∘ e.symm
  set L := D.projIn x ∘ e.symm
  have h2 : ContMDiffAt boundingCorners 𝓘(ℝ, BoundingModel →L[ℝ] F) 2 (D.inclIn x) x :=
    (D.smooth_incl x).of_le (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞)
  have hJ : ContDiffWithinAt ℝ 2 J R z₀ := (contMDiffAt_iff.1 h2).2
  have hL : DifferentiableWithinAt ℝ L R z₀ :=
    differentiableWithinAt_comp_extChartAt_symm ((D.smooth_proj x).mdifferentiableAt (by simp))
  have hev : ∀ᶠ z in 𝓝[R] z₀, z ∈ e.target ∧
      MDifferentiableAt boundingCorners 𝓘(ℝ, BoundingModel →L[ℝ] F) (D.inclIn x) (e.symm z) := by
    have h1 : Tendsto e.symm (𝓝[R] z₀) (𝓝 x) := by
      have h := continuousAt_extChartAt_symm (I := boundingCorners) x
      rw [ContinuousAt, hx'] at h
      exact h.mono_left nhdsWithin_le_nhds
    exact (eventually_mem_set.2 (extChartAt_target_mem_nhdsWithin x)).and
      (h1.eventually (((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h2).mono
        fun q hq => hq.mdifferentiableAt (by simp)))
  have hLJ : ∀ᶠ z in 𝓝[R] z₀, ∀ u, L z (J z u) = u :=
    hev.mono fun z hz u => D.projIn_inclIn (e.map_target hz.1) u
  have hA : connectionForm D.connection x =ᶠ[𝓝[R] z₀] projectionConnection L J R := by
    filter_upwards [hev] with z hz
    refine ContinuousLinearMap.ext fun w => ContinuousLinearMap.ext fun u => ?_
    have h := D.connectionForm_connection (e.map_target hz.1) hz.2 w u
    rw [e.right_inv hz.1] at h
    exact h
  have hproj : D.projector ∘ e.symm =ᶠ[𝓝[R] z₀] fun z => (J z).comp (L z) := by
    filter_upwards [hev] with z hz
    exact (D.inclIn_comp_projIn (e.map_target hz.1)).symm
  have hP : D.projector x = (J z₀).comp (L z₀) := by
    have h := hproj.eq_of_nhdsWithin hz₀
    simp only [Function.comp_apply, hx'] at h
    exact h
  have hm : (fun i => mfderiv boundingCorners 𝓘(ℝ, F →L[ℝ] F) D.projector x (v i)) =
      fun i => fderivWithin ℝ (fun z => (J z).comp (L z)) R z₀ (v i) := funext fun i => by
    rw [mfderiv_apply_eq_fderivWithin ((D.contMDiff_projector x).mdifferentiableAt (by simp)),
      hproj.fderivWithin_eq_of_mem hz₀]
  rw [show pontryaginDensity (clmTrace BoundingModel) (connectionForm D.connection x) R v z₀ =
      pontryaginDensity (clmTrace BoundingModel) (projectionConnection L J R) R v z₀ by
    exact congrArg altSum (funext fun σ => congrArg (clmTrace BoundingModel) (congrArg₂ (· * ·)
      (localCurvature_congr hA hz₀ _ _) (localCurvature_congr hA hz₀ _ _))),
    pontryaginDensity_projectionConnection boundingCorners.uniqueDiffOn hz₀
      (boundingCorners.range_subset_closure_interior hz₀) hJ hL hLJ v]
  show _ = -(1 / (8 * Real.pi ^ 2)) * idemForm (clmTrace F) (D.projector x)
    (fun i => mfderiv boundingCorners 𝓘(ℝ, F →L[ℝ] F) D.projector x (v i))
  erw [hm]
  rw [hP]
  ring

end Bounding

end TangentData

end Manifold

end
