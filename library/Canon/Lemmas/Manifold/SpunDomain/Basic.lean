/-
Closed 3-manifolds spun from planar domains.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.RegularLevelSet
import Canon.Lemmas.Manifold.Orientation.Transverse
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Spun planar domains

A smooth function `f` on the plane with compact sublevel set `f ≤ 0` and regular zero set spins
to the closed 3-manifold `f p + ‖v‖² = 0` in `ℝ² × ℝ²`: over an inner point of the domain it has
a circle, over a boundary point a single point.  For the disc it is the 3-sphere, and for the
disc with `g` holes it is the double of the handlebody of genus `g`.

## Main definitions

* `Manifold.SpunDomain.IsDefining f`: the conditions on `f`.
* `Manifold.SpunDomain.IsDefining.closedManifold`: the closed oriented 3-manifold.
-/

open scoped Manifold ContDiff Topology
open Module

noncomputable section

namespace Manifold.SpunDomain

/-- The plane of the planar domains. -/
abbrev Plane : Type :=
  EuclideanSpace ℝ (Fin 2)

/-- The space on which the spun domains are modelled. -/
abbrev Space : Type :=
  EuclideanSpace ℝ (Fin 3)

/-- The space `ℝ² × ℝ²` in which the spun domains lie. -/
abbrev Ambient : Type :=
  Plane × Plane

/-- The function `(p, v) ↦ f p + ‖v‖²` whose zero set is the spun domain of `f`. -/
def spinFun (f : Plane → ℝ) (q : Ambient) : ℝ :=
  f q.1 + ‖q.2‖ ^ 2

/-- The function `f` defines a compact planar domain with smooth boundary: it is smooth, its
differential does not vanish at its zeros, and the domain `f ≤ 0` is compact. -/
structure IsDefining (f : Plane → ℝ) : Prop where
  /-- The function is smooth. -/
  contDiff : ContDiff ℝ ∞ f
  /-- The boundary of the domain is regular. -/
  fderiv_ne_zero : ∀ p, f p = 0 → fderiv ℝ f p ≠ 0
  /-- The domain is compact. -/
  isCompact : IsCompact {p | f p ≤ 0}

namespace IsDefining

variable {f : Plane → ℝ} (h : IsDefining f)

include h in
/-- The spinning function is smooth. -/
theorem contDiff_spinFun : ContDiff ℝ ∞ (spinFun f) :=
  (h.contDiff.comp contDiff_fst).add (contDiff_snd.norm_sq ℝ)

include h in
/-- The differential of the spinning function. -/
theorem fderiv_spinFun_apply (q w : Ambient) :
    fderiv ℝ (spinFun f) q w = fderiv ℝ f q.1 w.1 + 2 * inner ℝ q.2 w.2 := by
  have h1 : HasFDerivAt (fun q : Ambient => f q.1) _ q :=
    ((h.contDiff.differentiable (by simp)) q.1).hasFDerivAt.comp q hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : Ambient => ‖q.2‖ ^ 2) _ q :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).norm_sq
  have h3 : HasFDerivAt (spinFun f) _ q := h1.add h2
  rw [h3.fderiv]
  simp [two_mul]

include h in
/-- The spun domain is a regular level set. -/
theorem isRegularLevelSet :
    Manifold.IsRegularLevelSet {q : Ambient | spinFun f q = 0} (spinFun f) where
  mem_iff _ := Iff.rfl
  contDiff := h.contDiff_spinFun
  fderiv_ne_zero q hq h0 := by
    by_cases hv : q.2 = 0
    · have hp : f q.1 = 0 := by simpa [spinFun, hv] using hq
      refine h.fderiv_ne_zero q.1 hp (ContinuousLinearMap.ext fun a => ?_)
      have h1 := congrArg (fun L : Ambient →L[ℝ] ℝ => L (a, 0)) h0
      simpa [h.fderiv_spinFun_apply] using h1
    · have h1 := congrArg (fun L : Ambient →L[ℝ] ℝ => L (0, q.2)) h0
      simp [h.fderiv_spinFun_apply, hv] at h1

/-- The points of the spun domain of `f`. -/
@[nolint unusedArguments]
def Carrier (_h : IsDefining f) : Type :=
  {q : Ambient | spinFun f q = 0}

/-- The inclusion of the spun domain in `ℝ² × ℝ²`. -/
def val (x : h.Carrier) : Ambient :=
  Subtype.val x

/-- The point of the spun domain with given coordinates. -/
def point (q : Ambient) (hq : spinFun f q = 0) : h.Carrier :=
  ⟨q, hq⟩

/-- A point of the spun domain satisfies its equation. -/
theorem spinFun_val (x : h.Carrier) : spinFun f (h.val x) = 0 :=
  Subtype.property x

/-- The coordinates of `point`. -/
@[simp] theorem val_point (q : Ambient) (hq : spinFun f q = 0) : h.val (h.point q hq) = q :=
  rfl

/-- The inclusion is injective. -/
theorem val_injective : Function.Injective h.val :=
  Subtype.val_injective

instance instTopologicalSpace : TopologicalSpace h.Carrier :=
  inferInstanceAs (TopologicalSpace {q : Ambient | spinFun f q = 0})

/-- The inclusion is an embedding. -/
theorem isEmbedding_val : Topology.IsEmbedding h.val :=
  Topology.IsEmbedding.subtypeVal

instance instT2Space : T2Space h.Carrier :=
  inferInstanceAs (T2Space {q : Ambient | spinFun f q = 0})

include h in
/-- The spun domain is compact. -/
theorem isCompact_zeroSet : IsCompact {q : Ambient | spinFun f q = 0} := by
  obtain ⟨C, hC⟩ := h.isCompact.exists_bound_of_continuousOn
    h.contDiff.continuous.continuousOn
  refine (h.isCompact.prod (isCompact_closedBall (0 : Plane) (Real.sqrt C))).of_isClosed_subset
    (isClosed_eq h.contDiff_spinFun.continuous continuous_const) fun q hq => ?_
  have hq' : f q.1 + ‖q.2‖ ^ 2 = 0 := hq
  have hp : f q.1 ≤ 0 := by nlinarith [norm_nonneg q.2]
  refine ⟨hp, mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le ?_)⟩
  have := hC q.1 hp
  rw [Real.norm_eq_abs, abs_of_nonpos hp] at this
  linarith

instance instCompactSpace : CompactSpace h.Carrier :=
  isCompact_iff_compactSpace.1 h.isCompact_zeroSet

/-- The ambient space has dimension `3 + 1`. -/
theorem finrank_ambient : finrank ℝ Ambient = 3 + 1 := by
  rw [finrank_prod, finrank_euclideanSpace_fin]

instance instChartedSpace : ChartedSpace Space h.Carrier :=
  h.isRegularLevelSet.chartedSpace finrank_ambient

instance instIsManifold : IsManifold (𝓡 3) ∞ h.Carrier :=
  h.isRegularLevelSet.isManifold finrank_ambient

/-- The inclusion is smooth. -/
theorem contMDiff_val : ContMDiff (𝓡 3) 𝓘(ℝ, Ambient) ∞ h.val :=
  h.isRegularLevelSet.contMDiff_val finrank_ambient

/-- A map into the spun domain is smooth as soon as it is smooth into `ℝ² × ℝ²`. -/
theorem contMDiff_of_comp_val {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] {k : WithTop ℕ∞} {F : M' → h.Carrier}
    (hF : ContMDiff I' 𝓘(ℝ, Ambient) k fun x => h.val (F x)) : ContMDiff I' (𝓡 3) k F :=
  h.isRegularLevelSet.contMDiff_of_comp_val finrank_ambient hF

/-- A map into the spun domain is smooth at a point as soon as it is smooth there into
`ℝ² × ℝ²`. -/
theorem contMDiffAt_of_comp_val {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] {k : WithTop ℕ∞} {F : M' → h.Carrier} {x : M'}
    (hF : ContMDiffAt I' 𝓘(ℝ, Ambient) k (fun y => h.val (F y)) x) :
    ContMDiffAt I' (𝓡 3) k F x := by
  rw [contMDiffAt_iff_target]
  refine ⟨h.isEmbedding_val.continuousAt_iff.2 hF.continuousAt, ?_⟩
  exact (Classical.choice
    (h.isRegularLevelSet.nonempty_sliceData (n := 3) finrank_ambient (F x))).proj.contMDiff
      |>.contMDiffAt.comp x hF

/-- The differential of the inclusion is injective. -/
theorem injective_mfderiv_val (x : h.Carrier) :
    Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, Ambient) h.val x) :=
  h.isRegularLevelSet.injective_mfderiv_val finrank_ambient x

/-- Tangent vectors are killed by the differential of the spinning function. -/
theorem fderiv_spinFun_mfderiv_val (x : h.Carrier) (v : TangentSpace (𝓡 3) x) :
    fderiv ℝ (spinFun f) (h.val x) (mfderiv (𝓡 3) 𝓘(ℝ, Ambient) h.val x v) = 0 :=
  h.isRegularLevelSet.fderiv_mfderiv_val finrank_ambient x v

/-- The field `(∇f p, v)` along the spun domain, which points to larger values of the spinning
function. -/
def normal (x : h.Carrier) : Ambient :=
  ((InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ f (h.val x).1), (h.val x).2)

/-- The normal field is continuous. -/
theorem continuous_normal : Continuous h.normal := by
  have hc : Continuous h.val := h.isEmbedding_val.continuous
  exact ((InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
    ((h.contDiff.continuous_fderiv (by simp)).comp hc.fst)).prodMk hc.snd

/-- The differential of the spinning function is positive on the normal field. -/
theorem fderiv_spinFun_normal_pos (x : h.Carrier) :
    0 < fderiv ℝ (spinFun f) (h.val x) (h.normal x) := by
  set n := (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ f (h.val x).1) with hn
  have h1 : fderiv ℝ f (h.val x).1 n = ‖n‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hn, InnerProductSpace.toDual_symm_apply]
  rw [h.fderiv_spinFun_apply]
  change 0 < fderiv ℝ f (h.val x).1 n + 2 * inner ℝ (h.val x).2 (h.val x).2
  rw [h1, real_inner_self_eq_norm_sq]
  by_cases hv : (h.val x).2 = 0
  · have hp : f (h.val x).1 = 0 := by simpa [spinFun, hv] using h.spinFun_val x
    have hn0 : n ≠ 0 := fun h0 => h.fderiv_ne_zero _ hp (by simpa [hn] using h0)
    positivity
  · positivity

/-- The normal field is not tangent to the spun domain. -/
theorem normal_notMem_range (x : h.Carrier) :
    h.normal x ∉ Set.range (mfderiv (𝓡 3) 𝓘(ℝ, Ambient) h.val x) := by
  rintro ⟨v, hv⟩
  have h1 := h.fderiv_spinFun_normal_pos x
  rw [← hv, h.fderiv_spinFun_mfderiv_val] at h1
  exact lt_irrefl _ h1

/-- The product basis of `ℝ² × ℝ²`. -/
def ambientBasis : Basis (Fin (finrank ℝ Space + 1)) ℝ Ambient :=
  ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.prod
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).reindex
    (finSumFinEquiv.trans (finCongr (by rw [finrank_euclideanSpace_fin])))

/-- The orientation of the spun domain for which a frame is positive when, with the normal field
in front, it is positive in `ℝ² × ℝ²`. -/
def orientation : Manifold.Orientation (𝓡 3) h.Carrier :=
  Manifold.Orientation.ofTransverse ambientBasis (h.contMDiff_val.of_le (by simp))
    h.continuous_normal h.injective_mfderiv_val h.normal_notMem_range

/-- The spun domain as a closed oriented 3-manifold. -/
def closedManifold : BordismB.ClosedOrientedManifold 3 where
  carrier := h.Carrier
  orientation := h.orientation

end IsDefining

end Manifold.SpunDomain
