/-
The linear model of a field near a standard zero with one contracting direction.
-/
import Canon.Lemmas.Sutured.DiagramOfField.HeightFlow
import Canon.Sutured.Diagram
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The model of a saddle

A saddle chart of a field at a zero is a chart to space, centred at the zero, in which one
coordinate of the field is minus the coordinate of the point and the two others are the
coordinates themselves.  Orbits in the chart are exponentials, so the orbits that stay in it for
all negative times lie in the plane where the contracting coordinate vanishes.

## Main definitions

* `Sutured.saddleSign k i`, `Sutured.saddleFlow k t x`: the linear model.
* `Sutured.IsSaddleChart v p k Φ`.

## Main results

* `Sutured.HasStandardZero.exists_isSaddleChart`,
  `Sutured.HasStandardZero.exists_isSaddleChart_neg`.
* `Sutured.IsSaddleChart.flow_symm`, `Sutured.IsSaddleChart.apply_flow`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

/-- The rates of the linear saddle whose contracting coordinate is `k`. -/
def saddleSign (k i : Fin 3) : ℝ := if i = k then -1 else 1

/-- The flow of the linear saddle whose contracting coordinate is `k`. -/
def saddleFlow (k : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => Real.exp (saddleSign k i * t) * x i

/-- The coordinates of the linear flow. -/
theorem saddleFlow_apply (k : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    saddleFlow k t x i = Real.exp (saddleSign k i * t) * x i :=
  rfl

/-- The linear flow starts at the identity. -/
theorem saddleFlow_zero (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : saddleFlow k 0 x = x :=
  PiLp.ext fun i => by simp [saddleFlow]

/-- On the plane where the contracting coordinate vanishes the linear flow is a dilatation. -/
theorem saddleFlow_eq_smul {k : Fin 3} {x : EuclideanSpace ℝ (Fin 3)} (hx : x k = 0) (t : ℝ) :
    saddleFlow k t x = Real.exp t • x := by
  refine PiLp.ext fun i => ?_
  rcases eq_or_ne i k with rfl | hi
  · simp [saddleFlow, hx]
  · simp [saddleFlow, saddleSign, hi]

/-- On the axis of the contracting coordinate the linear flow is a contraction. -/
theorem saddleFlow_eq_smul_of_axis {k : Fin 3} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ i, i ≠ k → x i = 0) (t : ℝ) : saddleFlow k t x = Real.exp (-t) • x := by
  refine PiLp.ext fun i => ?_
  rcases eq_or_ne i k with rfl | hi
  · simp [saddleFlow, saddleSign]
  · simp [saddleFlow, hx i hi]

/-- The velocity of the linear flow. -/
theorem hasDerivAt_saddleFlow (k : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun s => saddleFlow k s x)
      (WithLp.toLp 2 fun i => saddleSign k i * saddleFlow k t x i) t := by
  have h : HasDerivAt (fun s => fun i => Real.exp (saddleSign k i * s) * x i)
      (fun i => saddleSign k i * saddleFlow k t x i) t := by
    refine hasDerivAt_pi.2 fun i => ?_
    have := (((hasDerivAt_id t).const_mul (saddleSign k i)).exp.mul_const (x i))
    simpa [saddleFlow_apply, mul_assoc, mul_comm, mul_left_comm] using this
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- A chart centred at `p` in which the field is the linear saddle contracting the coordinate
`k`. -/
structure IsSaddleChart (v : ∀ q : M, TangentSpace (𝓡∂ 3) q) (p : M) (k : Fin 3)
    (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) : Prop where
  /-- The chart is defined at the point. -/
  mem : p ∈ Φ.source
  /-- The point is the centre. -/
  apply_eq_zero : Φ p = 0
  /-- The domain consists of interior points. -/
  subset_interior : Φ.source ⊆ (𝓡∂ 3).interior M
  /-- The chart is smooth. -/
  smooth : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Φ Φ.source
  /-- The inverse is smooth. -/
  smooth_symm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞ Φ.symm Φ.target
  /-- The field read in the chart. -/
  reading : ∀ q ∈ Φ.source,
    (show EuclideanSpace ℝ (Fin 3) from
      mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Φ q (v q)) =
        WithLp.toLp 2 fun i => saddleSign k i * Φ q i

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A chart of the smooth structure at an interior point, moved so that the point is the centre
and cut to a given neighbourhood. -/
theorem exists_centred_chart {e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) {p : M} (hp : p ∈ (𝓡∂ 3).interior M)
    (hpe : p ∈ e.source) {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), p ∈ Φ.source ∧
      Φ.source ⊆ e.source ∩ (𝓡∂ 3).interior M ∩ U ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Φ Φ.source ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞ Φ.symm Φ.target ∧
      ∀ q, Φ q = (e q).1 - (e p).1 := by
  set c : EuclideanSpace ℝ (Fin 3) := (e p).1
  have hint : ∀ q ∈ e.source, q ∈ (𝓡∂ 3).interior M ↔ 0 < (e q).1 0 := fun q hq => by
    refine (Brouwer.isInteriorPoint_iff_of_mem_source (𝓡∂ 3) e hq).trans ?_
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    rfl
  have hshift : ∀ y : EuclideanSpace ℝ (Fin 3), 0 < (y + c) 0 →
      ((𝓡∂ 3).symm (y + c)).1 = y + c := fun y hy =>
    (𝓡∂ 3).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hy.le)
  let Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)) :=
    { toFun := fun q => (e q).1 - c
      invFun := fun y => e.symm ((𝓡∂ 3).symm (y + c))
      source := e.source ∩ {q | 0 < (e q).1 0}
      target := {y | 0 < (y + c) 0} ∩ (fun y => (𝓡∂ 3).symm (y + c)) ⁻¹' e.target
      map_source' := fun q hq => by
        have h1 : (e q).1 - c + c = (e q).1 := sub_add_cancel _ _
        refine ⟨?_, ?_⟩
        · show 0 < ((e q).1 - c + c) 0
          rw [h1]; exact hq.2
        · show (𝓡∂ 3).symm ((e q).1 - c + c) ∈ e.target
          rw [h1, show (𝓡∂ 3).symm (e q).1 = e q from (𝓡∂ 3).left_inv _]
          exact e.map_source hq.1
      map_target' := fun y hy => by
        refine ⟨e.map_target hy.2, ?_⟩
        show 0 < (e (e.symm ((𝓡∂ 3).symm (y + c)))).1 0
        rw [e.right_inv hy.2, hshift y hy.1]
        exact hy.1
      left_inv' := fun q hq => by
        simp only [sub_add_cancel]
        rw [show (𝓡∂ 3).symm (e q).1 = e q from (𝓡∂ 3).left_inv _, e.left_inv hq.1]
      right_inv' := fun y hy => by
        rw [e.right_inv hy.2, hshift y hy.1, add_sub_cancel_right]
      open_source := e.continuousOn.isOpen_inter_preimage e.open_source
        (isOpen_lt continuous_const
          ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val))
      open_target := (isOpen_lt continuous_const
          ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp (continuous_add_const c))).inter
        (e.open_target.preimage ((𝓡∂ 3).continuous_symm.comp (continuous_add_const c)))
      continuousOn_toFun := ((continuous_subtype_val.comp_continuousOn e.continuousOn).sub
        continuousOn_const).mono inter_subset_left
      continuousOn_invFun := e.continuousOn_symm.comp
        ((𝓡∂ 3).continuous_symm.comp (continuous_add_const c)).continuousOn fun y hy => hy.2 }
  refine ⟨Φ.restrOpen U hU, ⟨⟨hpe, (hint p hpe).1 hp⟩, hpU⟩,
    fun q hq => ⟨⟨hq.1.1, (hint q hq.1.1).2 hq.1.2⟩, hq.2⟩, ?_, ?_, fun q => rfl⟩
  · exact ((((𝓡∂ 3).contMDiff).comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he)).sub
      contMDiffOn_const).mono fun q hq => hq.1.1
  · refine ((contMDiffOn_symm_of_mem_maximalAtlas he).comp
      ((𝓡∂ 3).contMDiffOn_symm.comp
        ((contDiff_id.add contDiff_const).contMDiff.contMDiffOn (s := Φ.target)) fun y hy => ?_)
        fun y hy => hy.2).mono fun y hy => hy.1
    show y + c ∈ range (𝓡∂ 3)
    rw [range_modelWithCornersEuclideanHalfSpace]
    show (0 : ℝ) ≤ (y + c) 0
    exact le_of_lt hy.1

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A standard zero gives a chart centred at it in which the field is diagonal with the rates
`-1` on the first `k` coordinates and `1` on the others. -/
theorem HasStandardZero.exists_centred_reading {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {p : M}
    {k : ℕ} (hz : HasStandardZero w p k) {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), p ∈ Φ.source ∧ Φ p = 0 ∧
      Φ.source ⊆ (𝓡∂ 3).interior M ∩ U ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Φ Φ.source ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞ Φ.symm Φ.target ∧
      ∀ q ∈ Φ.source, (show EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Φ q (w q)) =
          WithLp.toLp 2 fun i : Fin 3 => (if (i : ℕ) < k then -1 else 1) * Φ q i := by
  obtain ⟨hp, e, he, hpe, hread⟩ := hz
  obtain ⟨Φ, hpΦ, hsub, hs, hs', hΦ⟩ := exists_centred_chart he hp hpe hU hpU
  refine ⟨Φ, hpΦ, by rw [hΦ, sub_self], fun q hq => ⟨(hsub hq).1.2, (hsub hq).2⟩, hs, hs',
    fun q hq => ?_⟩
  have hqe := (hsub hq).1.1
  have hd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun r => (e r).1) q :=
    ((((𝓡∂ 3).contMDiff).comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he)).contMDiffAt
      (e.open_source.mem_nhds hqe)).mdifferentiableAt (n := ∞) (by simp)
  have h1 : mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Φ q =
      mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun r => (e r).1) q := by
    rw [show (Φ : M → EuclideanSpace ℝ (Fin 3)) = (fun r => (e r).1) - fun _ => (e p).1 from
      funext hΦ, mfderiv_sub hd mdifferentiableAt_const, mfderiv_const]
    exact sub_zero _
  rw [h1]
  refine (hread q hqe).trans (PiLp.ext fun i => ?_)
  simp [hΦ]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A zero of index one has a saddle chart. -/
theorem HasStandardZero.exists_isSaddleChart {w v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {p : M}
    (hz : HasStandardZero w p 1) {U : Set M} (hU : IsOpen U) (hpU : p ∈ U)
    (hv : ∀ q ∈ U, v q = w q) :
    ∃ Φ, IsSaddleChart v p 0 Φ ∧ Φ.source ⊆ U := by
  obtain ⟨Φ, h1, h2, h3, h4, h5, h6⟩ := hz.exists_centred_reading hU hpU
  refine ⟨Φ, ⟨h1, h2, fun q hq => (h3 hq).1, h4, h5, fun q hq => ?_⟩, fun q hq => (h3 hq).2⟩
  rw [hv q (h3 hq).2]
  refine (h6 q hq).trans (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [saddleSign]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A zero of index two has a saddle chart for the opposite field. -/
theorem HasStandardZero.exists_isSaddleChart_neg {w v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {p : M}
    (hz : HasStandardZero w p 2) {U : Set M} (hU : IsOpen U) (hpU : p ∈ U)
    (hv : ∀ q ∈ U, v q = -w q) :
    ∃ Φ, IsSaddleChart v p 2 Φ ∧ Φ.source ⊆ U := by
  obtain ⟨Φ, h1, h2, h3, h4, h5, h6⟩ := hz.exists_centred_reading hU hpU
  refine ⟨Φ, ⟨h1, h2, fun q hq => (h3 hq).1, h4, h5, fun q hq => ?_⟩, fun q hq => (h3 hq).2⟩
  rw [hv q (h3 hq).2]
  show mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Φ q (-w q) = _
  rw [map_neg]
  refine (congrArg (fun z : EuclideanSpace ℝ (Fin 3) => -z) (h6 q hq)).trans
    (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [saddleSign]

namespace IsSaddleChart

variable {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M} {p : M} {k : Fin 3}
  {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} (hΦ : IsSaddleChart v p k Φ)
  (h : IsHeightFlow v g Θ)

include hΦ

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The centre is the image of the zero. -/
theorem symm_zero : Φ.symm 0 = p := by
  rw [← hΦ.apply_eq_zero, Φ.left_inv hΦ.mem]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The centre lies in the target. -/
theorem zero_mem_target : (0 : EuclideanSpace ℝ (Fin 3)) ∈ Φ.target :=
  hΦ.apply_eq_zero ▸ Φ.map_source hΦ.mem

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The linear flow, carried back, follows the field. -/
theorem hasMFDerivAt_symm_saddleFlow {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hx : saddleFlow k t x ∈ Φ.target) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s => Φ.symm (saddleFlow k s x)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v (Φ.symm (saddleFlow k t x)))) := by
  set y := saddleFlow k t x
  set q := Φ.symm y
  have hq : q ∈ Φ.source := Φ.map_target hx
  have hd := hasDerivAt_saddleFlow k t x
  have hs : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) Φ.symm y :=
    (hΦ.smooth_symm.contMDiffAt (Φ.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have hs1 : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Φ q :=
    (hΦ.smooth.contMDiffAt (Φ.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have hcomp := hs.hasMFDerivAt.comp t
    (hasMFDerivAt_iff_hasFDerivAt.2 (hd.hasFDerivAt))
  -- the differential of the inverse carries the model field to the field
  have hvel : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) Φ.symm y
      (WithLp.toLp 2 fun i => saddleSign k i * y i) = v q := by
    have hinv : (Φ.symm ∘ Φ) =ᶠ[𝓝 q] id :=
      eventually_of_mem (Φ.open_source.mem_nhds hq) fun r hr => Φ.left_inv hr
    have h1 := mfderiv_comp (g := Φ.symm) (f := Φ) q
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (Φ.right_inv hx ▸ hs) hs1
    rw [hinv.mfderiv_eq, mfderiv_id] at h1
    have h2 := congrArg
      (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L (v q)) h1
    have h3 : (show EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Φ q (v q)) =
          WithLp.toLp 2 fun i => saddleSign k i * y i := by
      rw [hΦ.reading q hq, Φ.right_inv hx]
    have key : ∀ z, Φ q = z → ∀ u : EuclideanSpace ℝ (Fin 3),
        (show EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) Φ.symm z u) =
        (show EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) Φ.symm (Φ q) u) := by
      rintro z rfl u
      rfl
    rw [← h3]
    exact (key y (Φ.right_inv hx) _).trans h2.symm
  refine hcomp.congr_mfderiv ?_
  refine ContinuousLinearMap.ext fun (r : ℝ) => ?_
  show mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) Φ.symm y
    (r • WithLp.toLp 2 fun i => saddleSign k i * y i) = r • v q
  rw [← hvel]
  exact (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) Φ.symm y).map_smul r _

include h

variable [T2Space M]

/-- An orbit follows the linear flow as long as that stays in the chart. -/
theorem flow_symm {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hx : ∀ s ∈ uIcc 0 t, saddleFlow k s x ∈ Φ.target) :
    Θ t (Φ.symm x) = Φ.symm (saddleFlow k t x) := by
  have hc : IsMIntegralCurveOn (fun s => Φ.symm (saddleFlow k s x)) v (uIcc 0 t) := fun s hs =>
    (hΦ.hasMFDerivAt_symm_saddleFlow (hx s hs)).hasMFDerivWithinAt
  rcases le_total 0 t with ht | ht
  · rw [uIcc_of_le ht] at hc
    simpa [saddleFlow_zero] using (h.eq_flow_of_Icc hc (right_mem_Icc.2 ht)).symm
  · rw [uIcc_of_ge ht] at hc
    have h1 := h.eq_flow_of_Icc hc (right_mem_Icc.2 ht)
    simp only [saddleFlow_zero, zero_sub] at h1
    rw [h1, h.flow_flow_neg]

omit [T2Space M] in
/-- While an orbit is in the chart its reading follows the linear flow. -/
theorem apply_flow {q : M} {a b : ℝ} (hab : a ≤ b)
    (hq : ∀ u ∈ Icc a b, Θ u q ∈ Φ.source) :
    Φ (Θ b q) = saddleFlow k (b - a) (Φ (Θ a q)) := by
  have hd : ∀ u ∈ Icc a b, HasDerivAt (fun u => Φ (Θ u q))
      (WithLp.toLp 2 fun i => saddleSign k i * Φ (Θ u q) i) u := by
    intro u hu
    have h1 := HasMFDerivAt.comp u
      ((hΦ.smooth.contMDiffAt (Φ.open_source.mem_nhds (hq u hu))).mdifferentiableAt
        (by simp)).hasMFDerivAt (h.isMIntegralCurve q u)
    have h2 := HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := EuclideanSpace ℝ (Fin 3))
      (hasMFDerivAt_iff_hasFDerivAt.1 h1)
    refine h2.congr_deriv ?_
    show mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Φ (Θ u q) ((1 : ℝ) • v (Θ u q)) = _
    rw [one_smul]
    exact hΦ.reading _ (hq u hu)
  refine PiLp.ext fun i => ?_
  set G := fun u => Real.exp (-(saddleSign k i * u)) * Φ (Θ u q) i
  have hG : ∀ u ∈ Icc a b, HasDerivAt G 0 u := by
    intro u hu
    have h1 : HasDerivAt (fun u => Φ (Θ u q) i) (saddleSign k i * Φ (Θ u q) i) u :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u (hd u hu)
    have h2 := (((hasDerivAt_id u).const_mul (saddleSign k i)).neg.exp).mul h1
    refine h2.congr_deriv ?_
    simp
    ring
  have := constant_of_has_deriv_right_zero (fun u hu => (hG u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hG u (Ico_subset_Icc_self hu)).hasDerivWithinAt) b (right_mem_Icc.2 hab)
  rw [saddleFlow_apply]
  simp only [G] at this
  calc Φ (Θ b q) i
      = Real.exp (saddleSign k i * b) * (Real.exp (-(saddleSign k i * b)) * Φ (Θ b q) i) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = _ := by
        rw [this, ← mul_assoc, ← Real.exp_add]
        congr 2
        ring

end IsSaddleChart

end Sutured
