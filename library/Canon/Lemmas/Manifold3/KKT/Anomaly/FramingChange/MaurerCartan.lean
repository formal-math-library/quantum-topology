/-
The trace of the cube of the Maurer–Cartan form of a change of frame.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Connection
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.EndThree
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Manifold.Integral

/-!
# The trace of the cube of the Maurer–Cartan form

For a map `g` of a three-manifold into the invertible endomorphisms of three-space, `a = g⁻¹ dg`,
and the three-form `tr (a ∧ a ∧ a)` has the value `∑ sign σ · tr (a v₀ a v₁ a v₂)`, the vectors
permuted by `σ`.

* `Manifold3.KKT.maurerCartan`, `Manifold3.KKT.cubeTraceForm`: the two forms.
* `Manifold3.KKT.cubeTraceForm_apply`: the value.
* `Manifold3.KKT.continuousInCharts_cubeTraceForm`: the three-form is continuous in charts.
* `Manifold3.KKT.cubeTraceForm_eventually_one`: it vanishes where `g` is locally constant.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

/-- The trace of an endomorphism of three-space. -/
abbrev traceThree : EndThree →L[ℝ] ℝ := clmTrace (EuclideanSpace ℝ (Fin 3))

/-- The continuation is multiplicative on the block and keeps it. -/
theorem blockExtend_mul_blockMap (X Y : EndThree) :
    blockExtend X * blockMap Y = blockMap (X * Y) := by
  refine ContinuousLinearMap.ext fun v => ?_
  show blockExtend X (blockMap Y v) = blockMap (X * Y) v
  rw [blockExtend_apply, blockMap_apply, blockMap_apply]
  rfl

/-- The action on the block is multiplicative. -/
theorem blockMap_mul (X Y : EndThree) : blockMap X * blockMap Y = blockMap (X * Y) := by
  refine ContinuousLinearMap.ext fun v => ?_
  show blockMap X (blockMap Y v) = blockMap (X * Y) v
  rw [blockMap_apply, blockMap_apply, blockMap_apply]
  rfl

/-- The trace of the action on the block. -/
theorem clmTrace_blockMap (X : EndThree) :
    clmTrace BoundingModel (blockMap X) = traceThree X := by
  rw [clmTrace_apply, clmTrace_apply]
  show LinearMap.trace ℝ BoundingModel ((LinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 3))).comp ((X : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _).comp
      (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3))))) = _
  rw [LinearMap.trace_comp_comm' ]
  rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (g : M → EndThree)

/-- The form `g⁻¹ dg`. -/
def maurerCartan (x : M) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EndThree :=
  (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) (Ring.inverse (g x))).comp
    (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EndThree from mvfderiv (𝓡 3) g x)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The value of `g⁻¹ dg`. -/
theorem maurerCartan_apply (x : M) (v : TangentSpace (𝓡 3) x) :
    maurerCartan g x v = Ring.inverse (g x) * mvfderiv (𝓡 3) g x v := rfl

/-- The three-form `tr (a ∧ a ∧ a)` of `a = g⁻¹ dg`. -/
def cubeTraceForm (x : M) : TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ :=
  show EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ from
    ContinuousMultilinearMap.alternatization (traceThree.compContinuousMultilinearMap
      ((ContinuousMultilinearMap.mkPiAlgebraFin ℝ 3 EndThree).compContinuousLinearMap
        fun _ => maurerCartan g x))

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The value of the three-form.** -/
theorem cubeTraceForm_apply (x : M) (v : Fin 3 → TangentSpace (𝓡 3) x) :
    cubeTraceForm g x v = ∑ e : Equiv.Perm (Fin 3), ((Equiv.Perm.sign e : ℤ) : ℝ) *
      traceThree (maurerCartan g x (v (e 0)) * maurerCartan g x (v (e 1)) *
        maurerCartan g x (v (e 2))) := by
  show ContinuousMultilinearMap.alternatization _ (show Fin 3 → EuclideanSpace ℝ (Fin 3) from v) = _
  rw [ContinuousMultilinearMap.alternatization_apply_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine congrArg (_ * ·) ?_
  simp [List.ofFn_succ, mul_assoc]
  rfl

variable {g}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The form vanishes where `g` is constant near the point. -/
theorem cubeTraceForm_eventually_one {x : M} (h : g =ᶠ[𝓝 x] fun _ => 1) :
    cubeTraceForm g x = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hz : mvfderiv (𝓡 3) g x = 0 := by
    show mfderiv (𝓡 3) 𝓘(ℝ, EndThree) g x = 0
    rw [h.mfderiv_eq, mfderiv_const]
    rfl
  refine (cubeTraceForm_apply g x v).trans ?_
  show _ = (0 : ℝ)
  exact Finset.sum_eq_zero fun e _ => by simp [maurerCartan_apply, hz]

/-- The derivative of `g` along a coordinate vector field. -/
theorem mvfderiv_coordinate {c x : M} (hx : x ∈ (extChartAt (𝓡 3) c).source)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EndThree) g x) (v : EuclideanSpace ℝ (Fin 3)) :
    mvfderiv (𝓡 3) g x (tangentCoordChange (𝓡 3) c x x v) =
      fderiv ℝ (g ∘ (extChartAt (𝓡 3) c).symm) (extChartAt (𝓡 3) c x) v := by
  have hy := (extChartAt (𝓡 3) c).map_source hx
  have hs : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (extChartAt (𝓡 3) c).symm
      (extChartAt (𝓡 3) c x) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) c _ hy).contMDiffAt
      ((isOpen_extChartAt_target c).mem_nhds hy)).mdifferentiableAt (by simp)
  have hg' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EndThree) g
      ((extChartAt (𝓡 3) c).symm (extChartAt (𝓡 3) c x)) := by
    rwa [(extChartAt (𝓡 3) c).left_inv hx]
  have h := mfderiv_comp (extChartAt (𝓡 3) c x) hg' hs
  rw [mfderiv_eq_fderiv] at h
  have hd := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 3) (x₀ := c) (x := x)
    (by rwa [← extChartAt_source (I := 𝓡 3)])
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hd
  rw [hd, (extChartAt (𝓡 3) c).left_inv hx] at h
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EndThree => L v) h).symm

/-- **The three-form is continuous in charts.** -/
theorem continuousInCharts_cubeTraceForm
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ g) (hgb : ∀ x, Function.Bijective (g x)) :
    ContinuousInCharts (𝓡 3) (cubeTraceForm g) := by
  intro c v
  have hG : ContDiffOn ℝ ∞ (g ∘ (extChartAt (𝓡 3) c).symm) (extChartAt (𝓡 3) c).target :=
    contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm c))
  have hD := hG.continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target c) (by simp)
  have hinv : ContinuousOn (fun x => Ring.inverse (g x)) (extChartAt (𝓡 3) c).source := by
    intro x _
    obtain ⟨u, hu⟩ := isUnit_of_bijective (hgb x)
    exact ((hu ▸ NormedRing.inverse_continuousAt u : ContinuousAt Ring.inverse (g x)).comp
      hg.continuous.continuousAt).continuousWithinAt
  have ha : ∀ i, ContinuousOn (fun x => maurerCartan g x (tangentCoordChange (𝓡 3) c x x (v i)))
      (extChartAt (𝓡 3) c).source := fun i => by
    refine (hinv.mul (((hD.comp (continuousOn_extChartAt c)
      (extChartAt (𝓡 3) c).mapsTo).clm_apply (continuousOn_const (c := v i))))).congr
        fun x hx => ?_
    show Ring.inverse (g x) * mvfderiv (𝓡 3) g x _ = _
    rw [mvfderiv_coordinate hx ((hg x).mdifferentiableAt (by simp))]
    rfl
  exact (continuousOn_finsetSum _ fun e _ => continuousOn_const.mul
    (traceThree.continuous.comp_continuousOn (((ha _).mul (ha _)).mul (ha _)))).congr
      fun x _ => cubeTraceForm_apply g x _

variable {o : Manifold.Orientation (𝓡 3) M} (W : BordismB.Bounding (𝓡 3) M o)

/-- **The Maurer–Cartan form on the collar.** -/
theorem chartMaurerCartan_collar (hg : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ g)
    (hgb : ∀ x, Function.Bijective (g x)) (p : EuclideanHalfSpace 1 × M)
    (u : TangentSpace boundingCorners p) :
    chartMaurerCartan W g (W.collar p) (extChartAt boundingCorners (W.collar p) (W.collar p))
        (mfderiv boundingCorners boundingCorners W.collar p u) =
      blockMap (maurerCartan g p.2 (show BoundingModel from u).2) := by
  set q := W.collar p
  have hq : q ∈ (extChartAt boundingCorners q).source := mem_extChartAt_source q
  have hd : fderivWithin ℝ (collarChange W g ∘ (extChartAt boundingCorners q).symm)
      (range boundingCorners) (extChartAt boundingCorners q q)
      (mfderiv boundingCorners boundingCorners W.collar p u) =
      blockMap (mvfderiv (𝓡 3) g p.2 (show BoundingModel from u).2) := by
    refine (mvfderiv_tangentCoordChange hq
      ((contMDiffAt_collarChange W hg p).mdifferentiableAt (by simp)) _).symm.trans ?_
    erw [tangentCoordChange_self (mem_extChartAt_source q)]
    have hf : ContMDiffAt boundingCorners 𝓘(ℝ, BoundingModel →L[ℝ] BoundingModel) ∞
        (fun a : EuclideanHalfSpace 1 × M => blockExtend (g a.2)) p :=
      ((contDiff_const.add blockMap.contDiff).comp_contMDiff (hg.comp contMDiff_snd)) p
    rw [collarChange, mvfderiv_collarLift W hf]
    have hb : HasFDerivAt (fun X : EndThree => blockExtend X) blockMap (g p.2) :=
      (blockMap.hasFDerivAt.const_add normalProj)
    have h := (hb.hasMFDerivAt).comp p
      (((hg p.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
        (hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡 3) p))
    show mfderiv boundingCorners _ _ p u = _
    rw [show (fun a : EuclideanHalfSpace 1 × M => blockExtend (g a.2)) =
      (fun X : EndThree => blockExtend X) ∘ g ∘ Prod.snd from rfl, h.mfderiv]
    rfl
  show Ring.inverse (collarChange W g ((extChartAt boundingCorners q).symm
    (extChartAt boundingCorners q q))) * _ = _
  rw [(extChartAt boundingCorners q).left_inv hq]
  erw [hd]
  have hu : IsUnit (g p.2) := isUnit_of_bijective (hgb p.2)
  have hU : IsUnit (collarChange W g q) := by
    rw [collarChange, collarLift_collar]
    exact isUnit_of_bijective (bijective_blockExtend (hgb p.2))
  show _ = blockMap (Ring.inverse (g p.2) * mvfderiv (𝓡 3) g p.2 (show BoundingModel from u).2)
  conv_lhs => rw [show mvfderiv (𝓡 3) g p.2 (show BoundingModel from u).2 =
    g p.2 * (Ring.inverse (g p.2) * mvfderiv (𝓡 3) g p.2 (show BoundingModel from u).2) by
      rw [← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul], ← blockExtend_mul_blockMap,
    show blockExtend (g p.2) = collarChange W g q from
      (collarLift_collar W (fun a => blockExtend (g a.2)) p).symm,
    ← mul_assoc, Ring.inverse_mul_cancel _ hU, one_mul]

end Manifold3.KKT

end
