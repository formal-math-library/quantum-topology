/-
Connections in a frame flat on an open set are pure gauge on its simply connected open subsets.
-/
import Canon.Lemmas.Covering.Continuation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.GlobalGauge
import Canon.Lemmas.Gauge.Holonomy.Primitive
import Canon.Lemmas.InstantonFloer.Closed.FlatConnection
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Canon.Lemmas.Covering.SublevelPotential
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Pure gauges on open sets

Where `*F_A = 0` the connection is near every point `g⁻¹ dg` for a function `g` to the unit
quaternions; two such functions on a connected open set differ by a constant factor on the left, and
on a simply connected open set the local ones continue to one function.

## Main results

* `FarTopology.InstantonClosed.exists_pureGauge_nhds`: gauges near a point.
* `FarTopology.InstantonClosed.exists_eq_const_mul_of_pureGauge`: uniqueness up to a constant.
* `FarTopology.InstantonClosed.exists_pureGauge_of_isSimplyConnected`: gauges on simply connected
  open sets.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix.Norms.L2Operator
open Set Metric Filter InstantonFloer.Closed
open Matrix (specialUnitaryGroup)
open Gauge (mem_lieAlgebra_specialUnitaryGroup_iff)
open Quaternion (toMatrix toMatrixCLM ofMatrixCLM)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- A smooth `SU(2)` connection which is flat at the points of an open set is pure gauge near
each of them. -/
theorem exists_isPrimitiveOn_of_curvature_eq_zero
    (C : Gauge.Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)) {U : Set M} (hU : IsOpen U)
    (hC : ∀ x ∈ U, C.curvature x = 0) {x₀ : M} (hx₀ : x₀ ∈ U) :
    ∃ (V : Set M) (h : M → specialUnitaryGroup (Fin 2) ℂ),
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ Gauge.IsPrimitiveOn C V h := by
  classical
  set φ := extChartAt (𝓡 3) x₀ with hφ
  set O := φ.target ∩ φ.symm ⁻¹' U
  have hO : IsOpen O :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀) hU
  set c := φ x₀
  have hcO : c ∈ O := ⟨mem_extChartAt_target x₀, by
    show φ.symm (φ x₀) ∈ U
    rwa [φ.left_inv (mem_extChartAt_source x₀)]⟩
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hO c hcO
  set α := Gauge.connectionInChart C x₀
  have hs : ContDiffOn ℝ ∞ α φ.target :=
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))
      (F := Matrix (Fin 2) (Fin 2) ℂ) (0 : Fin 1)).symm.contDiff).comp_contDiffOn (C.smooth' x₀)
  have hskew : ∀ z ∈ φ.target, ∀ v, star (α z v) = -α z v := fun z _ v => by
    rw [Gauge.connectionInChart_apply, Manifold.formInChart_apply]
    rw [Matrix.star_eq_conjTranspose]
    exact ((mem_lieAlgebra_specialUnitaryGroup_iff _).1 (C.mem_lieAlgebra' _ _)).1
  have htr : ∀ z ∈ φ.target, ∀ v, (α z v).trace = 0 := fun z _ v => by
    rw [Gauge.connectionInChart_apply, Manifold.formInChart_apply]
    exact ((mem_lieAlgebra_specialUnitaryGroup_iff _).1 (C.mem_lieAlgebra' _ _)).2
  -- the Maurer-Cartan equation in the chart
  have hflat : ∀ z ∈ O, ∀ u v,
      fderiv ℝ α z u v - fderiv ℝ α z v u + (α z u * α z v - α z v * α z u) = 0 := by
    intro z hz u v
    have hz' : φ.target ∈ 𝓝 z := (isOpen_extChartAt_target x₀).mem_nhds hz.1
    have hd : DifferentiableAt ℝ (Manifold.formInChartB (𝓡 3) x₀ C.toFun) z :=
      ((C.smooth' x₀).contDiffAt hz').differentiableAt (by simp)
    have hda : DifferentiableAt ℝ α z := (hs.contDiffAt hz').differentiableAt (by simp)
    have h0 : Manifold.formInChartB (𝓡 3) x₀ C.curvature z = 0 := by
      ext w
      rw [Manifold.formInChart_apply, hC _ hz.2]
      rfl
    unfold Gauge.Connection.curvature at h0
    rw [Manifold.formInChart_add, Pi.add_apply, Manifold.formInChart_extDeriv C.smooth' x₀ hz.1,
      (𝓡 3).range_eq_univ, extDerivWithin_univ] at h0
    have h1 := congrArg (fun β : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ]
      Matrix (Fin 2) (Fin 2) ℂ => β ![u, v]) h0
    refine Eq.trans ?_ (h1.trans rfl)
    congr 1
    · rw [← congrFun (Manifold.extDeriv_self (Manifold.formInChartB (𝓡 3) x₀ C.toFun)) z]
      refine ((Manifold.extDeriv_oneForm_apply hd u v).trans ?_).symm
      have hw : ∀ w, fderiv ℝ (fun y => Manifold.formInChartB (𝓡 3) x₀ C.toFun y ![w]) z =
          (ContinuousLinearMap.apply ℝ _ w).comp (fderiv ℝ α z) := fun w => by
        simp only [← Gauge.connectionInChart_apply]
        exact ((ContinuousLinearMap.apply ℝ _ w).hasFDerivAt.comp z hda.hasFDerivAt).fderiv
      rw [hw v, hw u]
      rfl
    · have k : ∀ w, α z w = C.toFun (φ.symm z)
          ![tangentCoordChange (𝓡 3) x₀ (φ.symm z) (φ.symm z) w] := fun w => by
        rw [Gauge.connectionInChart_apply, Manifold.formInChart_apply]
        congr 1
        funext i
        fin_cases i
        rfl
      rw [k, k]
      refine (Manifold.wedgeOne_apply_one (I := 𝓡 3)
        (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)) C.toFun C.toFun (φ.symm z) _ _
        ).symm.trans ?_
      refine congrArg _ ?_
      funext i
      fin_cases i <;> rfl
  obtain ⟨g, hg, hgd⟩ := Gauge.exists_unitary_primitive (half_lt_self hR)
    (hs.mono fun z hz => (hball hz).1) (fun z hz => hskew z (hball hz).1)
    fun z hz => hflat z (hball hz)
  have hcB : c ∈ ball c (R / 2) := mem_ball_self (half_pos hR)
  have hsub : ball c (R / 2) ⊆ O := (ball_subset_ball (by linarith)).trans hball
  have hdetd : ∀ z ∈ ball c (R / 2),
      HasFDerivAt (fun y => (g y).det) (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) z := fun z hz =>
    Gauge.hasFDerivAt_det_eq_zero (hgd z hz).2.2 (htr z (hsub hz).1)
  have hdet : ∀ z ∈ ball c (R / 2), (g z).det = (g c).det := fun z hz =>
    (convex_ball c (R / 2)).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hdetd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (fderivWithin_of_isOpen isOpen_ball hw).trans (hdetd w hw).fderiv) hz hcB
  have hmem : ∀ z ∈ ball c (R / 2), star (g c) * g z ∈ specialUnitaryGroup (Fin 2) ℂ := by
    intro z hz
    have h1 : g c ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
      Matrix.mem_unitaryGroup_iff.2 (hgd c hcB).1
    refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨mul_mem (Unitary.star_mem h1)
      (Matrix.mem_unitaryGroup_iff.2 (hgd z hz).1), ?_⟩
    rw [Matrix.det_mul, hdet z hz, ← Matrix.det_mul, (hgd c hcB).2.1, Matrix.det_one]
  set V := φ.source ∩ φ ⁻¹' ball c (R / 2)
  have hV : IsOpen V := (continuousOn_extChartAt x₀).isOpen_inter_preimage
    (isOpen_extChartAt_source x₀) isOpen_ball
  set f : M → Matrix (Fin 2) (Fin 2) ℂ := fun x => star (g c) * g (φ x)
  refine ⟨V, fun x => if hx : x ∈ V then ⟨f x, hmem _ hx.2⟩ else 1, hV,
    ⟨mem_extChartAt_source x₀, hcB⟩,
    fun x hx => φ.left_inv hx.1 ▸ (hsub hx.2).2, fun x hx => ?_, fun x hx v => ?_⟩
  all_goals
    have hxc : x ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).source := by
      rw [← extChartAt_source (I := 𝓡 3)]; exact hx.1
    have hev : (fun y => Subtype.val (if hy : y ∈ V then (⟨f y, hmem _ hy.2⟩ :
        specialUnitaryGroup (Fin 2) ℂ) else 1)) =ᶠ[𝓝 x] f := by
      filter_upwards [hV.mem_nhds hx] with y hy
      rw [dif_pos hy]
  · exact (((contDiff_const (c := star (g c))).mul hg).contMDiff.contMDiffAt.comp x
      (contMDiffAt_extChartAt' (I := 𝓡 3) hxc)).congr_of_eventuallyEq hev
  · have hmd := ((HasFDerivAt.const_mul (hgd (φ x) hx.2).2.2 (star (g c))).hasMFDerivAt.comp x
      (mdifferentiableAt_extChartAt hxc).hasMFDerivAt).mfderiv
    have hval : α (φ x) (tangentCoordChange (𝓡 3) x x₀ x v) = C x ![v] := by
      rw [Gauge.connectionInChart_apply, Manifold.formInChart_apply, φ.left_inv hx.1]
      congr 1
      funext k
      fin_cases k
      show tangentCoordChange (𝓡 3) x₀ x x (tangentCoordChange (𝓡 3) x x₀ x v) = v
      exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hx.1⟩,
        mem_extChartAt_source x⟩).trans (tangentCoordChange_self (mem_extChartAt_source x))
    rw [hev.mfderiv_eq, dif_pos hx]
    refine (congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L v)
      hmd).trans ?_
    rw [← hval, Manifold.mfderiv_extChartAt_eq_tangentCoordChange hxc]
    exact (mul_assoc _ _ _).symm

/-- **Gauges near a point of flatness.** -/
theorem exists_pureGauge_nhds {A : Form M} (hA : IsConnection A) {U : Set M} (hU : IsOpen U)
    (hflat : ∀ x ∈ U, ∀ a, starCurvature e A a x = 0) {x₀ : M} (hx₀ : x₀ ∈ U) :
    ∃ (V : Set M) (g : M → ℍ[ℝ]), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ (∀ x, ‖g x‖ = 1) ∧
      (∀ x ∈ V, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g x) ∧
      ∀ x ∈ V, ∀ a, A a x = star (g x) * e.deriv a g x := by
  obtain ⟨V, h, hV, hxV, hVU, hh⟩ := exists_isPrimitiveOn_of_curvature_eq_zero
    (gaugeConnection e hA) hU
    (fun x hx => eq_zero_of_forall_frame_pair (e := e) _ fun a => by
      rw [curvature_gaugeConnection hA, hflat x hx a, map_zero]) hx₀
  have hcm : ∀ x ∈ V, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => ofMatrixCLM (h y : _)) x :=
    fun x hx => ofMatrixCLM.contDiff.contDiffAt.comp_contMDiffAt (hh.contMDiffAt x hx)
  have hn : ∀ x, ‖ofMatrixCLM (h x : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := fun x =>
    Quaternion.norm_ofMatrixCLM (h x).2
  refine ⟨V, fun x => ofMatrixCLM (h x : _), hV, hxV, hVU, hn, hcm, fun x hx a => ?_⟩
  have hne : ofMatrixCLM (h x : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := fun h0 => by
    have := hn x
    simp [h0] at this
  have hd := hh.deriv_eq x hx (e.toFun a x)
  rw [gaugeConnection_apply_frame] at hd
  have hfun : (fun y => toMatrix (ofMatrixCLM (h y : Matrix (Fin 2) (Fin 2) ℂ))) =
      fun y => (h y : Matrix (Fin 2) (Fin 2) ℂ) :=
    funext fun y => Quaternion.toMatrix_ofMatrixCLM (h y).2
  have h1 := deriv_clm_comp e toMatrixCLM ((hcm x hx).mdifferentiableAt (by simp)) a
  have h2 : toMatrix (e.deriv a (fun y => ofMatrixCLM (h y : _)) x) =
      toMatrix (ofMatrixCLM (h x : Matrix (Fin 2) (Fin 2) ℂ) * A a x) := by
    rw [map_mul, Quaternion.toMatrix_ofMatrixCLM (h x).2]
    refine (h1.symm.trans ?_).trans hd
    change Manifold.frameDeriv e.toFun a
      (fun y => toMatrix (ofMatrixCLM (h y : Matrix (Fin 2) (Fin 2) ℂ))) x = _
    rw [hfun]
    rfl
  rw [Quaternion.toMatrix_injective h2, ← mul_assoc, Quaternion.star_mul_self,
    Quaternion.normSq_eq_norm_mul_self, hn x]
  simp

/-- Two gauges of one connection on a connected open set differ by a constant on the left. -/
theorem exists_eq_const_mul_of_pureGauge {A : Form M} (hA : IsConnection A) {U : Set M}
    (hU : IsOpen U) (hc : IsPreconnected U) {g g' : M → ℍ[ℝ]}
    (hn : ∀ x ∈ U, ‖g x‖ = 1) (hn' : ∀ x ∈ U, ‖g' x‖ = 1)
    (hg : ∀ x ∈ U, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g x)
    (hg' : ∀ x ∈ U, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g' x)
    (he : ∀ x ∈ U, ∀ a, A a x = star (g x) * e.deriv a g x)
    (he' : ∀ x ∈ U, ∀ a, A a x = star (g' x) * e.deriv a g' x) :
    ∃ c : ℍ[ℝ], ‖c‖ = 1 ∧ ∀ x ∈ U, g' x = c * g x := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, norm_one, fun x hx => (notMem_empty x hx).elim⟩
  have hone : ∀ q : ℍ[ℝ], ‖q‖ = 1 → q * star q = 1 ∧ star q * q = 1 := fun q hq => by
    rw [Quaternion.self_mul_star, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hq]
    simp
  have hd : ∀ {p : M → ℍ[ℝ]}, (∀ x ∈ U, ‖p x‖ = 1) →
      (∀ x ∈ U, ∀ a, A a x = star (p x) * e.deriv a p x) →
      ∀ x ∈ U, ∀ a, e.deriv a p x = p x * A a x := fun {p} hp hpe x hx a => by
    rw [hpe x hx a, ← mul_assoc, (hone _ (hp x hx)).1, one_mul]
  set r : M → ℍ[ℝ] := fun x => g' x * star (g x)
  have hrd : ∀ x ∈ U, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) r x := fun x hx => by
    obtain ⟨L, hL⟩ := exists_clm_eq_star
    exact (hg' x hx).mul (by
      simpa only [← hL, Function.comp_def] using
        L.differentiableAt.mdifferentiableAt.comp x (hg x hx))
  have hr0 : ∀ x ∈ U, ∀ a, e.deriv a r x = 0 := fun x hx a => by
    rw [deriv_mul_star a (hg' x hx) (hg x hx), hd hn' he' x hx a, hd hn he x hx a, star_mul,
      mul_assoc (g' x), ← mul_add, ← add_mul,
      show star (A a x) = -A a x from Quaternion.star_eq_neg.2 ((hA a).2 x)]
    simp
  have hzero : ∀ x ∈ U, mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) r x = 0 := fun x hx => by
    ext1 v
    rw [show v = ∑ a, e.isFrame.coeff a x v • e.toFun a x from
      (Module.Basis.sum_repr (e.isFrame.toBasisAt (mem_univ x)) v).symm.trans
        (Finset.sum_congr rfl fun a _ => by
          rw [e.isFrame.toBasisAt_coe]
          exact congrArg (· • e.toFun a x)
            (e.isFrame.coeff_apply_of_mem (mem_univ x) (fun _ => v) a).symm), map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [map_smul, show mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) r x (e.toFun a x) = 0 from hr0 x hx a, smul_zero]
  refine ⟨r x₀, by simp [r, hn x₀ hx₀, hn' x₀ hx₀], fun x hx => ?_⟩
  have heq : r x = r x₀ := by
    have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 hc
    have hloc : IsLocallyConstant fun y : U => r y :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun y =>
        continuous_subtype_val.continuousAt.eventually
          (Manifold.eventually_eq_of_mfderiv_eq_zero (I := 𝓡 3) hU hrd hzero y.2)
    exact hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨x₀, hx₀⟩
  rw [← heq, mul_assoc, (hone _ (hn x hx)).2, mul_one]

/-- **Gauges on simply connected open sets.** -/
theorem exists_pureGauge_of_isSimplyConnected {A : Form M} (hA : IsConnection A) {U : Set M}
    (hU : IsOpen U) [SimplyConnectedSpace U] (hflat : ∀ x ∈ U, ∀ a, starCurvature e A a x = 0) :
    ∃ g : M → ℍ[ℝ], (∀ x, ‖g x‖ = 1) ∧ (∀ x ∈ U, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g x) ∧
      ∀ x ∈ U, ∀ a, A a x = star (g x) * e.deriv a g x := by
  classical
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  choose V g hV hxV hVU hn hcm he using fun x : U =>
    exists_pureGauge_nhds (e := e) hA hU hflat x.2
  -- unit quaternions act on the left
  obtain ⟨dev, hdev⟩ := exists_forall_eventually_eq_smul (B := U) (G := unitary ℍ[ℝ]) (Y := ℍ[ℝ])
    (U := fun i => Subtype.val ⁻¹' V i) (f := fun i y => g i y)
    (fun i => (hV i).preimage continuous_subtype_val) (fun x => ⟨x, hxV x⟩)
    (fun i j x hx => by
      obtain ⟨N, hNo, hxN, hNsub, hNc⟩ := PathTransport.exists_isOpen_isPathConnected
        (((hV i).inter (hV j)).mem_nhds (x := (x : M)) hx)
      obtain ⟨c, hc, hcg⟩ := exists_eq_const_mul_of_pureGauge hA hNo hNc.isConnected.isPreconnected
        (fun y _ => hn i y) (fun y _ => hn j y)
        (fun y hy => (hcm i y (hNsub hy).1).mdifferentiableAt (by simp))
        (fun y hy => (hcm j y (hNsub hy).2).mdifferentiableAt (by simp))
        (fun y hy => he i y (hNsub hy).1) (fun y hy => he j y (hNsub hy).2)
      have hcu : c ∈ unitary ℍ[ℝ] := by
        rw [Unitary.mem_iff, Quaternion.self_mul_star, Quaternion.star_mul_self,
          Quaternion.normSq_eq_norm_mul_self, hc]
        simp
      exact ⟨⟨c, hcu⟩, eventually_of_mem
        (continuous_subtype_val.continuousAt.preimage_mem_nhds (hNo.mem_nhds hxN))
        fun y hy => hcg y hy⟩)
    (fun i x _ c hc => Subtype.ext (mul_right_cancel₀ (b := g i x) (fun h => by
      have := hn i x
      simp [h] at this) ((hc.self_of_nhds).trans (one_mul _).symm)))
  let f : M → ℍ[ℝ] := fun y => if hy : y ∈ U then dev ⟨y, hy⟩ else 1
  have hloc : ∀ x : U, ∃ c : ℍ[ℝ], ‖c‖ = 1 ∧ f =ᶠ[𝓝 (x : M)] fun y => c * g x y := fun x => by
    obtain ⟨c, hc⟩ := hdev x x (hxV x)
    have hc1 : ‖(c : ℍ[ℝ])‖ = 1 := CStarRing.norm_coe_unitary c
    refine ⟨c, hc1, ?_⟩
    rw [EventuallyEq, ← hU.isOpenEmbedding_subtypeVal.map_nhds_eq x, eventually_map]
    filter_upwards [hc] with y hy
    simp only [f, dif_pos y.2]
    exact hy
  refine ⟨f, fun x => ?_, fun x hx => ?_, fun x hx a => ?_⟩
  · by_cases hx : x ∈ U
    · obtain ⟨c, hc, h⟩ := hloc ⟨x, hx⟩
      rw [h.self_of_nhds, norm_mul, hc, hn, one_mul]
    · simp [f, hx]
  · obtain ⟨c, -, h⟩ := hloc ⟨x, hx⟩
    exact ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).comp_contMDiffAt
      (contMDiffAt_const.prodMk_space (hcm ⟨x, hx⟩ x (hxV _)))).congr_of_eventuallyEq h
  · obtain ⟨c, hc, h⟩ := hloc ⟨x, hx⟩
    have hd : e.deriv a f x = c * e.deriv a (g ⟨x, hx⟩) x := by
      simp only [OrientedFrame.deriv, Manifold.frameDeriv, h.mfderiv_eq]
      exact Manifold.frameDeriv_clm_apply e.toFun a (ContinuousLinearMap.mul ℝ ℍ[ℝ] c)
        ((hcm ⟨x, hx⟩ x (hxV _)).mdifferentiableAt (by simp))
    rw [hd, h.self_of_nhds, he ⟨x, hx⟩ x (hxV _) a, star_mul, mul_assoc,
      ← mul_assoc (star c), Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hc]
    simp

end FarTopology.InstantonClosed

end
