/-
A spin-c structure read in a chart and an orthonormal frame, as data for the Weitzenböck formula.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.LeviCivitaChart
import Canon.Lemmas.Manifold.SpincFour.SmoothConnection
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.FrameAlgebra
import Canon.Lemmas.Riemannian.OrthonormalLocalFrame
import Canon.Lemmas.Riemannian.Weitzenbock.Frame

/-!
# Orthonormal charts of a spin-c structure

An orthonormal chart consists of a frame of spinors, a preferred chart and an orthonormal frame
of tangent vectors in its coordinates.  With a connection on the determinant line it gives data
`Riemannian.Weitzenbock.DiracFrame` on `ℂ² ⊕ ℂ²`.

## Main definitions

* `Manifold.SpincStructureFour.OrthonormalChart S`: the charts.
* `OrthonormalChart.diracFrame`: the data read in the chart.

## Main results

* `OrthonormalChart.exists_mem`: every point of every frame has such a chart.
* `OrthonormalChart.fderiv_cliffMatrix`: Clifford multiplication is parallel in the chart.
* `OrthonormalChart.contDiffOn_spinPair`: the spin connection is smooth.
* `OrthonormalChart.isDiracFrame`: the data satisfy the hypotheses of the Weitzenböck formula.
-/

open Bundle Matrix Module Set Filter
open scoped Manifold ContDiff Matrix Topology

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxSynthPendingDepth 3

namespace Manifold.SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M}

/-- A chart inside the domain of a spinor frame with an orthonormal frame in its coordinates. -/
structure OrthonormalChart (S : SpincStructureFour g o) where
  /-- The spinor frame. -/
  index : S.Index
  /-- The centre of the chart. -/
  center : M
  /-- The domain in coordinates. -/
  domain : Set (EuclideanSpace ℝ (Fin 4))
  /-- The domain is open. -/
  isOpen : IsOpen domain
  /-- It lies in the chart and over the spinor frame. -/
  subset : domain ⊆ (chartAt (EuclideanSpace ℝ (Fin 4)) center).target ∩
    (chartAt (EuclideanSpace ℝ (Fin 4)) center).symm ⁻¹' S.baseSet index
  /-- The frame. -/
  frame : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)
  /-- The frame is smooth. -/
  contDiffOn_frame : ∀ a, ContDiffOn ℝ ∞ (frame a) domain
  /-- The frame is orthonormal. -/
  orthonormal : ∀ z ∈ domain, ∀ a b,
    leviCivita.chartMetric g center z (frame a z) (frame b z) = if a = b then 1 else 0

namespace OrthonormalChart

variable {S : SpincStructureFour g o} (C : OrthonormalChart S) (A : DeterminantConnection S)

/-- The point with given coordinates. -/
def point (z : EuclideanSpace ℝ (Fin 4)) : M :=
  (chartAt (EuclideanSpace ℝ (Fin 4)) C.center).symm z

/-- The tangent vector of the frame at the point with given coordinates. -/
def tangent (a : Fin 4) (z : EuclideanSpace ℝ (Fin 4)) : TangentSpace (𝓡 4) (C.point z) :=
  (tangentCoordChange (𝓡 4) C.center (C.point z) (C.point z) (C.frame a z) :
    EuclideanSpace ℝ (Fin 4))

/-- The field of tangent vectors given by a member of the frame. -/
def field (a : Fin 4) (y : M) : TangentSpace (𝓡 4) y :=
  (tangentCoordChange (𝓡 4) C.center y y
    (C.frame a (chartAt (EuclideanSpace ℝ (Fin 4)) C.center y)) : EuclideanSpace ℝ (Fin 4))

/-- Clifford multiplication by the frame. -/
def cliffMatrix (a : Fin 4) (z : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 2) (Fin 2) ℂ :=
  S.clifford C.index (C.point z) (C.tangent a z)

/-- The covariant derivative `∇_a e_b` in coordinates. -/
def covariant (a b : Fin 4) (z : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  fderiv ℝ (C.frame b) z (C.frame a z) +
    Riemannian.christoffel (leviCivita.chartMetric g C.center) z (C.frame a z) (C.frame b z)

/-- The connection coefficients `⟨∇_a e_b, e_c⟩`. -/
def coeff (a b c : Fin 4) (z : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  leviCivita.chartMetric g C.center z (C.covariant a b z) (C.frame c z)

/-- The matrices of the spin connection on both kinds of spinors, along the frame. -/
def spinPair (a : Fin 4) (z : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ :=
  ((A.spinConnection C.index (C.point z)).1 (C.tangent a z),
    (A.spinConnection C.index (C.point z)).2 (C.tangent a z))

/-- The connection form of the determinant line along the frame. -/
def lineForm (a : Fin 4) (z : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  formInChartB (𝓡 4) C.center (A.form C.index) z ![C.frame a z]

/-- The data of the Weitzenböck formula in the chart. -/
def diracFrame : Riemannian.Weitzenbock.DiracFrame (Fin 4) (EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace ℂ (Fin 2 ⊕ Fin 2)) where
  domain := C.domain
  vec := C.frame
  coeff := C.coeff
  cliff a z := SpincFour.matrixOp (cliffordBlock (C.cliffMatrix a z))
  conn a z := SpincFour.matrixOp
    (fromBlocks (C.spinPair A a z).1 0 0 (C.spinPair A a z).2)

variable {C} {z : EuclideanSpace ℝ (Fin 4)}

/-- The coordinates lie in the image of the chart. -/
theorem mem_target (hz : z ∈ C.domain) :
    z ∈ (chartAt (EuclideanSpace ℝ (Fin 4)) C.center).target :=
  (C.subset hz).1

/-- The point lies in the domain of the spinor frame. -/
theorem point_mem_baseSet (hz : z ∈ C.domain) : C.point z ∈ S.baseSet C.index :=
  (C.subset hz).2

/-- The point lies in the domain of the chart. -/
theorem point_mem_source (hz : z ∈ C.domain) :
    C.point z ∈ (chartAt (EuclideanSpace ℝ (Fin 4)) C.center).source :=
  (chartAt (EuclideanSpace ℝ (Fin 4)) C.center).map_target (mem_target hz)

/-- The coordinates of the point. -/
theorem chartAt_point (hz : z ∈ C.domain) :
    chartAt (EuclideanSpace ℝ (Fin 4)) C.center (C.point z) = z :=
  (chartAt (EuclideanSpace ℝ (Fin 4)) C.center).right_inv (mem_target hz)

/-- A tangent vector given by coordinates in the chart has those coordinates. -/
theorem coordChange_point (hz : z ∈ C.domain) (v : EuclideanSpace ℝ (Fin 4)) :
    tangentCoordChange (𝓡 4) (C.point z) C.center (C.point z)
      (tangentCoordChange (𝓡 4) C.center (C.point z) (C.point z) v) = v := by
  have hs : C.point z ∈ (extChartAt (𝓡 4) C.center).source := by
    rw [extChartAt_source]; exact point_mem_source hz
  exact (tangentCoordChange_comp ⟨⟨hs, mem_extChartAt_source _⟩, hs⟩).trans
    (tangentCoordChange_self hs)

/-- The tangent vectors are orthonormal. -/
theorem inner_tangent (hz : z ∈ C.domain) (a b : Fin 4) :
    g.inner (C.point z) (C.tangent a z) (C.tangent b z) = if a = b then 1 else 0 :=
  C.orthonormal z hz a b

/-- The Clifford matrices satisfy the relations. -/
theorem isUnitaryClifford (hz : z ∈ C.domain) :
    IsUnitaryClifford fun a => C.cliffMatrix a z := fun a b => by
  show (S.clifford C.index (C.point z) (C.tangent a z))ᴴ *
      S.clifford C.index (C.point z) (C.tangent b z) +
    (S.clifford C.index (C.point z) (C.tangent b z))ᴴ *
      S.clifford C.index (C.point z) (C.tangent a z) = _
  rw [S.conjTranspose_clifford_mul_add (point_mem_baseSet hz), inner_tangent hz a b]
  split_ifs
  · ext r s; by_cases h : r = s <;> simp [h, Matrix.ofNat_apply]
  · simp

/-- The field of a member of the frame is smooth. -/
theorem contMDiffAt_field (hz : z ∈ C.domain) (a : Fin 4) :
    ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y, C.field a y⟩ : TangentBundle (𝓡 4) M)) (C.point z) := by
  refine ((trivializationAt (EuclideanSpace ℝ (Fin 4))
    (TangentSpace (𝓡 4)) C.center).contMDiffAt_section_iff (IB := 𝓡 4) (n := ∞)
      (s := C.field a) (point_mem_source hz)).2 ?_
  have hc : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (chartAt (EuclideanSpace ℝ (Fin 4)) C.center) (C.point z) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas C.center)
      (point_mem_source hz)
  have hf : ContDiffAt ℝ ∞ (C.frame a) (chartAt (EuclideanSpace ℝ (Fin 4)) C.center (C.point z)) := by
    rw [chartAt_point hz]
    exact (C.contDiffOn_frame a).contDiffAt (C.isOpen.mem_nhds hz)
  refine (hf.contMDiffAt.comp (C.point z) hc).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (EuclideanSpace ℝ (Fin 4)) C.center).open_source.mem_nhds
    (point_mem_source hz)] with y hy
  have hs : y ∈ (extChartAt (𝓡 4) C.center).source := by rw [extChartAt_source]; exact hy
  exact (tangentCoordChange_comp ⟨⟨hs, mem_extChartAt_source y⟩, hs⟩).trans
    (tangentCoordChange_self hs)

/-- The field takes the values of the frame. -/
theorem field_point (hz : z ∈ C.domain) (a : Fin 4) : C.field a (C.point z) = C.tangent a z := by
  rw [field, chartAt_point hz]
  rfl

/-- The entries of the Clifford matrices are smooth. -/
theorem contDiffOn_cliffMatrix (a : Fin 4) :
    ContDiffOn ℝ ∞ (fun z r s => C.cliffMatrix a z r s) C.domain := by
  refine contDiffOn_pi.2 fun r => contDiffOn_pi.2 fun s => fun z hz => ?_
  refine ContDiffAt.contDiffWithinAt ?_
  have h := (S.contMDiffAt_clifford_apply (point_mem_baseSet hz) (contMDiffAt_field hz a) r s)
  have hs : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (chartAt (EuclideanSpace ℝ (Fin 4)) C.center).symm z :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas C.center)).contMDiffAt
      ((chartAt (EuclideanSpace ℝ (Fin 4)) C.center).open_target.mem_nhds (mem_target hz))
  refine (contMDiffAt_iff_contDiffAt.1 (h.comp z hs)).congr_of_eventuallyEq ?_
  filter_upwards [C.isOpen.mem_nhds hz] with w hw
  show S.clifford C.index (C.point w) (C.tangent a w) r s =
    S.clifford C.index (C.point w) (C.field a (C.point w)) r s
  rw [field_point hw]

/-- A vector is the sum of its components in the frame. -/
theorem eq_sum_frame (hz : z ∈ C.domain) (v : EuclideanSpace ℝ (Fin 4)) :
    v = ∑ c, leviCivita.chartMetric g C.center z v (C.frame c z) • C.frame c z := by
  set G := leviCivita.chartMetric g C.center z
  set d := v - ∑ c, G v (C.frame c z) • C.frame c z
  have hd : ∀ b, G d (C.frame b z) = 0 := fun b => by
    simp [d, map_sub, map_sum, C.orthonormal z hz, G]
  have hli := linearIndependent_frame hz
  have hspan : Submodule.span ℝ (Set.range fun c => C.frame c z) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp)
  have hall : G d = 0 := by
    refine ContinuousLinearMap.coe_inj.1 (LinearMap.ext_on hspan ?_)
    rintro _ ⟨b, rfl⟩
    exact hd b
  by_contra hne
  have hpos := (leviCivita.isMetricOn_chartMetric g C.center).pos z (mem_target hz) d
    (sub_ne_zero.2 hne)
  change 0 < G d d at hpos
  rw [hall] at hpos
  simp at hpos
where
  /-- Orthonormal vectors are independent. -/
  linearIndependent_frame (hz : z ∈ C.domain) : LinearIndependent ℝ fun c => C.frame c z := by
    refine Fintype.linearIndependent_iff.2 fun k hk b => ?_
    have h := congrArg (fun w => leviCivita.chartMetric g C.center z w (C.frame b z)) hk
    simpa [map_sum, C.orthonormal z hz] using h

/-- The connection coefficients are skew. -/
theorem coeff_skew (hz : z ∈ C.domain) (a b c : Fin 4) :
    C.coeff a b c z = -C.coeff a c b z := by
  set G := leviCivita.chartMetric g C.center
  have hM := leviCivita.isMetricOn_chartMetric g C.center
  have hG := (hM.contDiffAt (mem_target hz)).differentiableAt (by simp)
  have hd : ∀ e, DifferentiableAt ℝ (C.frame e) z := fun e =>
    ((C.contDiffOn_frame e).contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hev : (fun w => G w (C.frame b w) (C.frame c w)) =ᶠ[𝓝 z]
      fun _ => if b = c then (1 : ℝ) else 0 :=
    eventually_of_mem (C.isOpen.mem_nhds hz) fun w hw => C.orthonormal w hw b c
  have h := congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ => L (C.frame a z)) hev.fderiv_eq
  rw [fderiv_clm_apply (hG.clm_apply (hd b)) (hd c), fderiv_clm_apply hG (hd b),
    fderiv_fun_const] at h
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Pi.zero_apply, _root_.zero_apply,
    Riemannian.fderiv_eq_christoffel hM.symm (hM.isInvertible (mem_target hz))] at h
  simp only [coeff, covariant, map_add, _root_.add_apply]
  rw [hM.symm z (fderiv ℝ (C.frame c) z (C.frame a z)) (C.frame b z),
    hM.symm z (Riemannian.christoffel G z (C.frame a z) (C.frame c z)) (C.frame b z)]
  linarith

/-- The connection has no torsion. -/
theorem torsion_free (hz : z ∈ C.domain) (a b : Fin 4) :
    fderiv ℝ (C.frame b) z (C.frame a z) - fderiv ℝ (C.frame a) z (C.frame b z) =
      ∑ c, (C.coeff a b c z - C.coeff b a c z) • C.frame c z := by
  simp only [sub_smul, Finset.sum_sub_distrib, coeff, ← eq_sum_frame hz, covariant]
  rw [Riemannian.christoffel_comm (leviCivita.isMetricOn_chartMetric g C.center).symm z
    (C.frame a z) (C.frame b z)]
  abel

/-- The connection coefficients are smooth. -/
theorem contDiffOn_coeff (a b c : Fin 4) : ContDiffOn ℝ ∞ (C.coeff a b c) C.domain := by
  have hM := leviCivita.isMetricOn_chartMetric g C.center
  have hsub : C.domain ⊆ (chartAt (EuclideanSpace ℝ (Fin 4)) C.center).target :=
    fun _ hw => mem_target hw
  have hcov : ContDiffOn ℝ ∞ (C.covariant a b) C.domain :=
    (((C.contDiffOn_frame b).fderiv_of_isOpen C.isOpen (by simp)).clm_apply
      (C.contDiffOn_frame a)).add
      ((((hM.contDiffOn_christoffelCLM).mono hsub).clm_apply (C.contDiffOn_frame a)).clm_apply
        (C.contDiffOn_frame b) |>.congr fun w _ => by simp)
  exact (((hM.contDiffOn).mono hsub).clm_apply hcov).clm_apply (C.contDiffOn_frame c)

/-- The covariant derivative of a field of the frame along the frame. -/
theorem leviCivita_field (hz : z ∈ C.domain) (a b : Fin 4) :
    leviCivita g (C.field b) (C.point z) (C.tangent a z) =
      ∑ c, C.coeff a b c z • C.tangent c z := by
  set x := C.point z
  have hA := leviCivita.chartField_apply_leviCivita (g := g) (point_mem_source hz)
    (contMDiffAt_field hz b) (C.tangent a z)
  have hcf : leviCivita.chartField (C.field b) C.center =ᶠ[𝓝 z] C.frame b := by
    filter_upwards [C.isOpen.mem_nhds hz] with w hw
    show tangentCoordChange (𝓡 4) ((extChartAt (𝓡 4) C.center).symm w) C.center
      ((extChartAt (𝓡 4) C.center).symm w) (C.field b (C.point w)) = _
    rw [field_point hw]
    exact coordChange_point hw _
  have hv : ∀ e, tangentCoordChange (𝓡 4) x C.center x (C.tangent e z) = C.frame e z :=
    fun e => coordChange_point hz _
  rw [chartAt_point hz, field_point hz, hv, hv, hcf.fderiv_eq] at hA
  change _ = C.covariant a b z at hA
  have hs : x ∈ (extChartAt (𝓡 4) C.center).source := by
    rw [extChartAt_source]; exact point_mem_source hz
  refine (((tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hs⟩,
    mem_extChartAt_source x⟩).trans (tangentCoordChange_self
      (mem_extChartAt_source x))).symm.trans ?_)
  rw [hA]
  conv_lhs => rw [eq_sum_frame hz (C.covariant a b z)]
  rw [map_sum]
  exact Finset.sum_congr rfl fun c _ => ContinuousLinearMap.map_smul _ _ _

/-- A function differentiated along the frame is its reading differentiated along the fields. -/
theorem mfderiv_tangent {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {h : M → G}
    (hz : z ∈ C.domain) (hh : ContMDiffAt (𝓡 4) 𝓘(ℝ, G) ∞ h (C.point z)) (a : Fin 4) :
    (show G from mfderiv (𝓡 4) 𝓘(ℝ, G) h (C.point z) (C.tangent a z)) =
      fderiv ℝ (h ∘ C.point) z (C.frame a z) := by
  have hφ : MDifferentiableAt (𝓡 4) (𝓡 4) C.point z :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas C.center
      (n := ∞))).contMDiffAt ((chartAt (EuclideanSpace ℝ (Fin 4)) C.center).open_target.mem_nhds
        (mem_target hz))).mdifferentiableAt (by simp)
  rw [← mfderiv_eq_fderiv, mfderiv_comp z (hh.mdifferentiableAt (by simp)) hφ]
  refine congrArg (fun v => (show G from mfderiv (𝓡 4) 𝓘(ℝ, G) h (C.point z) v)) ?_
  have hd := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 4) (point_mem_source hz)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hd
  have he : extChartAt (𝓡 4) C.center (C.point z) = z := chartAt_point hz
  rw [he] at hd
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) =>
    L (C.frame a z)) hd).symm

/-- **Clifford multiplication is parallel**, read in the chart. -/
theorem fderiv_cliffMatrix (hz : z ∈ C.domain) (a b : Fin 4) :
    Matrix.of (fderiv ℝ (fun w r s => C.cliffMatrix b w r s) z (C.frame a z)) +
      ((C.spinPair A a z).2 * C.cliffMatrix b z - C.cliffMatrix b z * (C.spinPair A a z).1) =
      ∑ c, C.coeff a b c z • C.cliffMatrix c z := by
  set x := C.point z with hx
  have hsc := A.isSpinConnectionAt_spinConnection (point_mem_baseSet hz)
  have hY := contMDiffAt_field hz b
  have hd := ((contDiffOn_cliffMatrix (C := C) b).contDiffAt
    (C.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hlc : S.clifford C.index x (leviCivita g (C.field b) x (C.tangent a z)) =
      ∑ c, C.coeff a b c z • C.cliffMatrix c z := by
    rw [leviCivita_field hz, map_sum]
    exact Finset.sum_congr rfl fun c _ => LinearMap.map_smul (S.clifford C.index x) _ _
  ext r s
  have h := hsc.2 (C.field b) hY (C.tangent a z) r s
  rw [field_point hz, hlc] at h
  rw [← h, Matrix.add_apply]
  refine congrArg (· + _) ?_
  refine Eq.trans ?_ (mfderiv_tangent hz
    (S.contMDiffAt_clifford_apply (point_mem_baseSet hz) hY r s) a).symm
  rw [Matrix.of_apply, ← fderiv_apply_apply hd r s]
  refine congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ => L (C.frame a z)) ?_
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [C.isOpen.mem_nhds hz] with w hw
  rw [Function.comp_apply, field_point hw]
  rfl
where
  /-- The derivative of an entry is the entry of the derivative. -/
  fderiv_apply_apply {Φ : EuclideanSpace ℝ (Fin 4) → Fin 2 → Fin 2 → ℂ}
      {z : EuclideanSpace ℝ (Fin 4)} {v : EuclideanSpace ℝ (Fin 4)}
      (hd : DifferentiableAt ℝ Φ z) (r s : Fin 2) :
      fderiv ℝ (fun w => Φ w r s) z v = fderiv ℝ Φ z v r s := by
    rw [fderiv_apply (differentiableAt_pi.1 hd r) s, fderiv_apply hd r]
    rfl

/-- The trace of the spin connection on positive spinors is the connection form. -/
theorem trace_spinPair (hz : z ∈ C.domain) (a : Fin 4) :
    (C.spinPair A a z).1.trace = Complex.I * (C.lineForm A a z : ℂ) := by
  rw [spinPair, (((A.isSpinConnectionAt_spinConnection (point_mem_baseSet hz)).1) _).2.2,
    lineForm]
  refine congrArg (fun r : ℝ => Complex.I * (r : ℂ)) ?_
  exact congrArg (A.form C.index (C.point z)) (funext fun k => by fin_cases k; rfl)

/-- The connection form along the frame is smooth. -/
theorem contDiffOn_lineForm (a : Fin 4) : ContDiffOn ℝ ∞ (C.lineForm A a) C.domain := by
  have h : ContDiffOn ℝ ∞ (formInChartB (𝓡 4) C.center (A.form C.index)) C.domain :=
    (A.contDiffOn_form C.index C.center).mono fun w hw => by
      simp only [mem_inter_iff, extChartAt_coe_symm, extChartAt_target, mem_preimage,
        modelWithCornersSelf_coe_symm, modelWithCornersSelf_coe, range_id, inter_univ,
        preimage_id_eq, id_eq, Function.comp_apply]
      exact C.subset hw
  let e := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin 4)) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv
  refine ((e.symm.contDiff.comp_contDiffOn h).clm_apply (C.contDiffOn_frame a)).congr
    fun w _ => ?_
  show formInChartB (𝓡 4) C.center (A.form C.index) w ![C.frame a w] = _
  have he := congrArg (fun η : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ => η ![C.frame a w])
    (e.apply_symm_apply (formInChartB (𝓡 4) C.center (A.form C.index) w))
  exact he.symm

/-- **The spin connection is smooth.** -/
theorem contDiffOn_spinPair (a : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => ((fun r s => (C.spinPair A a z).1 r s),
      (fun r s => (C.spinPair A a z).2 r s))) C.domain := by
  intro z₀ hz₀
  refine ContDiffAt.contDiffWithinAt ?_
  let eqs : (Fin 4 → Fin 2 → Fin 2 → ℂ) → ((Fin 2 → Fin 2 → ℂ) × (Fin 2 → Fin 2 → ℂ)) →ₗ[ℝ]
      (Fin 4 → Fin 2 → Fin 2 → ℂ) × ℂ := fun P =>
    { toFun := fun X => (fun b r s =>
        (Matrix.of X.2 * Matrix.of (P b) - Matrix.of (P b) * Matrix.of X.1) r s,
        (Matrix.of X.1).trace)
      map_add' := fun X Y => by
        ext <;> simp [← Matrix.of_add_of, Matrix.mul_add, Matrix.add_mul, Matrix.trace] <;> ring
      map_smul' := fun c X => by
        refine Prod.ext (funext fun b => funext fun r => funext fun s => ?_) ?_
        · simp [← Matrix.smul_of, mul_sub, Matrix.mul_apply]
          ring
        · simp [← Matrix.smul_of, Matrix.trace] }
  let L : EuclideanSpace ℝ (Fin 4) → ((Fin 2 → Fin 2 → ℂ) × (Fin 2 → Fin 2 → ℂ)) →L[ℝ]
      (Fin 4 → Fin 2 → Fin 2 → ℂ) × ℂ :=
    fun z => LinearMap.toContinuousLinearMap (eqs fun b r s => C.cliffMatrix b z r s)
  let rhs : EuclideanSpace ℝ (Fin 4) → (Fin 4 → Fin 2 → Fin 2 → ℂ) × ℂ := fun z =>
    (fun b r s => (∑ c, C.coeff a b c z • C.cliffMatrix c z r s) -
      fderiv ℝ (fun w r s => C.cliffMatrix b w r s) z (C.frame a z) r s,
      Complex.I * (C.lineForm A a z : ℂ))
  have hP : ∀ b r s, ContDiffAt ℝ ∞ (fun z => C.cliffMatrix b z r s) z₀ := fun b r s =>
    contDiffAt_pi.1 (contDiffAt_pi.1
      ((contDiffOn_cliffMatrix b).contDiffAt (C.isOpen.mem_nhds hz₀)) r) s
  have hL : ContDiffAt ℝ ∞ L z₀ := by
    refine Riemannian.contDiffAt_clm_apply fun X => ?_
    refine ContDiffAt.prodMk (contDiffAt_pi.2 fun b => contDiffAt_pi.2 fun r =>
      contDiffAt_pi.2 fun s => ?_) contDiffAt_const
    simp only [Matrix.sub_apply, Matrix.mul_apply,
      Matrix.of_apply]
    exact (ContDiffAt.sum fun k _ => contDiffAt_const.mul (hP b k s)).sub
      (ContDiffAt.sum fun k _ => (hP b r k).mul contDiffAt_const)
  have hr : ContDiffAt ℝ ∞ rhs z₀ := by
    refine ContDiffAt.prodMk (contDiffAt_pi.2 fun b => contDiffAt_pi.2 fun r =>
      contDiffAt_pi.2 fun s => ContDiffAt.sub (ContDiffAt.sum fun c _ =>
        ((contDiffOn_coeff a b c).contDiffAt (C.isOpen.mem_nhds hz₀)).smul (hP c r s)) ?_)
      (contDiffAt_const.mul ((Complex.ofRealCLM.contDiff.contDiffAt).comp z₀
        ((contDiffOn_lineForm A a).contDiffAt (C.isOpen.mem_nhds hz₀))))
    exact contDiffAt_pi.1 (contDiffAt_pi.1
      ((((contDiffOn_cliffMatrix b).fderiv_of_isOpen C.isOpen (by simp)).clm_apply
        (C.contDiffOn_frame a)).contDiffAt (C.isOpen.mem_nhds hz₀)) r) s
  refine ContDiffAt.of_apply_eq hL hr ?_ ?_
  · refine (injective_iff_map_eq_zero _).2 fun X hX => ?_
    have h1 : ∀ b, Matrix.of X.2 * C.cliffMatrix b z₀ = C.cliffMatrix b z₀ * Matrix.of X.1 :=
      fun b => sub_eq_zero.1 (Matrix.ext fun r s => congrFun (congrFun
        (congrFun (congrArg Prod.fst hX) b) r) s)
    obtain ⟨e1, e2⟩ := (isUnitaryClifford hz₀).eq_zero_of_intertwine h1 (congrArg Prod.snd hX)
    exact Prod.ext e1 e2
  · filter_upwards [C.isOpen.mem_nhds hz₀] with z hz
    refine Prod.ext (funext fun b => funext fun r => funext fun s => ?_) (trace_spinPair A hz a)
    have h := congrFun (congrFun (fderiv_cliffMatrix A hz a b) r) s
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply] at h
    exact eq_sub_of_add_eq' h

/-- Block diagonal matrices of smooth families are smooth. -/
private theorem contDiffOn_blockDiag {f : EuclideanSpace ℝ (Fin 4) →
    (Fin 2 → Fin 2 → ℂ) × (Fin 2 → Fin 2 → ℂ)} {U : Set (EuclideanSpace ℝ (Fin 4))}
    (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun w r s => fromBlocks (Matrix.of (f w).1) 0 0 (Matrix.of (f w).2) r s)
      U := by
  refine contDiffOn_pi.2 fun r => contDiffOn_pi.2 fun s => ?_
  rcases r with r | r <;> rcases s with s | s <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.of_apply]
  · exact contDiffOn_pi.1 (contDiffOn_pi.1 hf.fst r) s
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_pi.1 (contDiffOn_pi.1 hf.snd r) s

/-- The block of a Clifford matrix, linear in its entries. -/
private def blockCLM : (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun P r s => cliffordBlock (Matrix.of P) r s
      map_add' := fun P Q => by
        funext r s; rcases r with r | r <;> rcases s with s | s <;> (simp [cliffordBlock]; try ring)
      map_smul' := fun c P => by
        funext r s; rcases r with r | r <;> rcases s with s | s <;> simp [cliffordBlock] }

/-- Clifford blocks of smooth families are smooth. -/
private theorem contDiffOn_block {f : EuclideanSpace ℝ (Fin 4) → Fin 2 → Fin 2 → ℂ}
    {U : Set (EuclideanSpace ℝ (Fin 4))} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun w => blockCLM (f w)) U :=
  blockCLM.contDiff.comp_contDiffOn hf

/-- A sum of block matrices is the block matrix of the sums. -/
private theorem sum_fromBlocks {P Q R T : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ} :
    ∑ c, fromBlocks (P c) (Q c) (R c) (T c) =
      fromBlocks (∑ c, P c) (∑ c, Q c) (∑ c, R c) (∑ c, T c) := by
  ext r s
  rcases r with r | r <;> rcases s with s | s <;> simp [Matrix.sum_apply]

/-- **The data read in the chart satisfy the hypotheses of the Weitzenböck formula.** -/
theorem isDiracFrame : Riemannian.Weitzenbock.IsDiracFrame (C.diracFrame A) where
  isOpen := C.isOpen
  contDiffOn_vec a := (C.contDiffOn_frame a).of_le (WithTop.coe_le_coe.2 le_top)
  contDiffOn_coeff a b c := (contDiffOn_coeff a b c).of_le (WithTop.coe_le_coe.2 le_top)
  contDiffOn_conn a := by
    have h := contDiffOn_spinPair (C := C) A a
    refine ((SpincFour.entriesOp.contDiff.comp_contDiffOn
      (contDiffOn_blockDiag h)).of_le (WithTop.coe_le_coe.2 le_top)).congr fun w _ => ?_
    rfl
  contDiffOn_cliff a := by
    refine ((SpincFour.entriesOp.contDiff.comp_contDiffOn
      (contDiffOn_block (contDiffOn_cliffMatrix a))).of_le (WithTop.coe_le_coe.2 le_top)).congr
        fun w _ => ?_
    rfl
  independent z hz := eq_sum_frame.linearIndependent_frame hz
  coeff_skew a b c z hz := coeff_skew hz a b c
  torsion_free a b z hz := torsion_free hz a b
  clifford z hz := (isUnitaryClifford hz).isClifford
  conn_skew a z hz u v := by
    refine SpincFour.inner_matrixOp_of_skew ?_ u v
    have h := (A.isSpinConnectionAt_spinConnection (point_mem_baseSet hz)).1 (C.tangent a z)
    simp [spinPair, fromBlocks_conjTranspose, fromBlocks_neg, h.1, h.2.1]
  compatible a b z hz := by
    have h := fderiv_cliffMatrix A hz a b
    have hskew := (A.isSpinConnectionAt_spinConnection (point_mem_baseSet hz)).1 (C.tangent a z)
    have hd := ((contDiffOn_cliffMatrix (C := C) b).contDiffAt
      (C.isOpen.mem_nhds hz)).differentiableAt (by simp)
    set D := Matrix.of (fderiv ℝ (fun w r s => C.cliffMatrix b w r s) z (C.frame a z))
    have hdv : (C.diracFrame A).dv a ((C.diracFrame A).cliff b) z =
        SpincFour.matrixOp (cliffordBlock D) := by
      have hfun : (C.diracFrame A).cliff b =
          fun w => SpincFour.entriesOp (blockCLM (fun r s => C.cliffMatrix b w r s)) := rfl
      rw [Riemannian.Weitzenbock.DiracFrame.dv, hfun]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] _ => L (C.frame a z))
        ((SpincFour.entriesOp.comp blockCLM).hasFDerivAt.comp z hd.hasFDerivAt).fderiv
    rw [hdv]
    simp only [diracFrame, ← map_mul, ← map_sub, ← map_add, ← map_smul, ← map_sum]
    refine congrArg SpincFour.matrixOp ?_
    have hT := congrArg conjTranspose h
    simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_mul, conjTranspose_sum,
      conjTranspose_smul, star_trivial] at hT
    simp only [spinPair] at h hT ⊢
    rw [hskew.1, hskew.2.1] at hT
    simp only [cliffordBlock, fromBlocks_multiply, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg,
      fromBlocks_smul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_zero]
    rw [sum_fromBlocks]
    simp only [Finset.sum_neg_distrib, smul_neg, smul_zero, Finset.sum_const_zero]
    refine congrArg₂ (fun X Y => fromBlocks 0 X Y 0) ?_ ?_
    · rw [← hT]
      simp only [Matrix.mul_neg, Matrix.neg_mul]
      abel
    · rw [← h]
      abel

/-- Every point of the domain of a spinor frame lies in an orthonormal chart of that frame, with
any given centre whose chart contains the point. -/
theorem exists_mem (S : SpincStructureFour g o) {i : S.Index} {x p : M} (hx : x ∈ S.baseSet i)
    (hp : x ∈ (chartAt (EuclideanSpace ℝ (Fin 4)) p).source) :
    ∃ C : OrthonormalChart S, C.index = i ∧ C.center = p ∧
      chartAt (EuclideanSpace ℝ (Fin 4)) p x ∈ C.domain := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : M => TangentSpace (𝓡 4) x) := ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  set e := chartAt (EuclideanSpace ℝ (Fin 4)) p
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let s : Fin 4 → (y : M) → TangentSpace (𝓡 4) y := fun a => chartExtend p (b a)
  have hcoord : ∀ y ∈ e.source, ∀ v : EuclideanSpace ℝ (Fin 4),
      tangentCoordChange (𝓡 4) y p y (tangentCoordChange (𝓡 4) p y y v) = v := fun y hy v => by
    have hs : y ∈ (extChartAt (𝓡 4) p).source := by rw [extChartAt_source]; exact hy
    exact (tangentCoordChange_comp ⟨⟨hs, mem_extChartAt_source _⟩, hs⟩).trans
      (tangentCoordChange_self hs)
  have hli : ∀ y ∈ e.source, LinearIndependent ℝ fun a => s a y := fun y hy => by
    have := b.linearIndependent.map' (tangentCoordChange (𝓡 4) p y y).toLinearMap
      (LinearMap.ker_eq_bot.2 fun u v huv => by
        rw [← hcoord y hy u, ← hcoord y hy v]
        exact congrArg _ huv)
    exact this
  have hgs := fun a => contMDiffOn_gramSchmidtNormed (I := 𝓡 4) (n := ∞)
    (F := EuclideanSpace ℝ (Fin 4)) (V := fun y : M => TangentSpace (𝓡 4) y)
    (s := s) (fun a => contMDiffOn_chartExtend p (b a)) hli a
  let Y : Fin 4 → (y : M) → TangentSpace (𝓡 4) y := fun a y =>
    InnerProductSpace.gramSchmidtNormed ℝ (fun c => s c y) a
  refine ⟨{
    index := i
    center := p
    domain := e.target ∩ e.symm ⁻¹' S.baseSet i
    isOpen := e.isOpen_inter_preimage_symm (S.isOpen_baseSet i)
    subset := fun z hz => hz
    frame := fun a => leviCivita.chartField (Y a) p
    contDiffOn_frame := fun a z hz => ?_
    orthonormal := fun z hz a c => ?_ }, rfl, rfl, e.map_source hp, ?_⟩
  · have h := leviCivita.contDiffAt_chartField (p := p) (e.map_target hz.1)
      ((hgs a).contMDiffAt (e.open_source.mem_nhds (e.map_target hz.1)))
    rw [e.right_inv hz.1] at h
    exact h.contDiffWithinAt
  · have hy := e.map_target hz.1
    have key : ∀ d, tangentCoordChange (𝓡 4) p (e.symm z) (e.symm z)
        (leviCivita.chartField (Y d) p z) = Y d (e.symm z) := fun d => by
      have hs : e.symm z ∈ (extChartAt (𝓡 4) p).source := by rw [extChartAt_source]; exact hy
      exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hs⟩, mem_extChartAt_source _⟩).trans
        (tangentCoordChange_self (mem_extChartAt_source _))
    show g.inner (e.symm z) (tangentCoordChange (𝓡 4) p (e.symm z) (e.symm z) _)
      (tangentCoordChange (𝓡 4) p (e.symm z) (e.symm z) _) = _
    rw [key, key]
    exact (orthonormal_iff_ite.1
      (InnerProductSpace.gramSchmidtNormed_orthonormal (hli _ hy))) a c
  · show e.symm (e x) ∈ S.baseSet i
    rwa [e.left_inv hp]

end OrthonormalChart

end Manifold.SpincStructureFour
