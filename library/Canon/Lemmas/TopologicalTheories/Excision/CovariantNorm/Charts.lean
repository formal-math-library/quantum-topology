/-
The length of the covariant derivatives of sections over a bifold.
-/
import Canon.InstantonFloer.SobolevConnections
import Canon.Lemmas.TopologicalTheories.Excision.SkewTriples
import Canon.Lemmas.GaugeAnalysis.BifoldSigns
import Canon.Lemmas.InstantonFloer.CovDerivNatural
import Canon.Lemmas.InstantonFloer.SobolevComparison

/-!
# Covariant derivatives over a bifold

The covariant derivatives of a form on a bifold with values in the adjoint bundle are taken in the
charts, for a connection of the bundle and the Levi-Civita connection of the metric.  Off the
singular set their length does not depend on the chart, so it is a function on the bifold.

## Main definitions

* `FarTopology.Excision.CovariantNorm.IsTensor`: tensor fields with values in the adjoint bundle.
* `FarTopology.Excision.CovariantNorm.covDerivLengthSq`: the square of the length of `∇^l a`.

## Main results

* `FarTopology.Excision.CovariantNorm.covDerivLengthSq_chart`: the length in a chart.
* `FarTopology.Excision.CovariantNorm.continuousOn_covDerivLengthSq`
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory InstantonWeb Matrix

noncomputable section

namespace FarTopology.Excision.CovariantNorm

open FourTorus (toTriple ofTriple ofTriple_toTriple toTriple_ofTriple)
open InstantonFloer.Admissible.TorusModel (so3)

/-- The matrix of an endomorphism. -/
def frameMatrix (T : End3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun s t => T (EuclideanSpace.single t 1) s

theorem frameMatrix_mulVec (T : End3) (v : Fin 3 → ℝ) :
    frameMatrix T *ᵥ v = (T (WithLp.toLp 2 v)).ofLp := by
  have hv : WithLp.toLp 2 v = ∑ t, v t • EuclideanSpace.single t (1 : ℝ) := by
    ext s
    simp [Finset.sum_apply, Pi.single_apply]
  funext s
  rw [hv, map_sum]
  simp [frameMatrix, mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem frameMatrix_mem {T : End3} (h : IsRotation T) :
    frameMatrix T ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  have h1 : frameMatrix T = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis T.toLinearMap := by
    ext s t
    simp [frameMatrix, LinearMap.toMatrix_apply]
  refine mem_specialOrthogonalGroup_iff.2 ⟨(mem_orthogonalGroup_iff' _ _).2 ?_, ?_⟩
  · ext s t
    have h2 := congrArg (fun L : End3 => inner ℝ (EuclideanSpace.single s (1 : ℝ))
      (L (EuclideanSpace.single t 1))) h.1
    simp only [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right] at h2
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [frameMatrix, PiLp.inner_apply, mul_comm, EuclideanSpace.inner_single_left,
      Pi.single_apply, eq_comm] using h2
  · rw [h1, LinearMap.det_toMatrix]
    exact h.2

/-- A skew endomorphism is the cross product with its triple. -/
theorem ofLp_apply_of_skew {B : End3} (h : star B = -B) (v : EuclideanSpace ℝ (Fin 3)) :
    (B v).ofLp = crossProduct (toTriple B) v.ofLp := by
  have h1 := ofTriple_toTriple h
  rw [FourTorus.ofTriple_apply] at h1
  generalize toTriple B = a at h1 ⊢
  rw [← h1, ← frameMatrix_mulVec, so3]
  funext s
  fin_cases s <;> simp [frameMatrix, mulVec, dotProduct, Fin.sum_univ_three, cross_apply,
    FlatModel.ofMatrix] <;> ring

/-- Skew endomorphisms which a rotation matches have triples which it matches. -/
theorem toTriple_of_mul_eq {T a b : End3} (hT : IsRotation T) (ha : star a = -a) (hb : star b = -b)
    (h : b * T = T * a) : toTriple b = frameMatrix T *ᵥ toTriple a := by
  have hM := frameMatrix_mem hT
  have h1 : ∀ v : Fin 3 → ℝ, crossProduct (toTriple b - frameMatrix T *ᵥ toTriple a)
      (frameMatrix T *ᵥ v) = 0 := fun v => by
    have h2 := congrArg (fun L : End3 => (L (WithLp.toLp 2 v)).ofLp) h
    simp only [mul_apply_eq_comp] at h2
    rw [ofLp_apply_of_skew hb, ← frameMatrix_mulVec, ← WithLp.toLp_ofLp 2 (a (WithLp.toLp 2 v)),
      ← frameMatrix_mulVec, ofLp_apply_of_skew ha] at h2
    rw [map_sub, LinearMap.sub_apply, (InstantonFloer.rotation_mulVec hM _ _).1, h2, sub_self]
  refine sub_eq_zero.1 ?_
  have h3 : ∀ w : Fin 3 → ℝ, crossProduct (toTriple b - frameMatrix T *ᵥ toTriple a) w = 0 :=
    fun w => by
      have h4 := h1 ((frameMatrix T)ᵀ *ᵥ w)
      rwa [mulVec_mulVec, (mem_orthogonalGroup_iff _ _).1
        (mem_specialOrthogonalGroup_iff.1 hM).1, one_mulVec] at h4
  generalize toTriple b - frameMatrix T *ᵥ toTriple a = c at h3 ⊢
  have h5 := h3 ![1, 0, 0]
  have h6 := h3 ![0, 1, 0]
  simp only [cross_apply, cons_val_zero, cons_val_one, cons_val, mul_zero, mul_one, sub_zero,
    zero_sub, sub_self] at h5 h6
  funext s
  fin_cases s
  · simpa using congrFun h6 2
  · simpa using congrFun h5 2
  · simpa using congrFun h5 1

/-! ### Changes of charts -/

section Charts

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S} {p : ℕ}

/-- The Jacobian matrix in the coordinate space. -/
theorem jacobian_ofLp {ψ : Coord 4 → Coord 4} {r : InstantonFloer.Coord}
    (h : DifferentiableAt ℝ ψ (WithLp.toLp 2 r)) :
    InstantonFloer.jacobian (fun x => (ψ (WithLp.toLp 2 x)).ofLp) r =
      InstantonWeb.jacobian ψ (WithLp.toLp 2 r) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ
  have h1 : HasFDerivAt (fun x : InstantonFloer.Coord => (ψ (WithLp.toLp 2 x)).ofLp)
      ((e : Coord 4 →L[ℝ] InstantonFloer.Coord).comp ((fderiv ℝ ψ (WithLp.toLp 2 r)).comp
        (e.symm : InstantonFloer.Coord →L[ℝ] Coord 4))) r :=
    e.hasFDerivAt.comp r (h.hasFDerivAt.comp r e.symm.hasFDerivAt)
  ext ν μ
  rw [InstantonFloer.jacobian, h1.fderiv]
  rfl

variable {P : BifoldBundle A}

/-- The tensor fields of degree `p` with values in the adjoint bundle, in the frames. -/
structure IsTensor (P : BifoldBundle A) (a : A.Index → Coord 4 → (Fin p → Fin 4) → End3) :
    Prop where
  contDiffOn i : ContDiffOn ℝ ∞ (a i) (A.domain i)
  star_eq i z idx : star (a i z idx) = -a i z idx
  lift {i j U ψ} : A.IsLift i j U ψ → ∀ r ∈ U, IsFree (A.axes i) r → ∀ idx,
    (∑ idx' : Fin p → Fin 4, (∏ s, InstantonWeb.jacobian ψ r (idx' s) (idx s)) • a j (ψ r) idx') *
      P.transition i j r (ψ r) = P.transition i j r (ψ r) * a i r idx

/-- Sections of the adjoint bundle are tensor fields of degree zero. -/
theorem isTensor_zeroForm {u : FrameZeroForm A} (hu : P.IsZeroForm u) :
    IsTensor P (p := 0) fun i z _ => u i z where
  contDiffOn i := contDiffOn_pi.2 fun _ => hu.1 i
  star_eq i z _ := hu.2.2.1 i z
  lift h r hr hf idx := by simpa using hu.2.2.2 _ _ _ _ h r hr hf

/-- One-forms are tensor fields of degree one. -/
theorem isTensor_oneForm {u : FrameOneForm A} (hu : P.IsOneForm u) :
    IsTensor P (p := 1) fun i z idx => u i z (idx 0) where
  contDiffOn i := contDiffOn_pi.2 fun idx => hu.1 i (idx 0)
  star_eq i z idx := hu.2.2.1 i z (idx 0)
  lift h r hr hf idx := by
    rw [← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp]
    simpa using hu.2.2.2 _ _ _ _ h r hr hf (idx 0)

/-- Two-forms are tensor fields of degree two. -/
theorem isTensor_twoForm {u : FrameTwoForm A} (hu : P.IsTwoForm u) :
    IsTensor P (p := 2) fun i z idx => u i z (idx 0) (idx 1) where
  contDiffOn i := contDiffOn_pi.2 fun idx => hu.1 i (idx 0) (idx 1)
  star_eq i z idx := hu.2.2.1 i z (idx 0) (idx 1)
  lift h r hr hf idx := by
    rw [← (finTwoArrowEquiv (Fin 4)).symm.sum_comp, Fintype.sum_prod_type]
    simpa [Fin.prod_univ_two] using hu.2.2.2.2 _ _ _ _ h r hr hf (idx 0) (idx 1)

/-- The metric of a chart in the coordinate space. -/
def chartGram (g : BifoldMetric A) (i : A.Index) (x : InstantonFloer.Coord) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  g.gram i (WithLp.toLp 2 x)

/-- A connection in a chart, with values in `ℝ³`. -/
def chartForm (B : FrameOneForm A) (i : A.Index) (x : InstantonFloer.Coord) (μ : Fin 4) :
    Fin 3 → ℝ :=
  toTriple (B i (WithLp.toLp 2 x) μ)

/-- A tensor field in a chart, with values in `ℝ³`. -/
def chartTensor (a : A.Index → Coord 4 → (Fin p → Fin 4) → End3) (i : A.Index) :
    InstantonFloer.TensorField p :=
  fun x idx => toTriple (a i (WithLp.toLp 2 x) idx)

/-- The domain of a chart in the coordinate space. -/
def chartDomain (A : BifoldAtlas 4 (𝓡 4) W S) (i : A.Index) : Set InstantonFloer.Coord :=
  {x | WithLp.toLp 2 x ∈ A.domain i}

theorem contDiff_toLp : ContDiff ℝ ∞ fun x : InstantonFloer.Coord => (WithLp.toLp 2 x : Coord 4) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.contDiff

theorem isOpen_chartDomain (i : A.Index) : IsOpen (chartDomain A i) :=
  (A.isOpen_domain i).preimage contDiff_toLp.continuous

theorem contDiffOn_toLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Coord 4 → F}
    {U : Set (Coord 4)} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun x : InstantonFloer.Coord => f (WithLp.toLp 2 x))
      {x | WithLp.toLp 2 x ∈ U} :=
  hf.comp contDiff_toLp.contDiffOn fun _ hx => hx

theorem contDiffOn_chartGram (g : BifoldMetric A) (i : A.Index) (μ ν : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => chartGram g i x μ ν) (chartDomain A i) :=
  contDiffOn_toLp (g.contDiffOn_gram i μ ν)

theorem contDiffOn_chartForm {B : FrameOneForm A} (hB : P.IsConnection B) (i : A.Index)
    (μ : Fin 4) (s : Fin 3) : ContDiffOn ℝ ∞ (fun x => chartForm B i x μ s) (chartDomain A i) :=
  contDiffOn_pi.1 (toTriple.contDiff.comp_contDiffOn (contDiffOn_toLp (hB.1 i μ))) s

theorem contDiffOn_chartTensor {a : A.Index → Coord 4 → (Fin p → Fin 4) → End3}
    (ha : IsTensor P a) (i : A.Index) :
    ContDiffOn ℝ ∞ (chartTensor a i) (chartDomain A i) :=
  contDiffOn_pi.2 fun idx => toTriple.contDiff.comp_contDiffOn
    (contDiffOn_toLp (contDiffOn_pi.1 (ha.contDiffOn i) idx))

set_option maxSynthPendingDepth 3 in
/-- Two free points over one point are matched by a change of charts. -/
theorem exists_isChartChange (g : BifoldMetric A) {B : FrameOneForm A} (hB : P.IsConnection B)
    {i j : A.Index} {x y : InstantonFloer.Coord} (hx : x ∈ chartDomain A i)
    (hf : IsFree (A.axes i) (WithLp.toLp 2 x)) (hy : y ∈ chartDomain A j)
    (h : A.chart i (WithLp.toLp 2 x) = A.chart j (WithLp.toLp 2 y)) :
    ∃ (U : Set InstantonFloer.Coord) (φ : InstantonFloer.Coord → InstantonFloer.Coord)
      (H : InstantonFloer.Coord → Matrix (Fin 3) (Fin 3) ℝ),
      InstantonFloer.IsChartChange U (chartDomain A j) φ H (chartGram g i) (chartGram g j)
        (chartForm B i) (chartForm B j) ∧ U ⊆ chartDomain A i ∧ x ∈ U ∧ φ x = y ∧
      (∀ r ∈ U, H r ∈ orthogonalGroup (Fin 3) ℝ) ∧
      ∀ {p : ℕ} {a : A.Index → Coord 4 → (Fin p → Fin 4) → End3}, IsTensor P a → ∀ r ∈ U, ∀ idx,
        InstantonFloer.pullTensor φ (chartTensor a j) r idx = H r *ᵥ chartTensor a i r idx := by
  obtain ⟨U, ψ, hU, hxU, hUi, hψx, hψ, hs, hc⟩ := A.exists_lift i j _ hx _ hy h
  have hl : A.IsLift i j U ψ := ⟨hU, hUi, hψ, hs, hc⟩
  obtain ⟨T, hT, hTe⟩ := P.exists_extension i j U ψ hl
  let V : Set (Coord 4) := U ∩ {r | IsFree (A.axes i) r}
  have hV : IsOpen V := hU.inter (GaugeAnalysis.isOpen_setOf_isFree _)
  have hVU : V ⊆ U := inter_subset_left
  have hd {r : Coord 4} (hr : r ∈ V) : DifferentiableAt ℝ ψ r :=
    (hs.contDiffAt (hU.mem_nhds hr.1)).differentiableAt (by simp)
  have hj {r : InstantonFloer.Coord} (hr : WithLp.toLp 2 r ∈ V) := jacobian_ofLp (hd hr)
  have hreg {r : Coord 4} (hr : r ∈ V) : A.IsRegularPoint j (ψ r) := ⟨hψ hr.1, by
    have h1 : A.chart i r ∉ S := fun h => (A.chart_mem_iff i r (hUi hr.1)).1 h hr.2
    rw [← hc r hr.1, A.chart_mem_iff j _ (hψ hr.1)] at h1
    exact not_not.1 h1⟩
  have hrot {r : Coord 4} (hr : r ∈ V) : IsRotation (T r) := by
    rw [hTe r hr.1 hr.2]
    exact P.isRotation i j r _ ⟨hUi hr.1, hr.2⟩ (hreg hr) (hc r hr.1).symm
  refine ⟨{r | WithLp.toLp 2 r ∈ V}, fun r => (ψ (WithLp.toLp 2 r)).ofLp,
    fun r => frameMatrix (T (WithLp.toLp 2 r)), ⟨hV.preimage contDiff_toLp.continuous,
      isOpen_chartDomain j, ?_, fun r hr => hψ hr.1, ?_, contDiffOn_chartGram g j,
      fun r hr => g.posDef_gram j _ hr, ?_, ?_, ?_⟩, fun r hr => hUi hr.1, ⟨hxU, hf⟩, ?_,
      fun r hr => (mem_specialOrthogonalGroup_iff.1 (frameMatrix_mem (hrot hr))).1, ?_⟩
  · exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).contDiff.comp_contDiffOn
      (contDiffOn_toLp (hs.mono hVU))
  · intro a b
    exact ((EuclideanSpace.proj a).comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.single b 1))).contDiff.comp_contDiffOn (contDiffOn_toLp (hT.mono hVU))
  · intro r hr h0
    have h1 := congrArg Matrix.det (g.gram_lift i j U ψ hl _ hr.1)
    rw [det_mul, det_mul, det_transpose, ← hj hr, h0] at h1
    simp [(g.posDef_gram i _ (hUi hr.1)).det_pos.ne] at h1
  · intro r hr
    rw [hj hr]
    exact g.gram_lift i j U ψ hl _ hr.1
  · intro r hr μ v
    have hTd : DifferentiableAt ℝ T (WithLp.toLp 2 r) :=
      (hT.contDiffAt (hU.mem_nhds hr.1)).differentiableAt (by simp)
    have h1 := hB.2.2.2 i j U ψ hl _ hr.1 hr.2 μ
    have h2 : (fun t => P.transition i j t (ψ t)) =ᶠ[𝓝 (WithLp.toLp 2 r)] T := by
      filter_upwards [hV.mem_nhds hr] with t ht using (hTe t ht.1 ht.2).symm
    rw [pderiv, h2.fderiv_eq, ← hTe _ hr.1 hr.2] at h1
    have h3 := congrArg (fun L : End3 => (L (WithLp.toLp 2 v)).ofLp) h1
    simp only [mul_apply_eq_comp, _root_.sub_apply, WithLp.ofLp_sub] at h3
    have h4 : star (∑ ν, InstantonWeb.jacobian ψ (WithLp.toLp 2 r) ν μ •
        B j (ψ (WithLp.toLp 2 r)) ν) = -∑ ν, InstantonWeb.jacobian ψ (WithLp.toLp 2 r) ν μ •
          B j (ψ (WithLp.toLp 2 r)) ν := by
      simp only [star_sum, star_smul, star_trivial, hB.2.2.1, smul_neg, Finset.sum_neg_distrib]
    rw [ofLp_apply_of_skew h4, ← frameMatrix_mulVec, map_sum] at h3
    have h5 : InstantonFloer.partialDeriv μ (fun s => frameMatrix (T (WithLp.toLp 2 s)) *ᵥ v) r =
        (fderiv ℝ T (WithLp.toLp 2 r) (EuclideanSpace.single μ 1) (WithLp.toLp 2 v)).ofLp := by
      let L : End3 →L[ℝ] Fin 3 → ℝ :=
        (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ] _).comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 v))
      have h6 : (fun s : InstantonFloer.Coord => frameMatrix (T (WithLp.toLp 2 s)) *ᵥ v) =
          fun s => L (T (WithLp.toLp 2 s)) := funext fun s => frameMatrix_mulVec _ v
      have h7 := L.hasFDerivAt.comp r (hTd.hasFDerivAt.comp r
        (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.hasFDerivAt)
      rw [InstantonFloer.partialDeriv, h6]
      exact congrArg (fun D : InstantonFloer.Coord →L[ℝ] Fin 3 → ℝ => D (Pi.single μ 1)) h7.fderiv
    have h6 : frameMatrix (T (WithLp.toLp 2 r)) *ᵥ crossProduct (chartForm B i r μ) v =
        (T (WithLp.toLp 2 r) (B i (WithLp.toLp 2 r) μ (WithLp.toLp 2 v))).ofLp := by
      rw [chartForm, ← ofLp_apply_of_skew (hB.2.2.1 i _ μ) (WithLp.toLp 2 v), frameMatrix_mulVec]
    rw [hj hr, h5, h6]
    refine Eq.trans ?_ h3
    simp only [map_smul]
    rfl
  · exact congrArg WithLp.ofLp hψx
  · intro p a ha r hr idx
    have h1 := ha.lift hl _ hr.1 hr.2 idx
    rw [← hTe _ hr.1 hr.2] at h1
    have h2 := toTriple_of_mul_eq (hrot hr) (ha.star_eq i _ idx) ?_ h1
    · refine Eq.trans ?_ h2
      rw [map_sum, InstantonFloer.pullTensor, hj hr]
      exact Finset.sum_congr rfl fun idx' _ => (map_smul toTriple _ _).symm
    · simp only [star_sum, star_smul, star_trivial, ha.star_eq, smul_neg, Finset.sum_neg_distrib]

/-! ### The length of the covariant derivatives -/

/-- The square of the length of the covariant derivative of order `l` in a chart. -/
def chartEnergy (g : BifoldMetric A) (B : FrameOneForm A) (l : ℕ)
    (a : A.Index → Coord 4 → (Fin p → Fin 4) → End3) (i : A.Index) (z : Coord 4) : ℝ :=
  InstantonFloer.tensorLengthSq (g.gram i z)
    (InstantonFloer.iterCovDeriv (chartGram g i) (chartForm B i) (chartTensor a i) l z.ofLp)

/-- The square of the length `|∇^l a|` at a point of a bifold, where `∇` is formed with the
connection `B` and the Levi-Civita connection of `g`: its value in the charts over the point, which
agree off the singular set. -/
def covDerivLengthSq (g : BifoldMetric A) (B : FrameOneForm A) (l : ℕ)
    (a : A.Index → Coord 4 → (Fin p → Fin 4) → End3) (x : W) : ℝ≥0∞ :=
  ⨆ (i : A.Index) (z : Coord 4) (_ : z ∈ A.domain i ∧ A.chart i z = x),
    ENNReal.ofReal (chartEnergy g B l a i z / p.factorial)

variable (g : BifoldMetric A) {B : FrameOneForm A} (hB : P.IsConnection B)
  {a : A.Index → Coord 4 → (Fin p → Fin 4) → End3} (ha : IsTensor P a)
include hB ha

/-- **The length does not depend on the chart.** -/
theorem covDerivLengthSq_chart (l : ℕ) {i : A.Index} {z : Coord 4} (hz : A.IsRegularPoint i z) :
    covDerivLengthSq g B l a (A.chart i z) =
      ENNReal.ofReal (chartEnergy g B l a i z / p.factorial) := by
  refine le_antisymm (iSup_le fun j => iSup_le fun y => iSup_le fun hy => ?_)
    (le_iSup_of_le i (le_iSup_of_le z (le_iSup_of_le ⟨hz.1, rfl⟩ le_rfl)))
  obtain ⟨U, φ, H, hc, hU, hzU, hφ, hH, hp⟩ := exists_isChartChange (P := P) (x := z.ofLp)
    (y := y.ofLp) g hB hz.1 hz.2 hy.1 hy.2.symm
  have h1 := hc.pullTensor_iterCovDeriv
    (fun μ ν => (contDiffOn_chartGram g i μ ν).mono hU) (fun x hx => g.posDef_gram i _ (hU hx))
    (fun μ s => (contDiffOn_chartForm hB i μ s).mono hU) (contDiffOn_chartForm hB j)
    (fun idx => (contDiffOn_pi.1 (contDiffOn_chartTensor ha i) idx).mono hU)
    (fun idx => contDiffOn_pi.1 (contDiffOn_chartTensor ha j) idx) (hp ha) l
  have h2 := hc.tensorLengthSq_pullTensor hzU (hH _ hzU) (h1 _ hzU)
  rw [hφ] at h2
  exact (congrArg (fun r : ℝ => ENNReal.ofReal (r / p.factorial)) h2.symm).le

theorem continuousOn_chartEnergy (l : ℕ) (i : A.Index) :
    ContinuousOn (chartEnergy g B l a i) (A.domain i) := by
  have h1 : ContinuousOn (InstantonFloer.iterCovDeriv (chartGram g i) (chartForm B i)
      (chartTensor a i) l) (chartDomain A i) := continuousOn_pi.2 fun idx =>
    (InstantonFloer.contDiffOn_iterCovDeriv (isOpen_chartDomain i) (contDiffOn_chartGram g i)
      (fun x hx => g.posDef_gram i _ hx) (contDiffOn_chartForm hB i)
        (fun idx => contDiffOn_pi.1 (contDiffOn_chartTensor ha i) idx) l idx).continuousOn
  have h2 := (InstantonFloer.continuousOn_tensorLengthSq (q := p + l) (contDiffOn_chartGram g i)
    fun x hx => g.posDef_gram i _ hx).comp (continuousOn_id.prodMk h1) fun x hx => ⟨hx, mem_univ _⟩
  exact h2.comp (PiLp.continuous_ofLp 2 _).continuousOn fun z hz => hz

/-- The length is continuous off the singular set. -/
theorem continuousOn_covDerivLengthSq (l : ℕ) : ContinuousOn (covDerivLengthSq g B l a) Sᶜ := by
  intro x hx
  obtain ⟨i, z, hz, rfl⟩ := A.exists_chart x
  have hf : IsFree (A.axes i) z := not_not.1 (mt (A.chart_mem_iff i z hz).2 hx)
  refine ContinuousAt.continuousWithinAt ?_
  have hO : IsOpen (A.domain i ∩ {z | IsFree (A.axes i) z}) :=
    (A.isOpen_domain i).inter (GaugeAnalysis.isOpen_setOf_isFree _)
  have h1 : 𝓝 (A.chart i z) ≤ map (A.chart i) (𝓝 z) := by
    intro V hV
    obtain ⟨U, hUV, hU, hzU⟩ := mem_nhds_iff.1 (inter_mem hV ((A.isOpen_domain i).mem_nhds hz))
    exact mem_of_superset ((A.isOpen_image i U hU fun y hy => (hUV hy).2).mem_nhds
      (mem_image_of_mem _ hzU)) (image_subset_iff.2 fun y hy => (hUV hy).1)
  refine Tendsto.mono_left ?_ h1
  have h2 : ContinuousAt (fun y => ENNReal.ofReal (chartEnergy g B l a i y / p.factorial)) z :=
    ENNReal.continuous_ofReal.continuousAt.comp
      (((continuousOn_chartEnergy g hB ha l i).continuousAt
        ((A.isOpen_domain i).mem_nhds hz)).div_const _)
  rw [covDerivLengthSq_chart g hB ha l ⟨hz, hf⟩]
  exact tendsto_map'_iff.2 (h2.congr' (eventuallyEq_of_mem (hO.mem_nhds ⟨hz, hf⟩) fun y hy =>
    (covDerivLengthSq_chart g hB ha l hy).symm))

end Charts

end FarTopology.Excision.CovariantNorm
