/-
The trajectories that a section cuts out have signs.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.OrientedSolutions
import Canon.Lemmas.MonopoleFloer.OrbitCount
import Canon.Lemmas.MonopoleFloer.PathSign
import Canon.Lemmas.MonopoleFloer.SectionDeriv

/-!
# The signs of the trajectories that a section cuts out

A section of the line bundle of a basepoint orients the solutions of the linearised equation along a
trajectory by its derivative.  This is gauge invariant, and all borders oriented in this way give
the trajectory the same sign.

## Main results

* `MonopoleFloer.sectionDeriv_gauge`, `MonopoleFloer.IsPlaneBorder.gauge`: gauge transforms of the
  derivative and of the borders.
* `MonopoleFloer.IsPlaneBorder.hasPositiveValues`: all of them orient the solutions in the same way.
* `MonopoleFloer.isUnit_signedCount_plane`: **the count** of one trajectory.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Module Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction direction_sq_add_sq_add_sq spinorSMul contMDiff_direction)
open SingularInstanton (Border)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {p : Y} {σ : BlownUp Y → ℂ}
  (hσ : IsBasepointSection e (direction he u) p σ)

include he in
/-- The variation held by a pair is linear in the pair. -/
private theorem toTangent_add_smul {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor))
    {x y : Field Y} (hx : IsSmoothField x) (hy : IsSmoothField y) (a b : ℝ) :
    toTangent e c (a • x + b • y) = a • toTangent e c x + b • toTangent e c y := by
  have hi {x : Field Y} (hx : IsSmoothField x) :=
    integrable_frameVolume he (hc.2.continuous.inner hx.2.continuous)
  have h : ∫ z, ⟪c.spinor z, (a • x + b • y).2 z⟫ ∂frameVolume e =
      a * ∫ z, ⟪c.spinor z, x.2 z⟫ ∂frameVolume e +
        b * ∫ z, ⟪c.spinor z, y.2 z⟫ ∂frameVolume e := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi hx).const_mul a) ((hi hy).const_mul b)]
    simp [inner_add_right, real_inner_smul_right]
  rw [toTangent, h]
  refine Prod.ext rfl (Prod.ext rfl (funext fun z => ?_))
  simp only [toTangent, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
  module

omit [CompactSpace Y] in
private theorem isSmoothField_toTangent {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor))
    {x : Field Y} (hx : IsSmoothField x) :
    IsSmoothField ((toTangent e c x).1, (toTangent e c x).2.2) :=
  ⟨hx.1, hx.2.sub (((∫ y, ⟪c.spinor y, x.2 y⟫ ∂frameVolume e) •
    ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.2)⟩

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- The members of the weighted paths are smooth at each time. -/
private theorem isSmoothField_apply {v : ExtendedPath Y} (hv : v ∈ weightedPaths Y) (t : ℝ) :
    IsSmoothField (v t).2 := by
  have h : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => (t, y) :=
    contMDiff_const.prodMk contMDiff_id
  exact ⟨hv.2.1.1.comp h, hv.2.1.2.comp h⟩

variable [T2Space Y] (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ y, u y ≠ 0) {γ : ℝ → BlownUp Y}
  (hγ : ∀ t, IsSmoothField ((γ t).form, (γ t).spinor))
include hσ hu hu0 hγ

section Gauge

variable {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
include hg

omit [CompactSpace Y] [T2Space Y] hu in
/-- The derivative of the section along a transform. -/
theorem sectionDeriv_gauge {v : ExtendedPath Y} (hv : v ∈ weightedPaths Y) :
    sectionDeriv σ (fun t => (γ t).gauge (e := e) he u g) (fun t =>
        toTangent e ((γ t).gauge (e := e) he u g) (gaugePath (e := e) he u g v t).2) =
      g p * sectionDeriv σ γ fun t => toTangent e (γ t) (v t).2 := by
  have h1 := toTangent_turn (he := he) hu0 hg (γ 0) (v 0).2
  have h2 := isSmoothField_toTangent (e := e) (hγ 0) (isSmoothField_apply hv 0)
  have h3 (s : ℝ) : σ (((γ 0).gauge (e := e) he u g).move s
      (turnTangent he u g (toTangent e (γ 0) (v 0).2))) =
        g p * σ ((γ 0).move s (toTangent e (γ 0) (v 0).2)) := by
    rw [← gauge_move, hσ.apply_gauge hg (isSmoothField_add_smul (hγ 0) h2 s)]
  refine (congrArg (fun w => deriv (fun s : ℝ => σ (((γ 0).gauge (e := e) he u g).move s w)) 0)
    h1).trans ?_
  simp only [h3]
  exact deriv_const_mul_field _

variable (hq : IsTame he u q)
include hq

/-- **Gauge transformations carry the borders along** that orient solutions by a section. -/
theorem IsPlaneBorder.gauge {b : Border (ExtendedPath Y) (ExtendedPath Y)}
    (hb : IsPlaneBorder he u q σ γ b) :
    IsPlaneBorder he u q σ (fun t => (γ t).gauge (e := e) he u g) (gaugeBorder he u g b) := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨φ, h1, h2⟩ := exists_linearEquiv_gaugePath (e := e) (he := he) hu0 hg
  have h3 (v : ExtendedPath Y) : gaugePath (e := e) he u (fun y => (g y)⁻¹)
      (gaugePath (e := e) he u g v) = v := by
    rw [← h1, ← h2, φ.symm_apply_apply]
  obtain ⟨hf, h, w, hw, hd, ho⟩ := hb
  refine ⟨isFraming_gauge hu hu0 hq hg hγ hf, h, fun j => gaugePath (e := e) he u g (w j),
    fun j => ⟨gaugePath_mem_slowPaths hn hu0 hg (hw j).1, ?_⟩, ?_, ?_⟩
  · rw [pathOperator_gaugePath hu hu0 hq hg hγ _ (hw j).1, (hw j).2, ← h1, map_zero]
  · exact hd.trans_eq (congrArg Matrix.det (Matrix.ext fun i j =>
      congrFun (congrArg b.Q (h3 (w j)).symm) (Fin.cast h.symm i)))
  · rw [sectionDeriv_gauge hσ hu0 hγ hg (hw 0).1, sectionDeriv_gauge hσ hu0 hγ hg (hw 1).1]
    have h4 := Complex.conj_mul' (g p)
    rw [hg.2 p, Complex.ofReal_one, one_pow] at h4
    rwa [map_mul, mul_mul_mul_comm, h4, one_mul]

end Gauge

omit [T2Space Y] hu hu0 in
/-- **All borders for a section orient the solutions in the same way.** -/
theorem IsPlaneBorder.hasPositiveValues
    (hl : IsLinearMap ℝ fun v : slowPaths Y 0 => pathOperator he u q γ (fun _ => 0) v)
    {w : Fin 2 → ExtendedPath Y} (hw : ∀ j, w j ∈ weightedPaths Y ∧
      pathOperator he u q γ (fun _ => 0) (w j) = 0)
    (ho : 0 < (starRingEnd ℂ (sectionDeriv σ γ fun t => toTangent e (γ t) (w 0 t).2) *
      sectionDeriv σ γ fun t => toTangent e (γ t) (w 1 t).2).im)
    {b : Border (ExtendedPath Y) (ExtendedPath Y)} (hb : IsPlaneBorder he u q σ γ b) :
    HasPositiveValues b w := by
  obtain ⟨hf, h2, v, hv, hp, ho'⟩ := hb
  choose A hA using fun j => FurtherTheory.exists_eq_sum_of_det_pos (U0 := slowPaths Y 0)
    (T0 := slowPaths Y 0) hf hl hv ⟨h2, hp⟩ (hw j).1 (hw j).2
  refine FurtherTheory.det_pos_of_eq_sum (U0 := slowPaths Y 0) (T0 := slowPaths Y 0) hf
    (fun j => (hv j).1) ⟨h2, hp⟩ (A := Matrix.of fun i j => A j i) ?_ hA
  have hs (j : Fin 2) := isSmoothField_apply (hv j).1 0
  have h3 (j : Fin 2) : (sectionDeriv σ γ fun t => toTangent e (γ t) (w j t).2) =
      A j 0 • (sectionDeriv σ γ fun t => toTangent e (γ t) (v 0 t).2) +
        A j 1 • sectionDeriv σ γ fun t => toTangent e (γ t) (v 1 t).2 := by
    have h4 : (w j 0).2 = A j 0 • (v 0 0).2 + A j 1 • (v 1 0).2 := by
      rw [hA j, Fin.sum_univ_two]
      rfl
    rw [sectionDeriv, h4, toTangent_add_smul (he := he) (hγ 0) (hs 0) (hs 1)]
    exact hσ.deriv_move_add_smul he u (hγ 0) (isSmoothField_toTangent (hγ 0) (hs 0))
      (isSmoothField_toTangent (hγ 0) (hs 1)) _ _
  rw [h3, h3] at ho
  rw [Matrix.det_fin_two]
  generalize (sectionDeriv σ γ fun t => toTangent e (γ t) (v 0 t).2) = x at ho ho'
  generalize (sectionDeriv σ γ fun t => toTangent e (γ t) (v 1 t).2) = y at ho ho'
  have h5 : (starRingEnd ℂ (A 0 0 • x + A 0 1 • y) * (A 1 0 • x + A 1 1 • y)).im =
      (A 0 0 * A 1 1 - A 1 0 * A 0 1) * (starRingEnd ℂ x * y).im := by
    simp
    ring
  rw [h5] at ho
  exact (pos_iff_pos_of_mul_pos ho).2 ho'

omit hσ hu hu0 hγ

/-- **The count of one trajectory that a section cuts out** is a sign. -/
theorem isUnit_signedCount_plane {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {p : Y} {σ : BlownUp Y → ℂ}
    (hσ : IsBasepointSection e (direction he u) p σ) (hq : IsTame he u q)
    (d : OrientationData he u q)
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
    {hT : SolvableOperator (freeOperator hn)} {γ : EReal → BlownUp Y}
    {K : EReal → End ℝ (FrameFields he SpinorPair)} (hK : K ∈ convergingTerms hT)
    (h : HaveOperators q γ hn 0 K) {A B : CriticalClass he u q}
    (hγ : IsTrajectory he u q A B fun t : ℝ => γ t) (ha : A.IsRepresentedBy he u q (γ ⊥))
    (hb : B.IsRepresentedBy he u q (γ ⊤)) (hN : IsNondegenerate he u q (γ ⊤))
    (h0 : TendsToPoint e atBot (fun t : ℝ => γ t) (γ ⊥))
    (h1 : TendsToPoint e atTop (fun t : ℝ => γ t) (γ ⊤))
    (hβ : ∃ β, IsPlaneBorder he u q σ (fun t : ℝ => γ t) β ∧ β.m = 0) :
    IsUnit (signedCount {gaugeOrbit (e := e) he u fun t : ℝ => γ t}
      (d.IsSignOf (fun γ β => IsPlaneBorder he u q σ γ β ∧ β.m = 0) A B)) := by
  have hu := d.contMDiff_field
  have hu0 := d.field_ne_zero
  refine isUnit_signedCount_gaugeOrbit hq d hγ ha hb h0 h1
    (fun hγ hg hβ => ⟨hβ.1.gauge hσ hu hu0 hγ hg hq, hβ.2⟩)
    (fun _ _ hβ => AdditionalLemmas.hasFewestUnknowns_of_m_eq_zero hβ.1.1 hβ.2) hβ fun hf hg => ?_
  obtain ⟨_, ⟨-, -, w, hw, -, ho⟩, -⟩ := hβ
  obtain ⟨ε, hε⟩ := exists_forall_isGluingSign hu hu0 hq hK h hN hf hg hw
  exact ⟨ε, fun β hβ => hε hβ.1.1 hβ.2 (hβ.1.hasPositiveValues hσ (fun t => (hγ.2.1 t).1)
    (isLinearMap_pathOperator hu hu0 fun t => h t) hw ho)⟩

end MonopoleFloer
