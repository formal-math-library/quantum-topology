/-
Sections over the complement of a set of codimension two.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.AlongMap
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Connected

/-!
# Solutions off a set of codimension two

Sections of a bundle of quaternion algebras which satisfy a linear equation of first order off a set
of codimension two extend to smooth sections.

## Main result

* `FurtherProofs.Orbifold.IsSlight.exists_isSmooth_of_deriv_eq`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Module

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (MetricBundle MetricFrame IsPieceMap)
open PropertyP (contDiffOn_formPullback formPullback)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxSynthPendingDepth 3 in
/-- Functions with values in the quaternions. -/
private theorem exists_contDiffOn_of_fderiv {S W : Set E} (hS : dimH S + 2 ≤ finrank ℝ E)
    (hW : IsOpen W) (hWS : IsOpen (W \ S)) {α β γ : E → E →L[ℝ] ℍ[ℝ]} (hα : ContDiffOn ℝ ∞ α W)
    (hβ : ContDiffOn ℝ ∞ β W) (hγ : ContDiffOn ℝ ∞ γ W) {f : E → ℍ[ℝ]}
    (hf : ∀ z ∈ W \ S, DifferentiableAt ℝ f z ∧
      ∀ v, fderiv ℝ f z v = f z * β z v - α z v * f z + γ z v) :
    ∃ g, ContDiffOn ℝ ∞ g W ∧ EqOn g f (W \ S) := by
  let m : (E →L[ℝ] ℍ[ℝ]) →L[ℝ] ℍ[ℝ] →L[ℝ] E →L[ℝ] ℍ[ℝ] :=
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).precompR E).flip
  let m' : (E →L[ℝ] ℍ[ℝ]) →L[ℝ] ℍ[ℝ] →L[ℝ] E →L[ℝ] ℍ[ℝ] :=
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.precompR E).flip
  have hL : ContDiffOn ℝ ∞ (fun z => m (β z) - m' (α z)) W :=
    (m.contDiff.comp_contDiffOn hβ).sub (m'.contDiff.comp_contDiffOn hα)
  refine exists_contDiffOn_of_hasFDerivAt hS hW hWS hL hγ fun z hz => ?_
  have h1 : m (β z) (f z) - m' (α z) (f z) + γ z = fderiv ℝ f z :=
    ContinuousLinearMap.ext fun v => ((hf z hz).2 v).symm
  have h2 := (hf z hz).1.hasFDerivAt
  rw [← h1] at h2
  exact h2

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {S : Set M} {F : InstantonKnot.QuaternionBundle T} {A B C : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  {f : M → ℍ[ℝ]}

/-- One-forms in a chart and a gauge. -/
private def chartForm (F : InstantonKnot.QuaternionBundle T) {k : T.Index} (r : E → T.piece k)
    (a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : E → E →L[ℝ] ℍ[ℝ] :=
  formPullback (T.isLocalFrameOn_gaugeFrame k) r fun i y => F.forms.read k a y i

/-- The potential in a chart and a gauge. -/
private def chartPotential (F : InstantonKnot.QuaternionBundle T) {k : T.Index}
    (r : E → T.piece k) : E → E →L[ℝ] ℍ[ℝ] :=
  formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k 0)

variable {k : T.Index} {W : Set E} {q : E → M} {r : E → T.piece k}

private theorem contDiffOn_chartForm [I.Boundaryless] (hr : IsPieceMap W q r)
    {a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (ha : F.forms.IsSmooth a) :
    ContDiffOn ℝ ∞ (chartForm F r a) W := by
  refine contDiffOn_formPullback hr.isOpen hr.contMDiffOn fun i y => ?_
  have h1 := (ha k).contMDiffAt ((T.isOpen_source k).mem_nhds y.2)
  exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℍ[ℝ]) i).contMDiff.contMDiffAt.comp _ h1).comp y
    contMDiff_subtype_val.contMDiffAt

private theorem contDiffOn_chartPotential [I.Boundaryless] (hr : IsPieceMap W q r) :
    ContDiffOn ℝ ∞ (chartPotential F r) W :=
  contDiffOn_formPullback hr.isOpen hr.contMDiffOn fun i y =>
    InstantonKnot.QuaternionBundle.isSmoothAt_forms_iff.1
      ((MetricBundle.isSmooth_zero (F := F.forms)).isSmoothAt y) i

/-- The equation in a chart and a gauge. -/
private theorem fderiv_read (hr : IsPieceMap W q r) {z : E} (hz : z ∈ W) (hf : F.IsDiffAt f (q z))
    (h : ∀ i, F.deriv i f (q z) = f (q z) * B (q z) i - A (q z) i * f (q z) + C (q z) i) (v : E) :
    fderiv ℝ (fun y => F.read k f (q y)) z v =
      F.read k f (q z) * (chartForm F r B z v + chartPotential F r z v) -
        (chartForm F r A z v + chartPotential F r z v) * F.read k f (q z) +
          chartForm F r C z v := by
  have h1 := hr.fderiv_read hz hf v
  have h2 : T.value (F.gradient f (q z)) (q z) (mfderiv 𝓘(ℝ, E) I q z v) =
      f (q z) * T.value (B (q z)) (q z) (mfderiv 𝓘(ℝ, E) I q z v) -
        T.value (A (q z)) (q z) (mfderiv 𝓘(ℝ, E) I q z v) * f (q z) +
          T.value (C (q z)) (q z) (mfderiv 𝓘(ℝ, E) I q z v) := by
    simp only [T.value_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : F.gradient f (q z) i = F.deriv i f (q z) := rfl
    rw [h3, h, smul_add, smul_sub, mul_smul_comm, smul_mul_assoc]
  rw [h2, map_add, map_sub, F.turn_mul, F.turn_mul, ← hr.formPullback_read hz,
    ← hr.formPullback_read hz, ← hr.formPullback_read hz, Ring.lie_def] at h1
  rw [eq_sub_of_add_eq h1, mul_add, add_mul]
  change F.read k f (q z) * chartForm F r B z v - chartForm F r A z v * F.read k f (q z) +
    chartForm F r C z v - (chartPotential F r z v * F.read k f (q z) -
      F.read k f (q z) * chartPotential F r z v) = _
  abel

variable [I.Boundaryless]

/-- Near each point the section agrees with a smooth one off the slight set. -/
private theorem exists_isSmoothAt (hS : IsSlight I S) (hA : F.forms.IsSmooth A)
    (hB : F.forms.IsSmooth B) (hC : F.forms.IsSmooth C) (hf : ∀ x ∉ S, F.IsSmoothAt f x)
    (h : ∀ i, ∀ x ∉ S, F.deriv i f x = f x * B x i - A x i * f x + C x i) (x₀ : M) :
    ∃ W, IsOpen W ∧ x₀ ∈ W ∧ ∃ g : M → ℍ[ℝ], (∀ x ∈ W, F.IsSmoothAt g x) ∧ EqOn g f (W \ S) := by
  set k := T.index x₀
  have hk : x₀ ∈ T.source k := T.mem_source_index x₀
  set φ := extChartAt I x₀
  have hW : IsOpen (φ.target ∩ φ.symm ⁻¹' T.source k) :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
      (T.isOpen_source k)
  set W := φ.target ∩ φ.symm ⁻¹' T.source k
  have hφ : ContMDiffOn 𝓘(ℝ, E) I ∞ φ.symm W := (contMDiffOn_extChartAt_symm x₀).mono
    inter_subset_left
  -- the chart as a map to the domain of the gauge
  classical
  let r (z : E) : T.piece k := if hz : φ.symm z ∈ T.source k then ⟨φ.symm z, hz⟩ else ⟨x₀, hk⟩
  have hr {z : E} (hz : z ∈ W) : (r z : M) = φ.symm z := congrArg Subtype.val (dif_pos hz.2)
  have hr' : IsPieceMap W φ.symm r := by
    refine ⟨hW, fun z hz => ?_, hr⟩
    refine ((ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_).contMDiffWithinAt
    refine (hφ.contMDiffAt (hW.mem_nhds hz)).congr_of_eventuallyEq ?_
    filter_upwards [hW.mem_nhds hz] with y hy using hr hy
  -- the part off the slight set
  have hS' {z : E} (hz : z ∈ W) : z ∈ φ '' (φ.source ∩ S) ↔ φ.symm z ∈ S := by
    refine ⟨?_, fun h => ⟨_, ⟨φ.map_target hz.1, h⟩, φ.right_inv hz.1⟩⟩
    rintro ⟨x, ⟨hx, hxS⟩, rfl⟩
    rwa [φ.left_inv hx]
  have hWS : IsOpen (W \ φ '' (φ.source ∩ S)) := by
    have h1 : W \ φ '' (φ.source ∩ S) = W ∩ φ.symm ⁻¹' Sᶜ := Set.ext fun z =>
      and_congr_right fun hz => not_congr (hS' hz)
    rw [h1]
    exact hφ.continuousOn.isOpen_inter_preimage hW hS.isClosed.isOpen_compl
  obtain ⟨g, hg, hgf⟩ := exists_contDiffOn_of_fderiv (hS.dimH_add_two_le x₀) hW hWS
    (f := fun z => F.read k f (φ.symm z))
    ((contDiffOn_chartForm hr' hA).add (contDiffOn_chartPotential hr'))
    ((contDiffOn_chartForm hr' hB).add (contDiffOn_chartPotential hr'))
    (contDiffOn_chartForm hr' hC) fun z hz => by
      have hzS : φ.symm z ∉ S := fun h => hz.2 ((hS' hz.1).2 h)
      refine ⟨?_, fderiv_read hr' hz.1 (hf _ hzS).isDiffAt fun i => h i _ hzS⟩
      have h1 := (MetricBundle.isSmoothAt_iff hz.1.2).1 (hf _ hzS)
      exact ((h1.comp z (hφ.contMDiffAt (hW.mem_nhds hz.1))).contDiffAt).differentiableAt (by simp)
  refine ⟨φ.source ∩ T.source k, (isOpen_extChartAt_source x₀).inter (T.isOpen_source k),
    ⟨mem_extChartAt_source x₀, hk⟩, fun x => (F.turn k x).symm (g (φ x)), fun x hx => ?_,
      fun x hx => ?_⟩
  · have hx' : φ x ∈ W := ⟨φ.map_source hx.1, by rw [mem_preimage, φ.left_inv hx.1]; exact hx.2⟩
    refine (MetricBundle.isSmoothAt_iff hx.2).2 ?_
    refine (((hg.contDiffAt (hW.mem_nhds hx')).contMDiffAt).comp x
      (contMDiffAt_extChartAt' (by simpa [φ] using hx.1))).congr_of_eventuallyEq
        (.of_forall fun y => (F.turn k y).apply_symm_apply _)
  · have hx' : φ x ∈ W := ⟨φ.map_source hx.1.1, by
      rw [mem_preimage, φ.left_inv hx.1.1]; exact hx.1.2⟩
    have h1 : g (φ x) = F.read k f (φ.symm (φ x)) := hgf ⟨hx', fun h => hx.2 (by
      rwa [hS' hx', φ.left_inv hx.1.1] at h)⟩
    rw [φ.left_inv hx.1.1] at h1
    exact (congrArg _ h1).trans ((F.turn k x).symm_apply_apply _)

/-- **Solutions of linear equations of first order** off a set of codimension two are smooth. -/
theorem IsSlight.exists_isSmooth_of_deriv_eq (hS : IsSlight I S) (hA : F.forms.IsSmooth A)
    (hB : F.forms.IsSmooth B) (hC : F.forms.IsSmooth C) (hf : ∀ x ∉ S, F.IsSmoothAt f x)
    (h : ∀ i, ∀ x ∉ S, F.deriv i f x = f x * B x i - A x i * f x + C x i) :
    ∃ g, F.IsSmooth g ∧ EqOn g f Sᶜ := by
  choose W hW hx g hg hgf using exists_isSmoothAt hS hA hB hC hf h
  have h1 {x y : M} (hy : y ∈ W x) : g y y = g x y := by
    refine (F.turn (T.index y) y).injective (tendsto_nhds_unique_of_frequently_eq
      (hg y y (hx y)).continuousAt (hg x y hy).continuousAt ?_)
    have h2 : W x ∩ W y ∈ 𝓝 y := inter_mem ((hW x).mem_nhds hy) ((hW y).mem_nhds (hx y))
    refine ((mem_closure_iff_frequently.1 (hS.dense_compl y)).and_eventually h2).mono fun z hz => ?_
    exact congrArg (F.turn _ z) ((hgf y ⟨hz.2.2, hz.1⟩).trans (hgf x ⟨hz.2.1, hz.1⟩).symm)
  refine ⟨fun x => g x x, MetricBundle.isSmooth_iff.2 fun x => (hg x x (hx x)).congr_of_eventuallyEq
    ?_, fun x hxS => hgf x ⟨hx x, hxS⟩⟩
  filter_upwards [(hW x).mem_nhds (hx x)] with y hy using h1 hy

end FurtherProofs.Orbifold
