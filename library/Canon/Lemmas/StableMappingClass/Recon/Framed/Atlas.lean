/-
The space of framed curves is a smooth manifold.
-/
import Canon.Lemmas.StableMappingClass.Recon.Framed.Chart
import Canon.Lemmas.StableMappingClass.Recon.Framed.Transition
import Canon.Lemmas.StableMappingClass.Recon.Framed.TransitionScalar
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The smooth structure of the space of framed curves

The parameters and scalars of a holomorphic framed family that embeds openly are coordinates on
the space of framed curves with a mark.  The change between two of them is holomorphic, so the
space is a smooth manifold.

## Main definitions

* `StableMappingClass.Recon.FramedChart g n d`, `FramedChart.chart`.
* `StableMappingClass.Recon.framedChartedSpace`.

## Main results

* `StableMappingClass.Recon.isManifold_framedModuli`.
* `StableMappingClass.Recon.FramedChart.contMDiffOn_chart`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n d : ℕ}

/-- The real dimension of the space of framed curves. -/
abbrev framedDim (d n : ℕ) : ℕ :=
  (d + n) * 2

/-- Real coordinates on parameters and scalars. -/
def framedModel (d n : ℕ) :
    ((Fin d → ℂ) × (Fin n → ℂ)) ≃L[ℝ] EuclideanSpace ℝ (Fin (framedDim d n)) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, finrank_real_of_complex, finrank_real_of_complex,
      Module.finrank_fin_fun, Module.finrank_fin_fun, finrank_euclideanSpace_fin]
    ring)

/-- A holomorphic framed family with an open set of parameters and scalars embedded openly in the
space of framed curves. -/
structure FramedChart (g n d : ℕ) where
  /-- The family. -/
  family : BallFamilyData g n d
  /-- The framing. -/
  framing : Framing family
  isHolomorphic : framing.IsHolomorphic
  /-- The parameters and scalars. -/
  domain : Set (BallBase d × (Fin n → ℂˣ))
  isOpen_domain : IsOpen domain
  nonempty : domain.Nonempty
  isOpenEmbedding :
    IsOpenEmbedding (domain.domRestrict fun q => q.2 • framing.classMap q.1)

namespace FramedChart

variable (c : FramedChart g n d)

/-- The real coordinates on the domain. -/
theorem isOpenEmbedding_coord :
    IsOpenEmbedding fun p : c.domain => framedModel d n (framedParams p.1) :=
  (framedModel d n).toHomeomorph.isOpenEmbedding.comp
    ((isOpenEmbedding_params d n).comp c.isOpen_domain.isOpenEmbedding_subtypeVal)

/-- The chart of the space of framed curves. -/
def chart : OpenPartialHomeomorph (FramedModuli g n) (EuclideanSpace ℝ (Fin (framedDim d n))) :=
  haveI := c.nonempty.to_subtype
  (c.isOpenEmbedding.toOpenPartialHomeomorph _).symm.trans
    (c.isOpenEmbedding_coord.toOpenPartialHomeomorph _)

/-- Its domain consists of the classes of the family. -/
theorem chart_source :
    c.chart.source = (fun q => q.2 • c.framing.classMap q.1) '' c.domain := by
  have := c.nonempty.to_subtype
  simp [chart]

/-- Its value at the class of a parameter and scalars. -/
theorem chart_smul_classMap {q : BallBase d × (Fin n → ℂˣ)} (hq : q ∈ c.domain) :
    c.chart (q.2 • c.framing.classMap q.1) = framedModel d n (framedParams q) := by
  have := c.nonempty.to_subtype
  have h := c.isOpenEmbedding.toOpenPartialHomeomorph_left_inv (x := ⟨q, hq⟩)
  simp only [domRestrict_apply] at h
  simp [chart, h]

/-- The class of a parameter and scalars from its coordinates. -/
theorem chart_symm_framedModel {q : BallBase d × (Fin n → ℂˣ)} (hq : q ∈ c.domain) :
    framedModel d n (framedParams q) ∈ c.chart.target ∧
      c.chart.symm (framedModel d n (framedParams q)) = q.2 • c.framing.classMap q.1 := by
  have hs : q.2 • c.framing.classMap q.1 ∈ c.chart.source := by
    rw [c.chart_source]
    exact mem_image_of_mem _ hq
  rw [← c.chart_smul_classMap hq]
  exact ⟨c.chart.map_source hs, c.chart.left_inv hs⟩

/-- Points of the range of the coordinates. -/
theorem exists_eq_of_mem_target {y : EuclideanSpace ℝ (Fin (framedDim d n))}
    (hy : y ∈ c.chart.target) :
    ∃ q ∈ c.domain, y = framedModel d n (framedParams q) ∧
      c.chart.symm y = q.2 • c.framing.classMap q.1 := by
  have hs := c.chart.map_target hy
  rw [c.chart_source] at hs
  obtain ⟨q, hq, hqy⟩ := hs
  refine ⟨q, hq, ?_, hqy.symm⟩
  rw [← c.chart.right_inv hy, ← hqy, c.chart_smul_classMap hq]

end FramedChart

/-- **Framed families in framed charts**: near a parameter and scalars whose class is in a framed
chart the coordinates are smooth. -/
theorem exists_framedChart_coordinates (hn : 0 < n) (hg : 2 < 2 * g + n)
    (hS : HasRigidSlices g (n + 1) (d + 1)) {B : BallFamilyData g n d} {v : Framing B}
    (hv : v.IsHolomorphic) (c : FramedChart g n d) {q : BallBase d × (Fin n → ℂˣ)}
    (hq : q.2 • v.classMap q.1 ∈ c.chart.source) :
    ∃ O ∈ 𝓝 (framedParams q), ∃ Ψ : (Fin d → ℂ) × (Fin n → ℂ) → EuclideanSpace ℝ (Fin
        (framedDim d n)), ContDiffOn ℝ ∞ Ψ O ∧ ∀ p, framedParams p ∈ O →
      Ψ (framedParams p) ∈ c.chart.target ∧
        c.chart.symm (Ψ (framedParams p)) = p.2 • v.classMap p.1 := by
  rw [c.chart_source] at hq
  obtain ⟨q', hq', hqq⟩ := hq
  obtain ⟨U, hU, φ, L, t, hφ, -, hL, h⟩ :=
    exists_transition hn hg hS v c.framing c.isOpen_domain c.isOpenEmbedding hq' hqq.symm
  set U₀ : Set (Fin d → ℂ) := interior U ∩ ball 0 1
  have hU₀ : IsOpen U₀ := isOpen_interior.inter isOpen_ball
  have hq₀ : (q.1 : Fin d → ℂ) ∈ U₀ := ⟨mem_interior_iff_mem_nhds.2 hU, q.1.2⟩
  have hφd : DifferentiableOn ℂ φ U₀ := hφ.mono (inter_subset_left.trans interior_subset)
  have htd : DifferentiableOn ℂ (fun b j => (t b j : ℂ)) U₀ :=
    differentiableOn_transitionScalar hv c.isHolomorphic isOpen_interior
      (hφ.continuousOn.mono interior_subset) (fun y hy => hL y (interior_subset hy)) fun b hb =>
      (h b (interior_subset hb)).imp fun _ h => h.2
  set Φ : (Fin d → ℂ) × (Fin n → ℂ) → (Fin d → ℂ) × (Fin n → ℂ) :=
    fun p => (φ p.1, fun j => p.2 j * ((q.2 j : ℂ)⁻¹ * t p.1 j))
  have hΦd : DifferentiableOn ℂ Φ (U₀ ×ˢ univ) := by
    refine DifferentiableOn.prodMk (hφd.comp differentiableOn_fst fun p hp => hp.1)
      (differentiableOn_pi.2 fun j => ?_)
    exact (by fun_prop :
      Differentiable ℂ fun p : (Fin d → ℂ) × (Fin n → ℂ) => p.2 j).differentiableOn.mul
      ((differentiableOn_const _).mul ((differentiableOn_pi.1 htd j).comp differentiableOn_fst
        fun p hp => hp.1))
  have hopen : IsOpen (U₀ ×ˢ (univ : Set (Fin n → ℂ))) := hU₀.prod isOpen_univ
  set O : Set ((Fin d → ℂ) × (Fin n → ℂ)) := U₀ ×ˢ univ ∩ Φ ⁻¹' (framedParams '' c.domain)
  have hO : IsOpen O := hΦd.continuousOn.isOpen_inter_preimage hopen
    ((isOpenEmbedding_params d n).isOpenMap _ c.isOpen_domain)
  have hqO : framedParams q ∈ O := by
    obtain ⟨hb, hW, -⟩ := h q.1 (interior_subset hq₀.1)
    refine ⟨⟨hq₀, mem_univ _⟩, _, hW, Prod.ext rfl (funext fun j => ?_)⟩
    exact (mul_inv_cancel_left₀ (q.2 j).ne_zero _).symm
  refine ⟨O, hO.mem_nhds hqO, fun p => framedModel d n (Φ p),
    (framedModel d n).contDiff.comp_contDiffOn (((contDiffOn_of_differentiableOn hopen hΦd).mono
      inter_subset_left).restrict_scalars ℝ), fun p ⟨⟨hp, _⟩, w, hw, hwp⟩ => ?_⟩
  obtain ⟨hb, -, e, he, -⟩ := h p.1 (interior_subset hp.1)
  have hw1 : w.1 = ⟨φ p.1, hb⟩ := Subtype.ext (congrArg Prod.fst hwp)
  have hw2 : w.2 = p.2 * q.2⁻¹ * t p.1 := funext fun j => Units.ext (by
    have := congrFun (congrArg Prod.snd hwp) j
    simpa [framedParams, Φ, mul_assoc] using this)
  have heq : q.2 • v.classMap p.1 = t p.1 • c.framing.classMap ⟨φ p.1, hb⟩ :=
    FramedModuli.mk_eq_mk_iff.2 ⟨e, he⟩
  obtain ⟨h₁, h₂⟩ := c.chart_symm_framedModel hw
  simp only [← hwp]
  refine ⟨h₁, h₂.trans ?_⟩
  rw [hw1, hw2, mul_smul, ← heq, smul_smul, inv_mul_cancel_right]

/-- The framed charts of the dimension of the moduli space cover it. -/
theorem exists_mem_chart_source (hn : 0 < n) (hg : 2 < 2 * g + n) (x : FramedModuli g n) :
    ∃ c : FramedChart g n (3 * g + n - 3), x ∈ c.chart.source := by
  obtain ⟨B, v, -, hv, -, hx, W, hW, hWc, hemb⟩ := exists_framedChart hn hg (hasRigidSlices hg) x
  refine ⟨⟨B, v, hv, W, hW, ⟨_, hWc⟩, hemb⟩, ?_⟩
  rw [FramedChart.chart_source]
  exact ⟨_, hWc, by simp [hx]⟩

/-- **The charted space of framed curves**, by framed charts. -/
@[instance_reducible]
def framedChartedSpace (hn : 0 < n) (hg : 2 < 2 * g + n) :
    ChartedSpace (EuclideanSpace ℝ (Fin (framedDim (3 * g + n - 3) n))) (FramedModuli g n) where
  atlas := range fun c : FramedChart g n (3 * g + n - 3) => c.chart
  chartAt x := (exists_mem_chart_source hn hg x).choose.chart
  mem_chart_source x := (exists_mem_chart_source hn hg x).choose_spec
  chart_mem_atlas _ := mem_range_self _

/-- The rigid slices of the curves with one more mark. -/
theorem hasRigidSlices_succ (hn : 0 < n) (hg : 2 < 2 * g + n) :
    HasRigidSlices g (n + 1) (3 * g + n - 3 + 1) := by
  have h : 3 * g + n - 3 + 1 = 3 * g + (n + 1) - 3 := by omega
  rw [h]
  exact hasRigidSlices (by omega)

/-- **The space of framed curves is a smooth manifold.** -/
theorem isManifold_framedModuli (hn : 0 < n) (hg : 2 < 2 * g + n) :
    letI := framedChartedSpace hn hg
    IsManifold (𝓡 (framedDim (3 * g + n - 3) n)) ∞ (FramedModuli g n) := by
  let := framedChartedSpace hn hg
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨c, rfl⟩ ⟨c', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id, id_comp, comp_id]
  rintro y ⟨hy, hy'⟩
  change y ∈ c.chart.target at hy
  change c.chart.symm y ∈ c'.chart.source at hy'
  obtain ⟨p, -, rfl, hps⟩ := c.exists_eq_of_mem_target hy
  rw [hps] at hy'
  obtain ⟨O, hO, Ψ, hΨ, hval⟩ :=
    exists_framedChart_coordinates hn hg (hasRigidSlices_succ hn hg) c.isHolomorphic c' hy'
  set e := framedModel (3 * g + n - 3) n
  have hO' : e.symm ⁻¹' O ∈ 𝓝 (e (framedParams p)) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [e.symm_apply_apply])
  refine ContDiffAt.contDiffWithinAt (((hΨ.comp e.symm.contDiff.contDiffOn fun z hz => hz)
    |>.contDiffAt hO').congr_of_eventuallyEq ?_)
  filter_upwards [c.chart.open_target.eventually_mem hy, hO'] with z hz hzO
  obtain ⟨p', hp', rfl, hps'⟩ := c.exists_eq_of_mem_target hz
  rw [mem_preimage, e.symm_apply_apply] at hzO
  obtain ⟨ht, hs⟩ := hval p' hzO
  change c'.chart (c.chart.symm (e (framedParams p'))) = Ψ (e.symm (e (framedParams p')))
  rw [e.symm_apply_apply, hps', ← hs, c'.chart.right_inv ht]

/-- **The coordinates of a framed chart are smooth.** -/
theorem FramedChart.contMDiffOn_chart (hn : 0 < n) (hg : 2 < 2 * g + n)
    (c : FramedChart g n (3 * g + n - 3)) :
    letI := framedChartedSpace hn hg
    ContMDiffOn (𝓡 (framedDim (3 * g + n - 3) n)) (𝓡 (framedDim (3 * g + n - 3) n)) ∞ c.chart
      c.chart.source := by
  let := framedChartedSpace hn hg
  have := isManifold_framedModuli hn hg
  exact contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (mem_range_self c))

end StableMappingClass.Recon
