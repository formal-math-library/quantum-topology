import Canon.AlgebraicGeometry.Analytic.Moishezon
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.Module.Cardinality

noncomputable section

open Complex Filter Topology Manifold OnePoint Set

namespace NT.Witnesses.AlgebraicGeometry.Analytic.Moishezon

/-- The affine coordinate `z` of a point of `ℂP¹` (`∞ ↦ 0`, junk). -/
def affine (p : OnePoint ℂ) : ℂ := p.elim 0 id

@[simp] theorem affine_coe (z : ℂ) : affine (z : OnePoint ℂ) = z := rfl

@[simp] theorem affine_infty : affine ∞ = 0 := rfl

/-- The chart of `ℂP¹` at its finite points: the affine coordinate on `ℂ = ℂP¹ ∖ {∞}`. -/
def affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ where
  toFun := affine
  invFun := (↑)
  source := {∞}ᶜ
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' z _ := Set.mem_compl_singleton_iff.2 (coe_ne_infty z)
  left_inv' p hp := by
    obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 (Set.mem_compl_singleton_iff.1 hp)
    rfl
  right_inv' _ _ := rfl
  open_source := isOpen_compl_singleton
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine continuousOn_of_forall_continuousAt fun p hp => ?_
    obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 (Set.mem_compl_singleton_iff.1 hp)
    exact continuousAt_coe.2 continuousAt_id
  continuousOn_invFun := continuous_coe.continuousOn

@[simp] theorem affineChart_apply (p : OnePoint ℂ) : affineChart p = affine p := rfl

@[simp] theorem affineChart_symm_apply (z : ℂ) : affineChart.symm z = (z : OnePoint ℂ) := rfl

theorem affineChart_source : affineChart.source = {∞}ᶜ := rfl

theorem affineChart_target : affineChart.target = Set.univ := rfl

/-- The coordinate `w = 1/z` at `∞`: `∞ ↦ 0`, `z ↦ z⁻¹` (so `0 ↦ 0`, junk: `0` is not in the
source of the chart). -/
def invCoord (p : OnePoint ℂ) : ℂ := p.elim 0 fun z => z⁻¹

/-- The inverse of `invCoord`: `0 ↦ ∞`, `w ↦ w⁻¹`. -/
def invCoordSymm (w : ℂ) : OnePoint ℂ := if w = 0 then ∞ else ((w⁻¹ : ℂ) : OnePoint ℂ)

@[simp] theorem invCoord_coe (z : ℂ) : invCoord (z : OnePoint ℂ) = z⁻¹ := rfl

@[simp] theorem invCoord_infty : invCoord ∞ = 0 := rfl

theorem invCoordSymm_zero : invCoordSymm 0 = ∞ := by simp [invCoordSymm]

theorem invCoordSymm_of_ne {w : ℂ} (hw : w ≠ 0) :
    invCoordSymm w = ((w⁻¹ : ℂ) : OnePoint ℂ) := by simp [invCoordSymm, hw]

/-- `z⁻¹ → 0` as `z → ∞` in `ℂ`. -/
theorem tendsto_invCoord_coe :
    Tendsto (invCoord ∘ ((↑) : ℂ → OnePoint ℂ)) (coclosedCompact ℂ) (𝓝 (invCoord ∞)) := by
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, invCoord_infty]
  exact Filter.tendsto_inv₀_cobounded

/-- `w⁻¹ → ∞` as `w → 0`, `w ≠ 0`. -/
theorem tendsto_inv_coclosedCompact :
    Tendsto (Inv.inv : ℂ → ℂ) (𝓝[≠] 0) (coclosedCompact ℂ) := by
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  exact Filter.tendsto_inv₀_nhdsNE_zero

theorem continuousAt_invCoord {p : OnePoint ℂ} (hp : p ≠ ((0 : ℂ) : OnePoint ℂ)) :
    ContinuousAt invCoord p := by
  by_cases h : p = ∞
  · subst h
    exact continuousAt_infty'.2 tendsto_invCoord_coe
  · obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 h
    have hz : z ≠ 0 := fun hz => hp (by rw [hz])
    exact continuousAt_coe.2 (continuousAt_inv₀ hz)

theorem continuousAt_invCoordSymm_zero : ContinuousAt invCoordSymm 0 := by
  have h1 : Tendsto invCoordSymm (𝓝[≠] (0 : ℂ)) (𝓝 ∞) := by
    refine (tendsto_coe_infty.comp tendsto_inv_coclosedCompact).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (invCoordSymm_of_ne hw).symm
  rw [ContinuousAt, invCoordSymm_zero, ← nhdsNE_sup_pure (0 : ℂ), Filter.tendsto_sup]
  exact ⟨h1, by simpa only [invCoordSymm_zero] using tendsto_pure_nhds invCoordSymm 0⟩

theorem continuousAt_invCoordSymm_of_ne {w : ℂ} (hw : w ≠ 0) : ContinuousAt invCoordSymm w := by
  have h : ContinuousAt (fun v : ℂ => ((v⁻¹ : ℂ) : OnePoint ℂ)) w :=
    continuous_coe.continuousAt.comp (continuousAt_inv₀ hw)
  refine h.congr ?_
  filter_upwards [eventually_ne_nhds hw] with v hv
  exact (invCoordSymm_of_ne hv).symm

theorem continuous_invCoordSymm : Continuous invCoordSymm :=
  continuous_iff_continuousAt.2 fun w => by
    by_cases hw : w = 0
    · subst hw
      exact continuousAt_invCoordSymm_zero
    · exact continuousAt_invCoordSymm_of_ne hw

/-- The chart of `ℂP¹` at `∞`: the coordinate `w = 1/z` on `ℂP¹ ∖ {0}`. -/
def invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ where
  toFun := invCoord
  invFun := invCoordSymm
  source := {((0 : ℂ) : OnePoint ℂ)}ᶜ
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' w _ := by
    refine Set.mem_compl_singleton_iff.2 ?_
    by_cases hw : w = 0
    · rw [hw, invCoordSymm_zero]
      exact infty_ne_coe 0
    · rw [invCoordSymm_of_ne hw]
      exact fun h => hw (inv_eq_zero.1 (coe_eq_coe.1 h))
  left_inv' p hp := by
    have hp' := Set.mem_compl_singleton_iff.1 hp
    by_cases h : p = ∞
    · subst h
      simp only [invCoord_infty, invCoordSymm_zero]
    · obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 h
      have hz : z ≠ 0 := fun hz => hp' (by rw [hz])
      rw [invCoord_coe, invCoordSymm_of_ne (inv_ne_zero hz), inv_inv]
  right_inv' w _ := by
    by_cases hw : w = 0
    · simp only [hw, invCoordSymm_zero, invCoord_infty]
    · rw [invCoordSymm_of_ne hw, invCoord_coe, inv_inv]
  open_source := isOpen_compl_singleton
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_of_forall_continuousAt fun _ hp =>
    continuousAt_invCoord (Set.mem_compl_singleton_iff.1 hp)
  continuousOn_invFun := continuous_invCoordSymm.continuousOn

@[simp] theorem invChart_apply (p : OnePoint ℂ) : invChart p = invCoord p := rfl

@[simp] theorem invChart_symm_apply (w : ℂ) : invChart.symm w = invCoordSymm w := rfl

theorem invChart_source : invChart.source = {((0 : ℂ) : OnePoint ℂ)}ᶜ := rfl

theorem invChart_target : invChart.target = Set.univ := rfl

/-- The atlas `{affineChart, invChart}` of `ℂP¹`; the chart at a finite point is the affine
chart, the chart at `∞` is `w = 1/z`. -/
instance : ChartedSpace ℂ (OnePoint ℂ) where
  atlas := {affineChart, invChart}
  chartAt p := p.elim invChart fun _ => affineChart
  mem_chart_source p := by
    by_cases h : p = ∞
    · subst h
      exact Set.mem_compl_singleton_iff.2 (infty_ne_coe 0)
    · obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 h
      exact Set.mem_compl_singleton_iff.2 (coe_ne_infty z)
  chart_mem_atlas p := by
    by_cases h : p = ∞
    · subst h
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 h
      exact Set.mem_insert _ _

theorem chartAt_infty : chartAt ℂ (∞ : OnePoint ℂ) = invChart := rfl

theorem chartAt_coe (z : ℂ) : chartAt ℂ (z : OnePoint ℂ) = affineChart := rfl

/-- A chart composed with its own inverse is the identity on its domain. -/
theorem contDiffOn_symm_trans_self (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ) :
    ContDiffOn ℂ ⊤ (e.symm.trans e) (e.symm.trans e).source :=
  contDiffOn_id.congr fun z hz => by
    rw [OpenPartialHomeomorph.trans_source] at hz
    exact e.right_inv hz.1

theorem ne_zero_of_mem_source_affine_inv {z : ℂ}
    (hz : z ∈ (affineChart.symm.trans invChart).source) : z ≠ 0 := by
  rintro rfl
  rw [OpenPartialHomeomorph.trans_source] at hz
  have h2 := hz.2
  rw [Set.mem_preimage, affineChart_symm_apply, invChart_source] at h2
  exact h2 (Set.mem_singleton _)

theorem ne_zero_of_mem_source_inv_affine {w : ℂ}
    (hw : w ∈ (invChart.symm.trans affineChart).source) : w ≠ 0 := by
  rintro rfl
  rw [OpenPartialHomeomorph.trans_source] at hw
  have h2 := hw.2
  rw [Set.mem_preimage, invChart_symm_apply, invCoordSymm_zero, affineChart_source] at h2
  exact h2 (Set.mem_singleton _)

/-- The transition `z ↦ w = 1/z` from the affine chart to the chart at `∞` is analytic. -/
theorem contDiffOn_affine_inv :
    ContDiffOn ℂ ⊤ (affineChart.symm.trans invChart) (affineChart.symm.trans invChart).source :=
  ((contDiffOn_inv ℂ : ContDiffOn ℂ ⊤ (Inv.inv : ℂ → ℂ) {0}ᶜ).mono fun _ hz =>
    ne_zero_of_mem_source_affine_inv hz).congr fun _ _ => rfl

/-- The transition `w ↦ z = 1/w` from the chart at `∞` to the affine chart is analytic. -/
theorem contDiffOn_inv_affine :
    ContDiffOn ℂ ⊤ (invChart.symm.trans affineChart) (invChart.symm.trans affineChart).source :=
  ((contDiffOn_inv ℂ : ContDiffOn ℂ ⊤ (Inv.inv : ℂ → ℂ) {0}ᶜ).mono fun _ hw =>
    ne_zero_of_mem_source_inv_affine hw).congr fun w hw => by
      rw [OpenPartialHomeomorph.trans_apply, invChart_symm_apply,
        invCoordSymm_of_ne (ne_zero_of_mem_source_inv_affine hw), affineChart_apply, affine_coe]

/-- `ℂP¹` is a complex-analytic manifold: the transitions are `z ↦ z⁻¹` on `ℂ ∖ {0}`. -/
instance : IsManifold 𝓘(ℂ) ⊤ (OnePoint ℂ) := by
  refine isManifold_of_contDiffOn 𝓘(ℂ) ⊤ (OnePoint ℂ) fun e e' he he' => ?_
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ]
  change e ∈ ({affineChart, invChart} : Set (OpenPartialHomeomorph (OnePoint ℂ) ℂ)) at he
  change e' ∈ ({affineChart, invChart} : Set (OpenPartialHomeomorph (OnePoint ℂ) ℂ)) at he'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he he'
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact contDiffOn_symm_trans_self _
  · exact contDiffOn_affine_inv
  · exact contDiffOn_inv_affine
  · exact contDiffOn_symm_trans_self _

instance : IsManifold 𝓘(ℂ) 1 (OnePoint ℂ) := IsManifold.of_le le_top

variable {g : OnePoint ℂ → ℂ}

/-- The points where a function has a local quotient presentation `a / b` with `b ≠ 0`. -/
def goodSet (g : OnePoint ℂ → ℂ) : Set (OnePoint ℂ) :=
  {x | ∃ V : Set (OnePoint ℂ), IsOpen V ∧ x ∈ V ∧ ∃ a b : OnePoint ℂ → ℂ,
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) a V ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) b V ∧
      b x ≠ 0 ∧ ∀ y ∈ V, b y ≠ 0 → g y = a y / b y}

theorem isOpen_goodSet (g : OnePoint ℂ → ℂ) : IsOpen (goodSet g) := by
  refine isOpen_iff_forall_mem_open.2 fun x ⟨V, hV, hxV, a, b, ha, hb, hbx, hg⟩ => ?_
  refine ⟨V ∩ b ⁻¹' {0}ᶜ, fun y hy => ⟨V, hV, hy.1, a, b, ha, hb, hy.2, hg⟩,
    hb.continuousOn.isOpen_inter_preimage hV isOpen_compl_singleton, hxV, hbx⟩

theorem dense_goodSet (hg : IsMeromorphic ℂ g) : Dense (goodSet g) := by
  intro x
  obtain ⟨V, hV, hxV, a, b, ha, hb, hcl, hgab⟩ := hg x
  exact closure_mono (fun y (hy : y ∈ V ∧ b y ≠ 0) =>
    (⟨V, hV, hy.1, a, b, ha, hb, hy.2, hgab⟩ : y ∈ goodSet g)) (hcl hxV)

theorem continuousAt_of_mem_goodSet {x : OnePoint ℂ} (hx : x ∈ goodSet g) :
    ContinuousAt g x := by
  obtain ⟨V, hV, hxV, a, b, ha, hb, hbx, hg⟩ := hx
  have hVn : V ∈ 𝓝 x := hV.mem_nhds hxV
  have hc : ContinuousAt (fun y => a y / b y) x :=
    (ha.continuousOn.continuousAt hVn).div (hb.continuousOn.continuousAt hVn) hbx
  refine hc.congr ?_
  filter_upwards [hVn, (hb.continuousOn.continuousAt hVn).eventually_ne hbx] with y hy hby
  exact (hg y hy hby).symm

/-- A meromorphic function on `ℂP¹`, read in the chart at `x`, is meromorphic (in Mathlib's
one-variable sense) at the image of `x`. -/
theorem meromorphicAt_comp_chart_symm (hg : IsMeromorphic ℂ g) (x : OnePoint ℂ) :
    MeromorphicAt (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
  obtain ⟨V, hVo, hxV, a, b, ha, hb, hcl, hgab⟩ := hg x
  set e := chartAt ℂ x with he
  have hxs : x ∈ e.source := mem_chart_source ℂ x
  have hsymm : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target :=
    mdifferentiableOn_atlas_symm (chart_mem_atlas ℂ x)
  have hWo : IsOpen (e.target ∩ e.symm ⁻¹' V) := e.isOpen_inter_preimage_symm hVo
  have hxW : e x ∈ e.target ∩ e.symm ⁻¹' V :=
    ⟨e.map_source hxs, by simpa [Set.mem_preimage, e.left_inv hxs] using hxV⟩
  have hWn : e.target ∩ e.symm ⁻¹' V ∈ 𝓝 (e x) := hWo.mem_nhds hxW
  have hAn : ∀ c : OnePoint ℂ → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) c V →
      AnalyticAt ℂ (c ∘ e.symm) (e x) := fun c hc => by
    have : DifferentiableOn ℂ (c ∘ e.symm) (e.target ∩ e.symm ⁻¹' V) := by
      rw [← mdifferentiableOn_iff_differentiableOn]
      exact hc.comp (hsymm.mono inter_subset_left) fun y hy => hy.2
    exact this.analyticAt hWn
  have hA := hAn a ha
  have hB := hAn b hb
  have hne : ∀ᶠ w in 𝓝[≠] (e x), (b ∘ e.symm) w ≠ 0 := by
    rcases hB.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
    · exfalso
      have hcont : ContinuousAt e x := e.continuousAt hxs
      have h1 : ∀ᶠ y in 𝓝 x, b y = 0 := by
        filter_upwards [hcont.eventually h0, e.open_source.mem_nhds hxs] with y hy hys
        simpa [Function.comp_apply, e.left_inv hys] using hy
      have h2 := hcl hxV
      rw [mem_closure_iff_frequently] at h2
      exact h2 (h1.mono fun y hy hy' => hy'.2 hy)
    · exact h0
  refine (hA.meromorphicAt.div hB.meromorphicAt).congr ?_
  filter_upwards [hne, nhdsWithin_le_nhds hWn] with w hw hwW
  simp only [Function.comp_apply, Pi.div_apply] at hw ⊢
  exact (hgab _ hwW.2 hw).symm

theorem meromorphicOn_coe (hg : IsMeromorphic ℂ g) :
    MeromorphicOn (fun z : ℂ => g z) univ := fun z _ =>
  meromorphicAt_comp_chart_symm hg (z : OnePoint ℂ)

theorem meromorphicAt_inv (hg : IsMeromorphic ℂ g) :
    MeromorphicAt (fun w : ℂ => g ((w⁻¹ : ℂ) : OnePoint ℂ)) 0 := by
  have h := meromorphicAt_comp_chart_symm hg ∞
  refine h.congr ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  simp only [Function.comp_apply, chartAt_infty, invChart_symm_apply, invCoordSymm_of_ne hw]

theorem isMeromorphic_affine : IsMeromorphic ℂ affine := by
  intro p
  by_cases hp : p = ∞
  · subst hp
    refine ⟨{((0 : ℂ) : OnePoint ℂ)}ᶜ, isOpen_compl_singleton,
      mem_compl_singleton_iff.2 (infty_ne_coe 0), fun _ => 1, invCoord, mdifferentiableOn_const,
      mdifferentiableOn_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ (∞ : OnePoint ℂ)), ?_, ?_⟩
    · have hd : Dense ({((0 : ℂ) : OnePoint ℂ)}ᶜ ∩ {∞}ᶜ) :=
        (dense_compl_singleton _).inter_of_isOpen_left (dense_compl_singleton _)
          isOpen_compl_singleton
      refine fun y _ => (hd.closure_eq ▸ mem_univ y : y ∈ closure _) |> closure_mono ?_
      rintro y ⟨hy0, hyi⟩
      refine ⟨hy0, ?_⟩
      obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 hyi
      have hz : z ≠ 0 := fun hz => hy0 (by rw [hz]; rfl)
      simpa using hz
    · intro y _ hy
      have hyi : y ≠ ∞ := by rintro rfl; exact hy rfl
      obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 hyi
      simp
  · obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 hp
    refine ⟨{∞}ᶜ, isOpen_compl_singleton, mem_compl_singleton_iff.2 (coe_ne_infty z), affine,
      fun _ => 1,
      mdifferentiableOn_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ (z : OnePoint ℂ)),
      mdifferentiableOn_const,
      fun y hy => subset_closure ⟨hy, one_ne_zero⟩, fun y _ _ => by simp⟩

theorem not_isGenericallyAlgDependent_affine :
    ¬ IsGenericallyAlgDependent (fun _ : Fin 1 => affine) := by
  rintro ⟨P, hP, U, -, hUd, hv⟩
  have hS : Dense (((↑) : ℂ → OnePoint ℂ) ⁻¹' U) := hUd.preimage isOpenMap_coe
  have hφ : Continuous fun z : ℂ => MvPolynomial.eval (fun _ : Fin 1 => z) P :=
    (MvPolynomial.continuous_eval (p := P)).comp (continuous_pi fun _ => continuous_id)
  have h0 : ∀ z : ℂ, MvPolynomial.eval (fun _ : Fin 1 => z) P = 0 := fun z =>
    congrFun (hφ.ext_on hS continuous_const fun z hz => by
      have := hv _ hz
      simp only [affine_coe] at this
      exact this) z
  refine hP (MvPolynomial.funext fun x => ?_)
  have hx : x = fun _ => x 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [map_zero, hx]
  exact h0 (x 0)

theorem codiscrete_iff {S : Set ℂ} :
    S ∈ codiscreteWithin (univ : Set ℂ) ↔ ∀ x, S ∈ 𝓝[≠] x := by
  simp [mem_codiscreteWithin_iff_forall_mem_nhdsNE]

theorem eq_of_eventuallyEq_nhdsNE {f f' : ℂ → ℂ} {z : ℂ} (hf : ContinuousAt f z)
    (hf' : ContinuousAt f' z) (h : f =ᶠ[𝓝[≠] z] f') : f z = f' z :=
  tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hf'.tendsto.mono_left nhdsWithin_le_nhds).congr' h.symm)

theorem exists_bound_of_nhdsNE_inv {Q : ℂ → Prop} (h : ∀ᶠ w in 𝓝[≠] (0 : ℂ), Q w⁻¹) :
    ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → Q z := by
  have h' : ∀ᶠ z in Bornology.cobounded ℂ, Q z := by
    filter_upwards [tendsto_inv₀_cobounded'.eventually h] with z hz
    simpa using hz
  obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1 h'
  exact ⟨R, fun z hz => hR (by simpa using hz)⟩

theorem eventually_norm_inv_gt (R : ℝ) : ∀ᶠ w in 𝓝[≠] (0 : ℂ), R < ‖w⁻¹‖ := by
  have h : ∀ᶠ z in Bornology.cobounded ℂ, R < ‖z‖ :=
    tendsto_norm_cobounded_atTop.eventually_gt_atTop R
  exact (tendsto_inv₀_nhdsNE_zero (α := ℂ)).eventually h

/-- Liouville at `∞`: an entire function with a limit at `∞` is constant. -/
theorem eq_of_tendsto_inv {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ}
    (hc : Tendsto (fun w => f w⁻¹) (𝓝[≠] 0) (𝓝 c)) (z : ℂ) : f z = c := by
  refine hf.apply_eq_of_tendsto_cocompact z ?_
  rw [← Metric.cobounded_eq_cocompact]
  have := hc.comp tendsto_inv₀_cobounded'
  simpa [Function.comp_def] using this

theorem zpow_toNat_mul {a : ℂ} (ha : a ≠ 0) (n : ℤ) :
    a ^ (-n).toNat * a ^ n = a ^ n.toNat := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ ha]
  congr 1
  omega

/-- A function meromorphic on `ℂ` and at `∞` agrees off a discrete set with `p / q`. -/
theorem exists_rational {G : ℂ → ℂ} (hG : MeromorphicOn G univ)
    (hI : MeromorphicAt (fun w => G w⁻¹) 0) :
    ∃ p q : Polynomial ℂ, q ≠ 0 ∧ ∀ᶠ z in codiscreteWithin (univ : Set ℂ),
      q.eval z * G z = p.eval z := by
  by_cases htop : ∃ z, meromorphicOrderAt G z = ⊤
  · obtain ⟨z₀, hz₀⟩ := htop
    refine ⟨0, 1, one_ne_zero, codiscrete_iff.2 fun x => ?_⟩
    have hx : meromorphicOrderAt G x = ⊤ := by
      by_contra hx
      exact hG.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ x)
        (mem_univ z₀) hx hz₀
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 hx] with z hz
    simp [hz]
  push Not at htop
  have hItop : meromorphicOrderAt (fun w => G w⁻¹) 0 ≠ ⊤ := by
    intro h
    obtain ⟨R, hR⟩ := exists_bound_of_nhdsNE_inv (Q := fun z => G z = 0)
      (meromorphicOrderAt_eq_top_iff.1 h)
    have hopen : IsOpen {z : ℂ | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
    have hz₀ : R < ‖((|R| + 1 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [le_abs_self R]
    exact htop _ (meromorphicOrderAt_eq_top_iff.2 (eventually_nhdsWithin_of_eventually_nhds
      (Filter.eventually_of_mem (hopen.mem_nhds hz₀) fun z hz => hR z hz)))
  obtain ⟨R₀, hR₀⟩ : ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → AnalyticAt ℂ G z ∧ G z ≠ 0 := by
    refine exists_bound_of_nhdsNE_inv ?_
    filter_upwards [hI.eventually_analyticAt,
      (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hI).1 hItop, self_mem_nhdsWithin]
      with w hw hw' hw0
    refine ⟨?_, hw'⟩
    have hG' : G = (fun w => G w⁻¹) ∘ Inv.inv := funext fun z => by simp
    rw [hG']
    exact hw.comp_of_eq (analyticAt_inv (inv_ne_zero hw0)) (inv_inv w)
  set d : ℂ → ℤ := ⇑(MeromorphicOn.divisor G univ) with hd
  have hd0 : ∀ z : ℂ, R₀ < ‖z‖ → d z = 0 := fun z hz => by
    obtain ⟨han, hne⟩ := hR₀ z hz
    rw [hd, MeromorphicOn.divisor_apply hG (mem_univ z),
      (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero han.meromorphicAt).1
        ⟨G z, hne, han.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩]
    rfl
  have hfin : (MeromorphicOn.divisor G univ).support.Finite := by
    have hloc : LocallyFiniteSupport d := fun z =>
      (MeromorphicOn.divisor G univ).supportLocallyFiniteWithinDomain z (mem_univ z)
    refine (hloc.finite_inter_support_of_isCompact (isCompact_closedBall (0 : ℂ) R₀)).subset
      fun z hz => ⟨?_, hz⟩
    by_contra hzb
    exact hz (hd0 z (by simpa using hzb))
  obtain ⟨h, hh, hh0, hGh⟩ := MeromorphicOn.extract_zeros_poles hG (fun u => htop u) hfin
  set s : Finset ℂ := hfin.toFinset with hs
  have hRf : (∏ᶠ u, (· - u) ^ d u) = ∏ u ∈ s, (· - u) ^ d u := by
    refine finprod_eq_prod_of_mulSupport_subset _ ?_
    rw [Function.FactorizedRational.mulSupport, hs, Set.Finite.coe_toFinset]
  have hRfz : ∀ z, (∏ᶠ u, (· - u) ^ d u) z = ∏ u ∈ s, (z - u) ^ d u := fun z => by
    rw [hRf, Finset.prod_apply]
    rfl
  rw [← hd] at hGh
  have hhd : Differentiable ℂ h := fun z => (hh z (mem_univ z)).differentiableAt
  have hhne : ∀ z, h z ≠ 0 := fun z => hh0 ⟨z, mem_univ z⟩
  have hhz : ∀ z : ℂ, R₀ < ‖z‖ → h z = G z / ∏ u ∈ s, (z - u) ^ d u := fun z hz => by
    have hR : AnalyticAt ℂ (∏ᶠ u, (· - u) ^ d u) z :=
      Function.FactorizedRational.analyticAt (hd0 z hz).ge
    have hRne : (∏ᶠ u, (· - u) ^ d u) z ≠ 0 :=
      Function.FactorizedRational.ne_zero (hd0 z hz)
    have heq := eq_of_eventuallyEq_nhdsNE (hR₀ z hz).1.continuousAt
      (hR.continuousAt.smul (hhd z).continuousAt) (codiscrete_iff.1 hGh z)
    rw [Pi.smul_apply', smul_eq_mul] at heq
    rw [← hRfz, heq, mul_div_cancel_left₀ _ hRne]
  have hRinf : MeromorphicAt (fun w : ℂ => ∏ u ∈ s, (w⁻¹ - u) ^ d u) 0 := by
    fun_prop
  have hH : MeromorphicAt (fun w => h w⁻¹) 0 := by
    refine (hI.div hRinf).congr ?_
    filter_upwards [eventually_norm_inv_gt R₀] with w hw
    simp only [Pi.div_apply]
    rw [hhz _ hw]
  have hHtop : meromorphicOrderAt (fun w => h w⁻¹) 0 ≠ ⊤ :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hH).2
      (Eventually.of_forall fun w => hhne w⁻¹)
  obtain ⟨c, hc⟩ : ∃ c, ∀ z, h z = c := by
    rcases le_or_gt 0 (meromorphicOrderAt (fun w => h w⁻¹) 0) with hk | hk
    · obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hH hk
      exact ⟨c, eq_of_tendsto_inv hhd hc⟩
    · have hk' : 0 ≤ meromorphicOrderAt (fun w => h w⁻¹)⁻¹ 0 := by
        rw [meromorphicOrderAt_inv]
        lift meromorphicOrderAt (fun w => h w⁻¹) 0 to ℤ using hHtop with k hk''
        rw [← WithTop.LinearOrderedAddCommGroup.coe_neg]
        exact_mod_cast (neg_pos.2 (by exact_mod_cast hk)).le
      obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hH.inv hk'
      have hinv := eq_of_tendsto_inv (hhd.inv hhne) (c := c) (hc.congr fun w => rfl)
      exact ⟨c⁻¹, fun z => by rw [← hinv z, Pi.inv_apply, inv_inv]⟩
  refine ⟨Polynomial.C c * ∏ u ∈ s, (Polynomial.X - Polynomial.C u) ^ (d u).toNat,
    ∏ u ∈ s, (Polynomial.X - Polynomial.C u) ^ (-d u).toNat,
    Finset.prod_ne_zero_iff.2 fun u _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero u), ?_⟩
  filter_upwards [hGh, compl_finite_mem_codiscreteWithin (s := univ) s.finite_toSet]
    with z hz hzs
  rw [hz, Pi.smul_apply', smul_eq_mul, hRfz, hc]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X]
  rw [← mul_assoc, ← Finset.prod_mul_distrib, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun u hu => zpow_toNat_mul (sub_ne_zero.2 ?_) _
  rintro rfl
  exact hzs hu

/-- Any two functions of the form `p₀ / q₀`, `p₁ / q₁` satisfy a common nonzero polynomial
relation: a localisation of `ℂ[X]` has transcendence degree `1` over `ℂ`. -/
theorem exists_relation (p₀ q₀ p₁ q₁ : Polynomial ℂ) (hq₀ : q₀ ≠ 0) (hq₁ : q₁ ≠ 0) :
    ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧ ∀ (z : ℂ) (x : Fin 2 → ℂ), q₀.eval z ≠ 0 →
      q₁.eval z ≠ 0 → q₀.eval z * x 0 = p₀.eval z → q₁.eval z * x 1 = p₁.eval z →
        MvPolynomial.eval x P = 0 := by
  set Q := q₀ * q₁ with hQdef
  have hQ : Q ≠ 0 := mul_ne_zero hq₀ hq₁
  have hle : Submonoid.powers Q ≤ nonZeroDivisors (Polynomial ℂ) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hQ
  have : IsDomain (Localization.Away Q) := IsLocalization.isDomain_localization hle
  have : FaithfulSMul (Polynomial ℂ) (Localization.Away Q) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (IsLocalization.injective (Localization.Away Q) hle)
  let a : Fin 2 → Localization.Away Q :=
    ![algebraMap _ _ (p₀ * q₁) * IsLocalization.Away.invSelf Q,
      algebraMap _ _ (p₁ * q₀) * IsLocalization.Away.invSelf Q]
  have hnot : ¬ AlgebraicIndependent ℂ a := by
    intro hind
    have h1 := hind.cardinalMk_le_trdeg
    have h2 : Algebra.trdeg ℂ (Localization.Away Q) = 1 := by
      have hadd := trdeg_add_eq ℂ (Polynomial ℂ) (A := Localization.Away Q)
      have halg := IsLocalization.isAlgebraic (Localization.Away Q) (Submonoid.powers Q)
      rw [trdeg_eq_zero (R := Polynomial ℂ) (A := Localization.Away Q),
        Polynomial.trdeg_of_isDomain, add_zero] at hadd
      exact hadd.symm
    rw [h2, Cardinal.mk_fin] at h1
    norm_num at h1
  rw [algebraicIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨P, hPa, hP⟩ := hnot
  refine ⟨P, hP, fun z x h0 h1 e0 e1 => ?_⟩
  have hQz : Q.eval z ≠ 0 := by rw [hQdef, Polynomial.eval_mul]; exact mul_ne_zero h0 h1
  have hunit : ∀ y : Submonoid.powers Q, IsUnit (Polynomial.aeval z (y : Polynomial ℂ)) := by
    rintro ⟨y, n, rfl⟩
    simp only [map_pow, Polynomial.coe_aeval_eq_eval]
    exact (IsUnit.mk0 _ hQz).pow n
  let ev : Localization.Away Q →ₐ[ℂ] ℂ := IsLocalization.liftAlgHom hunit
  have hev : ∀ r : Polynomial ℂ, ev (algebraMap _ _ r) = r.eval z := fun r => by
    simp [ev, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  have hinv : ev (IsLocalization.Away.invSelf Q) = (Q.eval z)⁻¹ := by
    have := congrArg ev (IsLocalization.Away.mul_invSelf (S := Localization.Away Q) Q)
    rw [map_mul, map_one, hev] at this
    exact eq_inv_of_mul_eq_one_right this
  have hQz' : Q.eval z = q₀.eval z * q₁.eval z := by rw [hQdef, Polynomial.eval_mul]
  have ha0 : ev (a 0) = x 0 := by
    have : ev (a 0) = p₀.eval z * q₁.eval z * (Q.eval z)⁻¹ := by
      simp only [a, Matrix.cons_val_zero, map_mul, hev, hinv]
    rw [this, hQz', ← e0]
    field_simp
  have ha1 : ev (a 1) = x 1 := by
    have : ev (a 1) = p₁.eval z * q₀.eval z * (Q.eval z)⁻¹ := by
      simp only [a, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, hev, hinv]
    rw [this, hQz', ← e1]
    field_simp
  have hx : x = fun i => ev (a i) := by
    funext i
    fin_cases i
    · exact ha0.symm
    · exact ha1.symm
  have := congrArg ev hPa
  rw [map_zero, MvPolynomial.comp_aeval_apply] at this
  rw [hx, ← MvPolynomial.coe_aeval_eq_eval]
  exact this

/-- A meromorphic function on `ℂP¹` is `p / q` at every finite point of its good set. -/
theorem rational_on_goodSet (hg : IsMeromorphic ℂ g) :
    ∃ p q : Polynomial ℂ, q ≠ 0 ∧
      ∀ z : ℂ, (z : OnePoint ℂ) ∈ goodSet g → q.eval z * g z = p.eval z := by
  obtain ⟨p, q, hq, hev⟩ := exists_rational (meromorphicOn_coe hg) (meromorphicAt_inv hg)
  refine ⟨p, q, hq, fun z hz => ?_⟩
  have hc : ContinuousAt (fun z : ℂ => g z) z :=
    (continuousAt_of_mem_goodSet hz).comp continuous_coe.continuousAt
  exact eq_of_eventuallyEq_nhdsNE (q.continuous.continuousAt.mul hc) p.continuous.continuousAt
    (codiscrete_iff.1 hev z)

/-- **The Riemann sphere `ℂP¹` is a Moishezon space**: compact, connected, of complex
dimension `1`, with the meromorphic function `z` transcendental over `ℂ` and any two meromorphic
functions algebraically dependent (both are rational in `z`).
Original citation: Milne, Lectures on Étale Cohomology, p. 57.
See more: Coman, Ma, Marinescu, Tian's theorem for Moishezon spaces, arXiv:2407.03193, §1 (smooth
projective varieties are Moishezon; here the projective line `ℙ¹_ℂ`).
Catalogue: nt-def-moishezon-space. -/
theorem moishCP1 : IsMoishezon ℂ (OnePoint ℂ) where
  compactSpace := inferInstance
  connectedSpace := inferInstance
  exists_independent := by
    rw [Module.finrank_self]
    exact ⟨fun _ => affine, fun _ => isMeromorphic_affine, not_isGenericallyAlgDependent_affine⟩
  dependent := by
    rw [Module.finrank_self]
    intro g hg
    obtain ⟨p₀, q₀, hq₀, h₀⟩ := rational_on_goodSet (hg 0)
    obtain ⟨p₁, q₁, hq₁, h₁⟩ := rational_on_goodSet (hg 1)
    obtain ⟨P, hP, hPev⟩ := exists_relation p₀ q₀ p₁ q₁ hq₀ hq₁
    set W : Set ℂ := {z | (q₀ * q₁).eval z ≠ 0} with hW
    have hWo : IsOpen W := isOpen_ne_fun (q₀ * q₁).continuous continuous_const
    have hWd : Dense W := by
      have hfin : {z : ℂ | (q₀ * q₁).eval z = 0}.Finite :=
        Polynomial.finite_setOfPred_isRoot (mul_ne_zero hq₀ hq₁)
      simpa [hW, Set.compl_ofPred] using hfin.countable.dense_compl ℂ
    have hgood := (isOpen_goodSet (g 0)).inter (isOpen_goodSet (g 1))
    refine ⟨P, hP, goodSet (g 0) ∩ goodSet (g 1) ∩ ((↑) '' W), hgood.inter (isOpenMap_coe W hWo),
      ((dense_goodSet (hg 0)).inter_of_isOpen_left (dense_goodSet (hg 1))
        (isOpen_goodSet _)).inter_of_isOpen_left (denseRange_coe.dense_image continuous_coe hWd)
        hgood, ?_⟩
    rintro x ⟨⟨hx0, hx1⟩, z, hzW, rfl⟩
    have hzW' : q₀.eval z * q₁.eval z ≠ 0 := by simpa [hW] using hzW
    exact hPev z (fun i => g i z) (left_ne_zero_of_mul hzW') (right_ne_zero_of_mul hzW')
      (h₀ z hx0) (h₁ z hx1)

end NT.Witnesses.AlgebraicGeometry.Analytic.Moishezon
