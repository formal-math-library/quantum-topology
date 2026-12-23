import Canon.NumberTheory.ModularForms.EichlerShimura.Period
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Algebra.Module.ZLattice.Basic

open Manifold Set Filter Topology

noncomputable section

namespace NT.Witnesses.NumberTheory.ModularForms.EichlerShimura.Period

variable (L : PeriodPair)

/-- The projection `π : ℂ → ℂ ⧸ Λ`. -/
def torusMk : ℂ → L.Torus := QuotientAddGroup.mk

theorem continuous_torusMk : Continuous (torusMk L) := continuous_quot_mk

theorem isOpenMap_torusMk : IsOpenMap (torusMk L) := QuotientAddGroup.isOpenMap_coe

theorem surjective_torusMk : Function.Surjective (torusMk L) := QuotientAddGroup.mk_surjective

theorem torusMk_eq_iff (a b : ℂ) : torusMk L a = torusMk L b ↔ a - b ∈ L.lattice := by
  rw [torusMk, QuotientAddGroup.eq_iff_sub_mem]
  rfl

instance : IsClosed (L.lattice.toAddSubgroup : Set ℂ) := ⟨L.isClosed_lattice.isOpen_compl⟩

instance : T2Space L.Torus := inferInstance

/-- The lattice is uniformly discrete. -/
theorem exists_radius : ∃ r : ℝ, 0 < r ∧ ∀ l ∈ L.lattice, ‖l‖ < 2 * r → l = 0 := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({0} : Set L.lattice)) 0 rfl
  refine ⟨ε / 2, by positivity, fun l hl hn => ?_⟩
  have : (⟨l, hl⟩ : L.lattice) ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, Subtype.dist_eq]
    simpa using (show ‖l‖ < ε by linarith)
  simpa using h this

/-- A radius `r` with `‖l‖ ≥ 2r` for every nonzero lattice vector `l`. -/
def radius : ℝ := (exists_radius L).choose

theorem radius_pos : 0 < radius L := (exists_radius L).choose_spec.1

theorem eq_zero_of_norm_lt (l : ℂ) (hl : l ∈ L.lattice) (hn : ‖l‖ < 2 * radius L) : l = 0 :=
  (exists_radius L).choose_spec.2 l hl hn

theorem injOn_torusMk (a : ℂ) : InjOn (torusMk L) (Metric.ball a (radius L)) := by
  intro x hx y hy hxy
  have h1 := Metric.mem_ball.mp hx
  have h2 := Metric.mem_ball.mp hy
  refine sub_eq_zero.mp (eq_zero_of_norm_lt L _ ((torusMk_eq_iff L x y).mp hxy) ?_)
  calc ‖x - y‖ = dist x y := (dist_eq_norm x y).symm
    _ ≤ dist x a + dist y a := dist_triangle_right _ _ _
    _ < 2 * radius L := by linarith

/-- The inverse of a chart: `π` on the ball of radius `r` around `a`. -/
def localSection (a : ℂ) : OpenPartialHomeomorph ℂ L.Torus :=
  OpenPartialHomeomorph.ofContinuousOpen
    ((injOn_torusMk L a).toPartialEquiv _ _) (continuous_torusMk L).continuousOn
    (isOpenMap_torusMk L) Metric.isOpen_ball

theorem localSection_apply (a z : ℂ) : localSection L a z = torusMk L z := rfl

theorem localSection_source (a : ℂ) :
    (localSection L a).source = Metric.ball a (radius L) := rfl

theorem localSection_target (a : ℂ) :
    (localSection L a).target = torusMk L '' Metric.ball a (radius L) := rfl

/-- The local lift `q ↦ (localSection a)⁻¹ q` of a point of the torus differs, locally around any
`z₀` with `π z₀` in its domain, from the identity by a constant lattice vector. -/
theorem eventuallyEq_lift (a z₀ : ℂ) (hz₀ : torusMk L z₀ ∈ (localSection L a).target) :
    (fun z => (localSection L a).symm (torusMk L z)) =ᶠ[𝓝 z₀]
      fun z => z + ((localSection L a).symm (torusMk L z₀) - z₀) := by
  set g := fun z => (localSection L a).symm (torusMk L z)
  have hmem : ∀ᶠ z in 𝓝 z₀, torusMk L z ∈ (localSection L a).target :=
    (continuous_torusMk L).continuousAt.preimage_mem_nhds
      ((localSection L a).open_target.mem_nhds hz₀)
  have hcont : ContinuousAt g z₀ :=
    ((localSection L a).continuousAt_symm hz₀).comp (continuous_torusMk L).continuousAt
  have hlat : ∀ z, torusMk L z ∈ (localSection L a).target → g z - z ∈ L.lattice := by
    intro z hz
    rw [← torusMk_eq_iff, ← localSection_apply L a]
    exact (localSection L a).right_inv hz
  have hclose : ∀ᶠ z in 𝓝 z₀, dist (g z - z) (g z₀ - z₀) < 2 * radius L :=
    (hcont.sub continuousAt_id).eventually
      (Metric.ball_mem_nhds _ (by linarith [radius_pos L]))
  filter_upwards [hmem, hclose] with z hz hd
  have h := eq_zero_of_norm_lt L _
    (sub_mem (hlat z hz) (hlat z₀ hz₀)) (by rwa [← dist_eq_norm])
  change g z = z + (g z₀ - z₀)
  linear_combination h

theorem contDiffAt_lift {n : WithTop ℕ∞} (a z₀ : ℂ)
    (hz₀ : torusMk L z₀ ∈ (localSection L a).target) :
    ContDiffAt ℂ n (fun z => (localSection L a).symm (torusMk L z)) z₀ :=
  (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq (eventuallyEq_lift L a z₀ hz₀)

/-- A chosen representative in `ℂ` of a point of the torus. -/
def rep (q : L.Torus) : ℂ := (surjective_torusMk L q).choose

theorem torusMk_rep (q : L.Torus) : torusMk L (rep L q) = q :=
  (surjective_torusMk L q).choose_spec

/-- The complex charts of `ℂ ⧸ Λ`: local inverses of `π`. -/
instance : ChartedSpace ℂ L.Torus where
  atlas := range fun a => (localSection L a).symm
  chartAt q := (localSection L (rep L q)).symm
  mem_chart_source q :=
    ⟨rep L q, Metric.mem_ball_self (radius_pos L), torusMk_rep L q⟩
  chart_mem_atlas q := ⟨rep L q, rfl⟩

theorem chartAt_torus (q : L.Torus) : chartAt ℂ q = (localSection L (rep L q)).symm := rfl

instance : IsManifold 𝓘(ℂ) ⊤ L.Torus := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨a, rfl⟩ ⟨b, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
    preimage_id_eq, id_eq, inter_univ, Function.id_comp, Function.comp_id,
    OpenPartialHomeomorph.symm_symm]
  intro z hz
  have hz' : z ∈ (localSection L a).source ∧
      localSection L a z ∈ (localSection L b).symm.source := by
    simpa [OpenPartialHomeomorph.trans_source] using hz
  exact (contDiffAt_lift L b z hz'.2).contDiffWithinAt

instance : CompactSpace L.Torus := by
  let b := L.basis
  have hK : IsCompact (closure (ZSpan.fundamentalDomain b)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (ZSpan.fundamentalDomain_isBounded b).closure
  refine ⟨?_⟩
  convert hK.image (continuous_torusMk L)
  refine (eq_univ_of_forall fun q => ?_).symm
  obtain ⟨z, rfl⟩ := surjective_torusMk L q
  refine ⟨ZSpan.fract b z, subset_closure (ZSpan.fract_mem_fundamentalDomain b z), ?_⟩
  rw [torusMk_eq_iff, ZSpan.fract_apply, sub_sub_cancel_left, neg_mem_iff,
    L.lattice_eq_span_range_basis]
  exact (ZSpan.floor b z).2

theorem mdifferentiable_torusMk : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (torusMk L) := by
  intro z
  rw [mdifferentiableAt_iff]
  refine ⟨(continuous_torusMk L).continuousAt, ?_⟩
  have h : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) z (torusMk L) =
      fun w => (localSection L (rep L (torusMk L z))).symm (torusMk L w) := by
    ext w
    simp [writtenInExtChartAt, chartAt_torus, chartAt_self_eq]
  rw [h]
  refine ((contDiffAt_lift (n := 1) L _ z ?_).differentiableAt one_ne_zero).differentiableWithinAt
  exact mem_chart_source ℂ (torusMk L z)

/-- The constant family `ℂ × (ℂ ⧸ Λ) → ℂ` of the complex torus of a lattice `Λ`, with zero
section `s ↦ (s, 0)`; every fibre is `ℂ ⧸ Λ`, uniformized by `a ↦ (s, π a)`. -/
def constantFamily :
    EllipticFamily 𝓘(ℂ) ℂ (𝓘(ℂ).prod 𝓘(ℂ)) (ℂ × L.Torus) where
  proj := Prod.fst
  zero s := (s, 0)
  mdifferentiable_proj := mdifferentiable_fst
  mdifferentiable_zero := mdifferentiable_id.prodMk mdifferentiable_const
  proj_zero _ := rfl
  isProperMap_proj := isProperMap_fst_of_compactSpace
  surjective_mfderiv_proj x := by
    rw [mfderiv_fst]
    exact fun v => ⟨(v, 0), rfl⟩
  exists_uniformization s := by
    refine ⟨L, fun a => (s, torusMk L a), mdifferentiable_const.prodMk (mdifferentiable_torusMk L),
      rfl, ?_, fun a b => ?_⟩
    · ext ⟨t, q⟩
      simp only [mem_range, Prod.mk.injEq, mem_preimage, mem_singleton_iff]
      refine ⟨fun ⟨a, h1, _⟩ => h1.symm, fun h => ⟨rep L q, h.symm, torusMk_rep L q⟩⟩
    · simp [torusMk_eq_iff]

/-- The family of the Gaussian elliptic curve `ℂ ⧸ (ℤ i + ℤ)`: the constant family
`ℂ × (ℂ ⧸ Λ_i) → ℂ` of the lattice `Λ_i = ℤ i + ℤ` of `i ∈ ℍ`. -/
def gaussianFamily : EllipticFamily 𝓘(ℂ) ℂ (𝓘(ℂ).prod 𝓘(ℂ))
    (ℂ × (UpperHalfPlane.periodPair UpperHalfPlane.I).Torus) :=
  constantFamily _

/-- Test (positive instance): for every lattice `Λ` the constant family `ℂ × (ℂ ⧸ Λ) → ℂ` of
the torus `ℂ ⧸ Λ` (the source's `ℂ/Λ`, spread over the non-empty base `ℂ`) is an elliptic family;
the witness `constantFamily`. -/
theorem nonempty_ellipticFamily :
    Nonempty (EllipticFamily 𝓘(ℂ) ℂ (𝓘(ℂ).prod 𝓘(ℂ)) (ℂ × L.Torus)) :=
  ⟨constantFamily L⟩

end NT.Witnesses.NumberTheory.ModularForms.EichlerShimura.Period
