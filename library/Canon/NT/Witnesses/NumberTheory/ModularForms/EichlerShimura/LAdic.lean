import Canon.NumberTheory.ModularForms.EichlerShimura.LAdic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Algebra.Module.ZLattice.Basic

open Manifold Set Filter Topology

noncomputable section

namespace NT.Witnesses.NumberTheory.ModularForms.EichlerShimura.LAdic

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

/-- The constant family `ℂ × (ℂ ⧸ Λ) → ℂ` of the torus of `Λ`, with zero section `s ↦ (s, 0)`. -/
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

/-- The charts of `ℂ × (ℂ ⧸ Λ)` at the points `(s, 0)` of the zero section are all the same. -/
theorem chartAt_zero (s s₀ : ℂ) :
    chartAt (ModelProd ℂ ℂ) ((s, 0) : ℂ × L.Torus) = chartAt (ModelProd ℂ ℂ) (s₀, 0) := rfl

/-- In the chart at `(s₀, 0)`, the tangent vector `(0, 1)` at `(s, 0)` has coordinates `(0, 1)`. -/
theorem trivializationAt_zero (s s₀ : ℂ) :
    (trivializationAt (ℂ × ℂ) (TangentSpace (𝓘(ℂ).prod 𝓘(ℂ))) ((s₀, 0) : ℂ × L.Torus)
      ⟨(s, 0), ((0 : ℂ), (1 : ℂ))⟩).2 = ((0 : ℂ), (1 : ℂ)) := by
  rw [TangentBundle.trivializationAt_apply, chartAt_zero L s s₀]
  set e := extChartAt (𝓘(ℂ).prod 𝓘(ℂ)) ((s₀, 0) : ℂ × L.Torus)
  have hy : e (s, 0) ∈ e.target := by
    refine e.map_source ?_
    rw [extChartAt_source, ← chartAt_zero L s s₀]
    exact mem_chart_source _ _
  have hid : (e ∘ e.symm) =ᶠ[𝓝 (e (s, 0))] id := by
    filter_upwards [extChartAt_target_mem_nhds' hy] with z hz using e.right_inv hz
  change fderivWithin ℂ (e ∘ e.symm) (range (𝓘(ℂ).prod 𝓘(ℂ))) (e (s, 0)) _ = _
  rw [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ, hid.fderiv_eq, fderiv_id]
  rfl

/-- `ψ⁻¹(1) = (0, 1)` lies in `Lie(E/S)`, the kernel of `d proj` at `(s, 0)`. -/
theorem mem_lieAlgebra (s : ℂ) :
    (((0 : ℂ), (1 : ℂ)) : TangentSpace (𝓘(ℂ).prod 𝓘(ℂ)) ((s, 0) : ℂ × L.Torus)) ∈
      (constantFamily L).lieAlgebra s := by
  change mfderiv (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) Prod.fst ((s, 0) : ℂ × L.Torus) ((0 : ℂ), (1 : ℂ)) = 0
  rw [mfderiv_fst]
  rfl

/-- The constant curve `ℂ × (ℂ ⧸ Λ) → ℂ` with `ψ⁻¹(1) = ∂/∂z` along the zero section. -/
def constantCurve : AnalyticEllipticCurve 𝓘(ℂ) ℂ where
  E := ℂ × L.Torus
  family := constantFamily L
  lieBasis s := ⟨((0 : ℂ), (1 : ℂ)), mem_lieAlgebra L s⟩
  lieBasis_ne_zero s h := by
    have := congrArg (fun v => (v.1 : ℂ × ℂ).2) h
    exact one_ne_zero this
  mdifferentiable_lieBasis s₀ := by
    rw [mdifferentiableAt_totalSpace]
    refine ⟨(mdifferentiable_id.prodMk mdifferentiable_const) s₀, ?_⟩
    change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) (fun s : ℂ =>
      (trivializationAt (ℂ × ℂ) (TangentSpace (𝓘(ℂ).prod 𝓘(ℂ))) ((s₀, 0) : ℂ × L.Torus)
        ⟨(s, 0), ((0 : ℂ), (1 : ℂ))⟩).2) s₀
    simp_rw [trivializationAt_zero L _ s₀]
    exact mdifferentiableAt_const

/-- The uniformisation `a ↦ (s, π a)` of the fibre of the constant curve at `s`. -/
theorem isUniformization (s : ℂ) :
    (constantCurve L).IsUniformization s L
      fun a => (show (constantCurve L).E from (s, torusMk L a)) := by
  refine ⟨mdifferentiable_const.prodMk (mdifferentiable_torusMk L), rfl, ?_, fun a b => ?_⟩
  · change range (fun a => ((s, torusMk L a) : ℂ × L.Torus)) = Prod.fst ⁻¹' {s}
    ext ⟨t, q⟩
    simp only [mem_range, Prod.mk.injEq, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨a, h1, _⟩ => h1.symm, fun h => ⟨rep L q, h.symm, torusMk_rep L q⟩⟩
  · change ((s, torusMk L a) : ℂ × L.Torus) = (s, torusMk L b) ↔ _
    simp [torusMk_eq_iff]

/-- `Λ = ℤω₁ + ℤω₂ + ℤnω₁ + ℤnω₂`: `ω₁, ω₂` span `Λ/nΛ`. -/
theorem lattice_eq_span (n : ℕ) :
    L.lattice = Submodule.span ℤ {L.ω₁, L.ω₂, (n : ℂ) * L.ω₁, (n : ℂ) * L.ω₂} := by
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · intro x hx
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · have h1 := L.ω₁_mem_lattice
    have h2 := L.ω₂_mem_lattice
    have hn : ∀ x ∈ L.lattice, (n : ℂ) * x ∈ L.lattice := fun x hx => by
      simpa using L.lattice.smul_mem (n : ℤ) hx
    rintro _ (rfl | rfl | rfl | rfl)
    exacts [h1, h2, hn _ h1, hn _ h2]

/-- The full level-`n` structure `P = π(ω₁/n)`, `Q = π(ω₂/n)` on the constant curve. -/
def levelStructure (n : ℕ) : (constantCurve L).FullLevelStructure n where
  P s := (s, torusMk L (L.ω₁ / n))
  Q s := (s, torusMk L (L.ω₂ / n))
  mdifferentiable_P := mdifferentiable_id.prodMk mdifferentiable_const
  mdifferentiable_Q := mdifferentiable_id.prodMk mdifferentiable_const
  isBasis s := ⟨L, fun a => (show (constantCurve L).E from (s, torusMk L a)), L.ω₁, L.ω₂,
    isUniformization L s, lattice_eq_span L n, rfl, rfl⟩

/-- The Gaussian elliptic curve `ℂ ⧸ (ℤ i + ℤ)` as the constant family over `ℂ`, with
`ψ⁻¹(1) = ∂/∂z` (Deligne, Sém. Bourbaki 355, §3, proof of Prop. 3.8: `E/S` with `ψ`). -/
def gaussianCurve : AnalyticEllipticCurve 𝓘(ℂ) ℂ :=
  constantCurve (UpperHalfPlane.periodPair UpperHalfPlane.I)

/-- The full level-`3` structure `P = π(i/3)`, `Q = π(1/3)` on the Gaussian curve, a point of
`G_3^a(ℂ)` (Deligne, Sém. Bourbaki 355, §3, proof of Prop. 3.8). -/
def gaussianLevelThree : gaussianCurve.FullLevelStructure 3 :=
  levelStructure _ 3

end NT.Witnesses.NumberTheory.ModularForms.EichlerShimura.LAdic
