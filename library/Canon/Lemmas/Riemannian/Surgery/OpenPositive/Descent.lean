/-
Directions of descent of a function on a manifold.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Directions of descent

A vector `V` is a direction of descent of `f` at a point if, in a chart, small steps with
velocities near `V` from nearby points lower `f` at a definite rate: the generalised derivative of
Clarke is negative.  No differentiability of `f` is used.

* `Descent.DecreasesIn`, `Descent.IsDescentAt`.
* `Descent.DecreasesIn.eventually`: the condition is open.
* `Descent.DecreasesIn.comp`: it does not depend on the chart.
* `Descent.convex_setOf_isDescentAt`: the directions of descent form a convex set.
* `Descent.exists_localSection`: a direction of descent extends to a local field of them.
* `Descent.eventually_lt_of_isMIntegralCurve`: a field of directions of descent lowers `f` along
  its integral curves.
-/

open Set Filter Bundle
open scoped Manifold ContDiff Topology Bundle

noncomputable section

namespace Descent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M]

/-- Steps from near `y` with velocities near `V` lower `f`, read in the chart `e`, at a definite
rate. -/
def DecreasesIn (f : M → ℝ) (e : OpenPartialHomeomorph M E) (y V : E) : Prop :=
  ∃ c > 0, ∀ᶠ q : (E × ℝ) × E in (𝓝 y ×ˢ 𝓝[>] 0) ×ˢ 𝓝 V,
    f (e.symm (q.1.1 + q.1.2 • q.2)) ≤ f (e.symm q.1.1) - c * q.1.2

variable {f : M → ℝ} {e : OpenPartialHomeomorph M E} {y V : E}

/-- The steps tend to their starting point. -/
theorem tendsto_step (y V : E) : Tendsto (fun q : (E × ℝ) × E => q.1.1 + q.1.2 • q.2)
    ((𝓝 y ×ˢ 𝓝[>] 0) ×ˢ 𝓝 V) (𝓝 y) := by
  have h1 : Tendsto (fun q : (E × ℝ) × E => q.1.2) ((𝓝 y ×ˢ 𝓝[>] 0) ×ˢ 𝓝 V) (𝓝 0) :=
    (tendsto_snd.comp tendsto_fst).mono_right nhdsWithin_le_nhds
  simpa using (tendsto_fst.comp tendsto_fst : Tendsto (fun q : (E × ℝ) × E => q.1.1)
    ((𝓝 y ×ˢ 𝓝[>] 0) ×ˢ 𝓝 V) (𝓝 y)).add (h1.smul tendsto_snd)

/-- **The condition is open.** -/
theorem DecreasesIn.eventually (h : DecreasesIn f e y V) :
    ∀ᶠ z in 𝓝 y, DecreasesIn f e z V := by
  obtain ⟨c, hc, hq⟩ := h
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 hq
  obtain ⟨qa, hqa, qb, hqb, hab⟩ := eventually_prod_iff.1 hpa
  filter_upwards [eventually_eventually_nhds.2 hqa] with z hz
  exact ⟨c, hc, eventually_prod_iff.2 ⟨_, eventually_prod_iff.2 ⟨qa, hz, qb, hqb, hab⟩, pb, hpb,
    hp⟩⟩

/-- **Convex combinations.** -/
theorem DecreasesIn.add {W : E} (h : DecreasesIn f e y V) (h' : DecreasesIn f e y W) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : DecreasesIn f e y (a • V + b • W) := by
  obtain ⟨c, hc, hq⟩ := h
  obtain ⟨c', hc', hq'⟩ := h'
  refine ⟨c * a + c' * b, by positivity, ?_⟩
  set l : Filter ((E × ℝ) × E) := (𝓝 y ×ˢ 𝓝[>] 0) ×ˢ 𝓝 (a • V + b • W)
  have hy : Tendsto (fun q : (E × ℝ) × E => q.1.1) l (𝓝 y) := tendsto_fst.comp tendsto_fst
  have hh : ∀ {a : ℝ}, 0 < a → Tendsto (fun q : (E × ℝ) × E => q.1.2 * a) l (𝓝[>] 0) :=
    fun {a} ha => by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using ((tendsto_snd.comp tendsto_fst).mono_right nhdsWithin_le_nhds :
          Tendsto (fun q : (E × ℝ) × E => q.1.2) l (𝓝 0)).mul_const a
      · exact ((tendsto_snd.comp tendsto_fst).eventually self_mem_nhdsWithin).mono
          fun q hq => mul_pos hq ha
  have hW : Tendsto (fun q : (E × ℝ) × E => b⁻¹ • (q.2 - a • V)) l (𝓝 W) := by
    have := ((tendsto_snd : Tendsto Prod.snd l (𝓝 (a • V + b • W))).sub_const (a • V)).const_smul b⁻¹
    rwa [add_sub_cancel_left, inv_smul_smul₀ hb.ne'] at this
  have h1 : Tendsto (fun q : (E × ℝ) × E => ((q.1.1, q.1.2 * a), V)) l
      ((𝓝 y ×ˢ 𝓝[>] 0) ×ˢ 𝓝 V) := (hy.prodMk (hh ha)).prodMk tendsto_const_nhds
  have h2 : Tendsto (fun q : (E × ℝ) × E => ((q.1.1 + (q.1.2 * a) • V, q.1.2 * b),
      b⁻¹ • (q.2 - a • V))) l ((𝓝 y ×ˢ 𝓝[>] 0) ×ˢ 𝓝 W) :=
    (((tendsto_step y V).comp h1).prodMk (hh hb)).prodMk hW
  filter_upwards [h1.eventually hq, h2.eventually hq'] with q e1 e2
  have e3 : q.1.1 + (q.1.2 * a) • V + (q.1.2 * b) • b⁻¹ • (q.2 - a • V) =
      q.1.1 + q.1.2 • q.2 := by
    rw [smul_smul, mul_inv_cancel_right₀ hb.ne', smul_sub, smul_smul, add_assoc, add_sub_cancel]
  rw [e3] at e2
  linarith

variable [ChartedSpace E M]

/-- A direction of descent of `f` at `z`. -/
def IsDescentAt (f : M → ℝ) (z : M) (V : TangentSpace 𝓘(ℝ, E) z) : Prop :=
  DecreasesIn f (chartAt E z) (chartAt E z z) V

/-- **Directions of descent form a convex set.** -/
theorem convex_setOf_isDescentAt (f : M → ℝ) (z : M) :
    Convex ℝ {V : TangentSpace 𝓘(ℝ, E) z | IsDescentAt f z V} := by
  refine convex_iff_forall_pos.2 fun V hV W hW a b ha hb _ => ?_
  exact DecreasesIn.add hV hW ha hb

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **Change of chart.** -/
theorem DecreasesIn.comp {e' : OpenPartialHomeomorph M E} (he : e ∈ atlas E M)
    (he' : e' ∈ atlas E M) {z : M} (hz : z ∈ e.source) (hz' : z ∈ e'.source)
    (h : DecreasesIn f e' (e' z) (fderiv ℝ (e' ∘ e.symm) (e z) V)) :
    DecreasesIn f e (e z) V := by
  obtain ⟨c, hc, hq⟩ := h
  refine ⟨c, hc, ?_⟩
  set τ := e' ∘ e.symm
  set D := fderiv ℝ τ (e z)
  have hτ : ContDiffAt ℝ ∞ τ (e z) := by
    have h1 := contMDiffAt_symm_of_mem_maximalAtlas (n := ∞)
      (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) he) (e.map_source hz)
    have h2 := contMDiffAt_of_mem_maximalAtlas (n := ∞)
      (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) he') hz'
    exact contMDiffAt_iff_contDiffAt.1 (h2.comp_of_eq h1 (e.left_inv hz))
  have hstrict : HasStrictFDerivAt τ D (e z) := hτ.hasStrictFDerivAt (by simp)
  set l : Filter ((E × ℝ) × E) := (𝓝 (e z) ×ˢ 𝓝[>] 0) ×ˢ 𝓝 V
  have hy : Tendsto (fun q : (E × ℝ) × E => q.1.1) l (𝓝 (e z)) := tendsto_fst.comp tendsto_fst
  have hh : Tendsto (fun q : (E × ℝ) × E => q.1.2) l (𝓝[>] 0) := tendsto_snd.comp tendsto_fst
  have hD : Tendsto (fun q : (E × ℝ) × E =>
      q.1.2⁻¹ • (τ (q.1.1 + q.1.2 • q.2) - τ q.1.1)) l (𝓝 (D V)) := by
    have h0 : (fun q : (E × ℝ) × E =>
        τ (q.1.1 + q.1.2 • q.2) - τ q.1.1 - D (q.1.2 • q.2)) =o[l] fun q => q.1.2 • q.2 := by
      have := hstrict.isLittleO.comp_tendsto (f := _) (k := fun q : (E × ℝ) × E =>
        (q.1.1 + q.1.2 • q.2, q.1.1)) ((tendsto_step (e z) V).prodMk_nhds hy)
      simpa [Function.comp_def] using this
    have h1 : (fun q : (E × ℝ) × E =>
        τ (q.1.1 + q.1.2 • q.2) - τ q.1.1 - D (q.1.2 • q.2)) =o[l] fun q => q.1.2 := by
      refine h0.trans_isBigO ?_
      have hb : (fun q : (E × ℝ) × E => q.2) =O[l] fun _ => (1 : ℝ) :=
        (tendsto_snd : Tendsto Prod.snd l (𝓝 V)).isBigO_one ℝ
      simpa using (Asymptotics.isBigO_refl (fun q : (E × ℝ) × E => q.1.2) l).smul hb
    have h2 : Tendsto (fun q : (E × ℝ) × E =>
        q.1.2⁻¹ • (τ (q.1.1 + q.1.2 • q.2) - τ q.1.1 - D (q.1.2 • q.2))) l (𝓝 0) :=
      h1.tendsto_inv_smul_nhds_zero
    have h3 : Tendsto (fun q : (E × ℝ) × E => D q.2) l (𝓝 (D V)) :=
      (D.continuous.tendsto V).comp tendsto_snd
    have h4 := h2.add h3
    rw [zero_add] at h4
    refine h4.congr' ?_
    filter_upwards [hh.eventually self_mem_nhdsWithin] with q hq
    rw [map_smul, smul_sub, inv_smul_smul₀ (ne_of_gt hq), sub_add_cancel]
  have hτy : Tendsto (fun q : (E × ℝ) × E => τ q.1.1) l (𝓝 (e' z)) := by
    have := (hτ.continuousAt.tendsto).comp hy
    simpa [τ, e.left_inv hz, Function.comp_def] using this
  have hsrc : ∀ᶠ y in 𝓝 (e z), e.symm y ∈ e'.source :=
    (e.continuousAt_symm (e.map_source hz)).preimage_mem_nhds
      (e'.open_source.mem_nhds (by rwa [e.left_inv hz]))
  filter_upwards [((hτy.prodMk hh).prodMk hD).eventually hq, hh.eventually self_mem_nhdsWithin,
    hy.eventually hsrc, (tendsto_step (e z) V).eventually hsrc] with q e1 hq0 e2 e3
  rw [smul_inv_smul₀ (ne_of_gt hq0), add_sub_cancel] at e1
  simpa [τ, e'.left_inv e2, e'.left_inv e3] using e1

/-- **A local field of directions of descent.** -/
theorem exists_localSection {x : M} (h : DecreasesIn f (chartAt E x) (chartAt E x x) V) :
    ∃ U ∈ 𝓝 x, ∃ s : (z : M) → TangentSpace 𝓘(ℝ, E) z,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun z => (⟨z, s z⟩ : TangentBundle 𝓘(ℝ, E) M)) U ∧
      ∀ z ∈ U, IsDescentAt f z (s z) := by
  set e := chartAt E x
  set T := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
  have hT : T.baseSet = e.source := rfl
  refine ⟨e.source ∩ e ⁻¹' {y | DecreasesIn f e y V},
    inter_mem (e.open_source.mem_nhds (mem_chart_source E x))
      ((e.continuousAt (mem_chart_source E x)).preimage_mem_nhds h.eventually),
    fun z => T.symm z V, ContMDiffOn.mono ?_ inter_subset_left, fun z hz => ?_⟩
  · rw [← hT]
    refine (Trivialization.contMDiffOn_section_baseSet_iff T).2
      ((contMDiffOn_const (c := V)).congr fun z hz => ?_)
    rw [T.apply_mk_symm hz]
  · refine DecreasesIn.comp (chart_mem_atlas E z) (chart_mem_atlas E x) (mem_chart_source E z)
      hz.1 ?_
    have hV : fderiv ℝ (e ∘ (chartAt E z).symm) (chartAt E z z) (T.symm z V) = V := by
      have h1 : (T ⟨z, T.symm z V⟩).2 = V := by rw [T.apply_mk_symm (hT ▸ hz.1)]
      rw [TangentBundle.trivializationAt_apply] at h1
      simpa [fderivWithin_univ] using h1
    rw [hV]
    exact hz.2

/-- **Descent along integral curves.** -/
theorem eventually_lt_of_isMIntegralCurve {v : (z : M) → TangentSpace 𝓘(ℝ, E) z} {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ v) {t : ℝ} (h : IsDescentAt f (γ t) (v (γ t))) :
    ∀ᶠ s in 𝓝[>] t, f (γ s) < f (γ t) := by
  obtain ⟨c, hc, hq⟩ := h
  set e := chartAt E (γ t)
  have hd : HasDerivAt (e ∘ γ) (v (γ t)) t := by
    have h1 := (hγ.isMIntegralCurveAt t).eventually_hasDerivAt.self_of_nhds
    exact h1.congr_deriv (tangentCoordChange_self (mem_extChartAt_source (γ t)))
  have hl : Tendsto (fun s => ((e (γ t), s - t), slope (e ∘ γ) t s)) (𝓝[>] t)
      ((𝓝 (e (γ t)) ×ˢ 𝓝[>] 0) ×ˢ 𝓝 (v (γ t) : E)) := by
    refine (tendsto_const_nhds.prodMk (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)).prodMk
      ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
        (nhdsWithin_mono t fun s hs => ne_of_gt hs))
    · simpa using ((continuous_sub_right t).tendsto t).mono_left nhdsWithin_le_nhds
    · exact eventually_mem_nhdsWithin.mono fun s hs => mem_Ioi.2 (sub_pos.2 (mem_Ioi.1 hs))
  filter_upwards [hl.eventually hq, eventually_mem_nhdsWithin,
    ((hγ.continuous.continuousAt (x := t)).preimage_mem_nhds
      (e.open_source.mem_nhds (mem_chart_source E (γ t)))) |> mem_nhdsWithin_of_mem_nhds]
    with s e1 hs hsrc
  rw [sub_smul_slope, vsub_eq_sub, Function.comp_apply, Function.comp_apply, add_sub_cancel,
    e.left_inv hsrc, e.left_inv (mem_chart_source E (γ t))] at e1
  linarith [mul_pos hc (sub_pos.2 (mem_Ioi.1 hs))]

end Descent
