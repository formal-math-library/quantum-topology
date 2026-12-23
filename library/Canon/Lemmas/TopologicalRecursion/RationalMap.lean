/-
Rational maps to the smooth model of a plane curve, and the inversion of the curve.
-/
import Canon.Lemmas.PlaneModel.GeometricComponent
import Canon.Lemmas.FurtherNotions.InversionForms
import Canon.Lemmas.TopologicalRecursion.SmoothModel

/-!
# Rational maps to the smooth model of a plane curve

Let the functions `x`, `ℓ` make the compact connected Riemann surface `X` the smooth model of a
plane curve: they separate all but finitely many points.  A map from a compact Riemann surface to
the curve with meromorphic coordinates is the map of a holomorphic map to `X`.  For, next to each
point the values of the map have only one limit `q`, as the functions on `X` are rational functions
of `x` and `ℓ` and separate the points, and a function with a simple zero at `q` is a coordinate.

So the inversion `(x, ℓ) ↦ (1 / x, 1 / ℓ)` is a holomorphic involution of `X` if it keeps the curve.

## Main results

* `TopologicalRecursion.exists_contMDiff_eventuallyEq`: rational maps are holomorphic.
* `TopologicalRecursion.existsUnique_isInversion_iff`: the inversion of a plane curve.
* `Knot.IsGeometricCurve.existsUnique_isInversion_iff`: the inversion of a component of the
  A-polynomial.
-/

noncomputable section

namespace TopologicalRecursion

open ComplementaryLemmas EynardOrantin Filter Set StableMappingClass.Moduli
open scoped Topology Manifold ContDiff

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {x ℓ : X → ℂ} {τ : Y → X}

/-- Let a map take points next to `p` to points next to `q`.  If the function `f` has no pole at
`q`, its value there is the limit at `p` of the meromorphic function `f ∘ τ`. -/
private theorem exists_tendsto_comp {p : Y} {q : X} {U : Ultrafilter Y} (hU : ↑U ≤ 𝓝[≠] p)
    (hq : Tendsto τ U (𝓝[≠] q)) {f : X → ℂ} (hf : RiemannSurface.MeromorphicAt f q)
    (h0 : 0 ≤ RiemannSurface.order f q) {g : Y → ℂ} (hg : RiemannSurface.MeromorphicAt g p)
    (hfg : f ∘ τ =ᶠ[𝓝[≠] p] g) :
    ∃ c, (c = 0 ↔ 0 < RiemannSurface.order f q) ∧ Tendsto g (𝓝[≠] p) (𝓝 c) := by
  obtain ⟨c, hc, hc0⟩ := exists_tendsto_of_order_nonneg hf h0
  have h1 : Tendsto g U (𝓝 c) := (hc.comp hq).congr' (hfg.filter_mono hU)
  have h2 : 0 ≤ RiemannSurface.order g p := by
    by_contra! h
    have h3 := (tendsto_cobounded_of_meromorphicOrderAt_neg h).comp (tendsto_chartAt_nhdsNE p)
    refine h1.not_tendsto (Metric.disjoint_nhds_cobounded c) ((h3.congr' ?_).mono_left hU)
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((chartAt ℂ p).open_source.mem_nhds
      (mem_chart_source ℂ p))] with y hy
    simp [(chartAt ℂ p).left_inv hy]
  obtain ⟨d, hd, -⟩ := exists_tendsto_of_order_nonneg hg h2
  exact ⟨c, hc0, tendsto_nhds_unique h1 (hd.mono_left hU) ▸ hd⟩

/-- If a function in normal form is inverted by a holomorphic map up to finitely many points, it is
inverted everywhere. -/
private theorem apply_eq_inv {σ : X → X} (hσ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω σ) {f : X → ℂ}
    (hf : ∀ p, MeromorphicNFAt (f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p))
    (h : ∀ᶠ p in cofinite, f (σ p) = (f p)⁻¹) (p : X) : f (σ p) = (f p)⁻¹ := by
  set χ := chartAt ℂ p with hχ
  set φ := chartAt ℂ (σ p) with hφ
  have hp : χ.symm (χ p) = p := χ.left_inv (mem_chart_source ℂ p)
  have h1 : AnalyticAt ℂ (φ ∘ σ ∘ χ.symm) (χ p) := by
    have h2 := (contMDiffAt_iff.1 (hσ p)).2
    rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h2
    simpa using h2.analyticAt
  have h2 : MeromorphicNFAt ((f ∘ φ.symm) ∘ φ ∘ σ ∘ χ.symm) (χ p) := by
    refine MeromorphicNFAt.comp_analyticAt ?_ h1
    rw [Function.comp_apply, Function.comp_apply, hp]
    exact hf (σ p)
  have h3 : (f ∘ φ.symm) ∘ φ ∘ σ ∘ χ.symm =ᶠ[𝓝[≠] (χ p)] (f ∘ χ.symm)⁻¹ := by
    have h4 : ∀ᶠ y in 𝓝[≠] p, σ y ∈ φ.source := mem_nhdsWithin_of_mem_nhds
      (hσ.continuous.continuousAt.preimage_mem_nhds
        (φ.open_source.mem_nhds (mem_chart_source ℂ (σ p))))
    filter_upwards [(tendsto_chartAt_symm_punctured p).eventually
      ((h.filter_mono (nhdsNE_le_cofinite p)).and h4)] with z hz
    exact (congrArg f (φ.left_inv hz.2)).trans hz.1
  have h4 := ((h2.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hf p).inv).1 h3).eq_of_nhds
  simpa only [Function.comp_apply, Pi.inv_apply, ← hχ, hp,
    φ.left_inv (mem_chart_source ℂ (σ p))] using h4

variable [CompactSpace X] [ConnectedSpace X]

/-- If the functions on `X` become meromorphic along `τ`, this map has a limit at each point. -/
private theorem exists_tendsto (hτ : Tendsto τ cofinite cofinite)
    (H : ∀ f, RiemannSurface.MeromorphicOn f univ →
      ∃ g, RiemannSurface.MeromorphicOn g univ ∧ f ∘ τ =ᶠ[cofinite] g) (p : Y) :
    ∃ q, Tendsto τ (𝓝[≠] p) (𝓝[≠] q) := by
  have hp : (𝓝[≠] p).NeBot := (tendsto_chartAt_symm_punctured p).neBot
  have hne : ∀ q, ∀ᶠ y in 𝓝[≠] p, τ y ≠ q := fun q =>
    (hτ.mono_left (nhdsNE_le_cofinite p)).eventually (eventually_cofinite_ne q)
  obtain ⟨q, hq⟩ := exists_clusterPt_of_compactSpace (map τ (𝓝[≠] p))
  refine ⟨q, tendsto_nhdsWithin_iff.2 ⟨tendsto_nhds_of_unique_mapClusterPt fun r hr =>
    by_contra fun hrq => ?_, hne q⟩⟩
  obtain ⟨f, hf, -, h⟩ := exists_order_eq_one q r
  obtain ⟨h1, h2⟩ := h (Ne.symm hrq)
  obtain ⟨g, hg, hfg⟩ := H f hf
  obtain ⟨U, hU, hUq⟩ := mapClusterPt_iff_ultrafilter.1 hq
  obtain ⟨V, hV, hVr⟩ := mapClusterPt_iff_ultrafilter.1 hr
  obtain ⟨c, hc0, hc⟩ := exists_tendsto_comp hU
    (tendsto_nhdsWithin_iff.2 ⟨hUq, hU (hne q)⟩) (hf q trivial) h1.le (hg p trivial)
    (hfg.filter_mono (nhdsNE_le_cofinite p))
  obtain ⟨d, hd0, hd⟩ := exists_tendsto_comp hV
    (tendsto_nhdsWithin_iff.2 ⟨hVr, hV (hne r)⟩) (hf r trivial) h2.ge (hg p trivial)
    (hfg.filter_mono (nhdsNE_le_cofinite p))
  have h3 := hd0.1 (tendsto_nhds_unique hd hc ▸ hc0.2 h1)
  exact h3.ne' h2

/-- Next to each point the map agrees with a holomorphic one. -/
private theorem exists_contMDiffAt (hτ : Tendsto τ cofinite cofinite)
    (H : ∀ f, RiemannSurface.MeromorphicOn f univ →
      ∃ g, RiemannSurface.MeromorphicOn g univ ∧ f ∘ τ =ᶠ[cofinite] g) (p : Y) :
    ∃ h : Y → X, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω h p ∧ h =ᶠ[𝓝[≠] p] τ := by
  have hp : (𝓝[≠] p).NeBot := (tendsto_chartAt_symm_punctured p).neBot
  obtain ⟨q, hq⟩ := exists_tendsto hτ H p
  obtain ⟨f, hf, h1, -⟩ := exists_order_eq_one q q
  obtain ⟨g, hg, hfg⟩ := H f hf
  obtain ⟨ψ, hψ, hψ0, hψf⟩ := exists_analyticAt_comp_eq_chartAt (h1 rfl)
  set χ := chartAt ℂ p with hχ
  set φ := chartAt ℂ q with hφ
  obtain ⟨c, hc0, hc⟩ := exists_tendsto_comp (Ultrafilter.of_le (𝓝[≠] p))
    (hq.mono_left (Ultrafilter.of_le _)) (hf q trivial) (by rw [h1 rfl]; simp) (hg p trivial)
    (hfg.filter_mono (nhdsNE_le_cofinite p))
  obtain rfl : c = 0 := hc0.2 (by rw [h1 rfl]; simp)
  have hgm : MeromorphicAt (g ∘ χ.symm) (χ p) := hg p trivial
  have hgt : Tendsto (g ∘ χ.symm) (𝓝[≠] (χ p)) (𝓝 0) :=
    hc.comp (tendsto_chartAt_symm_punctured p)
  set G := toMeromorphicNFAt (g ∘ χ.symm) (χ p) with hG
  have hGg : g ∘ χ.symm =ᶠ[𝓝[≠] (χ p)] G := hgm.eq_nhdsNE_toMeromorphicNFAt
  have hGa : AnalyticAt ℂ G (χ p) :=
    hgm.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.1
      ((tendsto_zero_iff_meromorphicOrderAt_pos hgm).1 hgt).le
  have hG0 : G (χ p) = 0 := tendsto_nhds_unique
    (hGa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hgt.congr' hGg)
  refine ⟨fun y => φ.symm (ψ (G (χ y))), ?_, ?_⟩
  · have h2 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω χ p :=
      contMDiffOn_chart.contMDiffAt (χ.open_source.mem_nhds (mem_chart_source ℂ p))
    have h3 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (ψ ∘ G) (χ p) :=
      (AnalyticAt.comp (by rwa [hG0]) hGa).contDiffAt.contMDiffAt
    have h4 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ.symm ((ψ ∘ G) (χ p)) := by
      rw [Function.comp_apply, hG0, hψ0]
      exact contMDiffOn_chart_symm.contMDiffAt (φ.open_target.mem_nhds (mem_chart_target ℂ q))
    exact (h4.comp (χ p) h3).comp p h2
  · filter_upwards [(tendsto_chartAt_nhdsNE p).eventually hGg, hq.eventually hψf,
      hfg.filter_mono (nhdsNE_le_cofinite p), mem_nhdsWithin_of_mem_nhds
        (χ.open_source.mem_nhds (mem_chart_source ℂ p)), hq.eventually (mem_nhdsWithin_of_mem_nhds
        (φ.open_source.mem_nhds (mem_chart_source ℂ q)))] with y h2 h3 h4 h5 h6
    rw [← h2, Function.comp_apply, χ.left_inv h5, ← h4, Function.comp_apply, h3, φ.left_inv h6]

/-- **Rational maps are holomorphic.**  Let `x` and `ℓ` separate all but finitely many points of the
compact connected Riemann surface `X`.  A map `τ` from a compact Riemann surface to `X` that takes
each value finitely often is, up to finitely many points, a holomorphic map if `x ∘ τ` and `ℓ ∘ τ`
are, up to finitely many points, meromorphic functions. -/
theorem exists_contMDiff_eventuallyEq [CompactSpace Y] (hx : RiemannSurface.MeromorphicOn x univ)
    (hℓ : RiemannSurface.MeromorphicOn ℓ univ)
    (hs : ∃ s : Set X, s.Finite ∧ InjOn (fun p => (x p, ℓ p)) sᶜ)
    (hτ : Tendsto τ cofinite cofinite) {a b : Y → ℂ} (ha : RiemannSurface.MeromorphicOn a univ)
    (hb : RiemannSurface.MeromorphicOn b univ) (hxa : x ∘ τ =ᶠ[cofinite] a)
    (hℓb : ℓ ∘ τ =ᶠ[cofinite] b) :
    ∃ σ : Y → X, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω σ ∧ σ =ᶠ[cofinite] τ := by
  have H : ∀ f, RiemannSurface.MeromorphicOn f univ →
      ∃ g, RiemannSurface.MeromorphicOn g univ ∧ f ∘ τ =ᶠ[cofinite] g := fun f hf => by
    obtain ⟨P, Q, h⟩ := (exists_finite_injOn_iff hx hℓ).1 hs f hf
    refine ⟨fun p => evalPolynomial a b P p / evalPolynomial a b Q p, fun p _ =>
      (meromorphicOn_evalPolynomial ha hb P p trivial).div
        (meromorphicOn_evalPolynomial ha hb Q p trivial), ?_⟩
    filter_upwards [hτ.eventually h, hxa, hℓb] with p h1 h2 h3
    rw [Function.comp_apply, h1.2, evalPolynomial, evalPolynomial, ← h2, ← h3]
    rfl
  choose h hh hhτ using exists_contMDiffAt hτ H
  have key : ∀ p, (fun y => h y y) =ᶠ[𝓝 p] h p := fun p => by
    have h1 := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hh p)
    have h2 := eventually_nhdsNE_eventually_nhds_iff.2 (hhτ p)
    filter_upwards [h1, eventually_nhdsWithin_iff.1 h2] with y h3 h4
    rcases eq_or_ne y p with rfl | hy
    · rfl
    have : (𝓝[≠] y).NeBot := (tendsto_chartAt_symm_punctured y).neBot
    have h5 : h p =ᶠ[𝓝[≠] y] h y :=
      EventuallyEq.trans (mem_nhdsWithin_of_mem_nhds (h4 hy)) (hhτ y).symm
    exact tendsto_nhds_unique ((hh y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((h3.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' h5)
  refine ⟨fun p => h p p, fun p => (hh p).congr_of_eventuallyEq (key p),
    eventually_cofinite_iff.2 fun p => ?_⟩
  filter_upwards [hhτ p, mem_nhdsWithin_of_mem_nhds (key p)] with y h1 h2
  exact h2.trans h1

/-- **The inversion of a plane curve.**  Let `x` and `ℓ`, in normal form, make the compact connected
Riemann surface `X` the smooth model of a plane curve.  The inversion `(x, ℓ) ↦ (1 / x, 1 / ℓ)` is
an involution of `X`, and only one, if and only if it takes all but finitely many points of the
curve to points of the curve. -/
theorem existsUnique_isInversion_iff
    (hx : ∀ p, MeromorphicNFAt (x ∘ (chartAt ℂ p).symm) (chartAt ℂ p p))
    (hℓ : ∀ p, MeromorphicNFAt (ℓ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p))
    (hs : ∃ s : Set X, s.Finite ∧ InjOn (fun p => (x p, ℓ p)) sᶜ) :
    (∃! σ, IsInversion x ℓ σ) ↔ ∀ᶠ p in cofinite, ∃ q, x q = (x p)⁻¹ ∧ ℓ q = (ℓ p)⁻¹ := by
  refine ⟨fun ⟨σ, hσ, _⟩ => .of_forall fun p => ⟨σ p, hσ.map_x p, hσ.map_ℓ p⟩, fun h => ?_⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : X → X, ∀ᶠ p in cofinite, x (τ p) = (x p)⁻¹ ∧ ℓ (τ p) = (ℓ p)⁻¹ := by
    classical
    refine ⟨fun p => if hp : ∃ q, x q = (x p)⁻¹ ∧ ℓ q = (ℓ p)⁻¹ then hp.choose else p, ?_⟩
    filter_upwards [h] with p hp
    simpa only [dif_pos hp] using hp.choose_spec
  obtain ⟨s, hsf, hi⟩ := id hs
  have hfin : Tendsto τ cofinite cofinite := by
    refine .cofinite_of_finite_preimage_singleton fun q => ?_
    have h1 : {p | p ∉ s ∧ x p = (x q)⁻¹ ∧ ℓ p = (ℓ q)⁻¹}.Subsingleton := fun p hp r hr =>
      hi hp.1 hr.1 (Prod.ext (hp.2.1.trans hr.2.1.symm) (hp.2.2.trans hr.2.2.symm))
    refine ((eventually_cofinite.1 hτ).union (hsf.union h1.finite)).subset fun p hp => ?_
    by_contra h2
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h2
    obtain ⟨h2, h3, h4⟩ := h2
    rw [mem_preimage, mem_singleton_iff] at hp
    exact h4 ⟨h3, by rw [← hp, h2.1, inv_inv], by rw [← hp, h2.2, inv_inv]⟩
  obtain ⟨σ, hσ, hστ⟩ := exists_contMDiff_eventuallyEq (a := fun p => (x p)⁻¹)
    (b := fun p => (ℓ p)⁻¹) (fun p _ => (hx p).meromorphicAt) (fun p _ => (hℓ p).meromorphicAt)
    hs hfin (fun p _ => (hx p).meromorphicAt.inv) (fun p _ => (hℓ p).meromorphicAt.inv)
    (hτ.mono fun p hp => hp.1) (hτ.mono fun p hp => hp.2)
  have h1 : ∀ᶠ p in cofinite, x (σ p) = (x p)⁻¹ ∧ ℓ (σ p) = (ℓ p)⁻¹ := by
    filter_upwards [hστ, hτ] with p hp h1
    rwa [hp]
  have hxσ := apply_eq_inv hσ hx (h1.mono fun p hp => hp.1)
  have hℓσ := apply_eq_inv hσ hℓ (h1.mono fun p hp => hp.2)
  have hσf : Tendsto σ cofinite cofinite := hfin.congr' hστ.symm
  have h2 : ∀ᶠ p in cofinite, σ (σ p) = p := by
    filter_upwards [hsf.eventually_cofinite_notMem,
      (hσf.comp hσf).eventually hsf.eventually_cofinite_notMem] with p h3 h4
    exact hi h4 h3 (Prod.ext (by simp [hxσ]) (by simp [hℓσ]))
  have h3 : Function.Involutive σ := congrFun <| (hσ.continuous.comp hσ.continuous).ext_on
    (dense_compl_of_finite (eventually_cofinite.1 h2)) continuous_id fun p hp => not_not.1 hp
  have h4 : IsInversion x ℓ σ := ⟨hσ, h3, hxσ, hℓσ⟩
  exact ⟨σ, h4, fun σ' h' => FurtherNotions.InversionForms.eq_of_isInversion hs h4 h'⟩

/-- **The inversion of a component of the A-polynomial.**  The spectral curve of the geometric
component has an involution `(x, l) ↦ (1 / x, 1 / l)`, and only one, if and only if every polynomial
that vanishes on the component vanishes at `(1 / x, 1 / l)` if `(x, l)` lies on it. -/
theorem _root_.Knot.IsGeometricCurve.existsUnique_isInversion_iff {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace ℂ Z] [RiemannSurface Z] {x l : Z → ℂ} {c : Z}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Knot.IsGeometricCurve K x l c) :
    (∃! σ, IsInversion x l σ) ↔ ∀ E : MvPolynomial (Fin 2) ℂ,
      (∀ᶠ p in cofinite, MvPolynomial.eval ![l p, x p] E = 0) →
        ∀ᶠ p in cofinite, MvPolynomial.eval ![(l p)⁻¹, (x p)⁻¹] E = 0 := by
  have := h.compact
  have := h.connected
  constructor
  · rintro ⟨σ, hσ, -⟩ E hE
    filter_upwards [hσ.involutive.injective.tendsto_cofinite.eventually hE] with p hp
    rwa [hσ.map_x, hσ.map_ℓ] at hp
  intro H
  obtain ⟨s, hs, hi⟩ := h.injOn
  refine (TopologicalRecursion.existsUnique_isInversion_iff (fun p => (h.meromorphic p).1)
    (fun p => (h.meromorphic p).2) ⟨s, hs, fun p hp q hq hpq =>
      hi hp hq (Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq))⟩).2 ?_
  obtain ⟨E, -, -, r, t, hr, ht, hst⟩ := PlaneModel.exists_bijOn (fun p => (h.meromorphic p).2)
    (fun p => (h.meromorphic p).1) h.order_sub_ne_top h.injOn
  have h1 : {p | p ∉ s ∧ ![(l p)⁻¹, (x p)⁻¹] ∈ t}.Finite :=
    Finite.of_finite_image (ht.subset (image_subset_iff.2 fun p hp => hp.2))
      fun p hp q hq hpq => hi hp.1 hq.1 (Prod.ext (inv_injective (congrFun hpq 0))
        (inv_injective (congrFun hpq 1)))
  filter_upwards [H E (hr.eventually_cofinite_notMem.mono fun p hp => (hst.mapsTo hp).1),
    hs.eventually_cofinite_notMem, h1.eventually_cofinite_notMem] with p h2 h3 h4
  obtain ⟨q, -, hq⟩ := hst.surjOn ⟨h2, fun h5 => h4 ⟨h3, h5⟩⟩
  exact ⟨q, congrFun hq 1, congrFun hq 0⟩

end TopologicalRecursion

end
