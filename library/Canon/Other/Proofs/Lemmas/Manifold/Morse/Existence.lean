import Canon.Other.Proofs.Lemmas.Manifold.Morse
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Existence of adapted Morse functions

On a compact manifold a smooth function which is `0` on one part of the boundary, `1` on the other,
strictly between in the interior, and has no critical point near the boundary can be changed in the
interior to an adapted Morse function. In each chart a small multiple of a linear form, cut off by
a bump function, makes the critical points non-degenerate, since by Sard's lemma almost every
linear form is a regular value of the differential; the conditions obtained so far are stable
under small perturbations. Small multiples of a function which is locally constant near the
critical points then separate their values.

## Main results

* `eventually_isNondegenerateOrRegular`: a family of functions stays Morse near a compact set.
* `exists_isMorseFunction_eq_near`: Morse functions with a prescribed germ along a closed set.
* `exists_isAdaptedMorseFunction_eq_near_boundary`: existence of adapted Morse functions.
-/

open Set Function Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology

namespace Canon

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a `C²` function on an open set, linear forms arbitrarily near zero are regular values of
minus the differential. -/
theorem frequently_injective_hessian_of_fderiv_add_eq_zero {U : Set E} (hU : IsOpen U)
    {g : E → ℝ} (hg : ContDiffOn ℝ 2 g U) :
    ∃ᶠ ℓ in 𝓝 (0 : E →L[ℝ] ℝ),
      ∀ y ∈ U, fderiv ℝ g y + ℓ = 0 → Injective (fderiv ℝ (fderiv ℝ g) y) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  obtain ⟨T⟩ : Nonempty ((E →L[ℝ] ℝ) ≃L[ℝ] E) := by
    refine FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq ?_
    rw [← LinearMap.toContinuousLinearMap.finrank_eq]
    exact Subspace.dual_finrank_eq
  set S := {y | y ∈ U ∧ ¬ Injective (fderiv ℝ (fderiv ℝ g) y)}
  have hd (y : E) (hy : y ∈ S) : HasFDerivWithinAt (fun z ↦ T (-fderiv ℝ g z))
      ((T : (E →L[ℝ] ℝ) →L[ℝ] E).comp (-fderiv ℝ (fderiv ℝ g) y)) S y :=
    ((T : (E →L[ℝ] ℝ) →L[ℝ] E).hasFDerivAt.comp y
      (((hg.contDiffAt (hU.mem_nhds hy.1)).fderiv_right (m := 1) le_rfl).differentiableAt
        (by simp)).hasFDerivAt.neg).hasFDerivWithinAt
  have hnull : Measure.addHaar (G := E) ((fun z ↦ T (-fderiv ℝ g z)) '' S) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _ hd fun y hy ↦ ?_
    obtain ⟨u, hu, hu'⟩ : ∃ u, fderiv ℝ (fderiv ℝ g) y u = 0 ∧ u ≠ 0 := by
      simpa [injective_iff_map_eq_zero] using hy.2
    refine LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun h ↦ hu' ?_
    refine (Submodule.mem_bot ℝ).1 (h ▸ LinearMap.mem_ker.2 ?_)
    simp [hu]
  rw [frequently_iff]
  intro V hV
  obtain ⟨O, hOV, hO, h0⟩ := _root_.mem_nhds_iff.1 hV
  have hTO : IsOpen (T '' O) := T.toHomeomorph.isOpenMap O hO
  have hnot : ¬ T '' O ⊆ (fun z ↦ T (-fderiv ℝ g z)) '' S := fun h ↦
    (hTO.measure_pos Measure.addHaar ⟨_, mem_image_of_mem _ h0⟩).ne' (measure_mono_null h hnull)
  obtain ⟨_, ⟨ℓ, hℓ, rfl⟩, hℓS⟩ := not_subset.1 hnot
  refine ⟨ℓ, hOV hℓ, fun y hy h ↦ ?_⟩
  by_contra hinj
  exact hℓS ⟨y, ⟨hy, hinj⟩, congrArg T (neg_eq_of_add_eq_zero_right h)⟩

omit [FiniteDimensional ℝ E] in
/-- The second derivative of a function along the second factor of a product is continuous in
both variables, as is the first. -/
theorem continuousAt_fderiv_prod_right {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set (P × E)} (hU : IsOpen U) {G : P × E → ℝ} (hG : ContDiffOn ℝ 2 G U) {q : P × E}
    (hq : q ∈ U) :
    ContinuousAt (fun q : P × E ↦ fderiv ℝ (fun y ↦ G (q.1, y)) q.2) q ∧
      ContinuousAt (fun q : P × E ↦ fderiv ℝ (fderiv ℝ fun y ↦ G (q.1, y)) q.2) q := by
  set D : P × E → (E →L[ℝ] ℝ) := fun q ↦
    (fderiv ℝ G q).comp (ContinuousLinearMap.inr ℝ P E) with hD
  have hD' : ContDiffOn ℝ 1 D U :=
    (hG.fderiv_of_isOpen hU le_rfl).clm_comp contDiffOn_const
  have h₁ : ∀ r ∈ U, fderiv ℝ (fun y ↦ G (r.1, y)) r.2 = D r := fun r hr ↦
    (((hG.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)).hasFDerivAt.comp
      (f := fun y : E ↦ (r.1, y)) r.2 (hasFDerivAt_prodMk_right r.1 r.2)).fderiv
  have h₂ : ∀ r ∈ U, fderiv ℝ (fderiv ℝ fun y ↦ G (r.1, y)) r.2 =
      (fderiv ℝ D r).comp (ContinuousLinearMap.inr ℝ P E) := fun r hr ↦ by
    have hev : fderiv ℝ (fun y ↦ G (r.1, y)) =ᶠ[𝓝 r.2] fun y ↦ D (r.1, y) := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hU.mem_nhds hr)] with y hy
      exact h₁ (r.1, y) hy
    rw [hev.fderiv_eq]
    exact (((hD'.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)).hasFDerivAt.comp
      (f := fun y : E ↦ (r.1, y)) r.2 (hasFDerivAt_prodMk_right r.1 r.2)).fderiv
  refine ⟨(hD'.continuousOn.continuousAt (hU.mem_nhds hq)).congr
      (Filter.eventually_of_mem (hU.mem_nhds hq) fun r hr ↦ (h₁ r hr).symm),
    ContinuousAt.congr ?_ (Filter.eventually_of_mem (hU.mem_nhds hq) fun r hr ↦ (h₂ r hr).symm)⟩
  exact ((hD'.fderiv_of_isOpen hU (m := 0) le_rfl).continuousOn.continuousAt
    (hU.mem_nhds hq)).clm_comp continuousAt_const

end Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Stability

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {F : P → M → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The members of a smooth family are smooth. -/
theorem contMDiff_member (hF : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ (uncurry F)) (p : P) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (F p) :=
  hF.comp (contMDiff_const.prodMk contMDiff_id)

omit [FiniteDimensional ℝ E] in
/-- The derivatives, read in the chart at an interior point, of a smooth family at a nearby point
depend continuously on the parameter and on the point. -/
theorem tendsto_fderiv_chart_family (hF : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    {x : M} (hx : I.IsInteriorPoint x) (p : P) :
    Tendsto (fun z : P × M ↦ fderiv ℝ (F z.1 ∘ (extChartAt I x).symm) (extChartAt I x z.2))
        (𝓝 (p, x)) (𝓝 (fderiv ℝ (F p ∘ (extChartAt I x).symm) (extChartAt I x x))) ∧
      Tendsto (fun z : P × M ↦
          fderiv ℝ (fderiv ℝ (F z.1 ∘ (extChartAt I x).symm)) (extChartAt I x z.2))
        (𝓝 (p, x)) (𝓝 (fderiv ℝ (fderiv ℝ (F p ∘ (extChartAt I x).symm))
          (extChartAt I x x))) := by
  set c := extChartAt I x
  set U : Set (P × E) := univ ×ˢ interior c.target
  have hU : IsOpen U := isOpen_univ.prod isOpen_interior
  have hG : ContDiffOn ℝ 2 (fun q : P × E ↦ F q.1 (c.symm q.2)) U := by
    have h : ContMDiffOn 𝓘(ℝ, P × E) (𝓘(ℝ, P).prod I) ∞ (fun q : P × E ↦ (q.1, c.symm q.2)) U :=
      (contDiff_fst.contMDiff.contMDiffOn).prodMk
        ((contMDiffOn_extChartAt_symm x).comp contDiff_snd.contMDiff.contMDiffOn
          fun q hq ↦ (interior_subset (s := c.target) hq.2 : q.2 ∈ c.target))
    exact ((contMDiffOn_iff_contDiffOn.1 (hF.comp_contMDiffOn h))).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hq : (p, c x) ∈ U :=
    ⟨mem_univ _, mem_interior_iff_mem_nhds.2
      (mem_interior_iff_mem_nhds.1 (I.isInteriorPoint_iff.1 hx))⟩
  have hc : Tendsto (fun z : P × M ↦ (z.1, c z.2)) (𝓝 (p, x)) (𝓝 (p, c x)) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (g := c) (x := (p, x)) (continuousAt_extChartAt x)
      continuousAt_snd)
  obtain ⟨h₁, h₂⟩ := continuousAt_fderiv_prod_right hU hG hq
  exact ⟨h₁.tendsto.comp hc, h₂.tendsto.comp hc⟩

omit [FiniteDimensional ℝ E] in
/-- Where the member for `p` has no critical point, neither have the nearby ones. -/
theorem eventually_not_isCriticalPoint (hF : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    {x : M} (hx : I.IsInteriorPoint x) {p : P} (h : ¬ IsCriticalPoint I (F p) x) :
    ∀ᶠ z in 𝓝 (p, x), ¬ IsCriticalPoint I (F z.1) z.2 := by
  have hne : fderiv ℝ (F p ∘ (extChartAt I x).symm) (extChartAt I x x) ≠ 0 := fun h0 ↦ h
    ((isCriticalPoint_iff_fderiv_eq_zero hx
      ((contMDiff_member hF p).mdifferentiableAt (by simp))).2 h0)
  have he : chartAt H x ∈ IsManifold.maximalAtlas I ∞ M :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas H x)
  filter_upwards [(tendsto_fderiv_chart_family hF hx p).1.eventually (eventually_ne_nhds hne),
    continuousAt_snd.eventually (extChartAt_source_mem_nhds (I := I) x),
    continuousAt_snd.eventually ((I.isOpen_interior (n := ∞) (by simp)).mem_nhds hx)]
    with z hz hs hi hcrit
  exact hz ((isCriticalPoint_iff_fderiv_extend_eq_zero he (extChartAt_source I x ▸ hs) hi
    ((contMDiff_member hF z.1).contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))).1 hcrit)

/-- Where a critical point of the member for `p` could only be non-degenerate, nearby members
have only non-degenerate critical points. -/
theorem eventually_isNondegenerateOrRegular
    (hF : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ (uncurry F)) {x : M} (hx : I.IsInteriorPoint x)
    {p : P} (h : IsCriticalPoint I (F p) x → IsNondegenerateCriticalPoint I (F p) x) :
    ∀ᶠ z in 𝓝 (p, x),
      IsCriticalPoint I (F z.1) z.2 → IsNondegenerateCriticalPoint I (F z.1) z.2 := by
  by_cases hc : IsCriticalPoint I (F p) x
  swap
  · exact (eventually_not_isCriticalPoint hF hx hc).mono fun z hz hz' ↦ absurd hz' hz
  have hinj : Injective (fderiv ℝ (fderiv ℝ (F p ∘ (extChartAt I x).symm)) (extChartAt I x x)) :=
    (injective_iff_map_eq_zero _).2 fun u hu ↦ (h hc).2.2.2 u fun v ↦ by
      simpa [chartHessian] using DFunLike.congr_fun hu v
  have he : chartAt H x ∈ IsManifold.maximalAtlas I ∞ M :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas H x)
  filter_upwards [(tendsto_fderiv_chart_family hF hx p).2.eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds hinj),
    continuousAt_snd.eventually (extChartAt_source_mem_nhds (I := I) x),
    continuousAt_snd.eventually ((I.isOpen_interior (n := ∞) (by simp)).mem_nhds hx)]
    with z hz hs hi hcrit
  have h2 : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (F z.1) z.2 :=
    (contMDiff_member hF z.1).contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hs' : z.2 ∈ (chartAt H x).source := extChartAt_source I x ▸ hs
  exact (isNondegenerateCriticalPoint_iff_of_mem_maximalAtlas he hs' hi h2).2
    ⟨(isCriticalPoint_iff_fderiv_extend_eq_zero he hs' hi h2).1 hcrit,
      fun u hu ↦ hz ((ContinuousLinearMap.ext hu).trans (map_zero _).symm)⟩

end Stability

/-- `f` is Morse on `K` with values strictly between `0` and `1`. -/
def IsGoodOn (I : ModelWithCorners ℝ E H) (f : M → ℝ) (K : Set M) : Prop :=
  ∀ x ∈ K, f x ∈ Ioo (0 : ℝ) 1 ∧ (IsCriticalPoint I f x → IsNondegenerateCriticalPoint I f x)

/-- A smooth family stays Morse with values in the open interval on a compact set of interior
points. -/
theorem eventually_isGoodOn {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {F : P → M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ (uncurry F)) {K : Set M} (hK : IsCompact K)
    (hKI : K ⊆ I.interior M) {p : P} (h : IsGoodOn I (F p) K) :
    ∀ᶠ q in 𝓝 p, IsGoodOn I (F q) K :=
  hK.eventually_forall_of_forall_eventually fun x hx ↦
    (hF.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds (h x hx).1)).and
      (eventually_isNondegenerateOrRegular hF (hKI hx) (h x hx).2)

variable [T2Space M] [CompactSpace M]

/-- Around an interior point there are a compact neighbourhood and a compact set of interior
points in a given neighbourhood, containing it, such that, for every smooth function, arbitrarily
small smooth perturbations supported in the second set make it Morse on the first. -/
theorem exists_local_morse_perturbation {x : M} (hx : I.IsInteriorPoint x) {s : Set M}
    (hs : s ∈ 𝓝 x) :
    ∃ K L : Set M, IsCompact K ∧ IsCompact L ∧ K ∈ 𝓝 x ∧ K ⊆ L ∧ L ⊆ s ∩ I.interior M ∧
      ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → ∃ F : (E →L[ℝ] ℝ) → M → ℝ,
        ContMDiff (𝓘(ℝ, E →L[ℝ] ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (uncurry F) ∧ F 0 = f ∧
        (∀ ℓ, ∀ y ∉ L, F ℓ y = f y) ∧
        ∃ᶠ ℓ in 𝓝 0, ∀ y ∈ K,
          IsCriticalPoint I (F ℓ) y → IsNondegenerateCriticalPoint I (F ℓ) y := by
  set c := extChartAt I x
  obtain ⟨b, hb⟩ : ∃ b : SmoothBumpFunction I x, tsupport b ⊆ s ∩ I.interior M := by
    obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
      (Filter.inter_mem hs ((I.isOpen_interior (n := ∞) (by simp)).mem_nhds hx))
    exact ⟨b, hb⟩
  have hbs : tsupport b ⊆ (chartAt H x).source := b.tsupport_subset_chartAt_source
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 b.eventuallyEq_one
  have hOs : O ⊆ tsupport b := fun y hy ↦ subset_tsupport _ (by simp [hO y hy])
  obtain ⟨K, hK, hxK, hKO⟩ := exists_compact_subset hOo hxO
  refine ⟨K, tsupport b, hK, b.hasCompactSupport, mem_interior_iff_mem_nhds.1 hxK,
    hKO.trans hOs, hb, fun f hf ↦ ?_⟩
  have hu : ContMDiff I 𝓘(ℝ, E) ∞ fun y ↦ b y • c y :=
    b.contMDiff_smul (contMDiffOn_extChartAt (n := ∞))
  refine ⟨fun ℓ y ↦ f y + ℓ (b y • c y),
    ((hf.comp contMDiff_snd).add (contMDiff_fst.clm_apply (hu.comp contMDiff_snd))), by simp,
    fun ℓ y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy], ?_⟩
  set U : Set E := interior c.target ∩ c.symm ⁻¹' O
  have hU : IsOpen U :=
    ((continuousOn_extChartAt_symm x).mono interior_subset).isOpen_inter_preimage
    isOpen_interior hOo
  have hg : ContDiffOn ℝ 2 (f ∘ c.symm) U :=
    ((contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))).of_le
      (WithTop.coe_le_coe.2 le_top)).mono (inter_subset_left.trans interior_subset)
  refine (frequently_injective_hessian_of_fderiv_add_eq_zero hU hg).mono fun ℓ hℓ y hy hcrit ↦ ?_
  have hyO : y ∈ O := hKO hy
  have hyi : I.IsInteriorPoint y := (hb (hOs hyO)).2
  have hys : y ∈ (chartAt H x).source := hbs (hOs hyO)
  have hyc : y ∈ c.source := by rwa [extChartAt_source]
  have he : chartAt H x ∈ IsManifold.maximalAtlas I ∞ M :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas H x)
  have hyU : c y ∈ U := by
    refine ⟨?_, by rwa [mem_preimage, c.left_inv hyc]⟩
    exact (ModelWithCorners.mem_interior_range_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas H y) (chart_mem_atlas H x) (mem_chart_source H y) hys).1
        ((I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H y)
          (mem_chart_source H y)).1 hyi)
  have h2 : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y ↦ f y + ℓ (b y • c y)) y :=
    (hf.add (ℓ.contMDiff.comp hu)).contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hev : (fun z ↦ f z + ℓ (b z • c z)) ∘ c.symm =ᶠ[𝓝 (c y)]
      fun z ↦ (f ∘ c.symm) z + ℓ z := by
    filter_upwards [hU.mem_nhds hyU] with z hz
    simp [hO _ hz.2, c.right_inv (interior_subset hz.1)]
  have h0 := (isCriticalPoint_iff_fderiv_extend_eq_zero he hys hyi h2).1 hcrit
  have hd1 : ∀ z ∈ U, fderiv ℝ (fun z ↦ (f ∘ c.symm) z + ℓ z) z = fderiv ℝ (f ∘ c.symm) z + ℓ :=
    fun z hz ↦ (((hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.add
      ℓ.hasFDerivAt).fderiv
  have hd2 : fderiv ℝ (fderiv ℝ ((fun z ↦ f z + ℓ (b z • c z)) ∘ c.symm)) (c y) =
      fderiv ℝ (fderiv ℝ (f ∘ c.symm)) (c y) := by
    rw [hev.fderiv.fderiv_eq, Filter.EventuallyEq.fderiv_eq
      (Filter.eventually_of_mem (hU.mem_nhds hyU) hd1 : _ =ᶠ[_] _)]
    exact fderiv_add_const ℓ
  have h1 : fderiv ℝ (f ∘ c.symm) (c y) + ℓ = 0 := by
    rw [← hd1 _ hyU, ← hev.fderiv_eq]
    exact h0
  refine (isNondegenerateCriticalPoint_iff_of_mem_maximalAtlas he hys hyi h2).2
    ⟨h0, fun u hu' ↦ hℓ _ hyU h1 ?_⟩
  rw [map_zero, ← hd2]
  exact ContinuousLinearMap.ext hu'

omit [CompactSpace M] in
/-- Around each point of a finite set of interior points a smooth function supported in a compact
set of interior points takes constant values, different at different points. -/
theorem exists_locallyConst_injOn {C : Set M} (hC : C.Finite) (hCI : C ⊆ I.interior M) :
    ∃ (L : Set M) (h : M → ℝ), IsCompact L ∧ L ⊆ I.interior M ∧ ContMDiff I 𝓘(ℝ, ℝ) ∞ h ∧
      (∀ y ∉ L, h y = 0) ∧ InjOn h C ∧ ∀ p ∈ C, h =ᶠ[𝓝 p] fun _ ↦ h p := by
  classical
  obtain ⟨U, hU, hdis⟩ := hC.t2_separation
  have hb : ∀ p : C, ∃ b : SmoothBumpFunction I (p : M), tsupport b ⊆ U p ∩ I.interior M := by
    intro p
    obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) (p : M)).mem_iff.1
      (((hU p).2.inter (I.isOpen_interior (n := ∞) (by simp))).mem_nhds ⟨(hU p).1, hCI p.2⟩)
    exact ⟨b, hb⟩
  choose b hb using hb
  have : Fintype C := hC.fintype
  let j : C → ℝ := fun p ↦ (Fintype.equivFin C p : ℕ) + 1
  refine ⟨⋃ p, tsupport (b p), fun y ↦ ∑ p, j p * b p y,
    isCompact_iUnion fun p ↦ (b p).hasCompactSupport, iUnion_subset fun p ↦ (hb p).trans
      inter_subset_right,
    ContMDiff.sum fun p _ ↦
      (contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun _ ↦ j p).smul (b p).contMDiff, fun y hy ↦ ?_, ?_⟩
  · exact Finset.sum_eq_zero fun p _ ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hy (mem_iUnion.2 ⟨p, h⟩)]
  have hloc : ∀ p : C, (fun y ↦ ∑ q, j q * b q y) =ᶠ[𝓝 (p : M)] fun _ ↦ j p := fun p ↦ by
    filter_upwards [(b p).eventuallyEq_one, (hU p).2.mem_nhds (hU p).1] with y hy hyU
    rw [Finset.sum_eq_single p (fun q _ hq ↦ ?_) (by simp)]
    · simp [hy]
    have : y ∉ tsupport (b q) := fun h ↦ (hdis q.2 p.2 fun e ↦ hq (Subtype.ext e)).le_bot
      ⟨(hb q h).1, hyU⟩
    simp [image_eq_zero_of_notMem_tsupport this]
  refine ⟨fun p hp q hq h ↦ ?_, fun p hp ↦ ?_⟩
  · have h' : j ⟨p, hp⟩ = j ⟨q, hq⟩ :=
      ((hloc ⟨p, hp⟩).eq_of_nhds).symm.trans (h.trans (hloc ⟨q, hq⟩).eq_of_nhds)
    simpa [j, Fin.val_inj, Subtype.ext_iff] using h'
  · filter_upwards [hloc ⟨p, hp⟩] with y hy
    exact hy.trans ((hloc ⟨p, hp⟩).eq_of_nhds).symm

variable {A B : Set M} {g : M → ℝ}

/-- A smooth function with values in the unit interval can be changed to a Morse function with
such values, without changing it near a closed set which contains the boundary and near which it
is Morse. -/
theorem exists_isMorseFunction_eq_near (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    {C : Set M} (hC : IsClosed C) (hCb : I.boundary M ⊆ C)
    (hb : ∀ x ∈ C, ∀ᶠ y in 𝓝 x, IsCriticalPoint I g y → IsNondegenerateCriticalPoint I g y)
    (hint : ∀ x ∈ I.interior M, g x ∈ Ioo (0 : ℝ) 1) :
    ∃ f : M → ℝ, IsMorseFunction I f ∧ (∀ x ∈ I.interior M, f x ∈ Ioo (0 : ℝ) 1) ∧
      ∀ x ∈ C, f =ᶠ[𝓝 x] g := by
  classical
  set Q : Set M :=
    {x | ∀ᶠ y in 𝓝 x, IsCriticalPoint I g y → IsNondegenerateCriticalPoint I g y}
  have hQ : IsOpen Q := isOpen_setOfPred_eventually_nhds
  have hQI : Qᶜ ⊆ I.interior M := fun x hx ↦ by
    rw [← I.compl_boundary]
    exact fun h ↦ hx (hb x (hCb h))
  choose! K L hK hL hxK hKL hLI hpert using fun x (hx : x ∈ Qᶜ) ↦
    exists_local_morse_perturbation (hQI hx) (hC.isOpen_compl.mem_nhds fun h ↦ hx (hb x h))
  obtain ⟨t, ht, htQ⟩ := hQ.isClosed_compl.isCompact.elim_nhds_subcover (fun x ↦ interior (K x))
    fun x hx ↦ interior_mem_nhds.2 (hxK x hx)
  set Lall : Set M := ⋃ x ∈ t, L x
  have hLall : IsCompact Lall := t.finite_toSet.isCompact_biUnion fun x hx ↦ hL x (ht x hx)
  have hLallI : Lall ⊆ I.interior M := iUnion₂_subset fun x hx ↦
    (hLI x (ht x hx)).trans inter_subset_right
  have hLallC : ∀ y ∈ Lall, y ∉ C := fun y hy ↦ by
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
    exact (hLI x (ht x hx) hyx).1
  set Z : Set M := Lall \ ⋃ x ∈ t, interior (K x)
  have hZ : IsCompact Z := hLall.diff (isOpen_biUnion fun _ _ ↦ isOpen_interior)
  have main : ∀ s ⊆ t, ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ (∀ y ∉ Lall, f y = g y) ∧
      (∀ y ∈ Lall, f y ∈ Ioo (0 : ℝ) 1) ∧
      ∀ y ∈ Z ∪ ⋃ x ∈ s, K x, IsCriticalPoint I f y → IsNondegenerateCriticalPoint I f y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine fun _ ↦ ⟨g, hg, fun _ _ ↦ rfl, fun y hy ↦ hint y (hLallI hy), fun y hy hcrit ↦ ?_⟩
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty] at hy
      exact (by_contra fun h ↦ hy.2 (htQ h) : y ∈ Q).self_of_nhds hcrit
    | insert a s ha ih =>
      intro hst
      obtain ⟨f, hf, hout, hval, hmorse⟩ := ih ((Finset.subset_insert a s).trans hst)
      have hat : a ∈ t := hst (Finset.mem_insert_self a s)
      obtain ⟨F, hF, hF0, hFL, hfreq⟩ := hpert a (ht a hat) f hf
      set D : Set M := Z ∪ ⋃ x ∈ s, K x
      have hD : IsCompact D := hZ.union (s.finite_toSet.isCompact_biUnion fun x hx ↦
        hK x (ht x (hst (Finset.mem_insert_of_mem hx))))
      have hDL : D ⊆ Lall := union_subset sdiff_subset (iUnion₂_subset fun x hx ↦
        (hKL x (ht x (hst (Finset.mem_insert_of_mem hx)))).trans
          (subset_biUnion_of_mem (u := L) (hst (Finset.mem_insert_of_mem hx))))
      have hgood : IsGoodOn I (F 0) D := fun y hy ↦ by
        rw [hF0]
        exact ⟨hval y (hDL hy), hmorse y hy⟩
      have hrange : ∀ᶠ q in 𝓝 (0 : E →L[ℝ] ℝ), ∀ y ∈ Lall, F q y ∈ Ioo (0 : ℝ) 1 :=
        hLall.eventually_forall_of_forall_eventually fun y hy ↦
          hF.continuous.continuousAt.eventually
            (isOpen_Ioo.mem_nhds (show F 0 y ∈ Ioo (0 : ℝ) 1 from hF0.symm ▸ hval y hy))
      obtain ⟨ℓ, hℓa, hℓD, hℓr⟩ :=
        (hfreq.and_eventually
          ((eventually_isGoodOn hF hD (hDL.trans hLallI) hgood).and hrange)).exists
      refine ⟨F ℓ, contMDiff_member hF ℓ, fun y hy ↦ ?_, hℓr, fun y hy ↦ ?_⟩
      · rw [hFL ℓ y fun h ↦ hy (mem_biUnion hat h), hout y hy]
      · simp only [Finset.set_biUnion_insert] at hy
        rcases hy with hy | hy | hy
        exacts [(hℓD y (Or.inl hy)).2, hℓa y hy, (hℓD y (Or.inr hy)).2]
  obtain ⟨f, hf, hout, hval, hmorse⟩ := main t subset_rfl
  have hfar : ∀ y ∉ Lall, f =ᶠ[𝓝 y] g := fun y hy ↦
    Filter.eventually_of_mem (hLall.isClosed.isOpen_compl.mem_nhds hy) hout
  refine ⟨f, ⟨hf, fun y hcrit ↦ ?_⟩, fun y hy ↦ ?_, fun y hy ↦ hfar y fun h ↦ hLallC y h hy⟩
  · by_cases hy : y ∈ Lall
    · refine hmorse y ?_ hcrit
      by_cases hy' : y ∈ ⋃ x ∈ t, interior (K x)
      · exact Or.inr (iUnion₂_mono (fun x _ ↦ interior_subset) hy')
      · exact Or.inl ⟨hy, hy'⟩
    · have hyQ : y ∈ Q := by_contra fun h ↦ by
        obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (htQ h)
        exact hy (mem_biUnion hx (hKL x (ht x hx) (interior_subset hyx)))
      have hcg : IsCriticalPoint I g y :=
        ⟨hg.mdifferentiableAt (by simp), by rw [← (hfar y hy).mfderiv_eq]; exact hcrit.2⟩
      obtain ⟨h₁, h₂, -, h₄⟩ := hyQ.self_of_nhds hcg
      refine ⟨h₁, h₂.congr_of_eventuallyEq (hfar y hy), hcrit, fun u hu ↦ h₄ u fun v ↦ ?_⟩
      have hev : f ∘ (extChartAt I y).symm =ᶠ[𝓝 (extChartAt I y y)]
          g ∘ (extChartAt I y).symm := by
        refine (hfar y hy).comp_tendsto ?_
        have := (continuousAt_extChartAt_symm (I := I) y).tendsto
        rwa [extChartAt_to_inv] at this
      rw [← hu v, chartHessian, chartHessian, hev.fderiv.fderiv_eq]
  · by_cases hy' : y ∈ Lall
    exacts [hval y hy', hout y hy' ▸ hint y hy]

/-- A smooth function with values in the unit interval, `0` exactly on one part `A` of the
boundary, `1` exactly on the other part `B` and without critical points near the boundary can be
changed to a Morse function with values in the unit interval, without changing it near the
boundary. -/
theorem exists_isMorseFunction_eq_near_boundary (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    (hb : ∀ x ∈ I.boundary M, ∀ᶠ y in 𝓝 x, ¬ IsCriticalPoint I g y)
    (hint : ∀ x ∈ I.interior M, g x ∈ Ioo (0 : ℝ) 1) :
    ∃ f : M → ℝ, IsMorseFunction I f ∧ (∀ x ∈ I.interior M, f x ∈ Ioo (0 : ℝ) 1) ∧
      ∀ x ∈ I.boundary M, f =ᶠ[𝓝 x] g :=
  exists_isMorseFunction_eq_near hg (I.isClosed_boundary (n := ∞) (by simp)) subset_rfl
    (fun x hx ↦ (hb x hx).mono fun _ h h' ↦ absurd h' h) hint

/-- A smooth function with values in the unit interval, `0` exactly on one part `A` of the
boundary, `1` exactly on the other part `B` and without critical points near the boundary can be
changed to an adapted Morse function, without changing it near the boundary. -/
theorem exists_isAdaptedMorseFunction_eq_near_boundary (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    (hbd : I.boundary M = A ∪ B) (hA : ∀ x ∈ A, g x = 0) (hB : ∀ x ∈ B, g x = 1)
    (hb : ∀ x ∈ I.boundary M, ∀ᶠ y in 𝓝 x, ¬ IsCriticalPoint I g y)
    (hint : ∀ x ∈ I.interior M, g x ∈ Ioo (0 : ℝ) 1) :
    ∃ f : M → ℝ, IsAdaptedMorseFunction I f A B ∧ ∀ x ∈ I.boundary M, f =ᶠ[𝓝 x] g := by
  classical
  obtain ⟨f, hf, hfi, hfb⟩ := exists_isMorseFunction_eq_near_boundary hg hb hint
  set C : Set M := {x | IsCriticalPoint I f x}
  have hC : C.Finite := hf.finite_setOf_isCriticalPoint
  have hCI : C ⊆ I.interior M := fun x hx ↦ (hf.2 x hx).1
  obtain ⟨L, h, hL, hLI, hh, hh0, hinj, hloc⟩ := exists_locallyConst_injOn hC hCI
  set F : ℝ → M → ℝ := fun s y ↦ f y + s * h y
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (uncurry F) :=
    (hf.1.comp contMDiff_snd).add (contMDiff_fst.smul (hh.comp contMDiff_snd))
  have hF0 : F 0 = f := funext fun y ↦ by simp [F]
  -- near the critical points the perturbation is constant
  set O : Set M := {y | ∀ᶠ z in 𝓝 y, h z = h y}
  have hCO : ∀ p ∈ C, O ∈ 𝓝 p := fun p hp ↦ by
    filter_upwards [eventually_eventually_nhds.2 (hloc p hp)] with y hy
    exact hy.mono fun z hz ↦ hz.trans hy.self_of_nhds.symm
  set V : Set M := interior O
  have hsame : ∀ s, ∀ y ∈ V, IsCriticalPoint I (F s) y → y ∈ C := fun s y hy hcrit ↦ by
    have hyO : y ∈ O := interior_subset hy
    have hev : F s =ᶠ[𝓝 y] fun z ↦ f z + s * h y :=
      Filter.Eventually.mono hyO fun z hz ↦ by simp [F, hz]
    refine ⟨hf.1.mdifferentiableAt (by simp), ?_⟩
    have h0 := hcrit.2
    have hd := (hf.1.mdifferentiableAt (x := y) (by simp)).hasMFDerivAt.add
      (hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ, ℝ)) (s * h y) y)
    rw [hev.mfderiv_eq] at h0
    exact (add_zero _).symm.trans (hd.mfderiv.symm.trans h0)
  have hout : ∀ s, ∀ y ∉ L, F s =ᶠ[𝓝 y] f := fun s y hy ↦
    Filter.eventually_of_mem (hL.isClosed.isOpen_compl.mem_nhds hy) fun z hz ↦ by
      simp [F, hh0 z hz]
  have hgood : ∀ᶠ s in 𝓝 (0 : ℝ), IsGoodOn I (F s) L := eventually_isGoodOn hF hL hLI
    fun y hy ↦ hF0.symm ▸ ⟨hfi y (hLI hy), hf.2 y⟩
  have hreg : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ y ∈ L \ V, ¬ IsCriticalPoint I (F s) y :=
    (hL.diff isOpen_interior).eventually_forall_of_forall_eventually fun y hy ↦
      eventually_not_isCriticalPoint hF (hLI hy.1) fun hc ↦
        hy.2 (mem_interior_iff_mem_nhds.2 (hCO y (show IsCriticalPoint I f y by rwa [hF0] at hc)))
  have hsep : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ p ∈ C, ∀ q ∈ C, p ≠ q → F s p ≠ F s q := by
    refine (hC.eventually_all).2 fun p hp ↦ (hC.eventually_all).2 fun q hq ↦ ?_
    by_cases hpq : f p = f q
    · filter_upwards [self_mem_nhdsWithin] with s hs hne heq
      simp only [F, hpq, add_right_inj, mul_eq_mul_left_iff] at heq
      exact heq.elim (fun e ↦ hne (hinj hp hq e)) hs
    · have : Tendsto (fun s ↦ F s p - F s q) (𝓝 0) (𝓝 (f p - f q)) := by
        simpa [F] using ((continuous_const.add (continuous_id.mul continuous_const)).sub
          (continuous_const.add (continuous_id.mul continuous_const))).tendsto
            (X := ℝ) (f := fun s ↦ F s p - F s q) 0
      exact ((this.eventually_ne (sub_ne_zero.2 hpq)).filter_mono nhdsWithin_le_nhds).mono
        fun s hs _ ↦ sub_ne_zero.1 hs
  obtain ⟨s, hsg, hsr, hss⟩ :=
    ((hgood.filter_mono nhdsWithin_le_nhds).and
      ((hreg.filter_mono nhdsWithin_le_nhds).and hsep)).exists
  have hcritC : ∀ y, IsCriticalPoint I (F s) y → y ∈ C := fun y hcrit ↦ by
    by_cases hy : y ∈ L
    · by_cases hyV : y ∈ V
      exacts [hsame s y hyV hcrit, absurd hcrit (hsr y ⟨hy, hyV⟩)]
    · exact ⟨hf.1.mdifferentiableAt (by simp), by rw [← (hout s y hy).mfderiv_eq]; exact hcrit.2⟩
  have hM : IsMorseFunction I (F s) := ⟨contMDiff_member hF s, fun y hcrit ↦ by
    by_cases hy : y ∈ L
    · exact (hsg y hy).2 hcrit
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hf.2 y (hcritC y hcrit)
      refine ⟨h₁, (contMDiff_member hF s).contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top), hcrit,
        fun u hu ↦ h₄ u fun v ↦ ?_⟩
      rw [← hu v, chartHessian, chartHessian]
      have hev : F s ∘ (extChartAt I y).symm =ᶠ[𝓝 (extChartAt I y y)]
          f ∘ (extChartAt I y).symm :=
        (hout s y hy).comp_tendsto <| by
          have := (continuousAt_extChartAt_symm (I := I) y).tendsto
          rwa [extChartAt_to_inv] at this
      rw [hev.fderiv.fderiv_eq]⟩
  have hval : ∀ y ∈ I.interior M, F s y ∈ Ioo (0 : ℝ) 1 := fun y hy ↦ by
    by_cases hy' : y ∈ L
    exacts [(hsg y hy').1, (hout s y hy').eq_of_nhds ▸ hfi y hy]
  have hbdy : ∀ y ∈ I.boundary M, F s =ᶠ[𝓝 y] g := fun y hy ↦
    (hout s y fun h' ↦ (I.disjoint_interior_boundary (M := M)).le_bot ⟨hLI h', hy⟩).trans (hfb y hy)
  have hends : ∀ y, y ∈ A ∧ F s y = 0 ∨ y ∈ B ∧ F s y = 1 ∨
      y ∈ I.interior M ∧ F s y ∈ Ioo (0 : ℝ) 1 := fun y ↦ by
    rcases (I.interior_union_boundary_eq_univ (M := M)).symm ▸ mem_univ y with hy | hy
    · exact Or.inr (Or.inr ⟨hy, hval y hy⟩)
    · have he := (hbdy y hy).eq_of_nhds
      rw [hbd] at hy
      rcases hy with hy | hy
      exacts [Or.inl ⟨hy, he.trans (hA y hy)⟩, Or.inr (Or.inl ⟨hy, he.trans (hB y hy)⟩)]
  refine ⟨F s, ⟨hM, fun y ↦ ?_, ?_, ?_, hbd, hM.finite_setOf_isCriticalPoint, ?_, ?_⟩, hbdy⟩
  · rcases hends y with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
    exacts [e.symm ▸ by norm_num, e.symm ▸ by norm_num, Ioo_subset_Icc_self e]
  · refine Subset.antisymm (fun y hy ↦ ?_) fun y hy ↦ ?_
    · rcases hends y with ⟨h', -⟩ | ⟨-, e⟩ | ⟨-, e⟩
      · exact h'
      · exact absurd (e.symm.trans hy) one_ne_zero
      · exact absurd (hy : F s y = 0) e.1.ne'
    · have hy' : y ∈ I.boundary M := hbd ▸ Or.inl hy
      exact (hbdy y hy').eq_of_nhds.trans (hA y hy)
  · refine Subset.antisymm (fun y hy ↦ ?_) fun y hy ↦ ?_
    · rcases hends y with ⟨-, e⟩ | ⟨h', -⟩ | ⟨-, e⟩
      · exact absurd (e.symm.trans hy) zero_ne_one
      · exact h'
      · exact absurd (hy : F s y = 1) e.2.ne
    · have hy' : y ∈ I.boundary M := hbd ▸ Or.inr hy
      exact (hbdy y hy').eq_of_nhds.trans (hB y hy)
  · intro p hp q hq heq
    by_contra hne
    exact hss p (hcritC p hp) q (hcritC q hq) hne heq
  · intro y hy
    exact hval y (hM.2 y hy).1

end Canon
