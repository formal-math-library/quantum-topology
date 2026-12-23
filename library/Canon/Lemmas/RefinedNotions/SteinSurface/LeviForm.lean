/-
The Levi form of a function on a complex surface, read in charts.
-/
import Canon.Lemmas.RefinedNotions.SteinSurface.Basic
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Levi

/-!
# The Levi form in the charts of a complex surface

The changes of charts of a complex surface are holomorphic, so strict plurisubharmonicity and strict
pseudoconvexity of the levels of a function may be read in any chart.

## Main results

* `RefinedNotions.levi_comp`: the Levi form after a holomorphic map.
* `RefinedNotions.isPseudoconvexAt_iff`, `RefinedNotions.isStrictlyPlurisubharmonicAt_iff`: the two
  conditions in an arbitrary chart.
-/

open Filter Set Topology SeidelSmith Manifold3
open scoped ContDiff Manifold

namespace RefinedNotions

section Comp

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E']

/-- The Levi form after a holomorphic map. -/
theorem levi_comp {F : E' → ℝ} {g : E → E'} {y : E} (hF : ContDiffAt ℝ 2 F (g y))
    (hg : ContDiffAt ℂ 2 g y) (v : E) : levi (F ∘ g) y v = levi F (g y) (fderiv ℂ g y v) := by
  have hd : ∀ᶠ z in 𝓝 y, DifferentiableAt ℂ g z :=
    (hg.eventually (by simp)).mono fun z hz => hz.differentiableAt two_ne_zero
  have h1 : fderiv ℝ (F ∘ g) =ᶠ[𝓝 y] fun z => (fderiv ℝ F (g z)).comp
      ((fderiv ℂ g z).restrictScalars ℝ) := by
    filter_upwards [hg.continuousAt.eventually (hF.eventually (by simp)), hd] with z hz hz'
    exact ((hz.differentiableAt two_ne_zero).hasFDerivAt.comp z
      (hz'.hasFDerivAt.restrictScalars ℝ)).fderiv
  have h2 : HasFDerivAt (fun z => (fderiv ℂ g z).restrictScalars ℝ)
      ((ContinuousLinearMap.restrictScalarsL ℂ E E' ℝ ℝ).comp
        ((fderiv ℂ (fderiv ℂ g) y).restrictScalars ℝ)) y :=
    (ContinuousLinearMap.restrictScalarsL ℂ E E' ℝ ℝ).hasFDerivAt.comp y
      (((hg.fderiv_right (m := 1) le_rfl).differentiableAt
        one_ne_zero).hasFDerivAt.restrictScalars ℝ)
  have h3 := ((((hF.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt.comp y
    (hd.self_of_nhds.hasFDerivAt.restrictScalars ℝ)).clm_comp h2).fderiv
  have h4 (w : E) : fderiv ℝ (fderiv ℝ (F ∘ g)) y w w =
      fderiv ℝ F (g y) (fderiv ℂ (fderiv ℂ g) y w w) +
        fderiv ℝ (fderiv ℝ F) (g y) (fderiv ℂ g y w) (fderiv ℂ g y w) := by
    rw [h1.fderiv_eq]
    exact congrArg (fun L => L w w) h3
  have h5 : fderiv ℂ (fderiv ℂ g) y (Complex.I • v) (Complex.I • v) =
      -fderiv ℂ (fderiv ℂ g) y v v := by
    rw [map_smul, map_smul, smul_apply, smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [levi, h4, h4, h5, map_neg, map_smul, levi]
  ring

end Comp

/-- On `ℂ²` a level is strictly pseudoconvex if the Levi form is positive on its complex tangent
lines. -/
theorem isPseudoconvexAt_iff_levi {F : ℂ × ℂ → ℝ} {y : ℂ × ℂ} : IsPseudoconvexAt F y ↔
    ∀ v, v ≠ 0 → fderiv ℝ F y v = 0 → fderiv ℝ F y (Complex.I • v) = 0 → 0 < levi F y v := by
  rw [IsPseudoconvexAt, mfderiv_eq_fderiv]
  rfl

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] {f : V → ℝ} {x : V}
  {e e' : OpenPartialHomeomorph V (ℂ × ℂ)}

/-- The differential in the preferred chart. -/
theorem mfderiv_eq_fderiv_chartAt (hf : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x) :
    mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x =
      fderiv ℝ (f ∘ (chartAt (ℂ × ℂ) x).symm) (chartAt (ℂ × ℂ) x x) := by
  rw [hf.mfderiv]
  simp only [writtenInExtChartAt, mfld_simps, fderivWithin_univ]
  rfl

variable [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V]

/-- A smooth function in a chart. -/
theorem contDiffAt_comp_symm (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f) (he : e ∈ atlas (ℂ × ℂ) V)
    (hx : x ∈ e.source) : ContDiffAt ℝ ∞ (f ∘ e.symm) (e x) :=
  (hf.contMDiffAt.comp (e x) ((contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, ℂ × ℂ)) he)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hx)))).contDiffAt

/-- The differential and the Levi form in two charts differ by a complex linear isomorphism. -/
theorem exists_injective_levi_eq (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f)
    (he : e ∈ atlas (ℂ × ℂ) V) (he' : e' ∈ atlas (ℂ × ℂ) V) (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) : ∃ L : ℂ × ℂ →L[ℂ] ℂ × ℂ, Function.Injective L ∧
      (∀ v, fderiv ℝ (f ∘ e.symm) (e x) v = fderiv ℝ (f ∘ e'.symm) (e' x) (L v)) ∧
      ∀ v, levi (f ∘ e.symm) (e x) v = levi (f ∘ e'.symm) (e' x) (L v) := by
  have hg {e e' : OpenPartialHomeomorph V (ℂ × ℂ)} (he : e ∈ atlas (ℂ × ℂ) V)
      (he' : e' ∈ atlas (ℂ × ℂ) V) (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
      ContDiffAt ℂ ω (e' ∘ e.symm) (e x) := by
    have h1 := (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (I := 𝓘(ℂ, ℂ × ℂ)) (n := ω) he)).contMDiffAt (e.open_target.mem_nhds (e.map_source hx))
    have h2 := (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (I := 𝓘(ℂ, ℂ × ℂ)) (n := ω) he')).contMDiffAt (e'.open_source.mem_nhds hx')
    exact (h2.comp_of_eq h1 (e.left_inv hx)).contDiffAt
  have hgx : (e' ∘ e.symm) (e x) = e' x := congrArg e' (e.left_inv hx)
  have hnear : ∀ᶠ z in 𝓝 (e x), e.symm z ∈ e'.source ∧ z ∈ e.target :=
    ((e.continuousAt_symm (e.map_source hx)).eventually
      (e'.open_source.mem_nhds (by rwa [e.left_inv hx]))).and
        (e.open_target.mem_nhds (e.map_source hx))
  have h1 : f ∘ e.symm =ᶠ[𝓝 (e x)] (f ∘ e'.symm) ∘ e' ∘ e.symm :=
    hnear.mono fun z hz => (congrArg f (e'.left_inv hz.1)).symm
  have h2 : (e ∘ e'.symm) ∘ e' ∘ e.symm =ᶠ[𝓝 (e x)] id := hnear.mono fun z hz =>
    (congrArg e (e'.left_inv hz.1)).trans (e.right_inv hz.2)
  have hf' : ContDiffAt ℝ 2 (f ∘ e'.symm) ((e' ∘ e.symm) (e x)) := by
    rw [hgx]
    exact (contDiffAt_comp_symm hf he' hx').of_le (by norm_cast)
  have hd := (hg he he' hx hx').differentiableAt (by simp)
  refine ⟨fderiv ℂ (e' ∘ e.symm) (e x), fun v w hvw => ?_, fun v => ?_, fun v => ?_⟩
  · have h3 := ((hgx ▸ (hg he' he hx' hx).differentiableAt (by simp)).hasFDerivAt.comp (e x)
      hd.hasFDerivAt).congr_of_eventuallyEq h2.symm |>.unique (hasFDerivAt_id _)
    have h4 (u : ℂ × ℂ) := DFunLike.congr_fun h3 u
    exact (h4 v).symm.trans ((congrArg _ hvw).trans (h4 w))
  · rw [h1.fderiv_eq, ((hf'.differentiableAt two_ne_zero).hasFDerivAt.comp (e x)
      (hd.hasFDerivAt.restrictScalars ℝ)).fderiv, hgx]
    rfl
  · rw [levi_congr h1, levi_comp hf' ((hg he he' hx hx').of_le le_top), hgx]

/-- Strict plurisubharmonicity in an arbitrary chart. -/
theorem isStrictlyPlurisubharmonicAt_iff (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f)
    (he : e ∈ atlas (ℂ × ℂ) V) (hx : x ∈ e.source) :
    IsSteinFillable.IsStrictlyPlurisubharmonicAt f x ↔
      ∀ v, v ≠ 0 → 0 < levi (f ∘ e.symm) (e x) v := by
  constructor
  · intro h v hv
    obtain ⟨L, hL, -, h2⟩ :=
      exists_injective_levi_eq hf he (chart_mem_atlas _ x) hx (mem_chart_source _ x)
    rw [h2]
    exact h _ ((map_ne_zero_iff L hL).2 hv)
  · intro h v hv
    obtain ⟨L, hL, -, h2⟩ :=
      exists_injective_levi_eq hf (chart_mem_atlas _ x) he (mem_chart_source _ x) hx
    exact (h _ ((map_ne_zero_iff L hL).2 hv)).trans_eq (h2 v).symm

/-- Strict pseudoconvexity of the level in an arbitrary chart. -/
theorem isPseudoconvexAt_iff (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f)
    (he : e ∈ atlas (ℂ × ℂ) V) (hx : x ∈ e.source) :
    IsPseudoconvexAt f x ↔ IsPseudoconvexAt (f ∘ e.symm) (e x) := by
  rw [isPseudoconvexAt_iff_levi, IsPseudoconvexAt,
    mfderiv_eq_fderiv_chartAt (hf.mdifferentiableAt (by simp))]
  constructor
  · intro h v hv h1 h2
    obtain ⟨L, hL, h3, h4⟩ :=
      exists_injective_levi_eq hf he (chart_mem_atlas _ x) hx (mem_chart_source _ x)
    rw [h3] at h1 h2
    rw [h4]
    exact h _ ((map_ne_zero_iff L hL).2 hv) h1 (by rwa [map_smul] at h2)
  · intro h v hv h1 h2
    obtain ⟨L, hL, h3, h4⟩ :=
      exists_injective_levi_eq hf (chart_mem_atlas _ x) he (mem_chart_source _ x) hx
    exact (h _ ((map_ne_zero_iff L hL).2 hv) ((h3 v).symm.trans h1)
      (by rw [← map_smul]; exact (h3 _).symm.trans h2)).trans_eq (h4 v).symm

end RefinedNotions
