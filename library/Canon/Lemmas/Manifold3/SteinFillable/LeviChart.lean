/-
Positive Levi forms on a complex surface.
-/
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold.MorseGeneric
import Canon.Lemmas.Manifold3.SteinFillable.LeviPositive
import Canon.Lemmas.FurtherNotions.VanishingExt.LeviForm
import Canon.Manifold3.SteinFillable

/-!
# Positive Levi forms on a complex surface

## Main definition

* `Manifold3.SteinFillable.IsLeviPositiveAt f ρ x`: the Levi form of `ρ` is positive on the complex
  tangencies to the level of `f` at `x`.

## Main result

* `Manifold3.SteinFillable.isLeviPositiveAt_iff`: the condition may be read in any chart.
-/

open scoped Manifold Topology ContDiff
open Set Filter FurtherNotions.VanishingExt

namespace Manifold3.SteinFillable

/-- Positivity on complex tangent lines is invariant under holomorphic immersions. -/
theorem IsLeviPositive.comp {f ρ : ℂ × ℂ → ℝ} {T : ℂ × ℂ → ℂ × ℂ} {z : ℂ × ℂ}
    (h : IsLeviPositive (fderiv ℝ f (T z)) (fderiv ℝ (fderiv ℝ ρ) (T z)))
    (hf : DifferentiableAt ℝ f (T z)) (hρ : ContDiffAt ℝ 2 ρ (T z)) (hT : ContDiffAt ℂ 2 T z)
    (hinj : Function.Injective (fderiv ℂ T z)) :
    IsLeviPositive (fderiv ℝ (f ∘ T) z) (fderiv ℝ (fderiv ℝ (ρ ∘ T)) z) := by
  have hTR : ContDiffAt ℝ 2 T z := hT.restrict_scalars ℝ
  have h1 : fderiv ℝ T z = (fderiv ℂ T z).restrictScalars ℝ :=
    ((hT.differentiableAt two_ne_zero).hasFDerivAt.restrictScalars ℝ).fderiv
  intro v hv h2 h3
  rw [fderiv_comp z hf (hTR.differentiableAt two_ne_zero), h1] at h2 h3
  rw [fderiv_fderiv_comp hTR hρ, fderiv_fderiv_comp hTR hρ, fderiv_fderiv_I_smul hT, h1, map_neg]
  have h4 := h (fderiv ℂ T z v) (fun h0 => hv (hinj (h0.trans (map_zero _).symm))) h2 (by
    simpa using h3)
  simp only [ContinuousLinearMap.coe_restrictScalars', map_smul]
  linarith

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V]

/-- The Levi form of `ρ` is positive on the complex lines tangent at `x` to the level of `f`, in the
chart at `x`. -/
def IsLeviPositiveAt (f ρ : V → ℝ) (x : V) : Prop :=
  IsLeviPositive (fderiv ℝ (f ∘ (chartAt (ℂ × ℂ) x).symm) (chartAt (ℂ × ℂ) x x))
    (fderiv ℝ (fderiv ℝ (ρ ∘ (chartAt (ℂ × ℂ) x).symm)) (chartAt (ℂ × ℂ) x x))

variable [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] {f ρ : V → ℝ}

/-- Positivity on complex tangent lines does not depend on the chart. -/
theorem isLeviPositive_changeOfChart {e e' : OpenPartialHomeomorph V (ℂ × ℂ)}
    (he : e ∈ atlas (ℂ × ℂ) V) (he' : e' ∈ atlas (ℂ × ℂ) V) {x : V} (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) (hf : DifferentiableAt ℝ (f ∘ e.symm) (e x))
    (hρ : ContDiffAt ℝ 2 (ρ ∘ e.symm) (e x))
    (h : IsLeviPositive (fderiv ℝ (f ∘ e.symm) (e x)) (fderiv ℝ (fderiv ℝ (ρ ∘ e.symm)) (e x))) :
    IsLeviPositive (fderiv ℝ (f ∘ e'.symm) (e' x))
      (fderiv ℝ (fderiv ℝ (ρ ∘ e'.symm)) (e' x)) := by
  have hT {a b : OpenPartialHomeomorph V (ℂ × ℂ)} (ha : a ∈ atlas (ℂ × ℂ) V)
      (hb : b ∈ atlas (ℂ × ℂ) V) (hxa : x ∈ a.source) (hxb : x ∈ b.source) :
      ContDiffAt ℂ 2 (b ∘ a.symm) (a x) := by
    have h1 : ContDiffOn ℂ ω _ _ := ((contDiffGroupoid ω 𝓘(ℂ, ℂ × ℂ)).compatible ha hb).1
    refine (h1.contDiffAt (x := a x) ?_).of_le le_top
    have h2 : a x ∈ (a.symm.trans b).source := by simp [hxa, hxb]
    simpa using (a.symm.trans b).open_source.mem_nhds h2
  have hTx : (e ∘ e'.symm) (e' x) = e x := congrArg e (e'.left_inv hx')
  have hnear : ∀ᶠ z in 𝓝 (e' x), e'.symm z ∈ e.source ∧ z ∈ e'.target :=
    ((e'.continuousAt_symm (e'.map_source hx')).eventually
      (e.open_source.mem_nhds (by rwa [e'.left_inv hx']))).and
        (e'.open_target.mem_nhds (e'.map_source hx'))
  have h1 : ∀ g : V → ℝ, g ∘ e'.symm =ᶠ[𝓝 (e' x)] (g ∘ e.symm) ∘ e ∘ e'.symm := fun g =>
    hnear.mono fun z hz => (congrArg g (e.left_inv hz.1)).symm
  rw [(h1 f).fderiv_eq, (h1 ρ).fderiv.fderiv_eq]
  refine IsLeviPositive.comp (hTx ▸ h) (hTx ▸ hf) (hTx ▸ hρ) (hT he' he hx' hx) ?_
  have h2 : (e' ∘ e.symm) ∘ e ∘ e'.symm =ᶠ[𝓝 (e' x)] id := hnear.mono fun z hz =>
    (congrArg e' (e.left_inv hz.1)).trans (e'.right_inv hz.2)
  have h3 := h2.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp (e' x) (hTx ▸ (hT he he' hx hx').differentiableAt two_ne_zero)
    ((hT he' he hx' hx).differentiableAt two_ne_zero), fderiv_id] at h3
  exact Function.LeftInverse.injective (DFunLike.congr_fun h3)

/-- A smooth function read in a chart is smooth. -/
theorem contDiffOn_comp_chartAt_symm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : V → W} (hg : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, W) ∞ g) (x₀ : V) :
    ContDiffOn ℝ ∞ (g ∘ (chartAt (ℂ × ℂ) x₀).symm) (chartAt (ℂ × ℂ) x₀).target := by
  have h := Manifold.contDiffOn_comp_extChartAt_symm hg x₀
  rw [(isOpen_extChartAt_target x₀).interior_eq] at h
  simpa using h

/-- A smooth function read in a chart is smooth at the image of a point. -/
theorem contDiffAt_comp_chartAt_symm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : V → W} (hg : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, W) ∞ g) {x₀ x : V}
    (hx : x ∈ (chartAt (ℂ × ℂ) x₀).source) :
    ContDiffAt ℝ ∞ (g ∘ (chartAt (ℂ × ℂ) x₀).symm) (chartAt (ℂ × ℂ) x₀ x) :=
  (contDiffOn_comp_chartAt_symm hg x₀).contDiffAt
    ((chartAt (ℂ × ℂ) x₀).open_target.mem_nhds ((chartAt (ℂ × ℂ) x₀).map_source hx))

/-- The first two derivatives of a smooth function read in a chart are continuous. -/
theorem continuousAt_fderiv_chartAt (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f) (x : V) :
    ContinuousAt (fun y =>
      (fderiv ℝ (f ∘ (chartAt (ℂ × ℂ) x).symm) (chartAt (ℂ × ℂ) x y),
        fderiv ℝ (fderiv ℝ (f ∘ (chartAt (ℂ × ℂ) x).symm)) (chartAt (ℂ × ℂ) x y))) x := by
  have h1 := (contDiffAt_comp_chartAt_symm hf (mem_chart_source _ x)).fderiv_right (m := 1)
    (by norm_cast)
  have h2 := (chartAt (ℂ × ℂ) x).continuousAt (mem_chart_source _ x)
  exact (h1.continuousAt.comp h2).prodMk ((h1.fderiv_right (m := 0) le_rfl).continuousAt.comp h2)

/-- Positivity on complex tangent lines in a fixed chart. -/
theorem isLeviPositiveAt_iff (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f)
    (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ) {x₀ x : V} (hx : x ∈ (chartAt (ℂ × ℂ) x₀).source) :
    IsLeviPositiveAt f ρ x ↔ IsLeviPositive
      (fderiv ℝ (f ∘ (chartAt (ℂ × ℂ) x₀).symm) (chartAt (ℂ × ℂ) x₀ x))
      (fderiv ℝ (fderiv ℝ (ρ ∘ (chartAt (ℂ × ℂ) x₀).symm)) (chartAt (ℂ × ℂ) x₀ x)) := by
  have hx' := mem_chart_source (ℂ × ℂ) x
  exact ⟨isLeviPositive_changeOfChart (chart_mem_atlas _ x) (chart_mem_atlas _ x₀) hx' hx
      ((contDiffAt_comp_chartAt_symm hf hx').differentiableAt (by simp))
      ((contDiffAt_comp_chartAt_symm hρ hx').of_le (by norm_cast)),
    isLeviPositive_changeOfChart (chart_mem_atlas _ x₀) (chart_mem_atlas _ x) hx hx'
      ((contDiffAt_comp_chartAt_symm hf hx).differentiableAt (by simp))
      ((contDiffAt_comp_chartAt_symm hρ hx).of_le (by norm_cast))⟩

/-- Critical points in a fixed chart. -/
theorem isCriticalPoint_iff_chartAt (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f) {x₀ x : V}
    (hx : x ∈ (chartAt (ℂ × ℂ) x₀).source) : Manifold.IsCriticalPoint 𝓘(ℝ, ℂ × ℂ) f x ↔
      fderiv ℝ (f ∘ (chartAt (ℂ × ℂ) x₀).symm) (chartAt (ℂ × ℂ) x₀ x) = 0 := by
  have h := Manifold.isCriticalPoint_extChartAt_symm_iff hf x₀ (y := chartAt (ℂ × ℂ) x₀ x) (by
    rw [(isOpen_extChartAt_target x₀).interior_eq]
    simpa using (chartAt (ℂ × ℂ) x₀).map_source hx)
  simpa [(chartAt (ℂ × ℂ) x₀).left_inv hx] using h

/-- Non-degenerate critical points in the chart at the point. -/
theorem isNondegenerateCriticalPoint_iff_chartAt (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f) (x : V) :
    Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℂ × ℂ) f x ↔
      fderiv ℝ (f ∘ (chartAt (ℂ × ℂ) x).symm) (chartAt (ℂ × ℂ) x x) = 0 ∧ ∀ u, u ≠ 0 →
        ∃ v, fderiv ℝ (fderiv ℝ (f ∘ (chartAt (ℂ × ℂ) x).symm)) (chartAt (ℂ × ℂ) x x) u v ≠ 0 := by
  have h := Manifold.isNondegenerateCriticalPoint_extChartAt_symm_iff hf x
    (y := chartAt (ℂ × ℂ) x x) (by
      rw [(isOpen_extChartAt_target x).interior_eq]
      simp)
  simpa using h

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] in
/-- Strictly plurisubharmonic functions have a positive Levi form on all complex lines. -/
theorem isStrictlyPlurisubharmonicAt_iff {x : V} :
    IsSteinFillable.IsStrictlyPlurisubharmonicAt ρ x ↔ IsLeviPositiveAt (fun _ => 0) ρ x := by
  have h : fderiv ℝ ((fun _ : V => (0 : ℝ)) ∘ (chartAt (ℂ × ℂ) x).symm) (chartAt (ℂ × ℂ) x x) = 0 :=
    (hasFDerivAt_const (0 : ℝ) _).fderiv
  rw [IsLeviPositiveAt, h]
  exact forall₂_congr fun v hv => ⟨fun h _ _ => h, fun h => h rfl rfl⟩

end Manifold3.SteinFillable
