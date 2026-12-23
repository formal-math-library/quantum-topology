/-
A topologically embedded torus of the three-torus that is no smooth submanifold.
-/
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.Surface.CircleImmersion
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The creased torus

The graph of `x ↦ exp (i |Im x₁|)` on the torus is a torus in the three-torus, a retract of it,
with a crease over `Im x₁ = 0`.  It is the image of a topological embedding and of no smooth
embedding.

## Main results

* `Manifold3.CreasedTorus.isEmbedding_graph`: it is a topologically embedded torus.
* `Manifold3.CreasedTorus.isPi1Injective`: it is injective on fundamental groups.
* `Manifold3.CreasedTorus.range_ne_of_isSmoothEmbedding`: no smooth embedding of a torus has it as
  its image.
-/

open Set Topology Function Filter Module
open scoped Manifold ContDiff

namespace Manifold3.CreasedTorus

attribute [local instance] finrank_real_complex_fact'

/-- The height of the creased torus over a point of the torus. -/
noncomputable def height (x : Circle × Circle) : Circle := Circle.exp |(x.1 : ℂ).im|

theorem continuous_height : Continuous height := by
  unfold height
  fun_prop

/-- The creased torus, as a graph. -/
def carrier : Set ((Circle × Circle) × Circle) := {p | p.2 = height p.1}

theorem range_graph : range (fun x => (x, height x)) = carrier := by
  ext ⟨x, z⟩
  simp [carrier, eq_comm]

/-- The creased torus is a topologically embedded torus. -/
theorem isEmbedding_graph : IsEmbedding (fun x => (x, height x)) :=
  .of_comp (continuous_id.prodMk continuous_height) continuous_fst IsEmbedding.id

/-- The creased torus is injective on fundamental groups, being a retract. -/
theorem isPi1Injective : IsPi1Injective carrier :=
  isPi1Injective_of_retraction (fun p => (p.1, height p.1))
    (continuous_fst.prodMk (continuous_height.comp continuous_fst)) (fun _ => rfl)
    fun _ hp => Prod.ext rfl (Eq.symm hp)

/-- The imaginary part in the chart at `1`. -/
noncomputable def imChart (u : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (((chartAt (EuclideanSpace ℝ (Fin 1)) (1 : Circle)).symm u : Circle) : ℂ).im

theorem differentiableAt_coe_chartSymm (z : Circle) :
    DifferentiableAt ℝ (fun u => (((chartAt (EuclideanSpace ℝ (Fin 1)) z).symm u : Circle) : ℂ))
      (chartAt (EuclideanSpace ℝ (Fin 1)) z z) := by
  have h := (Manifold.contMDiff_circle_coe.mdifferentiableAt (n := ∞) (x := z)
    (by simp)).differentiableWithinAt_writtenInExtChartAt
  simpa [writtenInExtChartAt, Function.comp_def, chartAt_self_eq,
      differentiableWithinAt_univ] using h

theorem differentiableAt_imChart :
    DifferentiableAt ℝ imChart (chartAt (EuclideanSpace ℝ (Fin 1)) (1 : Circle) 1) :=
  Complex.imCLM.differentiableAt.comp _ (differentiableAt_coe_chartSymm 1)

/-- Near `1` the imaginary part is a coordinate: its differential in the chart is injective. -/
theorem injective_fderiv_imChart :
    Injective (fderiv ℝ imChart (chartAt (EuclideanSpace ℝ (Fin 1)) (1 : Circle) 1)) := by
  set e := chartAt (EuclideanSpace ℝ (Fin 1)) (1 : Circle)
  set c : EuclideanSpace ℝ (Fin 1) → ℂ := fun u => ((e.symm u : Circle) : ℂ) with hc
  have hd : DifferentiableAt ℝ c (e 1) := differentiableAt_coe_chartSymm 1
  have hinj : Injective (fderiv ℝ c (e 1)) := by
    have h := Surface.CircleImmersion.injective_mfderiv_coe 1
    rw [(Manifold.contMDiff_circle_coe.mdifferentiableAt (n := ∞) (x := (1 : Circle))
      (by simp)).mfderiv] at h
    simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] at h
    exact h
  have hre : fderiv ℝ (fun u => (c u).re) (e 1) = 0 := by
    refine IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun u => ?_)
    simp only [hc, e.left_inv (mem_chart_source _ _)]
    simpa [Circle.norm_coe] using Complex.re_le_norm ((e.symm u : Circle) : ℂ)
  have hre' : fderiv ℝ (fun u => (c u).re) (e 1) = Complex.reCLM.comp (fderiv ℝ c (e 1)) :=
    Complex.reCLM.fderiv ▸ fderiv_comp (e 1) Complex.reCLM.differentiableAt hd
  have him' : fderiv ℝ imChart (e 1) = Complex.imCLM.comp (fderiv ℝ c (e 1)) :=
    Complex.imCLM.fderiv ▸ fderiv_comp (e 1) Complex.imCLM.differentiableAt hd
  intro v w hvw
  refine hinj (Complex.ext ?_ ?_)
  · have := DFunLike.congr_fun (hre'.symm.trans hre)
    simpa using (this v).trans (this w).symm
  · rw [him'] at hvw
    simpa using hvw

/-- A differentiable function bounded by twice one that vanishes to first order does so itself. -/
theorem fderiv_eq_zero_of_abs_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U W : E → ℝ} {a : E} (hW : HasFDerivAt W (0 : E →L[ℝ] ℝ) a) (hW0 : W a = 0)
    (h : ∀ᶠ x in 𝓝 a, |U x| ≤ 2 * |W x|) : HasFDerivAt U (0 : E →L[ℝ] ℝ) a := by
  have hU0 : U a = 0 := by simpa [hW0] using h.self_of_nhds
  rw [hasFDerivAt_iff_isLittleO] at hW ⊢
  simp only [hW0, hU0, zero_apply, sub_zero] at hW ⊢
  exact (Asymptotics.IsBigO.of_bound 2 (by simpa using h)).trans_isLittleO hW

/-- No smooth embedding of a torus has the creased torus as its image. -/
theorem range_ne_of_isSmoothEmbedding {f : Circle × Circle → (Circle × Circle) × Circle}
    (hf : Manifold.IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) ∞ f) :
    range f ≠ carrier := by
  intro hr
  obtain ⟨q, hq⟩ : (((1 : Circle), (1 : Circle)), (1 : Circle)) ∈ range f := by
    simp [hr, carrier, height]
  have hmd : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) f q :=
    (hf.isImmersion.isImmersionAt q).contMDiffAt.mdifferentiableAt (by simp)
  have hinj := (hf.isImmersion.isImmersionAt q).mfderiv_injective (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  rw [hmd.mfderiv] at hinj
  simp only [writtenInExtChartAt, hq] at hinj
  set a := extChartAt ((𝓡 1).prod (𝓡 1)) q q
  set φ := f ∘ (extChartAt ((𝓡 1).prod (𝓡 1)) q).symm with hφ
  set F := extChartAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 1))
    (((1 : Circle), (1 : Circle)), (1 : Circle)) ∘ φ
  replace hinj : Injective (fderivWithin ℝ F (range ((𝓡 1).prod (𝓡 1))) a) := hinj
  have hrange : range ((𝓡 1).prod (𝓡 1)) = univ := ModelWithCorners.Boundaryless.range_eq_univ
  rw [hrange, fderivWithin_univ] at hinj
  have hF : DifferentiableAt ℝ F a := by
    have h := hmd.differentiableWithinAt_writtenInExtChartAt
    simp only [writtenInExtChartAt, hq, hrange, differentiableWithinAt_univ] at h
    exact h
  set e := chartAt (EuclideanSpace ℝ (Fin 1)) (1 : Circle) with he
  have hφa : φ a = (((1 : Circle), (1 : Circle)), (1 : Circle)) := by
    simp only [hφ, Function.comp_apply, a]
    rw [extChartAt_to_inv, hq]
  have hcont : ContinuousAt φ a :=
    ContinuousAt.comp (by rw [extChartAt_to_inv]; exact hf.isEmbedding.continuous.continuousAt)
      (continuousAt_extChartAt_symm q)
  have hsrc : ∀ᶠ x in 𝓝 a, (φ x).1.1 ∈ e.source ∧ (φ x).2 ∈ e.source := by
    refine Eventually.and (hcont.fst.fst.preimage_mem_nhds (e.open_source.mem_nhds ?_))
      (hcont.snd.preimage_mem_nhds (e.open_source.mem_nhds ?_)) <;>
      simp [hφa, he]
  let U : _ → ℝ := fun x => imChart (F x).1.1
  let W : _ → ℝ := fun x => imChart (F x).2
  have hrel : ∀ᶠ x in 𝓝 a, U x = ((φ x).1.1 : ℂ).im ∧ W x = Real.sin |((φ x).1.1 : ℂ).im| := by
    filter_upwards [hsrc] with x hx
    have hmem : φ x ∈ carrier := hr ▸ mem_range_self _
    refine ⟨?_, ?_⟩
    · change (((e.symm (e (φ x).1.1)) : Circle) : ℂ).im = _
      rw [e.left_inv hx.1]
    · change (((e.symm (e (φ x).2)) : Circle) : ℂ).im = _
      rw [e.left_inv hx.2]
      have h2 : ((φ x).2 : ℂ).im = Real.sin |((φ x).1.1 : ℂ).im| := by
        rw [show (φ x).2 = height (φ x).1 from hmem]
        simp [height, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      exact h2
  have hle : ∀ z : Circle, |(z : ℂ).im| ≤ 1 := fun z => by
    simpa [Circle.norm_coe] using Complex.abs_im_le_norm (z : ℂ)
  have hbound : ∀ᶠ x in 𝓝 a, |U x| ≤ 2 * |W x| ∧ 0 ≤ W x := by
    filter_upwards [hrel] with x hx
    rw [hx.1, hx.2]
    have h1 := hle (φ x).1.1
    have h0 := abs_nonneg ((φ x).1.1 : ℂ).im
    have hs := Real.mul_le_sin h0 (by linarith [Real.two_le_pi])
    have hpi : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ two_pos Real.pi_pos]
      linarith [Real.pi_le_four]
    have := mul_le_mul_of_nonneg_right hpi h0
    refine ⟨?_, ?_⟩
    · rw [abs_of_nonneg (a := Real.sin _) (by linarith)]
      linarith
    · linarith
  have hFa : (F a).1.1 = e 1 ∧ (F a).2 = e 1 := by simp [F, hφa, he]
  have hi₁ : DifferentiableAt ℝ imChart (F a).1.1 := hFa.1 ▸ differentiableAt_imChart
  have hi₂ : DifferentiableAt ℝ imChart (F a).2 := hFa.2 ▸ differentiableAt_imChart
  have hdW : DifferentiableAt ℝ W a := DifferentiableAt.comp (g := imChart) a hi₂ hF.snd
  have hWa : W a = 0 := by rw [hrel.self_of_nhds.2, hφa]; simp
  have hW : HasFDerivAt W (0 : _ →L[ℝ] ℝ) a := by
    have hmin : IsLocalMin W a := hbound.mono fun x hx => hWa ▸ hx.2
    exact hmin.fderiv_eq_zero ▸ hdW.hasFDerivAt
  have hU := fderiv_eq_zero_of_abs_le hW hWa (hbound.mono fun x hx => hx.1)
  have hzero₁ : ∀ v, (fderiv ℝ F a v).1.1 = 0 := fun v => injective_fderiv_imChart <| by
    have h := (HasFDerivAt.comp (g := imChart) a hi₁.hasFDerivAt
      hF.hasFDerivAt.fst.fst).unique hU
    simpa [hFa.1] using DFunLike.congr_fun h v
  have hzero₂ : ∀ v, (fderiv ℝ F a v).2 = 0 := fun v => injective_fderiv_imChart <| by
    have h := (HasFDerivAt.comp (g := imChart) a hi₂.hasFDerivAt
      hF.hasFDerivAt.snd).unique hW
    simpa [hFa.2] using DFunLike.congr_fun h v
  let L := ((LinearMap.snd ℝ _ _).comp (LinearMap.fst ℝ _ _)).comp (fderiv ℝ F a).toLinearMap
  have hL : Injective L := fun v w h =>
    hinj (Prod.ext (Prod.ext ((hzero₁ v).trans (hzero₁ w).symm) h)
      ((hzero₂ v).trans (hzero₂ w).symm))
  have := LinearMap.finrank_le_finrank_of_injective hL
  simp at this

end Manifold3.CreasedTorus
