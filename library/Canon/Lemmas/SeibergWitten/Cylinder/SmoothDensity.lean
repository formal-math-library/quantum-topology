/-
Densities of smooth fields.
-/
import Canon.Lemmas.SeibergWitten.Compactness.SpinorSquare
import Mathlib.Tactic

/-!
# Densities of smooth fields

Curvature, derivative and density of a smooth field are continuous.
-/

open Filter Manifold MeasureTheory Quaternion Set
open scoped ContDiff Topology

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {w : M → ℍ[ℝ] × (Fin 3 → ℝ)}

/-- **Fatou's lemma for cut-off functions.**  A non-negative function whose products with a
sequence tending to one have integrals bounded by a convergent sequence is integrable, and its
integral is at most the limit. -/
theorem integrable_and_integral_le_of_cutoff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {χ : ℕ → X → ℝ} (hf : AEStronglyMeasurable f μ) (hf0 : ∀ x, 0 ≤ f x)
    (hχ0 : ∀ n x, 0 ≤ χ n x) (hχ : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (hi : ∀ n, Integrable (fun x => χ n x * f x) μ) {b : ℕ → ℝ} {l : ℝ}
    (hb : ∀ n, ∫ x, χ n x * f x ∂μ ≤ b n) (hl : Tendsto b atTop (𝓝 l)) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ l := by
  have hnn : ∀ n x, 0 ≤ χ n x * f x := fun n x => mul_nonneg (hχ0 n x) (hf0 x)
  have hl0 : 0 ≤ l :=
    ge_of_tendsto hl (Eventually.of_forall fun n => (integral_nonneg (hnn n)).trans (hb n))
  have hlim : ∀ x, liminf (fun n => ENNReal.ofReal (χ n x * f x)) atTop = ENNReal.ofReal (f x) :=
    fun x => by
      refine ((ENNReal.continuous_ofReal.tendsto _).comp ?_).liminf_eq
      simpa using (hχ x).mul_const (f x)
  have hlin : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal l := by
    simp_rw [← hlim]
    refine (lintegral_liminf_le' fun n =>
      ((hi n).aestronglyMeasurable.aemeasurable).ennreal_ofReal).trans ?_
    refine (liminf_le_liminf (Eventually.of_forall fun n => ?_)).trans
      ((ENNReal.continuous_ofReal.tendsto l).comp hl).liminf_eq.le
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hnn n))]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hint : Integrable f μ := ⟨hf, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)).2
    (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff hl0).1 ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf0)]
  exact hlin

variable [BoundarylessManifold I M] in
/-- The covariant derivatives of a smooth configuration are continuous. -/
theorem continuous_spinorDeriv_of_contMDiff
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w) (i : Fin 3) :
    Continuous fun x =>
      spinorDeriv he u x (w x).2 (w x).1 (fun j => (frameDeriv e j w x).1) i := by
  simp only [spinorDeriv_eq_covariantJet, covariantJet]
  have h1 := (contMDiff_spinCoeff (he := he) i).continuous
  have h2 := (contMDiff_baseConnection hdir i).continuous
  have h3 : Continuous fun x => imQ (direction he u x) := continuous_imQ.comp hdir.continuous
  have h4 := (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hw).continuous
  have h5 := hw.continuous
  fun_prop

/-- The curvature of a smooth configuration is continuous. -/
theorem continuous_curvature_of_contMDiff
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w) (i j : Fin 3) :
    Continuous fun x => curvature he u x (w x).2 (fun m => (frameDeriv e m w x).2) i j := by
  have hei : ∀ m, ContMDiff I I.tangent ∞ fun x => (⟨x, e m x⟩ : TangentBundle I M) := fun m =>
    contMDiff_totalSpace_of_isLocalFrameOn he m
  have h1 := (contMDiff_frameDeriv (hei i) hdir).continuous
  have h2 := (contMDiff_frameDeriv (hei j) hdir).continuous
  have h3 := hdir.continuous
  have h4 := (contMDiff_frameDeriv (hei i) hw).continuous
  have h5 := (contMDiff_frameDeriv (hei j) hw).continuous
  have h6 := hw.continuous
  have h7 : ∀ k, Continuous (structureFunction he i j k) := fun k =>
    (contMDiff_structureFunction he i j k).continuous
  simp only [curvature, dotProduct, cross_apply, Fin.sum_univ_three]
  fun_prop

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] in
/-- The Weitzenböck integrand of a smooth configuration is continuous. -/
theorem continuous_weitzenbockDensity_of_contMDiff
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w) :
    Continuous fun x => weitzenbockDensity he u x (w x, fun i => frameDeriv e i w x) := by
  have hψ : Continuous fun x => (w x).1 := continuous_fst.comp hw.continuous
  have hV : ∀ i, Continuous fun x =>
      spinorDeriv he u x (w x).2 (w x).1 (fun j => (frameDeriv e j w x).1) i := fun i =>
    continuous_spinorDeriv_of_contMDiff hdir hw i
  have hF := continuous_curvature_of_contMDiff hdir hw
  have hR : ∀ k, Continuous fun x => spinorRemainder he u k x ((w x).1, fun i =>
      spinorDeriv he u x (w x).2 (w x).1 (fun j => (frameDeriv e j w x).1) i) :=
    fun k => (continuous_spinorRemainder hdir k).clm_apply (hψ.prodMk (continuous_pi fun i => hV i))
  have hβ : ∀ k, Continuous fun x => cliffordCLM k (w x).1 ((w x).1 * imQ (direction he u x)) :=
    fun k => ((cliffordCLM k).continuous.comp hψ).clm_apply
      (hψ.mul (continuous_imQ.comp hdir.continuous))
  simp only [weitzenbockDensity, dirac_eq_sum, clifford]
  exact (((continuous_finsetSum _ fun i _ => continuous_const.mul (hV i)).norm.pow 2).sub
    (continuous_finsetSum _ fun i _ => (hV i).norm.pow 2) |>.add
      (continuous_const.mul (continuous_finsetSum _ fun k _ => (hF _ _).mul (hβ k)))).sub
    (continuous_finsetSum _ fun k _ => hψ.inner (hR k))

end SeibergWitten
