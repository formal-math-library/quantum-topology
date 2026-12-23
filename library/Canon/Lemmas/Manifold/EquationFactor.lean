/-
Hadamard's lemma for the zeros of a complex function with a surjective derivative.
-/
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Manifold.SubmersionChart

/-!
# Functions which vanish where another one does

A smooth complex function which vanishes where a complex function `g` with a surjective derivative
does is a sum of a multiple of `g` and a multiple of the conjugate of `g`, with smooth factors.

## Main result

* `Manifold.exists_eq_mul_add_mul_conj`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter

noncomputable section

namespace Manifold

/-- A real linear map of the complex numbers in terms of the identity and the conjugation. -/
theorem apply_eq_mul_add_mul_conj (L : ℂ →L[ℝ] ℂ) (z : ℂ) :
    L z = (L 1 - Complex.I * L Complex.I) / 2 * z +
      (L 1 + Complex.I * L Complex.I) / 2 * conj z := by
  have h : L z = z.re * L 1 + z.im * L Complex.I := by
    have h1 : z = z.re • (1 : ℂ) + z.im • Complex.I := by simp
    conv_lhs => rw [h1]
    rw [map_add, map_smul, map_smul]
    simp
  rw [h]
  apply Complex.ext <;> simp <;> ring

/-- Hadamard's lemma with a parameter. -/
theorem exists_contDiff_apply_eq {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P × ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (h0 : ∀ p, F (p, 0) = 0) :
    ∃ A : P × ℂ → ℂ →L[ℝ] ℂ, ContDiff ℝ ∞ A ∧ ∀ q, A q q.2 = F q := by
  refine ⟨fun q => Hadamard.meanFDeriv (fun w => F (q.1, w)) q.2, ?_, fun q => ?_⟩
  · have h1 (p : P) (w : ℂ) : fderiv ℝ (fun w => F (p, w)) w =
        fderiv ℝ F (p, w) ∘L .inr ℝ P ℂ :=
      ((hF.differentiable (by simp) (p, w)).hasFDerivAt.comp w
        (hasFDerivAt_prodMk_right p w)).fderiv
    refine contDiff_intervalIntegral_of_contDiff
      (ψ := fun (q : P × ℂ) s => fderiv ℝ (fun w => F (q.1, w)) (s • q.2)) ?_
    simp only [h1]
    exact (((hF.fderiv_right (m := ∞) (by simp)).comp (contDiff_fst.fst.prodMk
      (contDiff_snd.smul contDiff_fst.snd))).clm_comp contDiff_const)
  · refine (Hadamard.meanFDeriv_apply (hF.comp (contDiff_const.prodMk contDiff_id)) q.2).trans ?_
    simp [h0]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {f g : M → ℂ} {x : M}

/-- A function with a surjective derivative is a coordinate. -/
private theorem exists_chart (hg : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g y)
    (hs : Surjective (mfderiv I 𝓘(ℝ, ℂ) g x)) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ (K : Submodule ℝ E) (e : OpenPartialHomeomorph M (K × ℂ)), x ∈ e.source ∧ e.source ⊆ U ∧
      (∀ y ∈ e.source, (e y).2 = g y) ∧ ContMDiffOn I 𝓘(ℝ, K × ℂ) ∞ e e.source ∧
        ContMDiffOn 𝓘(ℝ, K × ℂ) I ∞ e.symm e.target := by
  obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.1 (inter_mem hU (inter_mem hg
    (extChartAt_source_mem_nhds (I := I) x)))
  set φ := extChartAt I x
  set G : E → ℂ := g ∘ φ.symm
  have hm : MDifferentiableAt I 𝓘(ℝ, ℂ) g x := hg.self_of_nhds.mdifferentiableAt (by simp)
  have hGd : DifferentiableAt ℝ G (φ x) := by
    have h := hm.differentiableWithinAt_writtenInExtChartAt
    rwa [I.range_eq_univ, differentiableWithinAt_univ] at h
  set D := fderiv ℝ G (φ x)
  have hD : Surjective D := fun w => by
    obtain ⟨v, hv⟩ := hs w
    rw [hm.mfderiv, I.range_eq_univ, fderivWithin_univ] at hv
    exact ⟨v, hv⟩
  obtain ⟨R, hR⟩ := D.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hD)
  have hR' (z : ℂ) : D (R z) = z := LinearMap.congr_fun hR z
  let P : E →L[ℝ] LinearMap.ker D.toLinearMap := (ContinuousLinearMap.id ℝ E -
    R.toContinuousLinearMap ∘L D).codRestrict _ fun v => by simp [hR']
  have hP (v : E) : (P v : E) = v - R (D v) := rfl
  have h1 : HasFDerivAt ((fun y => (P (φ y), g y)) ∘ φ.symm) (P.prod D) (φ x) := by
    refine (P.hasFDerivAt.prodMk hGd.hasFDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_target_mem_nhds (I := I) x] with z hz
    simp only [Function.comp_apply, φ.right_inv hz, G]
  have h2 : ContMDiffOn I 𝓘(ℝ, LinearMap.ker D.toLinearMap × ℂ) ∞ (fun y => (P (φ y), g y)) W := by
    intro y hy
    refine (ContMDiffAt.prodMk_space (ContMDiffAt.comp y P.contMDiff.contMDiffAt
      (contMDiffAt_extChartAt' ?_)) (hW hy).2.1).contMDiffWithinAt
    exact (extChartAt_source I x).subset (hW hy).2.2
  have h3 : Bijective (P.prod D) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun q => ⟨q.1 + R q.2, ?_⟩⟩
    · have h3 : P v = 0 := congrArg Prod.fst hv
      have h4 : D v = 0 := congrArg Prod.snd hv
      have h5 := hP v
      rwa [h3, h4, map_zero, sub_zero, eq_comm] at h5
    · have h3 : D (q.1 + R q.2) = q.2 := by
        rw [map_add, hR', show D q.1 = 0 from q.1.2, zero_add]
      refine Prod.ext (Subtype.ext ((hP _).trans ?_)) h3
      rw [h3, add_sub_cancel_right]
  obtain ⟨e, hxe, heW, hee, he, hei⟩ := exists_openPartialHomeomorph_of_bijective_fderiv hWo hxW h2
    (by rwa [h1.fderiv])
  exact ⟨_, e, hxe, fun y hy => (hW (heW hy).1).1, fun y hy => congrArg Prod.snd (hee y hy), he,
    hei⟩

/-- **Functions which vanish where `g` does.** -/
theorem exists_eq_mul_add_mul_conj (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f y)
    (hg : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g y) (hs : Surjective (mfderiv I 𝓘(ℝ, ℂ) g x))
    (h0 : ∀ᶠ y in 𝓝 x, g y = 0 → f y = 0) :
    ∃ α β : M → ℂ, (∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ α y ∧ ContMDiffAt I 𝓘(ℝ, ℂ) ∞ β y) ∧
      ∀ᶠ y in 𝓝 x, f y = α y * g y + β y * conj (g y) := by
  obtain ⟨K, e, hx, heU, heg, he, hei⟩ := exists_chart hg hs (hf.and h0)
  have hx' := e.map_source hx
  obtain ⟨χ, hχ, hχc, hχe, -, W, hW, hxW, hχ1⟩ := DiracSystem.exists_cutoff
    (isCompact_singleton (x := e x)) e.open_target (singleton_subset_iff.2 hx')
  have hfe : ContDiffOn ℝ ∞ (fun z => f (e.symm z)) e.target := fun z hz =>
    contMDiffWithinAt_iff_contDiffWithinAt.1
      ((heU (e.map_target hz)).1.comp_contMDiffWithinAt z (hei z hz))
  obtain ⟨A, hA, hAF⟩ := exists_contDiff_apply_eq (F := fun z => χ z • f (e.symm z))
    (DiracSystem.contDiff_smul_of_contDiffOn e.open_target hχ hχe hfe) fun p => by
      by_cases hp : (p, (0 : ℂ)) ∈ e.target
      · rw [(heU (e.map_target hp)).2 (by rw [← heg _ (e.map_target hp), e.right_inv hp]),
          smul_zero]
      · rw [image_eq_zero_of_notMem_tsupport fun h => hp (hχe h), zero_smul]
  refine ⟨fun y => (A (e y) 1 - Complex.I * A (e y) Complex.I) / 2,
    fun y => (A (e y) 1 + Complex.I * A (e y) Complex.I) / 2, ?_, ?_⟩
  · have h1 (p : ℂ) : ContDiff ℝ ∞ fun q => A q p := hA.clm_apply contDiff_const
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    have h2 := he.contMDiffAt (e.open_source.mem_nhds hy)
    exact ⟨ContMDiffAt.comp y (((h1 1).sub (contDiff_const.mul (h1 _))).div_const
      2).contMDiff.contMDiffAt h2, ContMDiffAt.comp y (((h1 1).add (contDiff_const.mul
        (h1 _))).div_const 2).contMDiff.contMDiffAt h2⟩
  · filter_upwards [e.open_source.mem_nhds hx, (e.continuousAt hx).preimage_mem_nhds
      (hW.mem_nhds (hxW rfl))] with y hy hyW
    rw [← heg y hy, ← apply_eq_mul_add_mul_conj, hAF, hχ1 _ hyW, one_smul, e.left_inv hy]

end Manifold
