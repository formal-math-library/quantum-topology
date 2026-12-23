/-
Exact perturbations supported in one open set meet every obstruction of the linearised operator at
a monopole of a manifold with an end.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.Spreading
import Canon.Lemmas.SeibergWitten.Cylinder.EndSmoothness

/-!
# The cokernel of the family of perturbed equations

At a monopole `f` of a manifold with an end the derivative of the equations perturbed by exact
forms supported in a fixed open set has dense range: a square integrable triple orthogonal to the
range of the linearised operator is smooth and solves the linearised equations, and if it is also
orthogonal to those exact forms, unique continuation modulo gauge makes it vanish.

## Main results

* `SeibergWitten.Cylinder.linearizedValue_eq_zero_of_orthogonal_range`: obstructions solve the
  linearised equations.
* `SeibergWitten.Cylinder.eq_zero_of_orthogonal_range_and_exact`: there are none orthogonal to
  the exact forms supported in an open set.
-/

open scoped Manifold ContDiff ENNReal Quaternion RealInnerProductSpace
open Set Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  {u : (x : M) → TangentSpace I x}
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
  {f : M → C₇} (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
  (hc : MemLp (linearizationField he u f) ∞ (frameVolume e))

include hu hf in
/-- **Obstructions solve the linearised equations**: a square integrable triple orthogonal to the
range is almost everywhere a smooth square integrable solution. -/
theorem linearizedValue_eq_zero_of_orthogonal_range (w : Lp TripleSpace 2 (frameVolume e))
    (hw : ∀ J, ⟪w, boundedLinearization he u f hc J⟫ = 0) :
    ∃ v : M → V₈, ContMDiff I 𝓘(ℝ, V₈) ∞ v ∧ MemLp v 2 (frameVolume e) ∧
      w =ᵐ[frameVolume e] (fun x => tripleEquiv (v x)) ∧ ∀ x, linearizedValue he u f v x = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  obtain ⟨h₀, hh₀, hae⟩ := exists_contMDiff_ae_eq_of_weakSolution hu hf hc (h := w) (k := 0)
    (fun b => by rw [hw b, inner_zero_left]) (k₀ := 0) contMDiff_const
    (Lp.coeFn_zero TripleSpace 2 (frameVolume e))
  set S : TripleSpace →L[ℝ] V₈ := (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)
  set v : M → V₈ := fun x => S (h₀ x) with hvdef
  have hv : ContMDiff I 𝓘(ℝ, V₈) ∞ v := S.contMDiff.comp hh₀
  have hvw : w =ᵐ[frameVolume e] fun x => tripleEquiv (v x) :=
    hae.trans (ae_of_all _ fun x => (tripleEquiv.apply_symm_apply (h₀ x)).symm)
  refine ⟨v, hv, ((S.comp_memLp' (Lp.memLp w)).ae_eq (hae.mono fun x hx => by
    simp only [Function.comp_apply, hvdef, hx])), hvw, ?_⟩
  set F : M → TripleSpace := fun x => tripleEquiv (linearizedValue he u f v x)
  have hF : Continuous F :=
    tripleEquiv.continuous.comp (contMDiff_linearizedValue he hu hf hv).continuous
  -- the value pairs to zero with every compactly supported smooth triple
  have hzero : ∀ b : M → V₈, ContMDiff I 𝓘(ℝ, V₈) ∞ b → HasCompactSupport b →
      ∫ x, ⟪F x, tripleEquiv (b x)⟫ ∂frameVolume e = 0 := fun b hb hbc => by
    obtain ⟨J, hJ⟩ := exists_jet_of_hasCompactSupport he hb hbc
    rw [integral_inner_linearizedValue_of_hasCompactSupport he hu hf hv hb hbc]
    refine Eq.trans (integral_congr_ae ?_) ((L2.inner_def _ _).symm.trans (hw J))
    filter_upwards [hvw, coeFn_boundedLinearization hc J, hJ] with x h1 h2 h3
    rw [h1, h2, h3]
    rfl
  have hFae : F =ᵐ[frameVolume e] fun _ => 0 := by
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I hF.locallyIntegrable fun g hg hgc => ?_
    refine ext_inner_right ℝ fun p => ?_
    have hint : Integrable (fun x => g x • F x) (frameVolume e) :=
      (hg.continuous.smul hF).integrable_of_hasCompactSupport hgc.smul_right
    rw [inner_zero_left, real_inner_comm, ← integral_inner hint p]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
      (hzero (fun x => g x • S p) (hg.smul contMDiff_const) hgc.smul_right)
    show ⟪p, g x • F x⟫ = ⟪F x, tripleEquiv (g x • S p)⟫
    rw [map_smul, show tripleEquiv (S p) = p from tripleEquiv.apply_symm_apply p,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm]
  have hF0 := (Continuous.ae_eq_iff_eq (frameVolume e) hF continuous_const).1 hFae
  intro x
  exact tripleEquiv.injective ((congrFun hF0 x).trans (map_zero tripleEquiv).symm)

variable {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  (hf0 : ∀ x, seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = 0)
  {τ : M → ℝ} (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hτc : ∀ T, IsCompact {x | τ x ≤ T}) {B : ℝ}
  (hB : ∀ x i, |frameDeriv e i τ x| ≤ B)

include hu hf hf0 hτ hτc hB in
/-- **The perturbations supported in one open set meet every obstruction.** -/
theorem eq_zero_of_orthogonal_range_and_exact [PreconnectedSpace M] (hE : finrank ℝ E = 3) {x₀ : M}
    (hx₀ : (f x₀).1 ≠ 0) {δ T : ℝ} (hδ : 0 < δ) (hend : ∀ x, T ≤ τ x → δ ≤ ‖(f x).1‖) {U : Set M}
    (hU : IsOpen U) (hUne : U.Nonempty) (w : Lp TripleSpace 2 (frameVolume e))
    (hw : ∀ J, ⟪w, boundedLinearization he u f hc J⟫ = 0)
    (horth : ∀ c : M → Fin 3 → ℝ, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ c → HasCompactSupport c →
      tsupport c ⊆ U → ∫ x, ⟪w x, tripleEquiv
        (((0 : ℍ[ℝ]), (fun k => frameCurl he (fun i y => c y i) k x), (0 : ℝ)) : V₈)⟫
          ∂frameVolume e = 0) :
    w = 0 := by
  obtain ⟨v, hv, hv2, hvw, hTv⟩ := linearizedValue_eq_zero_of_orthogonal_range he hu hf hc w hw
  have hzero := eq_zero_of_orthogonal_exact_on_open he hu hf hf0 hτ hτc hB hE hx₀ hδ hend hU hUne
    hv hv2 hTv fun c hc' hcc hcU => by
      refine Eq.trans (integral_congr_ae ?_) (horth c hc' hcc hcU)
      filter_upwards [hvw] with x hx
      rw [hx, inner_tripleEquiv 0]
      simp [spinorInner, dotProduct]
  refine Lp.ext (hvw.trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm))
  exact ae_of_all _ fun x => by simp [hzero]

end SeibergWitten.Cylinder

end
