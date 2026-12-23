import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CuspNormalForm
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.DevelopingMap
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.EndLoop
import Mathlib.Analysis.RCLike.Basic

/-!
# Holonomy families in the complex lengths of the meridians

A family of representations parametrised by the traces of the meridians becomes, through
`u ↦ 2 cosh (u / 2) - 2`, a family in the complex lengths `u` of the meridians, and near zero the
normal form of each cusp gives its conjugator and its modulus. The family depends on `u` only up
to the signs of the lengths.

## Main results

* `Canon.DeformedEnd.exists_isHolonomyFamily`
-/

noncomputable section

open Set Topology Filter Metric
open scoped MatrixGroups ContDiff

namespace Canon.DeformedEnd

open UpperHalfSpace3 LatticeCusp CuspNormalForm

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {m l : ι → Γ} {τ : ι → ℂ}

/-- The trace less two of a loxodromic of each complex length. -/
def traceParameter (u : ι → ℂ) (i : ι) : ℂ :=
  Complex.exp (u i / 2) + Complex.exp (-(u i / 2)) - 2

/-- The parameter is zero at zero. -/
theorem traceParameter_zero : traceParameter (0 : ι → ℂ) = 0 := by
  funext i
  simp [traceParameter]
  norm_num

/-- The parameter forgets the signs of the lengths. -/
theorem traceParameter_congr {u u' : ι → ℂ} (h : ∀ i, u' i = u i ∨ u' i = -u i) :
    traceParameter u' = traceParameter u := by
  funext i
  rcases h i with e | e <;> simp [traceParameter, e, neg_div, add_comm]

variable {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [Fintype ι]

/-- The parameter is analytic. -/
theorem analyticAt_traceParameter (u : ι → ℂ) :
    AnalyticAt 𝕜 (traceParameter : (ι → ℂ) → ι → ℂ) u := by
  refine AnalyticAt.pi fun i => ?_
  refine analyticAt_comp_of_complex (f := fun u : ι → ℂ => u i)
    (F := fun w => Complex.exp (w / 2) + Complex.exp (-(w / 2)) - 2) ?_
    ((ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι => ℂ) i).analyticAt u)
  exact (((analyticAt_id.fun_div analyticAt_const two_ne_zero).cexp).fun_add
    (analyticAt_id.fun_div analyticAt_const two_ne_zero).fun_neg.cexp).fun_sub analyticAt_const

variable [IsScalarTower ℝ 𝕜 ℂ]

/-- An analytic function is continuously differentiable over the reals. -/
theorem contDiffOn_of_analyticOnNhd {f : (ι → ℂ) → ℂ} {U : Set (ι → ℂ)} (hU : IsOpen U)
    (hf : AnalyticOnNhd 𝕜 f U) : ContDiffOn ℝ 1 f U :=
  AnalyticOn.contDiffOn (fun x hx => ((hf x hx).restrictScalars (𝕜 := ℝ)).analyticWithinAt)
    hU.uniqueDiffOn

/-- A family of representations in the traces of the meridians is near zero a holonomy family in
their complex lengths, with analytic cell matrices, conjugators and moduli, with these complex
lengths, and the same at parameters that differ by signs. -/
theorem exists_isHolonomyFamily (hD : IsCuspData Γ g h m l τ) {U : Set (ι → ℂ)}
    {b : (ι → ℂ) → Γ × V → SL(2, ℂ)} {K : (ι → ℂ) → Γ → SL(2, ℂ)}
    {ρ : (ι → ℂ) → Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} (hU : IsOpen U) (hU0 : 0 ∈ U)
    (hb : ∀ x r s, AnalyticOnNhd 𝕜 (fun z => b z x r s) U)
    (hK : ∀ γ r s, AnalyticOnNhd 𝕜 (fun z => K z γ r s) U)
    (hb0 : ∀ x, b 0 x = 1) (hK0 : ∀ γ, K 0 γ = 1)
    (hρ : ∀ z ∈ U, ∀ (γ : Γ) q, ρ z γ q = K z γ • γ • q)
    (hmap : ∀ z ∈ U, ∀ (γ : Γ) (x : Γ × V) (q : UpperHalfSpace3),
      ρ z γ ((b z x)⁻¹ • q) = (b z (γ * x.1, x.2))⁻¹ • γ • q)
    (htr : ∀ z ∈ U, ∀ i, (K z (m i) * (g i * translationMatrix 1 * (g i)⁻¹)).1.trace = 2 + z i) :
    ∃ ε > 0, ∃ (k : (ι → ℂ) → ι → SL(2, ℂ)) (T : (ι → ℂ) → ι → ℂ),
      IsHolonomyFamily g m l τ (ball 0 ε) (fun u => ρ (traceParameter u))
        (fun u => b (traceParameter u)) k T ∧
      (∀ u ∈ ball (0 : ι → ℂ) ε, traceParameter u ∈ U) ∧
      (∀ i, AnalyticOnNhd 𝕜 (fun u => T u i) (ball 0 ε)) ∧
      (∀ u ∈ ball (0 : ι → ℂ) ε, ∀ i, HasComplexLengths (ρ (traceParameter u) (m i))
        (ρ (traceParameter u) (l i)) (u i) (u i * T u i)) ∧
      ∀ u ∈ ball (0 : ι → ℂ) ε, ∀ u', (∀ i, u' i = u i ∨ u' i = -u i) →
        u' ∈ ball (0 : ι → ℂ) ε ∧ ρ (traceParameter u') = ρ (traceParameter u) ∧
          T u' = T u := by
  set Z : (ι → ℂ) → ι → ℂ := traceParameter
  have hZU : ∀ᶠ u in 𝓝 0, Z u ∈ U := (analyticAt_traceParameter (𝕜 := 𝕜) 0).continuousAt.eventually
    (hU.eventually_mem (by rwa [traceParameter_zero]))
  have hKZ : ∀ u, Z u ∈ U → ∀ γ r s, AnalyticAt 𝕜 (fun u => K (Z u) γ r s) u :=
    fun u hu γ r s => (hK γ r s (Z u) hu).comp (analyticAt_traceParameter u)
  have hZ0 : Z 0 ∈ U := by rwa [show Z 0 = 0 from traceParameter_zero]
  -- the matrices of the peripheral elements
  set E : ι → ℂ → SL(2, ℂ) := fun i w => g i * translationMatrix w * (g i)⁻¹
  set Mf : ι → (ι → ℂ) → SL(2, ℂ) := fun i u => K (Z u) (m i) * E i 1
  set Lf : ι → (ι → ℂ) → SL(2, ℂ) := fun i u => K (Z u) (l i) * E i (τ i)
  have hMρ : ∀ u, Z u ∈ U → ∀ i q, ρ (Z u) (m i) q = Mf i u • q := fun u hu i q => by
    rw [hρ _ hu, mul_smul, mul_smul, mul_smul, ← hD.meridian_smul, smul_inv_smul]
  have hLρ : ∀ u, Z u ∈ U → ∀ i q, ρ (Z u) (l i) q = Lf i u • q := fun u hu i q => by
    rw [hρ _ hu, mul_smul, mul_smul, mul_smul, ← hD.longitude_smul, smul_inv_smul]
  have hent : ∀ (γ : Γ) (B : SL(2, ℂ)) (a c : Fin 2), ∀ u, Z u ∈ U →
      AnalyticAt 𝕜 (fun u => (K (Z u) γ * B).1 a c) u := fun γ B a c u hu => by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hKZ u hu γ a 0).fun_mul analyticAt_const).fun_add
      ((hKZ u hu γ a 1).fun_mul analyticAt_const)
  have hM0 : ∀ i, Mf i 0 = g i * translationMatrix 1 * (g i)⁻¹ := fun i => by
    simp only [Mf, Z, traceParameter_zero, hK0, one_mul, E]
  have hL0 : ∀ i, Lf i 0 = g i * translationMatrix (τ i) * (g i)⁻¹ := fun i => by
    simp only [Lf, Z, traceParameter_zero, hK0, one_mul, E]
  have htr' : ∀ i, ∀ᶠ u in 𝓝 0, (Mf i u).1 0 0 + (Mf i u).1 1 1 =
      Complex.exp (u i / 2) + Complex.exp (-(u i / 2)) := fun i => hZU.mono fun u hu => by
    rw [← Matrix.trace_fin_two, htr _ hu]
    simp [Z, traceParameter]
  have hcomm : ∀ i, ∀ᶠ u in 𝓝 0, Mf i u * Lf i u = Lf i u * Mf i u := fun i => by
    set P : (ι → ℂ) → SL(2, ℂ) := fun u => Mf i u * Lf i u * (Lf i u * Mf i u)⁻¹
    have hP0 : P 0 = 1 := by
      have hT : translationMatrix 1 * translationMatrix (τ i) =
          translationMatrix (τ i) * translationMatrix 1 := by
        refine Subtype.ext ?_
        show !![(1 : ℂ), 1; 0, 1] * !![1, τ i; 0, 1] = !![1, τ i; 0, 1] * !![1, 1; 0, 1]
        simp [add_comm]
      have hgroup : ∀ w w', g i * translationMatrix w * (g i)⁻¹ *
          (g i * translationMatrix w' * (g i)⁻¹) =
            g i * (translationMatrix w * translationMatrix w') * (g i)⁻¹ := fun w w' => by group
      rw [show P 0 = Mf i 0 * Lf i 0 * (Lf i 0 * Mf i 0)⁻¹ from rfl, hM0, hL0, hgroup, hgroup,
        hT, mul_inv_cancel]
    have hc : ContinuousAt (fun u => (P u).1 0 0) 0 := by
      have hM := fun a c => (hent (m i) (E i 1) a c 0 hZ0).continuousAt
      have hL := fun a c => (hent (l i) (E i (τ i)) a c 0 hZ0).continuousAt
      simp only [P, Mf, Lf, Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at hM hL ⊢
      simp
      fun_prop
    filter_upwards [hZU, hc.eventually (isOpen_lt continuous_const Complex.continuous_re
      |>.eventually_mem (show (0 : ℝ) < ((P 0).1 0 0).re by simp [hP0]))] with u hu hre
    rcases eq_one_or_eq_neg_one_of_forall_smul_eq (a := P u) (fun p => by
      show (Mf i u * Lf i u * (Lf i u * Mf i u)⁻¹) • p = p
      rw [mul_smul, mul_smul (Mf i u), ← hLρ u hu, ← hMρ u hu, ← IsometryEquiv.mul_apply,
        ← map_mul, hD.meridian_mul_longitude, map_mul, IsometryEquiv.mul_apply, hMρ u hu,
        hLρ u hu, ← mul_smul (Lf i u), smul_inv_smul]) with h1 | h1
    · exact mul_inv_eq_one.1 h1
    · rw [h1] at hre
      simp at hre
      norm_num at hre
  choose k T hk hT hk0 hT0 hev using fun i => exists_conjugator_shape (g i)
    (fun a c => hent (m i) (E i 1) a c 0 hZ0) (fun a c => hent (l i) (E i (τ i)) a c 0 hZ0)
    (cf := fun u : ι → ℂ => u i)
    ((ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι => ℂ) i).analyticAt 0) (hM0 i) (hL0 i)
    rfl (htr' i) (hcomm i)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hZU.and ((eventually_all.2 hev).and (eventually_all.2 fun i =>
      (hT i).eventually_analyticAt.and (eventually_all.2 fun a => eventually_all.2 fun c =>
        (hk i a c).eventually_analyticAt))))
  refine ⟨ε, hε, fun u i => k i u, fun u i => T i u, ?_, fun u hu => (hball u hu).1,
    fun i u hu => ((hball u hu).2.2 i).1, fun u hu i => ?_, fun u hu u' huu' => ?_⟩
  · exact
      { isOpen := isOpen_ball
        zero_mem := mem_ball_self hε
        map_cell := fun u hu => hmap _ (hball u hu).1
        exists_matrix := fun γ => ⟨fun u => K (Z u) γ, fun r s =>
            contDiffOn_of_analyticOnNhd isOpen_ball fun u hu => hKZ u (hball u hu).1 γ r s,
          fun u hu q => hρ _ (hball u hu).1 γ q⟩
        meridian := fun u hu i q => by
          rw [hMρ u (hball u hu).1]
          exact ((hball u hu).2.1 i).1 q
        longitude := fun u hu i q => by
          rw [hLρ u (hball u hu).1]
          exact ((hball u hu).2.1 i).2.1 q
        holonomy_zero := fun γ q => by
          show ρ (Z 0) γ q = _
          rw [hρ _ hZ0, show Z 0 = 0 from traceParameter_zero, hK0, one_smul]
        cell_zero := fun x q => by
          show b (Z 0) x • q = q
          rw [show Z 0 = 0 from traceParameter_zero, hb0, one_smul]
        conjugator_zero := fun i q => by rw [hk0 i]
        modulus_zero := funext hT0
        contDiffOn_cell := fun x r s => contDiffOn_of_analyticOnNhd isOpen_ball fun u hu =>
          (hb x r s (Z u) (hball u hu).1).comp (analyticAt_traceParameter u)
        contDiffOn_conjugator := fun i r s => contDiffOn_of_analyticOnNhd isOpen_ball fun u hu =>
          ((hball u hu).2.2 i).2 r s
        contDiffOn_modulus := fun i => contDiffOn_of_analyticOnNhd isOpen_ball fun u hu =>
          ((hball u hu).2.2 i).1 }
  · have hU' := (hball u hu).1
    rw [show ρ (traceParameter u) (m i) = IsometryEquiv.constSMul (Mf i u) from
        IsometryEquiv.ext fun q => hMρ u hU' i q,
      show ρ (traceParameter u) (l i) = IsometryEquiv.constSMul (Lf i u) from
        IsometryEquiv.ext fun q => hLρ u hU' i q]
    exact ((hball u hu).2.1 i).2.2.1
  · have hz : Z u' = Z u := traceParameter_congr huu'
    refine ⟨?_, congrArg ρ hz, funext fun i => ((hball u hu).2.1 i).2.2.2 u' ?_ ?_ (huu' i)⟩
    · rw [mem_ball_zero_iff, pi_norm_lt_iff hε] at hu ⊢
      intro i
      rcases huu' i with e | e <;> simpa [e] using hu i
    · simp only [hz]
    · simp only [hz]

end Canon.DeformedEnd

end
