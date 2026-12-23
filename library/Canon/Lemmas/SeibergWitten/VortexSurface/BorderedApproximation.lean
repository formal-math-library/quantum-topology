/-
Smooth approximate solutions of linear equations with further unknowns on a punctured surface.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.TermOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LiftedBorders
import Canon.Lemmas.SeibergWitten.VortexSurface.ApproximateSolution

/-!
# Approximate solutions with further unknowns and equations

A linear equation `dh(X) + i dh(iX) = L (z, h, dh) + g` on a punctured surface gets further unknowns
and equations that are given by functions on the surface. If this system is invertible, it has
smooth approximate solutions with compact support.

## Main result

* `SeibergWitten.VortexSurface.exists_contMDiffOn_border`: the approximate solutions.
-/

universe u

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {M : Type u} {C : Parametrisation M} [T2Space C.Domain] [IsManifold 𝓘(ℂ) ω C.Domain]
  {ς : C.Domain → ℤˣ} {q : C.Domain → ℤ} {X : C.Domain → ℂ} (hX : IsSurfaceField C ς q X)
  {L : C.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ}

/-- The operator of a linear equation on smooth functions with compact support. -/
theorem termOperator_ae_eq (hL : IsBoundedTerm C L) {J : SobolevField hX} {g : C.Domain → ℂ}
    (hJ : (MetricBundle.trivial (surfaceMetric hX) ℂ).IsJet J.1 fun z : surface C => g z) :
    termOperator hX hL J =ᵐ[(surfaceMetric hX).volume]
      fun z => surfaceOperator C X 0 g z - L z (fieldJet X g z) := by
  have hD := (exists_termMap hX hL.continuousOn hL.exists_norm_le).choose_spec
  filter_upwards [ae_diracOperator_eq hX J, hD J, weakJet_ae_eq hX hJ,
    Lp.coeFn_sub ((MetricBundle.trivial (surfaceMetric hX) ℂ).diracOperator ![.id ℝ ℂ, mulI] 0 J)
      ((exists_termMap hX hL.continuousOn hL.exists_norm_le).choose J)] with z h1 h2 h3 h4
  refine h4.trans ?_
  rw [Pi.sub_apply, h1, h2, h3, surfaceOperator_zero_eq X g z.2]

variable [CompactSpace C.Domain] {m n : ℕ} {a : Fin m → SquareField hX}
  {f : Fin n → SobolevField hX →L[ℝ] ℝ} {N : Matrix (Fin n) (Fin m) ℝ} {κ : ℝ}

/-- **Linear equations with further unknowns and equations** have smooth approximate solutions with
compact support, which are bounded by the right-hand side. -/
theorem exists_contMDiffOn_border (hL : IsBoundedTerm C L) (hκ : 0 < κ)
    (hT : (borderedBy (termOperator hX hL) a f N).IsInvertible)
    (hTκ : ∀ x, κ * ‖x‖ ≤ ‖borderedBy (termOperator hX hL) a f N x‖) {a' : Fin m → C.Domain → ℂ}
    (ha : ∀ i, a i =ᵐ[(surfaceMetric hX).volume] fun z => a' i z) {f' : Fin n → C.Domain → ℂ}
    (hf : ∀ j x, f j x = ∫ z, ⟪f' j z,
      (MetricBundle.trivial (surfaceMetric hX) ℂ).jetValue x z⟫ ∂(surfaceMetric hX).volume)
    {c : C.Domain → ℂ} (hc : Continuous c) (hcs : tsupport c ⊆ C.interior) (y : Fin n → ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ (g : C.Domain → ℂ) (s : Fin m → ℝ),
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g C.interior ∧ tsupport g ⊆ C.interior ∧
      let μ := (surfaceMetric hX).volume
      let A := ∫ z : surface C, ‖c z‖ ^ 2 ∂μ + ∑ j, y j ^ 2
      let r (z : surface C) : ℂ :=
        surfaceOperator C X 0 g z - L z (fieldJet X g z) + ∑ i, s i • a' i z - c z
      Integrable (fun z : surface C => ‖fieldJet X g z‖ ^ 2) μ ∧
      ∫ z : surface C, ‖fieldJet X g z‖ ^ 2 ∂μ ≤ (4 / κ) ^ 2 * A ∧
      (∀ i, s i ^ 2 ≤ (4 / κ) ^ 2 * A) ∧ Integrable (fun z => ‖r z‖ ^ 2) μ ∧
      ∫ z, ‖r z‖ ^ 2 ∂μ ≤ ε ^ 2 * A ∧
      ∀ j, ((∫ z : surface C, ⟪f' j z, g z⟫ ∂μ) + N.mulVec s j - y j) ^ 2 ≤ ε ^ 2 * A := by
  set μ := (surfaceMetric hX).volume
  set F := MetricBundle.trivial (surfaceMetric hX) ℂ
  set T := borderedBy (termOperator hX hL) a f N
  have hn (f : SquareField hX) {f' : surface C → ℂ} (h : f =ᵐ[μ] f') :
      ∫ z, ‖f' z‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq f, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h] with z hz
    rw [real_inner_self_eq_norm_sq, hz]
  have hc2 := memLp_of_tsupport_subset hX hc hcs 2
  set G : SquareField hX := hc2.toLp
  have hGc : G =ᵐ[μ] fun z => c z := hc2.coeFn_toLp
  set A := ∫ z : surface C, ‖c z‖ ^ 2 ∂μ + ∑ j, y j ^ 2
  have hA : A = ‖G‖ ^ 2 + ∑ j, y j ^ 2 := by simp only [A, hn G hGc]
  have hA0 : 0 ≤ A := hA ▸ by positivity
  obtain ⟨x, hx⟩ := hT.bijective.surjective (G, y)
  have hGy : ‖(G, y)‖ ≤ √A := by
    refine max_le (Real.le_sqrt_of_sq_le ?_) ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg A)).2
      fun j => Real.abs_le_sqrt ?_)
    · rw [hA]
      exact le_add_of_nonneg_right (by positivity)
    · rw [hA]
      exact (Finset.single_le_sum (f := fun j => y j ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ j)).trans (le_add_of_nonneg_left (by positivity))
  have hxA : ‖x‖ ≤ κ⁻¹ * √A := by
    rw [← div_eq_inv_mul, le_div_iff₀' hκ]
    exact (hTκ x).trans (hx ▸ hGy)
  have hxA' : 0 ≤ κ⁻¹ * √A := (norm_nonneg x).trans hxA
  have h2 : (4 * (κ⁻¹ * √A)) ^ 2 = (4 / κ) ^ 2 * A := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hA0, div_pow, inv_pow]
    ring
  have hεA : (ε * √A) ^ 2 = ε ^ 2 * A := by rw [mul_pow, Real.sq_sqrt hA0]
  -- a smooth function with compact support near the solution
  obtain ⟨J, w, hw, hJ, hJ1, hJ2⟩ : ∃ (J : SobolevField hX) (w : surface C → ℂ),
      HasCompactSupport w ∧ F.IsJet J.1 w ∧ ‖J‖ ≤ 2 * (κ⁻¹ * √A) ∧
        ‖T (J, x.2) - (G, y)‖ ≤ ε * √A := by
    rcases hA0.eq_or_lt' with h0 | h0
    · have h1 : x = 0 := by simpa [h0] using hxA
      have h3 : (G, y) = 0 := by simpa [h0] using hGy
      exact ⟨0, 0, .zero, .zero, by simpa using hxA', by
        rw [h3, h1, h0, Real.sqrt_zero, mul_zero, sub_zero]
        exact (congrArg norm (map_zero T)).trans_le norm_zero.le⟩
    have h1 : 0 < √A := Real.sqrt_pos.2 h0
    set δ := min (κ⁻¹ * √A) (ε * √A / (‖T‖ + 1))
    have h3 : 0 < δ := by positivity
    obtain ⟨J, h4, w, hw, hJ⟩ := Metric.dense_iff.1 F.dense_isJet x.1 δ h3
    have h4 : ‖J - x.1‖ ≤ δ := (mem_ball_iff_norm.1 h4).le
    refine ⟨J, w, hw, hJ, ?_, ?_⟩
    · linarith [norm_le_norm_add_norm_sub' J x.1, min_le_left (κ⁻¹ * √A) (ε * √A / (‖T‖ + 1)),
        norm_fst_le x]
    · rw [← hx, ← map_sub]
      refine (T.le_of_opNorm_le (le_add_of_nonneg_right zero_le_one) _).trans ?_
      have h5 : ‖(J, x.2) - x‖ = ‖J - x.1‖ := by
        rw [Prod.norm_def]
        simp
      rw [h5]
      exact (le_div_iff₀' (by positivity)).1 (h4.trans (min_le_right _ _))
  obtain ⟨g, hg, hgw⟩ := exists_mem_surfaceTests (MetricBundle.isSmooth_trivial.1 hJ.isSmooth) hw
  obtain rfl : (fun z : surface C => g z) = w := funext hgw
  have h6 (i : Fin 3) : Integrable (fun z => ‖jetPart hX i J z‖ ^ 2) μ :=
    (Lp.memLp (jetPart hX i J)).integrable_norm_pow two_ne_zero
  have h7 : ∀ᵐ z : surface C ∂μ, ‖fieldJet X g z‖ ^ 2 ≤ ∑ i, ‖jetPart hX i J z‖ ^ 2 := by
    filter_upwards [weakJet_ae_eq hX hJ, ae_weakJet_eq hX J] with z h5 h6
    rw [← h5, h6, Fin.sum_univ_three]
    have h7 (a b : ℝ) : max a b ^ 2 ≤ a ^ 2 + b ^ 2 := by
      rcases max_choice a b with h | h <;> rw [h] <;> nlinarith [sq_nonneg a, sq_nonneg b]
    rw [Prod.norm_mk, Prod.norm_mk, add_assoc]
    exact (h7 _ _).trans (add_le_add_right (h7 _ _) _)
  have h8 : (T (J, x.2) - (G, y)).1 =ᵐ[μ] fun z : surface C => surfaceOperator C X 0 g z -
      L z (fieldJet X g z) + ∑ i, x.2 i • a' i z - c z := by
    have h5 : (T (J, x.2) - (G, y)).1 = termOperator hX hL J + ∑ i, x.2 i • a i - G := rfl
    rw [h5]
    filter_upwards [Lp.coeFn_sub (termOperator hX hL J + ∑ i, x.2 i • a i) G,
      Lp.coeFn_add (termOperator hX hL J) (∑ i, x.2 i • a i), termOperator_ae_eq hX hL hJ, hGc,
      Lp.coeFn_finsetSum Finset.univ fun i => x.2 i • a i,
      eventually_all.2 fun i => Lp.coeFn_smul (x.2 i) (a i), eventually_all.2 ha]
      with z e1 e2 e3 e4 e5 e6 e7
    rw [e1, Pi.sub_apply, e2, Pi.add_apply, e3, e4, e5, Finset.sum_apply]
    exact congrArg (fun b => _ + b - c z) (Finset.sum_congr rfl fun i _ => by
      rw [e6, Pi.smul_apply, e7])
  refine ⟨g, x.2, hg.1, fun p hp hp' => ?_, ?_, ?_, ?_,
    ((Lp.memLp _).ae_eq h8).integrable_norm_pow two_ne_zero, ?_, ?_⟩
  · exact notMem_tsupport_iff_eventuallyEq.2 (hg.2 p hp') hp
  · refine (integrable_finsetSum Finset.univ fun i _ => h6 i).mono' (((AEStronglyMeasurable.congr
      ?_ (weakJet_ae_eq hX hJ)).norm).pow 2) ?_
    · exact (((Lp.aestronglyMeasurable (jetPart hX 0 J)).prodMk ((Lp.aestronglyMeasurable
        (jetPart hX 1 J)).prodMk (Lp.aestronglyMeasurable (jetPart hX 2 J))))).congr
          ((ae_weakJet_eq hX J).mono fun z hz => hz.symm)
    · filter_upwards [h7] with z hz
      rwa [Real.norm_of_nonneg (sq_nonneg _)]
  · have h3 (i : Fin 3) : ‖jetPart hX i J‖ ^ 2 ≤ (2 * (κ⁻¹ * √A)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_jetPart_le hX i J).trans hJ1) 2
    calc ∫ z : surface C, ‖fieldJet X g z‖ ^ 2 ∂μ
      _ ≤ ∫ z, ∑ i, ‖jetPart hX i J z‖ ^ 2 ∂μ :=
        integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _)
          (integrable_finsetSum _ fun i _ => h6 i) h7
      _ = ∑ i, ‖jetPart hX i J‖ ^ 2 := by
        rw [integral_finsetSum _ fun i _ => h6 i]
        exact Finset.sum_congr rfl fun i _ => hn (jetPart hX i J) (.refl _ _)
      _ ≤ _ := by
        rw [Fin.sum_univ_three, ← h2]
        nlinarith [h3 0, h3 1, h3 2]
  · intro i
    have h3 : ‖x.2 i‖ ≤ κ⁻¹ * √A := (norm_le_pi_norm x.2 i).trans ((norm_snd_le x).trans hxA)
    rw [← h2, ← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (h3.trans (by linarith)) 2
  · have h3 := (norm_fst_le (T (J, x.2) - (G, y))).trans hJ2
    rw [hn _ h8]
    exact (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans_eq hεA
  · intro j
    have h3 := (norm_le_pi_norm (T (J, x.2) - (G, y)).2 j).trans ((norm_snd_le _).trans hJ2)
    have h4 : (T (J, x.2) - (G, y)).2 j = (∫ z : surface C, ⟪f' j z, g z⟫ ∂μ) +
        N.mulVec x.2 j - y j := by
      refine congrArg (· + N.mulVec x.2 j - y j) ((hf j J).trans (integral_congr_ae ?_))
      filter_upwards [hJ.fst_ae_eq] with z hz
      exact congrArg (fun w => ⟪f' j z, w⟫) hz
    rw [← h4, ← sq_abs, ← Real.norm_eq_abs]
    exact (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans_eq hεA

end SeibergWitten.VortexSurface
