/-
Trajectories of bounded energy are bounded.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Main
import Canon.Lemmas.SeibergWitten.FrameRotation.Dirac
import Canon.Lemmas.SeibergWitten.LargeField.TimeShift

/-!
# Trajectories of bounded energy

Let the energy of a trajectory of the perturbed Chern-Simons-Dirac functional be bounded over all
intervals of length two. Up to gauge transformations its translates have convergent subsequences, so
the spinor and its covariant derivatives are bounded.

## Main results

* `SeibergWitten.LargeField.gradientNorm_gaugeField`: the length of the covariant derivative does
  not change under gauge transformations.
* `SeibergWitten.LargeField.exists_norm_le_of_integral_le`: trajectories of bounded energy.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open FurtherProofs.InstantonKnot (cylinderFrame isLocalFrameOn_cylinderFrame
  frameDeriv_cylinderFrame_zero frameDeriv_cylinderFrame_succ)
open scoped NNReal ContDiff Manifold Matrix Quaternion Topology ComplexConjugate

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {z : ℝ → MonopoleFloer.Field Y}

/-- The covariant derivatives of a gauge transform. -/
theorem covariantPath_gaugeField (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hz : IsSmoothFamily z) (i : Option (Fin 3)) (t : ℝ) (y : Y) :
    covariantPath he u (fun t => (gaugeField he u g (z t)).1) i
        (fun t => (gaugeField he u g (z t)).2) t y =
      spinorSMul (direction he u y) (g y)
        (covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y) := by
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.2
  have hre : IsSmoothFunctionFamily fun (_ : ℝ) y => (g y).re :=
    isSmoothFunctionFamily_const (Complex.reCLM.contMDiff.comp hg.1)
  have him : IsSmoothFunctionFamily fun (_ : ℝ) y => -(g y).im :=
    isSmoothFunctionFamily_const ((-Complex.imCLM).contMDiff.comp hg.1)
  have hφN : IsSmoothFunctionFamily fun t y => (z t).2 y * imQ (direction he u y) :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hφ
      (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))
  have h0 : (fun t => (gaugeField he u g (z t)).2) = fun t y => (g y).re • (z t).2 y +
      (-(g y).im) • ((z t).2 y * imQ (direction he u y)) := funext fun t => funext fun y => by
    simp [gaugeField, spinorSMul, mul_add, sub_eq_add_neg, Quaternion.mul_coe_eq_smul]
  have h1 (a : ℝ → Y → Fin 3 → ℝ) := congrFun (congrFun (covariantPath_add (he := he) (u := u)
    (a := a) i (isSmoothFunctionFamily_bilin (ContinuousLinearMap.lsmul ℝ ℝ) hre hφ)
    (isSmoothFunctionFamily_bilin (ContinuousLinearMap.lsmul ℝ ℝ) him hφN)) t) y
  simp only [ContinuousLinearMap.lsmul_apply, covariantPath_smul i hre hφ,
    covariantPath_smul i him hφN, covariantPath_mul_direction hdir hn i hφ] at h1
  have h2 : covariantPath he u (fun t => (gaugeField he u g (z t)).1) i
      (fun t => (gaugeField he u g (z t)).2) t y =
        covariantPath he u (fun t => (z t).1) i (fun t => (gaugeField he u g (z t)).2) t y +
          (gaugeField he u g (z t)).2 y * (rightForm he u (gaugeField he u g (z t)).1 i y -
            rightForm he u (z t).1 i y) := by
    simp only [covariantPath, mul_sub]
    abel
  rw [h2, h0, h1, show (gaugeField he u g (z t)).2 y = _ from congrFun (congrFun h0 t) y]
  have h3 : spinorSMul (direction he u y) (g y) (covariantPath he u (fun t => (z t).1) i
      (fun t => (z t).2) t y) = (g y).re • covariantPath he u (fun t => (z t).1) i
        (fun t => (z t).2) t y + (-(g y).im) • (covariantPath he u (fun t => (z t).1) i
          (fun t => (z t).2) t y * imQ (direction he u y)) := by
    simp [spinorSMul, mul_add, sub_eq_add_neg, Quaternion.mul_coe_eq_smul]
  rw [h3]
  generalize covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y = D
  cases i with
  | none =>
    have h4 (c : Y → ℝ) : pathDeriv e none (fun _ => c) t y = 0 := deriv_const _ _
    simp [h4, rightForm]
  | some i =>
    have h3 := frameDeriv_eq_I_mul_im_mul (e := e) hg.1 hg.2 i y
    have h4 : pathDeriv e (some i) (fun (_ : ℝ) y => (g y).re) t y = (frameDeriv e i g y).re :=
      frameDeriv_clm_apply e i Complex.reCLM (hg.1.mdifferentiableAt (by simp))
    have h5 : pathDeriv e (some i) (fun (_ : ℝ) y => -(g y).im) t y = -(frameDeriv e i g y).im :=
      frameDeriv_clm_apply e i (-Complex.imCLM) (hg.1.mdifferentiableAt (by simp))
    have h6 : rightForm he u (gaugeField he u g (z t)).1 (some i) y -
        rightForm he u (z t).1 (some i) y =
          (conj (g y) * frameDeriv e i g y).im • imQ (direction he u y) := by
      simp only [rightForm, gaugeField, Complex.inv_eq_conj (hg.2 y)]
      module
    generalize (conj (g y) * frameDeriv e i g y).im = θ at h3 h6
    rw [h4, h5, h6, h3]
    simp only [add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, imQ_mul_self_of_unit (hn y),
      mul_neg, mul_one]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    module

/-- **The length of the covariant derivative** does not change under gauge transformations. -/
theorem gradientNorm_gaugeField (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hz : IsSmoothFamily z) (t : ℝ) (y : Y) :
    gradientNorm he u (fun t => (gaugeField he u g (z t)).1)
        (fun t => (gaugeField he u g (z t)).2) t y =
      gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y := by
  have h : direction he u y 0 ^ 2 + direction he u y 1 ^ 2 + direction he u y 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn y
  simp only [gradientNorm, covariantPath_gaugeField hn hg hdir hz, norm_spinorSMul h (hg.2 y)]

/-- The length of the covariant derivative of a multiple. -/
theorem gradientNorm_const_smul {a : ℝ → Y → Fin 3 → ℝ} {f : ℝ → Y → ℍ[ℝ]}
    (hf : IsSmoothFunctionFamily f) (c : ℝ) (t : ℝ) (y : Y) :
    gradientNorm he u a (fun t y => c • f t y) t y = |c| * gradientNorm he u a f t y := by
  simp only [gradientNorm, covariantPath_const_smul _ _ hf, norm_smul, mul_pow, Real.norm_eq_abs]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg c)]

/-- The length of the covariant derivative, in terms of those of the derivatives. -/
theorem exists_gradientNorm_le_of_norm_le [CompactSpace Y]
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (B : ℝ) :
    ∃ C, ∀ (z : ℝ → MonopoleFloer.Field Y) t y, ‖(z t).1 y‖ ≤ B → ‖(z t).2 y‖ ≤ B →
      (∀ i, ‖pathDeriv e i (fun t => (z t).2) t y‖ ≤ B) →
      gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ≤ C := by
  obtain ⟨K, hK, h1⟩ := exists_norm_le_of_continuous fun i : Option (Fin 3) =>
    (contMDiff_leftForm (he := he) i).continuous
  obtain ⟨K', hK', h2⟩ := exists_norm_le_of_continuous fun i : Fin 3 =>
    (contMDiff_baseConnection hdir i).continuous
  obtain ⟨N, hN, h3⟩ := exists_norm_le_of_continuous fun _ : Unit =>
    imQCLM.continuous.comp hdir.continuous
  refine ⟨√(4 * (B + K * B + B * (K' + B / 2 * N)) ^ 2), fun z t y ha hφ hd => ?_⟩
  have hB := (norm_nonneg _).trans ha
  have h4 (i : Option (Fin 3)) : ‖rightForm he u (z t).1 i y‖ ≤ K' + B / 2 * N := by
    cases i with
    | none =>
      change ‖(0 : ℍ[ℝ])‖ ≤ _
      rw [norm_zero]
      positivity
    | some i =>
      refine (norm_sub_le _ _).trans (add_le_add (h2 i y) ?_)
      rw [norm_smul]
      refine mul_le_mul ?_ (h3 () y) (norm_nonneg _) (by positivity)
      rw [norm_div, Real.norm_two]
      exact div_le_div_of_nonneg_right ((norm_le_pi_norm ((z t).1 y) i).trans ha) zero_le_two
  refine Real.sqrt_le_sqrt ((Finset.sum_le_card_nsmul Finset.univ _
    ((B + K * B + B * (K' + B / 2 * N)) ^ 2) fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (norm_add₃_le.trans (add_le_add (add_le_add (hd i) ?_) ?_)) 2).trans_eq (by simp))
  · rw [norm_mul]
    exact mul_le_mul (h1 i y) hφ (norm_nonneg _) hK
  · rw [norm_mul]
    exact mul_le_mul hφ (h4 i) (norm_nonneg _) hB

/-- Functions which approach a smooth one are bounded, with their first derivatives. -/
theorem _root_.FurtherProofs.MonopoleKnot.IsSupClose.exists_norm_le {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {f : ℕ → ℝ × Y → V}
    {g : ℝ × Y → V} (hf : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ (f n))
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ g) {K : Set (ℝ × Y)} (hK : IsCompact K)
    (h : IsSupClose (cylinderFrame e) K 1 atTop f fun _ => g) : ∃ C, ∀ᶠ n in atTop, ∀ p ∈ K,
      ‖f n p‖ ≤ C ∧ ∀ i, ‖frameDeriv (cylinderFrame e) i (f n) p‖ ≤ C := by
  have he' := isLocalFrameOn_cylinderFrame he
  have hS := (supSize_lt_top he' hK hg (k := 1)).ne
  refine ⟨(1 + (supSize (cylinderFrame e) K 1 g).toNNReal : ℝ≥0), (h.eventually_le he' hf
    (fun _ => hg) (.of_forall fun n => (ENNReal.coe_toNNReal hS).ge)).mono fun n hn p hp => ?_⟩
  exact ⟨NNReal.coe_le_coe.2 (enorm_le_coe.1 ((enorm_le_supSize hp).trans hn)), fun i =>
    NNReal.coe_le_coe.2 (enorm_le_coe.1 (((enorm_le_supSize (k := 0) hp).trans
      (supSize_frameDeriv_le i)).trans hn))⟩

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Paths that converge are bounded, with their first derivatives. -/
theorem _root_.FurtherProofs.MonopoleKnot.TendsToPath.exists_norm_le {J : Set ℝ}
    {z : ℕ → ℝ → MonopoleFloer.Field Y} {w : ℝ → MonopoleFloer.Field Y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (h : TendsToPath e J z w)
    (hz : ∀ n, IsSmoothFamily (z n)) (hw : IsSmoothFamily w) {a b t : ℝ} (ha : a ∈ J) (hb : b ∈ J)
    (ht : t ∈ Ioo a b) : ∃ C, ∀ᶠ n in atTop, ∀ y, ‖(z n t).1 y‖ ≤ C ∧ ‖(z n t).2 y‖ ≤ C ∧
      ∀ i, ‖pathDeriv e i (fun t => (z n t).2) t y‖ ≤ C := by
  have hK : IsCompact (({t} : Set ℝ) ×ˢ (univ : Set Y)) := isCompact_singleton.prod isCompact_univ
  have hc {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, (Fin 3 → ℝ) × ℍ[ℝ]) ∞ (cylinderField z) :=
    hz.1.prodMk_space hz.2
  have he' := isLocalFrameOn_cylinderFrame he
  have h1 := h.isSupClose he hz hw ha hb hK (prod_mono (singleton_subset_iff.2 ht) le_rfl) 1
  obtain ⟨C, hC⟩ := (h1.clm he' (fun n => hc (hz n)) (fun _ => hc hw)
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℍ[ℝ])).exists_norm_le he (fun n => (hz n).1) hw.1 hK
  obtain ⟨D, hD⟩ := (h1.clm he' (fun n => hc (hz n)) (fun _ => hc hw)
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℍ[ℝ])).exists_norm_le he (fun n => (hz n).2) hw.2 hK
  refine ⟨max C D, (hC.and hD).mono fun n hn y => ?_⟩
  have hy : (t, y) ∈ ({t} : Set ℝ) ×ˢ (univ : Set Y) := ⟨rfl, trivial⟩
  refine ⟨(hn.1 _ hy).1.trans (le_max_left _ _), (hn.2 _ hy).1.trans (le_max_right _ _),
    fun i => ?_⟩
  have h2 := (hz n).2.mdifferentiableAt (x := (t, y)) (by simp)
  cases i with
  | none =>
    exact (congrArg norm (frameDeriv_cylinderFrame_zero (e := e) h2)).ge.trans
      (((hn.2 _ hy).2 0).trans (le_max_right _ _))
  | some i =>
    exact (congrArg norm (frameDeriv_cylinderFrame_succ (e := e) h2 i)).ge.trans
      (((hn.2 _ hy).2 i.succ).trans (le_max_right _ _))

/-- **Trajectories of bounded energy** are bounded. -/
theorem exists_norm_le_of_integral_le (hn' : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : IsTame he u q)
    (hz : IsFlowOn he u (fun _ => q) univ z) {E : ℝ}
    (hE : ∀ t, ∫ s in (t - 1)..(t + 1), fieldNorm e 0 (timeDeriv 1 z s) ^ 2 ≤ E) :
    ∃ B, ∀ t y, ‖(z t).2 y‖ ≤ B ∧
      gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ≤ B := by
  have hdir := contMDiff_direction he u hu hu0
  by_contra! h
  choose t y h using fun n : ℕ => h n
  have hp := isTameFamily_const (m := ⊤) he hu hu0 hq
  have hzt (n : ℕ) := hz.shift (t n)
  have hE' (n : ℕ) : ∫ s in (0 - 1 : ℝ)..(0 + 1),
      fieldNorm e 0 (timeDeriv 1 (fun s => z (s + t n)) s) ^ 2 ≤ E := by
    simp only [timeDeriv_shift]
    rw [intervalIntegral.integral_comp_add_right fun s => fieldNorm e 0 (timeDeriv 1 z s) ^ 2,
      show (0 : ℝ) - 1 + t n = t n - 1 by ring, show (0 : ℝ) + 1 + t n = t n + 1 by ring]
    exact hE (t n)
  obtain ⟨ψ, hψ, g, hg, w, hw, h1⟩ := hp.exists_subseq_tendsToPath he hu hu0 (a := 0) (b := 0)
    (E := E) le_rfl (fun n => (hzt n).1) (.of_forall fun n => ⟨(hzt n).mono fun _ _ => trivial,
      hE' n⟩) strictMono_id
  have hg' (n : ℕ) : IsSmoothFamily fun s => gaugeField he u (g n) (z (s + t (ψ n))) :=
    ((hzt (ψ n)).gaugeField hu hu0 (hg n) fun _ _ x hx =>
      apply_gaugeField_of_isTame hq hu0 hdir (hg n) hx).1
  obtain ⟨B, hB⟩ := TendsToPath.exists_norm_le he h1 hg' hw (a := 0 - 1 / 2) (b := 0 + 1 / 2)
    (t := 0) (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num)) (by norm_num)
  obtain ⟨C, hC⟩ := exists_gradientNorm_le_of_norm_le (he := he) hdir B
  obtain ⟨N, hN⟩ := exists_nat_ge (max B C)
  obtain ⟨n, hn, hNn⟩ := (hB.and (eventually_ge_atTop N)).exists
  have h2 : max B C ≤ ψ n := hN.trans (Nat.cast_le.2 (hNn.trans hψ.le_apply))
  obtain ⟨h3, h4, h5⟩ := hn (y (ψ n))
  have h6 := hC (fun s => gaugeField he u (g n) (z (s + t (ψ n)))) 0 (y (ψ n)) h3 h4 h5
  rw [gradientNorm_gaugeField hn' (hg n) hdir (hzt (ψ n)).1, gradientNorm_comp_add_const
    (fun s => (z s).1) (fun s => (z s).2), zero_add] at h6
  have h7 := norm_spinorSMul (n := direction he u (y (ψ n)))
    (by simpa [dotProduct, Fin.sum_univ_three, sq] using hn' (y (ψ n))) ((hg n).2 (y (ψ n)))
  replace h4 := (h7 _).ge.trans h4
  rw [zero_add] at h4
  exact (h (ψ n) (h4.trans ((le_max_left B C).trans h2))).not_ge
    (h6.trans ((le_max_right B C).trans h2))

end SeibergWitten.LargeField
