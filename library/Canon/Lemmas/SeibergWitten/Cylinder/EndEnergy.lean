/-
The energy of a monopole on a manifold with flat ends, bounded by its level.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.NeckEnergy
import Canon.Lemmas.SeibergWitten.Cylinder.SmoothDensity
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch.SpinorMaximum

/-!
# The energy of a monopole on a manifold with flat ends

The bound of `SeibergWitten.IsMonopole.neck_energy_le` for a smooth monopole on a three-manifold
which need not be compact, for example one with cylindrical ends in the energy region `U`.  The
integrated formulas are used against cut-off functions `χ n` tending to one; what they lose
is `∫ |dχ n| (|ψ| |dψ| + |a|)`, which goes to zero for a monopole tending to the constant
solution along the ends, and then Fatou's lemma gives the integrability of the energy and the
same bound, whatever the length of the necks in `U`.

## Main results

* `SeibergWitten.integral_mul_sum_curvature_mul`: the pairing of the curvature with a closed form
  against a cut-off function.
* `SeibergWitten.integrable_and_integral_le_of_cutoff`: Fatou's lemma for cut-off functions.
* `SeibergWitten.Cylinder.energy_le_of_integrand_le`: the energy bound from a bound at every
  point.
* `SeibergWitten.Cylinder.end_energy_le`: the energy bound.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Quaternion Manifold Manifold.FrameHodge MeasureTheory Filter Module

noncomputable section

namespace SeibergWitten

/-- The pairings are bounded by the product of the norms. -/
theorem abs_cliffordCLM_le (k : Fin 3) (X Y : ℍ[ℝ]) : |cliffordCLM k X Y| ≤ ‖X‖ * ‖Y‖ := by
  rw [cliffordCLM_apply]
  refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_imQ_single, one_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {w : M → ℍ[ℝ] × (Fin 3 → ℝ)} {θ : M → Fin 3 → ℝ}

/-- **The curvature paired with a closed one-form against a cut-off function.** -/
theorem integral_mul_sum_curvature_mul (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w) (hθ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ θ)
    (hθc : ∀ k x, frameCurl he (fun i y => θ y i) k x = 0) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχc : HasCompactSupport χ) :
    ∫ x, χ x * (∑ k : Fin 3, curvature he u x (w x).2 (fun m => (frameDeriv e m w x).2)
        (k + 1) (k + 2) * θ x k) ∂frameVolume e =
      -(∫ x, χ x * (∑ k : Fin 3,
          areaComponent e (direction he u) (k + 1) (k + 2) x * θ x k) ∂frameVolume e)
        - ∫ x, ∑ k : Fin 3, θ x k * (frameDeriv e (k + 1) χ x * (w x).2 (k + 2)
          - frameDeriv e (k + 2) χ x * (w x).2 (k + 1)) ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hei : ∀ m, ContMDiff I I.tangent ∞ fun x => (⟨x, e m x⟩ : TangentBundle I M) := fun m =>
    contMDiff_totalSpace_of_isLocalFrameOn he m
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set π : Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) →L[ℝ] ℝ := fun j =>
    (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) j).comp
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)) with hπ
  have ha : ∀ j, ContMDiff I 𝓘(ℝ) ∞ fun x => (w x).2 j := fun j => (π j).contMDiff.comp hw
  have hda : ∀ i j x, (frameDeriv e i w x).2 j = frameDeriv e i (fun y => (w y).2 j) x :=
    fun i j x => (frameDeriv_clm_apply e i (π j) (hw.mdifferentiableAt h0)).symm
  set μ : Fin 3 → M → ℝ := fun l y => χ y * (w y).2 l with hμd
  have hμ : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (μ l) := fun l => hχ.mul (ha l)
  have hθl : ∀ l, ContMDiff I 𝓘(ℝ) ∞ fun y => θ y l := fun l => contMDiff_pi_space.1 hθ l
  have hW : ∀ i : Fin 3, ContMDiff I 𝓘(ℝ) 1
      fun y => μ (i + 1) y * θ y (i + 2) - μ (i + 2) y * θ y (i + 1) := fun i =>
    ((((hμ _).mul (hθl _)).sub ((hμ _).mul (hθl _))).of_le (by simp))
  have hWc : ∀ i : Fin 3, HasCompactSupport
      fun y => μ (i + 1) y * θ y (i + 2) - μ (i + 2) y * θ y (i + 1) := fun i =>
    HasCompactSupport.intro hχc fun x hx => by simp [μ, image_eq_zero_of_notMem_tsupport hx]
  -- Stokes
  have hst : ∫ x, ∑ k, θ x k * frameCurl he μ k x ∂frameVolume e = 0 := by
    have hpt : (fun x => ∑ k, θ x k * frameCurl he μ k x) = fun x =>
        ∑ i : Fin 3, (frameDeriv e i (fun y => μ (i + 1) y * θ y (i + 2)
            - μ (i + 2) y * θ y (i + 1)) x
          + frameDivergence he i x • (μ (i + 1) x * θ x (i + 2) - μ (i + 2) x * θ x (i + 1))) := by
      funext x
      have h := sum_mul_frameCurl_sub he (η := fun l y => θ y l) (μ := μ) (x := x)
        (fun l => (hθl l).mdifferentiableAt h0) fun l => (hμ l).mdifferentiableAt h0
      simp only [hθc, mul_zero, Finset.sum_const_zero, sub_zero] at h
      simpa only [smul_eq_mul] using h
    rw [hpt, integral_finsetSum _ fun i _ =>
      integrable_frameDeriv_add_frameDivergence_smul he i (hW i) (hWc i)]
    exact Finset.sum_eq_zero fun i _ =>
      integral_frameDeriv_add_frameDivergence_smul he i (hW i) (hWc i)
  have hpw : ∀ x, χ x * (∑ k : Fin 3, curvature he u x (w x).2
      (fun m => (frameDeriv e m w x).2) (k + 1) (k + 2) * θ x k) =
      (∑ k, θ x k * frameCurl he μ k x)
        - χ x * (∑ k : Fin 3, areaComponent e (direction he u) (k + 1) (k + 2) x * θ x k)
        - ∑ k : Fin 3, θ x k * (frameDeriv e (k + 1) χ x * (w x).2 (k + 2)
          - frameDeriv e (k + 2) χ x * (w x).2 (k + 1)) := fun x => by
    have hd : ∀ i l, frameDeriv e i (μ l) x =
        frameDeriv e i χ x * (w x).2 l + χ x * frameDeriv e i (fun y => (w y).2 l) x := fun i l =>
      frameDeriv_fun_bilin e i (ContinuousLinearMap.mul ℝ ℝ) (hχ.mdifferentiableAt h0)
        ((ha l).mdifferentiableAt h0)
    simp only [frameCurl, hd, curvature, areaComponent, hda, Fin.sum_univ_three]
    simp only [hμd]
    ring
  have hint : ∀ {G : M → ℝ}, Continuous G → (∀ x, x ∉ tsupport χ → G x = 0) →
      Integrable G (frameVolume e) := fun hG hG0 =>
    hG.integrable_of_hasCompactSupport (HasCompactSupport.intro hχc hG0)
  have hθk : ∀ k, Continuous fun x => θ x k := fun k => (hθl k).continuous
  have hχd : ∀ k, Continuous (frameDeriv e k χ) := fun k =>
    (contMDiff_frameDeriv (hei k) hχ).continuous
  have i3 : Integrable (fun x => ∑ k : Fin 3, θ x k * (frameDeriv e (k + 1) χ x * (w x).2 (k + 2)
      - frameDeriv e (k + 2) χ x * (w x).2 (k + 1))) (frameVolume e) :=
    hint (continuous_finsetSum _ fun k _ => (hθk k).mul (((hχd _).mul (ha _).continuous).sub
      ((hχd _).mul (ha _).continuous))) fun x hx => by
        simp [frameDeriv_eq_zero_of_notMem_tsupport e _ hx]
  have i2 : Integrable (fun x => χ x * (∑ k : Fin 3,
      areaComponent e (direction he u) (k + 1) (k + 2) x * θ x k)) (frameVolume e) :=
    hint (hχ.continuous.mul (continuous_finsetSum _ fun k _ =>
      (contMDiff_areaComponent he hdir _ _).continuous.mul (hθk k)))
      fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  have i1 : Integrable (fun x => ∑ k, θ x k * frameCurl he μ k x) (frameVolume e) := by
    have i0 : Integrable (fun x => χ x * (∑ k : Fin 3, curvature he u x (w x).2
        (fun m => (frameDeriv e m w x).2) (k + 1) (k + 2) * θ x k)) (frameVolume e) :=
      hint (hχ.continuous.mul (continuous_finsetSum _ fun k _ =>
        (continuous_curvature_of_contMDiff hdir hw _ _).mul (hθk k)))
        fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
    refine ((i0.add i2).add i3).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, hpw x]
    ring
  rw [integral_congr_ae (ae_of_all _ hpw), integral_sub (i1.sub' i2) i3, integral_sub i1 i2, hst,
    zero_sub]

/-- The flux of the pairings of a harmonic jet is a pairing with the projections on the
spinor. -/
theorem clifford_flux_eq (d : Fin 3 → ℝ) (p : ℍ[ℝ]) {V : Fin 3 → ℍ[ℝ]}
    (hV : ∑ i, clifford (Pi.single i 1) (V i) = 0) :
    ∑ k : Fin 3, (d (k + 1) * cliffordCLM k p (V (k + 2))
        - d (k + 2) * cliffordCLM k p (V (k + 1))) = ∑ i, d i * ⟪p, V i⟫ := by
  simp only [inner_eq_clifford_curl p V, hV, map_zero, sub_zero, Fin.sum_univ_three,
    show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  ring

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] in
/-- **What the integrated Weitzenböck formula loses at a cut-off** only sees the derivative of the
spinor, as the connection preserves the norm. -/
theorem abs_clifford_flux_le (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    (d : Fin 3 → ℝ) {x : M} {J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))}
    (hJ : dirac he u x J.1.2 J.1.1 (fun i => (J.2 i).1) = 0) :
    |∑ k : Fin 3, (d (k + 1) * cliffordCLM k J.1.1
          (spinorDeriv he u x J.1.2 J.1.1 (fun i => (J.2 i).1) (k + 2))
        - d (k + 2) * cliffordCLM k J.1.1
          (spinorDeriv he u x J.1.2 J.1.1 (fun i => (J.2 i).1) (k + 1)))| ≤
      2 * ((∑ k, |d k|) * (‖J.1.1‖ * ∑ i, ‖(J.2 i).1‖)) := by
  rw [dirac_eq_sum] at hJ
  rw [clifford_flux_eq d _ hJ]
  obtain ⟨-, hrel⟩ := direction_relations hdir hn x
  have hP : ∀ j, (baseConnection he u j x - (J.1.2 j / 2) • imQ (direction he u x)).re = 0 :=
    fun j => by simp [(hrel j).2, imQ_re]
  have hW : ∀ i, |d i * ⟪J.1.1, spinorDeriv he u x J.1.2 J.1.1 (fun i => (J.2 i).1) i⟫| ≤
      |d i| * (‖J.1.1‖ * ∑ j, ‖(J.2 j).1‖) := fun i => by
    rw [spinorDeriv_eq_covariantJet, inner_covariantJet (fun j => rfl) hP, abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => ‖(J.2 j).1‖)
        (fun j _ => norm_nonneg _) (Finset.mem_univ i)) (norm_nonneg _))) (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hW i).trans ?_)
  rw [← Finset.sum_mul]
  exact le_mul_of_one_le_left (by positivity) one_le_two

/-- What the pairing with a closed form loses at a cut-off. -/
theorem abs_oneForm_flux_le (d t a : Fin 3 → ℝ) :
    |∑ k : Fin 3, t k * (d (k + 1) * a (k + 2) - d (k + 2) * a (k + 1))| ≤
      2 * ((∑ k, |d k|) * ((∑ k, |t k|) * ∑ k, |a k|)) := by
  have hb : ∀ k i j : Fin 3, |t k| * |d i * a j| ≤
      |d i| * ((∑ l, |t l|) * ∑ l, |a l|) := fun k i j => by
    rw [abs_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (Finset.single_le_sum (fun l _ => abs_nonneg (t l)) (Finset.mem_univ k))
      (Finset.single_le_sum (fun l _ => abs_nonneg (a l)) (Finset.mem_univ j))
      (abs_nonneg _) (by positivity)) (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun k =>
    |d (k + 1)| * ((∑ l, |t l|) * ∑ l, |a l|) + |d (k + 2)| * ((∑ l, |t l|) * ∑ l, |a l|))
    fun k _ => ?_).trans (le_of_eq ?_))
  · rw [abs_mul]
    exact ((mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)).trans_eq
      (mul_add _ _ _)).trans (add_le_add (hb k _ _) (hb k _ _))
  · simp only [Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 from rfl,
      show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl]
    ring

/-- **The two formulas at a cut-off.**  A function below a function minus the combined integrand
has the integral against a cut-off bounded by the level and the loss. -/
theorem integral_mul_le_of_le_sub (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    (hθ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ θ)
    (hθc : ∀ k x, frameCurl he (fun i y => θ y i) k x = 0)
    (hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w)
    (hD : ∀ x, dirac he u x (w x).2 (w x).1 (fun i => (frameDeriv e i w x).1) = 0)
    {r : ℝ} (hr : 0 ≤ r) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχc : HasCompactSupport χ) (hχ0 : ∀ x, 0 ≤ χ x) {f g : M → ℝ}
    (hf : Integrable (fun x => χ x * f x) (frameVolume e))
    (hg : Integrable (fun x => χ x * g x) (frameVolume e))
    (hfg : ∀ x, f x ≤ g x - (weitzenbockDensity he u x (w x, fun i => frameDeriv e i w x)
      + 2 * r * ∑ k : Fin 3, curvature he u x (w x).2 (fun m => (frameDeriv e m w x).2)
          (k + 1) (k + 2) * θ x k)) :
    ∫ x, χ x * f x ∂frameVolume e ≤ (∫ x, χ x * g x ∂frameVolume e)
        + 2 * r * (∫ x, χ x * (∑ k : Fin 3,
            areaComponent e (direction he u) (k + 1) (k + 2) x * θ x k) ∂frameVolume e)
        + (2 + 4 * r) * ∫ x, (∑ k, |frameDeriv e k χ x|)
          * (‖(w x).1‖ * (∑ i, ‖(frameDeriv e i w x).1‖) + (∑ k, |θ x k|) * ∑ k, |(w x).2 k|)
          ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hθk : ∀ k, Continuous fun x => θ x k := fun k => (continuous_apply k).comp hθ.continuous
  have hψ : Continuous fun x => (w x).1 := continuous_fst.comp hw.continuous
  have iW : Integrable
      (fun x => χ x * weitzenbockDensity he u x (w x, fun i => frameDeriv e i w x))
      (frameVolume e) :=
    (hχ.continuous.mul
      (continuous_weitzenbockDensity_of_contMDiff hdir hw)).integrable_of_hasCompactSupport
        hχc.mul_right
  have iP : Integrable (fun x => χ x * ∑ k : Fin 3, curvature he u x (w x).2
      (fun m => (frameDeriv e m w x).2) (k + 1) (k + 2) * θ x k) (frameVolume e) :=
    (hχ.continuous.mul (continuous_finsetSum _ fun k _ =>
      (continuous_curvature_of_contMDiff hdir hw _ _).mul
        (hθk k))).integrable_of_hasCompactSupport hχc.mul_right
  have iL : Integrable (fun x => (∑ k, |frameDeriv e k χ x|)
      * (‖(w x).1‖ * (∑ i, ‖(frameDeriv e i w x).1‖) + (∑ k, |θ x k|) * ∑ k, |(w x).2 k|))
      (frameVolume e) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro hχc
      fun x hx => by simp [frameDeriv_eq_zero_of_notMem_tsupport e _ hx])
    exact (continuous_finsetSum _ fun k _ => ((contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he k) hχ).continuous).abs).mul
      ((hψ.norm.mul (continuous_finsetSum _ fun i _ =>
          (continuous_fst.comp (contMDiff_frameDeriv
            (contMDiff_totalSpace_of_isLocalFrameOn he i) hw).continuous).norm)).add
        ((continuous_finsetSum _ fun k _ => (hθk k).abs).mul (continuous_finsetSum _ fun k _ =>
          ((continuous_apply k).comp (continuous_snd.comp hw.continuous)).abs)))
  have h1 : ∫ x, χ x * f x ∂frameVolume e ≤
      ∫ x, (χ x * g x - (χ x * weitzenbockDensity he u x (w x, fun i => frameDeriv e i w x)
        + 2 * r * (χ x * ∑ k : Fin 3, curvature he u x (w x).2 (fun m => (frameDeriv e m w x).2)
          (k + 1) (k + 2) * θ x k))) ∂frameVolume e := by
    refine integral_mono hf (hg.sub' (iW.fun_add (iP.const_mul _))) fun x => ?_
    have := mul_le_mul_of_nonneg_left (hfg x) (hχ0 x)
    linarith
  rw [integral_sub hg (iW.fun_add (iP.const_mul _)), integral_add iW (iP.const_mul _),
    integral_const_mul, integral_mul_weitzenbockDensity_of_contMDiff hdir hn hw hχ hχc,
    integral_mul_sum_curvature_mul hdir hw hθ hθc hχ hχc] at h1
  set L := ∫ x, (∑ k, |frameDeriv e k χ x|)
      * (‖(w x).1‖ * (∑ i, ‖(frameDeriv e i w x).1‖) + (∑ k, |θ x k|) * ∑ k, |(w x).2 k|)
      ∂frameVolume e with hL
  have hl1 : |∫ x, ∑ k : Fin 3, (frameDeriv e (k + 1) χ x * cliffordCLM k (w x).1
        (spinorDeriv he u x (w x).2 (w x).1 (fun i => (frameDeriv e i w x).1) (k + 2))
      - frameDeriv e (k + 2) χ x * cliffordCLM k (w x).1
        (spinorDeriv he u x (w x).2 (w x).1 (fun i => (frameDeriv e i w x).1) (k + 1)))
      ∂frameVolume e| ≤ 2 * L := by
    rw [← Real.norm_eq_abs, hL, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (iL.const_mul 2) (ae_of_all _ fun x => ?_)
    exact (abs_clifford_flux_le (J := (w x, fun i => frameDeriv e i w x)) hdir hn
      (fun k => frameDeriv e k χ x) (hD x)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (by positivity)) (by positivity)) zero_le_two)
  have hl2 : |∫ x, ∑ k : Fin 3, θ x k * (frameDeriv e (k + 1) χ x * (w x).2 (k + 2)
      - frameDeriv e (k + 2) χ x * (w x).2 (k + 1)) ∂frameVolume e| ≤ 2 * L := by
    rw [← Real.norm_eq_abs, hL, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (iL.const_mul 2) (ae_of_all _ fun x => ?_)
    exact (abs_oneForm_flux_le (fun k => frameDeriv e k χ x) (θ x) (w x).2).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (by positivity)) (by positivity)) zero_le_two)
  have hrm := mul_le_mul_of_nonneg_left (abs_le.1 hl2).2 (mul_nonneg zero_le_two hr)
  linarith [(abs_le.1 hl1).1]

namespace Cylinder

variable {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {U : Set M} {r K Θ : ℝ}

/-- **The energy bound from a bound at every point.**  If a non-negative density `G` plus the
combined integrand is at most zero on an open set `U`, on whose complement the remainder and
the form are bounded, and the losses at the cut-off functions tend to zero, then `G` and the
energy of the complement are integrable and bounded by the level and the complement. -/
theorem energy_le_of_integrand_le (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    (hUo : IsOpen U) {G : M → ℝ} (hGc : Continuous G) (hG0 : ∀ x ∈ U, 0 ≤ G x)
    (hGle : ∀ x ∈ U, G x + (weitzenbockDensity he u x (w x, fun i => frameDeriv e i w x)
      + 2 * r * ∑ k : Fin 3, curvature he u x (w x).2 (fun m => (frameDeriv e m w x).2)
          (k + 1) (k + 2) * θ x k) ≤ 0)
    (hθ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ θ)
    (hθc : ∀ k x, frameCurl he (fun i y => θ y i) k x = 0)
    (hr : 0 ≤ r)
    (hvol : frameVolume e Uᶜ ≠ ⊤)
    (hη : IntegrableOn (fun x => ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2) Uᶜ (frameVolume e))
    (hA : Integrable (fun x => ∑ k : Fin 3,
      areaComponent e (direction he u) (k + 1) (k + 2) x * θ x k) (frameVolume e))
    (hK0 : 0 ≤ K) (hK : ∀ x ∉ U, ∀ k, ‖spinorRemainder he u k x‖ ≤ K)
    (hΘ : ∀ x ∉ U, ∀ k, |θ x k| ≤ Θ) (hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w)
    (hsol : ∀ x, seibergWittenAt he u η x (w x, fun i => frameDeriv e i w x) = 0)
    {χ : ℕ → M → ℝ} (hχ : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (χ n))
    (hχc : ∀ n, HasCompactSupport (χ n)) (hχ01 : ∀ n x, χ n x ∈ Icc (0 : ℝ) 1)
    (hχ1 : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (hloss : Tendsto (fun n => ∫ x, (∑ k, |frameDeriv e k (χ n) x|)
      * (‖(w x).1‖ * (∑ i, ‖(frameDeriv e i w x).1‖) + (∑ k, |θ x k|) * ∑ k, |(w x).2 k|)
      ∂frameVolume e) atTop (𝓝 0)) :
    IntegrableOn G U (frameVolume e) ∧
    IntegrableOn (fun x => (1 / 2) * ∑ i, ‖spinorDeriv he u x (w x).2 (w x).1
          (fun j => (frameDeriv e j w x).1) i‖ ^ 2 + ‖(w x).1‖ ^ 4 / 16) Uᶜ (frameVolume e) ∧
    (∫ x in U, G x ∂frameVolume e)
        + ∫ x in Uᶜ, ((1 / 2) * ∑ i, ‖spinorDeriv he u x (w x).2 (w x).1
            (fun j => (frameDeriv e j w x).1) i‖ ^ 2 + ‖(w x).1‖ ^ 4 / 16) ∂frameVolume e ≤
      2 * r * (∫ x, ∑ k : Fin 3, areaComponent e (direction he u) (k + 1) (k + 2) x * θ x k
          ∂frameVolume e)
        + (8 * (3 * K + 14 * K ^ 2) ^ 2 + 9 * r ^ 2 * Θ ^ 2) * (frameVolume e).real Uᶜ
        + 3 * ∫ x in Uᶜ, ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2 ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hUm : MeasurableSet U := hUo.measurableSet
  set V : Fin 3 → M → ℍ[ℝ] := fun i x =>
    spinorDeriv he u x (w x).2 (w x).1 (fun j => (frameDeriv e j w x).1) i
  set area : M → ℝ := fun x =>
    ∑ k : Fin 3, areaComponent e (direction he u) (k + 1) (k + 2) x * θ x k
  set pairF : M → ℝ := fun x => ∑ k : Fin 3,
    curvature he u x (w x).2 (fun m => (frameDeriv e m w x).2) (k + 1) (k + 2) * θ x k
  set Φ : M → ℝ := fun x =>
    weitzenbockDensity he u x (w x, fun i => frameDeriv e i w x) + 2 * r * pairF x with hΦ
  set outer : M → ℝ := fun x => (1 / 2) * ∑ i, ‖V i x‖ ^ 2 + ‖(w x).1‖ ^ 4 / 16
  set c0 : ℝ := 8 * (3 * K + 14 * K ^ 2) ^ 2 + 9 * r ^ 2 * Θ ^ 2
  set g : M → ℝ := Uᶜ.indicator fun x =>
    c0 + 3 * ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2 with hgd
  set f : M → ℝ := fun x => U.indicator G x + Uᶜ.indicator outer x with hfd
  -- continuity
  have hψ : Continuous fun x => (w x).1 := continuous_fst.comp hw.continuous
  have hVc : ∀ i, Continuous (V i) := fun i => continuous_spinorDeriv_of_contMDiff hdir hw i
  have hoc : Continuous outer :=
    (continuous_const.mul (continuous_finsetSum _ fun i _ => (hVc i).norm.pow 2)).add
      ((hψ.norm.pow 4).div_const 16)
  -- pointwise
  have hf0 : ∀ x, 0 ≤ f x := fun x => by
    refine add_nonneg (Set.indicator_nonneg (fun y hy => hG0 y hy) x)
      (Set.indicator_nonneg (fun y _ => ?_) x)
    positivity
  have hfle : ∀ x, f x ≤ g x - Φ x := fun x => by
    by_cases hx : x ∈ U
    · simp only [hfd, hgd, hΦ, pairF, hx, Set.indicator_of_mem, Set.indicator_of_notMem,
        Set.mem_compl_iff, not_true, not_false_eq_true]
      linarith [hGle x hx]
    · have h := outside_integrand_le (r := r) hn hK0 (hK x hx) (hΘ x hx) (hsol x)
      simp only [hfd, hgd, hΦ, outer, c0, pairF, V, hx, Set.indicator_of_mem,
        Set.indicator_of_notMem, Set.mem_compl_iff, not_false_eq_true, zero_add] at h ⊢
      exact h
  have hfm : AEStronglyMeasurable f (frameVolume e) :=
    (hGc.aestronglyMeasurable.indicator hUm).add (hoc.aestronglyMeasurable.indicator hUm.compl)
  have hgi : Integrable g (frameVolume e) := by
    rw [hgd, integrable_indicator_iff hUm.compl]
    exact (integrableOn_const hvol).add (hη.const_mul 3)
  -- the cut-off products
  have hχf : ∀ n, Integrable (fun x => χ n x * f x) (frameVolume e) := fun n => by
    have i1 : Integrable (fun x => χ n x * G x) (frameVolume e) :=
      ((hχ n).continuous.mul hGc).integrable_of_hasCompactSupport (hχc n).mul_right
    have i2 : Integrable (fun x => χ n x * outer x) (frameVolume e) :=
      ((hχ n).continuous.mul hoc).integrable_of_hasCompactSupport (hχc n).mul_right
    refine ((i1.indicator hUm).add (i2.indicator hUm.compl)).congr (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ U <;> simp [hfd, hx, Set.indicator_of_mem, Set.indicator_of_notMem]
  have hχg : ∀ n, Integrable (fun x => χ n x * g x) (frameVolume e) := fun n =>
    hgi.bdd_mul (c := 1) (hχ n).continuous.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hχ01 n x).1]
      exact (hχ01 n x).2)
  have hbound := fun n => integral_mul_le_of_le_sub hdir hn hθ hθc hw
    (fun x => congrArg Prod.fst (hsol x)) hr (hχ n) (hχc n)
    (fun x => (hχ01 n x).1) (hχf n) (hχg n) hfle
  -- the limit
  have hlimg : ∀ {G : M → ℝ}, Integrable G (frameVolume e) →
      Tendsto (fun n => ∫ x, χ n x * G x ∂frameVolume e) atTop
        (𝓝 (∫ x, G x ∂frameVolume e)) := fun {G} hG => by
    refine tendsto_integral_of_dominated_convergence (fun x => |G x|)
      (fun n => (hχ n).continuous.aestronglyMeasurable.mul hG.aestronglyMeasurable) hG.abs
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => by
        simpa using (hχ1 x).mul_const (G x))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ01 n x).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hχ01 n x).2
  have hlim := ((hlimg hgi).add ((hlimg hA).const_mul (2 * r))).add
    (hloss.const_mul (2 + 4 * r))
  rw [mul_zero, add_zero] at hlim
  obtain ⟨hfi, hfint⟩ := integrable_and_integral_le_of_cutoff hfm hf0 (fun n x => (hχ01 n x).1)
    hχ1 hχf hbound hlim
  have hi1 : IntegrableOn G U (frameVolume e) := hfi.integrableOn.congr_fun (fun x hx => by
    simp only [hfd, Set.indicator_of_mem hx,
      Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx), add_zero]) hUm
  have hi2 : IntegrableOn outer Uᶜ (frameVolume e) := hfi.integrableOn.congr_fun (fun x hx => by
    simp only [hfd, Set.indicator_of_mem hx, Set.indicator_of_notMem hx, zero_add]) hUm.compl
  refine ⟨hi1, hi2, le_trans (le_of_eq ?_) (hfint.trans_eq ?_)⟩
  · rw [hfd, integral_add (hi1.integrable_indicator hUm) (hi2.integrable_indicator hUm.compl),
      integral_indicator hUm, integral_indicator hUm.compl]
  · rw [hgd, integral_indicator hUm.compl,
      integral_add (f := fun _ => c0) (integrableOn_const hvol) (hη.const_mul 3), setIntegral_const,
      integral_const_mul, smul_eq_mul]
    simp only [area, c0]
    ring

/-- **The energy of a monopole on a manifold with flat ends.**  If the losses at the cut-off
functions tend to zero, the energy is integrable and bounded by the level and the complement of
the flat region. -/
theorem end_energy_le (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    (hU : IsEnergyRegion he u η θ r U) (hθ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ θ)
    (hθc : ∀ k x, frameCurl he (fun i y => θ y i) k x = 0)
    (hr : 0 ≤ r)
    (hvol : frameVolume e Uᶜ ≠ ⊤)
    (hη : IntegrableOn (fun x => ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2) Uᶜ (frameVolume e))
    (hA : Integrable (fun x => ∑ k : Fin 3,
      areaComponent e (direction he u) (k + 1) (k + 2) x * θ x k) (frameVolume e))
    (hK0 : 0 ≤ K) (hK : ∀ x ∉ U, ∀ k, ‖spinorRemainder he u k x‖ ≤ K)
    (hΘ : ∀ x ∉ U, ∀ k, |θ x k| ≤ Θ) (hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w)
    (hsol : ∀ x, seibergWittenAt he u η x (w x, fun i => frameDeriv e i w x) = 0)
    {χ : ℕ → M → ℝ} (hχ : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (χ n))
    (hχc : ∀ n, HasCompactSupport (χ n)) (hχ01 : ∀ n x, χ n x ∈ Icc (0 : ℝ) 1)
    (hχ1 : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (hloss : Tendsto (fun n => ∫ x, (∑ k, |frameDeriv e k (χ n) x|)
      * (‖(w x).1‖ * (∑ i, ‖(frameDeriv e i w x).1‖) + (∑ k, |θ x k|) * ∑ k, |(w x).2 k|)
      ∂frameVolume e) atTop (𝓝 0)) :
    IntegrableOn (fun x => ∑ i, ‖spinorDeriv he u x (w x).2 (w x).1
          (fun j => (frameDeriv e j w x).1) i‖ ^ 2 + (‖(w x).1‖ ^ 2 - 4 * r) ^ 2 / 8
        + 2 * r * normalBetaSq (direction he u x) (w x).1) U (frameVolume e) ∧
    IntegrableOn (fun x => (1 / 2) * ∑ i, ‖spinorDeriv he u x (w x).2 (w x).1
          (fun j => (frameDeriv e j w x).1) i‖ ^ 2 + ‖(w x).1‖ ^ 4 / 16) Uᶜ (frameVolume e) ∧
    (∫ x in U, (∑ i, ‖spinorDeriv he u x (w x).2 (w x).1
            (fun j => (frameDeriv e j w x).1) i‖ ^ 2 + (‖(w x).1‖ ^ 2 - 4 * r) ^ 2 / 8
          + 2 * r * normalBetaSq (direction he u x) (w x).1) ∂frameVolume e)
        + ∫ x in Uᶜ, ((1 / 2) * ∑ i, ‖spinorDeriv he u x (w x).2 (w x).1
            (fun j => (frameDeriv e j w x).1) i‖ ^ 2 + ‖(w x).1‖ ^ 4 / 16) ∂frameVolume e ≤
      2 * r * (∫ x, ∑ k : Fin 3, areaComponent e (direction he u) (k + 1) (k + 2) x * θ x k
          ∂frameVolume e)
        + (8 * (3 * K + 14 * K ^ 2) ^ 2 + 9 * r ^ 2 * Θ ^ 2) * (frameVolume e).real Uᶜ
        + 3 * ∫ x in Uᶜ, ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2 ∂frameVolume e := by
  have hψ : Continuous fun x => (w x).1 := continuous_fst.comp hw.continuous
  have hnk : ∀ k, Continuous fun x => direction he u x k := fun k =>
    (continuous_apply k).comp hdir.continuous
  refine energy_le_of_integrand_le hdir hn hU.isOpen ?_ (fun x _ => ?_) (fun x hx => ?_) hθ hθc hr
    hvol hη hA hK0 hK hΘ hw hsol hχ hχc hχ01 hχ1 hloss
  · exact ((continuous_finsetSum _ fun i _ =>
        (continuous_spinorDeriv_of_contMDiff hdir hw i).norm.pow 2).add
      ((((hψ.norm.pow 2).sub continuous_const).pow 2).div_const 8)).add
      (continuous_const.mul ((((Quaternion.continuous_imI.comp hψ).pow 2).add
        ((Quaternion.continuous_imJ.comp hψ).pow 2) |>.add
        ((Quaternion.continuous_imK.comp hψ).pow 2)).sub
          ((((hnk 0).mul (Quaternion.continuous_imI.comp hψ)).add
            ((hnk 1).mul (Quaternion.continuous_imJ.comp hψ)) |>.add
            ((hnk 2).mul (Quaternion.continuous_imK.comp hψ))).pow 2)))
  · have := normalBetaSq_nonneg (hn x) (w x).1
    positivity
  · rw [neck_integrand_eq hU hn hx (hsol x), neg_add_cancel]

end Cylinder

end SeibergWitten
