/-
The bound on configurations in the slice with bounded value of the equations.
-/
import Canon.Lemmas.SeibergWitten.Compactness.CompactPiece
import Canon.Lemmas.SeibergWitten.Generic.Piece

/-!
# The bound on almost monopoles in the slice

A configuration with co-closed one-form and bounded harmonic coordinates, at which the value of
the Seiberg-Witten map is bounded in `L²`, is bounded in `L²_1`: the integrated Weitzenböck
formula bounds the covariant derivative of the spinor and the curvature, and the inequality of
Poincaré bounds the one-form.

## Main results

* `SeibergWitten.exists_bound_fields_of_value`: the bound on the fields.
* `SeibergWitten.exists_bound_of_coclosed_value`: the bound on the configuration.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Quaternion Manifold MeasureTheory Module Filter

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- The fields of the a priori bound are bounded by the value of the equations. -/
theorem exists_bound_fields_of_value (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : ∀ k : Fin 3, MemLp (fun x => η x ![e (k + 1) x, e (k + 2) x]) 2 (frameVolume e))
    (B : ℝ) :
    ∃ C : ℝ, ∀ (c : Configuration he) (y : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)),
      (⇑y =ᵐ[frameVolume e] fun x => seibergWittenAt he u η x (c.1 x)) → ‖y‖ ≤ B →
      ∫ x, ((∑ i, ‖spinorDeriv he u x (c.1 x).1.2 (c.1 x).1.1
          (fun j => ((c.1 x).2 j).1) i‖ ^ 2) + ‖(c.1 x).1.1‖ ^ 4) ∂frameVolume e ≤ C ∧
      ∫ x, ∑ k : Fin 3, curvature he u x (c.1 x).1.2
          (fun m => ((c.1 x).2 m).2) (k + 1) (k + 2) ^ 2 ∂frameVolume e ≤ C := by
  have := isFiniteMeasure_frameVolume he
  have hdir := contMDiff_direction he u hu.1 hu.2
  obtain ⟨K, hK0, hK⟩ := exists_bound_spinorRemainder hdir
  set η' : Fin 3 → M → ℝ := fun k x => η x ![e (k + 1) x, e (k + 2) x]
  set Eη := ∫ x, ∑ k, η' k x ^ 2 ∂frameVolume e
  set L := 3 * K + 14 * K ^ 2
  refine ⟨128 * L ^ 2 * (frameVolume e).real univ + 32 * (2 * Eη + 6 * B ^ 2) + 16 * B ^ 2,
    fun c y hy hyB => ?_⟩
  have hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1 :=
    fun x => by simpa only [Fin.sum_univ_three] using sum_sq_direction he u (hu.2 x)
  obtain ⟨h4, hV, hF, -⟩ := memLp_configuration_fields hE hdir c
  set σ : Fin 3 → M → ℝ := fun k x =>
    curvature he u x (c.1 x).1.2 (fun m => ((c.1 x).2 m).2) (k + 1) (k + 2)
      + (1 / 4) * cliffordCLM k (c.1 x).1.1 ((c.1 x).1.1 * imQ (direction he u x))
  obtain ⟨hb1, hb2⟩ := integral_le_of_configuration hE hdir hn hK0 hK c (σ := σ)
    fun k => ae_of_all _ fun x => rfl
  have iy : Integrable (fun x => ‖y x‖ ^ 2) (frameVolume e) := (Lp.memLp y).norm.integrable_sq
  have hyn : ∫ x, ‖y x‖ ^ 2 ∂frameVolume e ≤ B ^ 2 := by
    rw [← norm_sq_lp]
    exact pow_le_pow_left₀ (norm_nonneg _) hyB 2
  have hD : ∫ x, ‖dirac he u x (c.1 x).1.2 (c.1 x).1.1
      (fun j => ((c.1 x).2 j).1)‖ ^ 2 ∂frameVolume e ≤ B ^ 2 := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) iy ?_).trans hyn
    filter_upwards [hy] with x hx
    rw [hx]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le (seibergWittenAt he u η x (c.1 x))) 2
  have iη : Integrable (fun x => ∑ k, η' k x ^ 2) (frameVolume e) :=
    integrable_finsetSum Finset.univ fun k _ => (hη k).integrable_sq
  have hσ : ∫ x, ∑ k, σ k x ^ 2 ∂frameVolume e ≤ 2 * Eη + 6 * B ^ 2 := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => Finset.sum_nonneg fun k _ => sq_nonneg _)
      ((iη.const_mul 2).add (iy.const_mul 6)) ?_).trans ?_
    · filter_upwards [hy] with x hx
      have hk : ∀ k, σ k x ^ 2 ≤ 2 * η' k x ^ 2 + 2 * ‖y x‖ ^ 2 := fun k => by
        have h : σ k x = -(η' k x + (y x).2 k) := by
          rw [hx]
          simp only [σ, η', seibergWittenAt, im_quadratic_eq_cliffordCLM]
          ring
        have h2 : (y x).2 k ^ 2 ≤ ‖y x‖ ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((norm_le_pi_norm (y x).2 k).trans (norm_snd_le _)) 2
        rw [h]
        linarith [sq_nonneg (η' k x - (y x).2 k),
          show (-(η' k x + (y x).2 k)) ^ 2 + (η' k x - (y x).2 k) ^ 2 =
            2 * η' k x ^ 2 + 2 * (y x).2 k ^ 2 by ring]
      simp only [Fin.sum_univ_three, Pi.add_apply]
      linarith [hk 0, hk 1, hk 2]
    · rw [integral_add' (iη.const_mul 2) (iy.const_mul 6), integral_const_mul, integral_const_mul]
      linarith
  have hvol : 0 ≤ L ^ 2 * (frameVolume e).real univ :=
    mul_nonneg (sq_nonneg _) measureReal_nonneg
  have hσ0 : 0 ≤ 2 * Eη + 6 * B ^ 2 :=
    (integral_nonneg fun x => Finset.sum_nonneg fun k _ => sq_nonneg _).trans hσ
  have hD0 : 0 ≤ B ^ 2 := sq_nonneg B
  constructor
  · have iψ := integrable_norm_fst_pow_four h4
    have iV : Integrable (fun x => ∑ i, ‖spinorDeriv he u x (c.1 x).1.2 (c.1 x).1.1
        (fun j => ((c.1 x).2 j).1) i‖ ^ 2) (frameVolume e) :=
      integrable_finsetSum Finset.univ fun i _ => (hV i).norm.integrable_sq
    refine (integral_mono (iV.add iψ) ((iV.const_mul 8).add iψ) fun x => ?_).trans
      (hb1.trans (by linarith))
    have : 0 ≤ ∑ i, ‖spinorDeriv he u x (c.1 x).1.2 (c.1 x).1.1
        (fun j => ((c.1 x).2 j).1) i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    simp only [Pi.add_apply]
    linarith
  · exact hb2.trans (by linarith)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {π : ↥(frameSobolevJets (Fin 3 → ℝ) he) →L[ℝ] W}

/-- **The bound in the slice.**  For coordinates which separate the harmonic forms, co-closed
configurations with bounded coordinates and bounded value are bounded in `L²_1`. -/
theorem exists_bound_of_coclosed_value (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : ∀ k : Fin 3, MemLp (fun x => η x ![e (k + 1) x, e (k + 2) x]) 2 (frameVolume e))
    (hπ : ∀ J : ↥(frameSobolevJets (Fin 3 → ℝ) he),
      (∀ᵐ x ∂frameVolume e, ∑ i, ((J.1 x).2 i i + frameDivergence he i x * (J.1 x).1 i) = 0) →
      (∀ᵐ x ∂frameVolume e, ∀ k : Fin 3, (J.1 x).2 (k + 1) (k + 2) - (J.1 x).2 (k + 2) (k + 1)
        - ∑ m, structureFunction he (k + 1) (k + 2) m x * (J.1 x).1 m = 0) →
      π J = 0 → J = 0)
    {P : Configuration he →L[ℝ] ↥(frameSobolevJets (Fin 3 → ℝ) he)}
    (hP : ∀ f, ∀ᵐ x ∂frameVolume e, (P f).1 x = ((f.1 x).1.2, fun i => ((f.1 x).2 i).2))
    (R B : ℝ) :
    ∃ C : ℝ, ∀ (f : Configuration he) (y : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)),
      (⇑y =ᵐ[frameVolume e] fun x => seibergWittenAt he u η x (f.1 x)) → ‖y‖ ≤ B →
      (∀ᵐ x ∂frameVolume e,
        ∑ i, (((f.1 x).2 i).2 i + frameDivergence he i x * (f.1 x).1.2 i) = 0) →
      ‖π (P f)‖ ≤ R → ‖f‖ ≤ C := by
  have := isFiniteMeasure_frameVolume he
  have hd := contMDiff_direction he u hu.1 hu.2
  have h0 : (0 : ℝ) ∈ ({0} : Set ℝ) := rfl
  obtain ⟨K, hK0, hK⟩ := exists_bound_coefficients he (e' := fun _ => e) (fun _ => he)
    (fun i j => (contMDiff_frameMatrix he he i j).comp contMDiff_snd) hd (u' := fun _ => u)
    (fun _ => rfl) (isCompact_singleton (x := (0 : ℝ)))
  obtain ⟨C₀, hC₀⟩ := exists_bound_fields_of_value hE hu hη B
  obtain ⟨CP, hCP0, hCP⟩ := exists_integral_sq_le_curl he hπ
  set R' := CP * (2 * C₀ + 6 * K ^ 2 * (frameVolume e).real univ + R ^ 2)
  obtain ⟨G, hG⟩ := exists_bound_oneForm_deriv he (e' := fun _ => e) (fun _ => he)
    (u' := fun _ => u) (fun _ => rfl) hK0 R' C₀
  obtain ⟨CS, -, hCS⟩ := exists_integral_norm_pow_four_le hE he
  set C₂ := 1 + 3 * (3 * K ^ 2 * (3 + 36 * K ^ 2 + 81 * K ^ 2))
  refine ⟨√(C₂ * ((frameVolume e).real univ + C₀ + (CS * (√R' + 3 * √G)) ^ 4) + R' + G),
    fun f y hy hyB hdiv hπR => ?_⟩
  obtain ⟨hVψ, hFb⟩ := hC₀ f y hy hyB
  obtain ⟨h4, hV, hF, -⟩ := memLp_configuration_fields hE hd f
  have iF : Integrable (fun x => ∑ k : Fin 3, curvature he u x (f.1 x).1.2
      (fun m => ((f.1 x).2 m).2) (k + 1) (k + 2) ^ 2) (frameVolume e) :=
    integrable_finsetSum Finset.univ fun k _ => (hF _ _).integrable_sq
  have haR : ∫ x, ∑ j, (f.1 x).1.2 j ^ 2 ∂frameVolume e ≤ R' := by
    have hJdiv : ∀ᵐ x ∂frameVolume e, ∑ i, (((P f).1 x).2 i i
        + frameDivergence he i x * ((P f).1 x).1 i) = 0 := by
      filter_upwards [hP f, hdiv] with x hx h0
      rw [hx]
      exact h0
    rw [integral_congr_ae (g := fun x => ∑ j, ((P f).1 x).1 j ^ 2) (by
      filter_upwards [hP f] with x hx
      rw [hx])]
    refine (hCP (P f) hJdiv).trans (mul_le_mul_of_nonneg_left (add_le_add ?_
      (pow_le_pow_left₀ (norm_nonneg _) hπR 2)) hCP0)
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => Finset.sum_nonneg fun k _ => sq_nonneg _)
      ((iF.const_mul 2).add (integrable_const (6 * K ^ 2))) ?_).trans ?_
    · filter_upwards [hP f] with x hx
      rw [hx]
      have hk : ∀ k : Fin 3, (((f.1 x).2 (k + 1)).2 (k + 2) - ((f.1 x).2 (k + 2)).2 (k + 1)
          - ∑ m, structureFunction he (k + 1) (k + 2) m x * (f.1 x).1.2 m) ^ 2 ≤
          2 * curvature he u x (f.1 x).1.2 (fun m => ((f.1 x).2 m).2) (k + 1) (k + 2) ^ 2
            + 2 * K ^ 2 := fun k => by
        have hb := pow_le_pow_left₀ (abs_nonneg _) ((hK 0 h0 x).2.2.2.1 (k + 1) (k + 2)) 2
        rw [sq_abs] at hb
        set b := direction he u x ⬝ᵥ crossProduct (frameDeriv e (k + 1) (direction he u) x)
          (frameDeriv e (k + 2) (direction he u) x)
        set z := curvature he u x (f.1 x).1.2 (fun m => ((f.1 x).2 m).2) (k + 1) (k + 2)
        have hz : ((f.1 x).2 (k + 1)).2 (k + 2) - ((f.1 x).2 (k + 2)).2 (k + 1)
            - ∑ m, structureFunction he (k + 1) (k + 2) m x * (f.1 x).1.2 m = z + b := by
          simp only [z, b, curvature]
          ring
        rw [hz]
        linarith [sq_nonneg (z - b), show (z + b) ^ 2 + (z - b) ^ 2 = 2 * z ^ 2 + 2 * b ^ 2 by ring]
      simp only [Fin.sum_univ_three, Pi.add_apply] at hk ⊢
      linarith [hk 0, hk 1, hk 2]
    · rw [integral_add' (iF.const_mul 2) (integrable_const _), integral_const_mul, integral_const,
        smul_eq_mul, mul_comm ((frameVolume e).real univ)]
      linarith
  have hcf : ∀ᵐ x ∂frameVolume e, f.1 x = transportJet he e x (f.1 x) :=
    ae_of_all _ fun x => (transportJet_self he x _).symm
  have hgG := hG 0 (fun x => (hK 0 h0 x).2.1) (fun x => (hK 0 h0 x).2.2.2.1)
    (fun x => (hK 0 h0 x).2.2.2.2.1) (fun x => (hK 0 h0 x).2.2.2.2.2) f f hcf hdiv haR iF hFb
  obtain ⟨hmem, hgmem, hweak⟩ := memLp_oneForm f
  obtain ⟨ha4, h4a⟩ := hCS (fun x => (f.1 x).1.2) (fun i x => ((f.1 x).2 i).2) R' G hmem hgmem
    hweak haR hgG
  have hN : ∀ x, ‖imQ (direction he u x)‖ = 1 := fun x => by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_sq_imQ]
    exact sum_sq_direction he u (hu.2 x)
  have hpt := ae_norm_sq_jet_le (e' := fun _ => e) (u' := fun _ => u) (t := 0) he (fun _ => he)
    hK0 hN (fun x => (hK 0 h0 x).1) (fun x => (hK 0 h0 x).2.1) (fun x => (hK 0 h0 x).2.2.1) f f
    hcf
  have ia : Integrable (fun x => ∑ j, (f.1 x).1.2 j ^ 2) (frameVolume e) :=
    integrable_finsetSum Finset.univ fun j _ => (memLp_component hmem j).integrable_sq
  have iG : Integrable (fun x => ∑ i, ∑ j, ((f.1 x).2 i).2 j ^ 2) (frameVolume e) :=
    integrable_finsetSum Finset.univ fun k _ => integrable_finsetSum Finset.univ fun j _ =>
      (memLp_component (hgmem k) j).integrable_sq
  have i4 : Integrable (fun x => ‖(f.1 x).1.2‖ ^ 4) (frameVolume e) :=
    ha4.integrable_norm_pow (by norm_num)
  have iP : Integrable (fun x => (∑ i, ‖spinorDeriv he u x (f.1 x).1.2 (f.1 x).1.1
      (fun j => ((f.1 x).2 j).1) i‖ ^ 2) + ‖(f.1 x).1.1‖ ^ 4) (frameVolume e) :=
    (integrable_finsetSum Finset.univ fun i _ => (hV i).norm.integrable_sq).fun_add
      (integrable_norm_fst_pow_four h4)
  have iB := ((integrable_const (1 : ℝ)).add iP).add i4
  refine Real.le_sqrt_of_sq_le ?_
  rw [configuration_norm_sq]
  refine (integral_mono_ae (Lp.memLp f.1).norm.integrable_sq
    (((iB.const_mul C₂).add ia).add iG) hpt).trans ?_
  rw [integral_add' ((iB.const_mul _).add ia) iG, integral_add' (iB.const_mul _) ia,
    integral_const_mul, integral_add' ((integrable_const _).add iP) i4,
    integral_add' (integrable_const _) iP, integral_const, smul_eq_mul, mul_one]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl hVψ) h4a) (by positivity)) haR) hgG

end SeibergWitten

end
