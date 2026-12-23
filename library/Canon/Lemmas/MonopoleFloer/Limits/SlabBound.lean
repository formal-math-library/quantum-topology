/-
Paths of monopole fields in Coulomb gauge over slabs.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.EquiSmall
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SlabGauge

/-!
# Bounds in Coulomb gauge

A path of monopole fields over a slab in Coulomb gauge is bounded in `L²_1` by its energy and its
norm in `L²`.  The connection solves a linear equation of Dirac type, so it is bounded in `L²_1`,
hence in `L⁴`, and the derivatives of the spinor differ from its covariant derivatives by functions
which are bounded in `L²`.

## Main result

* `MonopoleFloer.exists_sobolevSize_slabField_le_of_integral`
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal
open Set Manifold MeasureTheory SeibergWitten
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open FurtherProofs.MonopoleKnot
open FurtherProofs.InstantonKnot (valueSymbol isDiracSymbol_valueSymbol)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- **Paths of bounded energy in Coulomb gauge** are bounded with one derivative. -/
theorem exists_sobolevSize_slabField_le_of_integral (R : ℝ) {a a' b' b : ℝ} (ha : a < a')
    (hab : a' ≤ b') (hb : b' < b) : ∃ C : ℝ≥0, ∀ (c : ℝ → Y → ℝ) (w : ℝ → Field Y),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => c p.1 p.2) → IsSmoothFamily w →
      (∀ x, x.1 ∈ Icc a b → slabDivergence he c w x = 0) →
      ∫ t in a..b, (sliceEnergy he u (w t) + fieldNorm e 0 (gaugeVelocity he u c w t) ^ 2 +
        ∫ y, ‖slabField c w (t, y)‖ ^ 2 ∂frameVolume e) ≤ R →
      sobolevSize (cylinderFrame e) (Icc a' b' ×ˢ univ) 1 (slabField c w) ≤ C := by
  obtain ⟨a₁, ha1, ha2⟩ := exists_between ha
  obtain ⟨b₁, hb1, hb2⟩ := exists_between hb
  have hab' : a ≤ b := by linarith
  have hdir := contMDiff_direction he u hu hu0
  have hce := isLocalFrameOn_cylinderFrame he
  have hKc (s t : ℝ) : IsCompact (Icc s t ×ˢ (univ : Set Y)) := isCompact_Icc.prod isCompact_univ
  have hint {s s' t' t : ℝ} (h : s < s') (h' : t' < t) :
      Icc s' t' ×ˢ (univ : Set Y) ⊆ interior (Icc s t ×ˢ univ) := by
    rw [interior_prod_eq, interior_Icc, interior_univ]
    exact prod_mono (Icc_subset_Ioo h h') subset_rfl
  obtain ⟨C₁, hC₁⟩ := exists_sobolevSize_succ_le (by simp) hce (isDiracSymbol_valueSymbol (V := ℝ))
    (Z := fun _ => 0) contMDiff_const (V' := ℝ) 0 (hKc a₁ b₁) (hKc a b) (hint ha1 hb2) (S := {0})
    (by rintro f rfl; exact contMDiff_const)
    (fun x _ ε _ => ⟨univ, Filter.univ_mem, by rintro f rfl; simp⟩) 0 (D := 0)
    (by rintro f rfl; exact (sobolevSize_fun_zero (k := 1)).le)
  obtain ⟨C₂, hC₂⟩ := exists_norm_sum_smul_formCoeff_le he a b
  obtain ⟨C₃, hC₃⟩ := exists_eLpNorm_four_le (PiLp 2 fun _ : Fin 4 => ℝ) (by simp) hce (hKc a' b')
    (hKc a₁ b₁) (hint ha2 hb1)
  obtain ⟨K, hK0, hK⟩ := exists_norm_frameDeriv_le_spinorDeriv he hdir hu0
  have hS0 : Continuous fun y => ∑ k, starCurvature he u 0 y k ^ 2 :=
    continuous_finsetSum _ fun k _ => ((contMDiff_starCurvature_family he hdir (z := fun _ : ℝ => 0)
      ⟨contMDiff_const, contMDiff_const⟩ k).continuous.comp (Continuous.prodMk_right 0)).pow 2
  set N := ∫ y, ∑ k, starCurvature he u 0 y k ^ 2 ∂frameVolume e
  let Q (k : ℕ) (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal (r ^ (k : ℝ)⁻¹)
  set X : ℝ≥0∞ := C₁ * (Q 2 R + (Q 2 (3 * (R + (b - a) * N)) + C₂ * Q 2 R))
  set Z : ℝ≥0∞ := Q 2 R + (X + 4 * (Q 2 ((1 + K) ^ 2 * R) + C₃ * X * Q 4 R))
  have hX : X ≠ ⊤ := by finiteness
  have hZ : Z ≠ ⊤ := by finiteness
  refine ⟨Z.toNNReal, fun c w hc hw hdiv hR => ?_⟩
  rw [ENNReal.coe_toNNReal hZ]
  have hv := contMDiff_slabField hc hw
  have hV := isSmoothFamily_gaugeVelocity he hdir hc hw
  set V := gaugeVelocity he u c w
  set B : ℝ × Y → PiLp 2 fun _ : Fin 4 => ℝ := fun p => (slabField c w p).fst
  set Φ : ℝ × Y → ℍ[ℝ] := fun p => (w p.1).2 p.2
  have hB : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, PiLp 2 fun _ : Fin 4 => ℝ) ∞ B :=
    (WithLp.fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).contMDiff.comp hv
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ Φ := hw.2
  -- the density of the bound
  let D (p : ℝ × Y) : ℝ := sliceDensity he u (w p.1) p.2 +
    (‖(V p.1).2 p.2‖ ^ 2 + ∑ i, (V p.1).1 p.2 i ^ 2) + ‖slabField c w p‖ ^ 2
  have hD1 := continuous_sliceDensity he hdir hw
  have hD2 : Continuous fun p : ℝ × Y => ‖(V p.1).2 p.2‖ ^ 2 + ∑ i, (V p.1).1 p.2 i ^ 2 :=
    (hV.2.continuous.norm.pow 2).add (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hV.1.continuous).pow 2)
  have hD3 : Continuous fun p => ‖slabField c w p‖ ^ 2 := hv.continuous.norm.pow 2
  have hDc : Continuous D := (hD1.add hD2).add hD3
  have hi {F : ℝ × Y → ℝ} (hF : Continuous F) (t : ℝ) :
      Integrable (fun y => F (t, y)) (frameVolume e) :=
    integrable_frameVolume he (hF.comp (Continuous.prodMk_right t))
  have hDR : ∫ t in a..b, ∫ y, D (t, y) ∂frameVolume e ≤ R := by
    refine (intervalIntegral.integral_congr fun t _ => ?_).trans_le hR
    beta_reduce
    rw [fieldNorm_zero_sq, sliceEnergy]
    exact (integral_add (hi (hD1.add hD2) t) (hi hD3 t)).trans
      (congrArg (· + _) (integral_add (hi hD1 t) (hi hD2 t)))
  have hDle (p : ℝ × Y) : sliceDensity he u (w p.1) p.2 ≤ D p ∧ ‖(V p.1).2 p.2‖ ^ 2 ≤ D p ∧
      ∑ k, starCurvature he u (w p.1).1 p.2 k ^ 2 + ∑ i, (V p.1).1 p.2 i ^ 2 ≤ D p ∧
        ‖slabField c w p‖ ^ 2 ≤ D p := by
    have h1 := sliceDensity_nonneg he u (w p.1) p.2
    have h2 : ∑ k, starCurvature he u (w p.1).1 p.2 k ^ 2 ≤ sliceDensity he u (w p.1) p.2 :=
      le_add_of_nonneg_left (by positivity)
    have h3 : 0 ≤ ∑ i, (V p.1).1 p.2 i ^ 2 := by positivity
    have h4 := sq_nonneg ‖(V p.1).2 p.2‖
    have h5 := sq_nonneg ‖slabField c w p‖
    simp only [D]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hfst (v : PairSpace) : ‖v.fst‖ ≤ ‖v‖ := WithLp.norm_fst_le _ v
  have h1 : eLpNorm (slabField c w) 2
      ((frameVolume (cylinderFrame e)).restrict (Icc a b ×ˢ univ)) ≤ Q 2 R :=
    eLpNorm_slab_le he hv.continuous hDc two_ne_zero hab' (fun p _ => (hDle p).2.2.2) hDR
  -- the connection
  have h2 : sobolevSize (cylinderFrame e) (Icc a₁ b₁ ×ˢ univ) 1 B ≤ X := by
    refine (hC₁ 0 rfl B hB).trans (mul_le_mul_right (add_le_add
      ((eLpNorm_mono fun p => hfst _).trans h1) ?_) _)
    let S (p : ℝ × Y) : PiLp 2 fun _ : Fin 4 => ℝ := WithLp.toLp 2 (Fin.cons 0 fun i =>
      (V p.1).1 p.2 i + starCurvature he u (w p.1).1 p.2 i - starCurvature he u 0 p.2 i)
    have hS0' (k : Fin 3) : Continuous fun p : ℝ × Y => starCurvature he u 0 p.2 k :=
      (contMDiff_starCurvature_family he hdir (z := fun _ : ℝ => 0)
        ⟨contMDiff_const, contMDiff_const⟩ k).continuous
    have hSc : Continuous S := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
      Fin.cases continuous_const (fun i => (((continuous_apply i).comp hV.1.continuous).add
        (contMDiff_starCurvature_family he hdir hw i).continuous).sub (hS0' i)) j)
    have e1 : eLpNorm S 2 ((frameVolume (cylinderFrame e)).restrict (Icc a b ×ˢ univ)) ≤
        Q 2 (3 * (R + (b - a) * N)) := by
      refine eLpNorm_slab_le he hSc (D := fun p => 3 * (D p + ∑ k, starCurvature he u 0 p.2 k ^ 2))
        (continuous_const.mul (hDc.add (hS0.comp continuous_snd))) two_ne_zero hab'
        (fun p _ => ?_) ?_
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_left (hDle p).2.2.1 _)
          zero_le_three)
        simp only [EuclideanSpace.norm_sq_eq, S, Fin.sum_univ_succ (n := 3), Fin.cons_zero,
          Fin.cons_succ, Real.norm_eq_abs, sq_abs]
        rw [zero_pow two_ne_zero, zero_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        nlinarith [sq_nonneg ((V p.1).1 p.2 i - starCurvature he u (w p.1).1 p.2 i),
          sq_nonneg ((V p.1).1 p.2 i + starCurvature he u 0 p.2 i),
          sq_nonneg (starCurvature he u (w p.1).1 p.2 i + starCurvature he u 0 p.2 i)]
      · have e2 (t : ℝ) : ∫ y, 3 * (D (t, y) + ∑ k, starCurvature he u 0 y k ^ 2) ∂frameVolume e =
            3 * (∫ y, D (t, y) ∂frameVolume e + N) := by
          rw [integral_const_mul, integral_add (hi hDc t) (integrable_frameVolume he hS0)]
        simp only [e2]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
          ((continuous_integral_frameVolume he hDc).intervalIntegrable _ _)
          intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
        linarith
    have e2 : eLpNorm (fun p => ‖S p‖ + C₂ * ‖slabField c w p‖) 2
        ((frameVolume (cylinderFrame e)).restrict (Icc a b ×ˢ univ)) ≤
          Q 2 (3 * (R + (b - a) * N)) + C₂ * Q 2 R := by
      refine (eLpNorm_add_le hSc.norm.aestronglyMeasurable
        (hv.continuous.norm.const_mul (C₂ : ℝ)).aestronglyMeasurable one_le_two).trans
          (add_le_add ((eLpNorm_norm _).trans_le e1) (le_trans ?_ (mul_le_mul_right h1 _)))
      exact eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ fun p => by simp) 2
    refine le_trans (eLpNorm_mono_ae_real ((ae_restrict_iff' (hKc a b).measurableSet).2
      (ae_of_all _ fun p hp => ?_))) e2
    have e3 := sum_valueSymbol_slabField he (u := u) hc hw p
    rw [hdiv p hp.1] at e3
    simp only [zero_apply, add_zero]
    refine (congrArg norm e3).trans_le ((norm_add_le _ _).trans (add_le_add le_rfl ?_))
    exact (NNReal.coe_le_coe.2 (hC₂ p hp (B p))).trans
      (mul_le_mul_of_nonneg_left (hfst _) C₂.coe_nonneg)
  have h3 : eLpNorm B 4 ((frameVolume (cylinderFrame e)).restrict (Icc a' b' ×ˢ univ)) ≤ C₃ * X :=
    (hC₃ B hB).trans (mul_le_mul_right h2 _)
  -- the spinor
  have hμ : (frameVolume (cylinderFrame e)).restrict (Icc a' b' ×ˢ univ) ≤
      (frameVolume (cylinderFrame e)).restrict (Icc a b ×ˢ univ) :=
    Measure.restrict_mono (prod_mono (Icc_subset_Icc ha.le hb.le) subset_rfl) le_rfl
  have hΦv (p : ℝ × Y) : ‖Φ p‖ ≤ ‖slabField c w p‖ := WithLp.norm_snd_le _ (slabField c w p)
  have h4 : eLpNorm Φ 4 ((frameVolume (cylinderFrame e)).restrict (Icc a' b' ×ˢ univ)) ≤ Q 4 R :=
    (eLpNorm_mono_measure _ hμ).trans (eLpNorm_slab_le he hΦ.continuous hDc four_ne_zero hab'
      (fun p _ => ((le_add_of_nonneg_left (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))).trans (hDle p).1) hDR)
  have h5 (i : Fin 4) (p : ℝ × Y) : ‖frameDeriv (cylinderFrame e) i Φ p‖ ≤
      (1 + K) * √(D p) + ‖‖B p‖ • Φ p‖ := by
    have e1 : ‖Φ p‖ ≤ √(D p) := (hΦv p).trans (Real.le_sqrt_of_sq_le (hDle p).2.2.2)
    have e2 : K * ‖Φ p‖ ≤ K * √(D p) := mul_le_mul_of_nonneg_left e1 hK0
    have e3 : 0 ≤ K * ‖Φ p‖ := by positivity
    have e4 (j : Fin 4) : |B p j| / 2 * ‖Φ p‖ ≤ ‖B p‖ * ‖Φ p‖ :=
      mul_le_mul_of_nonneg_right ((half_le_self (abs_nonneg _)).trans (PiLp.norm_apply_le (B p) j))
        (norm_nonneg _)
    rw [norm_smul, norm_norm]
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [FurtherProofs.PropertyP.frameDeriv_cylinderFrame_zero (hΦ.mdifferentiableAt (by simp))]
      have e5 : deriv (fun s => Φ (s, p.2)) p.1 = (V p.1).2 p.2 -
          (orbitDirection he u (w p.1) fun y => c p.1 y / 2).2 p.2 :=
        (hasDerivAt_timeDeriv hw p.1 p.2).2.deriv.trans (add_sub_cancel_right _ _).symm
      have e6 : ‖(orbitDirection he u (w p.1) fun y => c p.1 y / 2).2 p.2‖ =
          |B p 0| / 2 * ‖Φ p‖ := by
        simp only [orbitDirection]
        rw [norm_smul, norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 p.2)) Complex.norm_I,
          Real.norm_eq_abs, abs_div, abs_two]
        rfl
      rw [e5]
      refine (norm_sub_le _ _).trans ?_
      rw [e6]
      linarith [e4 0, Real.le_sqrt_of_sq_le (hDle p).2.1]
    · rw [FurtherProofs.PropertyP.frameDeriv_cylinderFrame_succ (hΦ.mdifferentiableAt (by simp))]
      refine (hK (w p.1) p.2 k).trans ?_
      have e5 : ‖spinorDeriv he u p.2 ((w p.1).1 p.2) ((w p.1).2 p.2)
          (fun j => frameDeriv e j (w p.1).2 p.2) k‖ ≤ √(D p) := by
        refine Real.le_sqrt_of_sq_le (le_trans ?_ (hDle p).1)
        refine (Finset.single_le_sum (f := fun k => ‖spinorDeriv he u p.2 ((w p.1).1 p.2)
          ((w p.1).2 p.2) (fun j => frameDeriv e j (w p.1).2 p.2) k‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans ?_
        exact (le_add_of_nonneg_right (by positivity)).trans
          (le_add_of_nonneg_right (by positivity))
      have e6 : |(w p.1).1 p.2 k| / 2 * ‖(w p.1).2 p.2‖ ≤ ‖B p‖ * ‖Φ p‖ := e4 k.succ
      have e7 : K * ‖(w p.1).2 p.2‖ ≤ K * √(D p) := e2
      linarith
  have h6 (i : Fin 4) : eLpNorm (frameDeriv (cylinderFrame e) i Φ) 2
      ((frameVolume (cylinderFrame e)).restrict (Icc a' b' ×ˢ univ)) ≤
        Q 2 ((1 + K) ^ 2 * R) + C₃ * X * Q 4 R := by
    have e1 : Continuous fun p => (1 + K) * √(D p) := continuous_const.mul hDc.sqrt
    have e2 := hB.continuous.norm
    refine (eLpNorm_mono_real (h5 i)).trans ((eLpNorm_add_le e1.aestronglyMeasurable
      (e2.smul hΦ.continuous).norm.aestronglyMeasurable one_le_two).trans (add_le_add
        ((eLpNorm_mono_measure _ hμ).trans (eLpNorm_slab_le he e1 (continuous_const.mul hDc)
          two_ne_zero hab' (D := fun p => (1 + K) ^ 2 * D p) (fun p _ => ?_) ?_)) ?_))
    · rw [norm_mul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt ((sq_nonneg _).trans (hDle p).2.1), Real.norm_eq_abs, sq_abs]
    · simp only [integral_const_mul, intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hDR (sq_nonneg _)
    · rw [eLpNorm_norm]
      refine (SobolevEmbedding.eLpNorm_bilin_coeff_le (B := fun _ => ContinuousLinearMap.lsmul ℝ ℝ)
        (fun _ => ContinuousLinearMap.opNorm_lsmul_le) e2.aestronglyMeasurable
          hΦ.continuous.aestronglyMeasurable).trans ?_
      rw [Real.toNNReal_one, ENNReal.coe_one, one_mul, eLpNorm_norm]
      exact mul_le_mul' h3 h4
  -- together
  have h7 (i : Fin 4) (p : ℝ × Y) : ‖frameDeriv (cylinderFrame e) i (slabField c w) p‖ ≤
      ‖frameDeriv (cylinderFrame e) i B p‖ + ‖frameDeriv (cylinderFrame e) i Φ p‖ := by
    have e1 := hv.mdifferentiableAt (x := p) (by simp)
    have e2 : frameDeriv (cylinderFrame e) i B p =
        (frameDeriv (cylinderFrame e) i (slabField c w) p).fst :=
      frameDeriv_clm_apply _ i (WithLp.fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]) e1
    have e3 : frameDeriv (cylinderFrame e) i Φ p =
        (frameDeriv (cylinderFrame e) i (slabField c w) p).snd :=
      frameDeriv_clm_apply _ i (WithLp.sndL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]) e1
    rw [e2, e3, WithLp.prod_norm_eq_of_L2]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [norm_nonneg (frameDeriv (cylinderFrame e) i (slabField c w) p).fst,
      norm_nonneg (frameDeriv (cylinderFrame e) i (slabField c w) p).snd]
  rw [sobolevSize_succ, sobolevSize_zero]
  refine add_le_add ((eLpNorm_mono_measure _ hμ).trans h1) ?_
  have hBd (i : Fin 4) : Continuous (frameDeriv (cylinderFrame e) i B) :=
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hce i) hB).continuous
  have hΦd (i : Fin 4) : Continuous (frameDeriv (cylinderFrame e) i Φ) :=
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hce i) hΦ).continuous
  refine (Finset.sum_le_sum fun i _ => (eLpNorm_mono_real (h7 i)).trans (eLpNorm_add_le
    (hBd i).norm.aestronglyMeasurable (hΦd i).norm.aestronglyMeasurable one_le_two)).trans ?_
  rw [Finset.sum_add_distrib]
  simp only [eLpNorm_norm]
  refine add_le_add (le_trans ?_ h2) ((Finset.sum_le_sum fun i _ => h6 i).trans_eq
    (by simp [mul_add]))
  exact (Finset.sum_le_sum fun i _ => eLpNorm_mono_measure _ (Measure.restrict_mono (prod_mono
    (Icc_subset_Icc ha2.le hb1.le) subset_rfl) le_rfl)).trans le_add_self

end MonopoleFloer
