/-
Continuity of the integrands of the Sobolev norms of smooth paths of fields.
-/
import Canon.MonopoleFloer.Perturbation
import Canon.Lemmas.SeibergWitten.Compactness.FrameFamily

/-!
# The norms of smooth paths

The derivatives in the time and along the frame of a smooth family are smooth families, so for a
smooth path the integrands of the norms on `[0, 1] × Y` are continuous.  With this the norms of
the rescaled spinor part of a path are at most the rescaled norms of the path, in every order,
and so are their dual norms.

## Main results

* `MonopoleFloer.contMDiff_deriv_family`: derivatives in the time of smooth families.
* `MonopoleFloer.fieldNorm_scale_le`, `MonopoleFloer.pathNormNat_scale_le`,
  `MonopoleFloer.dualPathNorm_scale_le`: the norms of the rescaled spinor part.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivatives in the time of a smooth family of functions form a smooth family. -/
theorem contMDiff_deriv_family {F : ℝ → Y → V}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ fun p : ℝ × Y => F p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞
      fun p : ℝ × Y => deriv (fun s => F s p.2) p.1 := by
  set X : Fin 1 → (p : ℝ × Y) → TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p :=
    fun _ _ => ((1 : ℝ), 0) with hX
  have hXs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)).tangent ∞
      fun p => (⟨p, X 0 p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)) := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ)).tangent ∞
        fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
      (contMDiff_vectorSpace_iff_contDiff (V := fun _ : ℝ => (1 : ℝ))).2 contDiff_const
    have h2 : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y : Y => (⟨y, 0⟩ : TangentBundle (𝓡 3) Y) :=
      Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : Y → Type _)
    exact contMDiff_equivTangentBundleProd_symm.comp
      ((h1.comp contMDiff_fst).prodMk (h2.comp contMDiff_snd))
  refine (contMDiff_frameDeriv hXs hF).congr fun p => ?_
  simp only [frameDeriv]
  rw [mfderiv_prod_eq_add_apply (hF.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  simp only [hX]
  erw [map_zero, add_zero]
  exact fderiv_apply_one_eq_deriv.symm

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The components of the one-form of a smooth family form smooth families. -/
theorem IsSmoothFamily.form_apply {z : ℝ → Field Y} (hz : IsSmoothFamily z) (i : Fin 3) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => (z p.1).1 p.2 i :=
  contMDiff_pi_space.1 hz.1 i

/-- The derivatives in the time of a smooth path form a smooth path. -/
theorem isSmoothFamily_timeDeriv {z : ℝ → Field Y} (hz : IsSmoothFamily z) (j : ℕ) :
    IsSmoothFamily (timeDeriv j z) := by
  induction j with
  | zero => simpa [IsSmoothFamily, timeDeriv] using hz
  | succ j ih =>
    have h1 := contMDiff_deriv_family (F := fun t y => (timeDeriv j z t).1 y) ih.1
    have h2 := contMDiff_deriv_family (F := fun t y => (timeDeriv j z t).2 y) ih.2
    exact ⟨by simpa [timeDeriv, iteratedDeriv_succ] using h1,
      by simpa [timeDeriv, iteratedDeriv_succ] using h2⟩

/-- The sums of squares of derivatives along the frame of a smooth family are continuous. -/
theorem continuous_derivNormSq_family
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (l : ℕ) {F : ℝ → Y → V}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ fun p : ℝ × Y => F p.1 p.2) :
    Continuous fun p : ℝ × Y => derivNormSq e l (F p.1) p.2 := by
  induction l generalizing F with
  | zero => exact hF.continuous.norm.pow 2
  | succ l ih =>
    exact continuous_finsetSum _ fun i _ =>
      ih (F := fun t => frameDeriv e i (F t)) (SeibergWitten.contMDiff_frameDeriv_family he i hF)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Sums of squares of derivatives are not negative. -/
theorem derivNormSq_nonneg (l : ℕ) (f : Y → V) (y : Y) : 0 ≤ derivNormSq e l f y := by
  induction l generalizing f y with
  | zero => exact sq_nonneg _
  | succ l ih => exact Finset.sum_nonneg fun i _ => ih _ _

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivative along a frame field of a rescaled function. -/
theorem frameDeriv_const_smul (i : Fin 3) (r : ℝ) {f : Y → V} {y : Y}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f y) :
    frameDeriv e i (r • f) y = r • frameDeriv e i f y := by
  simp [frameDeriv, const_smul_mfderiv hf r]
  rfl

/-- The sums of squares of derivatives of a rescaled function. -/
theorem derivNormSq_const_smul (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (l : ℕ) (r : ℝ) {f : Y → V} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) (y : Y) :
    derivNormSq e l (r • f) y = r ^ 2 * derivNormSq e l f y := by
  induction l generalizing f y with
  | zero => simp [derivNormSq, norm_smul, mul_pow]
  | succ l ih =>
    simp only [derivNormSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : frameDeriv e i (r • f) = r • frameDeriv e i f := funext fun z =>
      frameDeriv_const_smul i r (hf.mdifferentiableAt (by simp))
    rw [h]
    exact ih (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf) y

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The sums of squares of derivatives of zero vanish. -/
theorem derivNormSq_const_zero (l : ℕ) (y : Y) : derivNormSq e l (fun _ => (0 : V)) y = 0 := by
  induction l generalizing y with
  | zero => simp [derivNormSq]
  | succ l ih =>
    have h : ∀ i, frameDeriv e i (fun _ => (0 : V)) = fun _ => 0 := fun i => funext fun z => by
      simp [frameDeriv]; rfl
    simp only [derivNormSq, h, ih, Finset.sum_const_zero]

variable [MeasurableSpace Y] [BorelSpace Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) [CompactSpace Y]

omit [CompactSpace Y] in
/-- The square of the norm of order zero. -/
theorem fieldNorm_zero_sq (x : Field Y) :
    fieldNorm e 0 x ^ 2 = ∫ y, ‖x.2 y‖ ^ 2 + ∑ i, x.1 y i ^ 2 ∂frameVolume e := by
  rw [fieldNorm, Real.sq_sqrt]
  · simp [derivNormSq]
  · simp only [zero_add, Finset.sum_range_one]
    exact integral_nonneg fun y => add_nonneg (derivNormSq_nonneg _ _ _)
      (Finset.sum_nonneg fun i _ => derivNormSq_nonneg _ _ _)

include he

/-- A continuous function on the closed manifold is integrable. -/
theorem integrable_frameVolume {G : Y → ℝ} (hG : Continuous G) :
    Integrable G (frameVolume e) :=
  have := isLocallyFiniteMeasure_frameVolume he
  hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The integrals over the slices of a continuous function are continuous in the time. -/
theorem continuous_integral_frameVolume {G : ℝ × Y → ℝ} (hG : Continuous G) :
    Continuous fun t => ∫ y, G (t, y) ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := frameVolume e) (f := fun t y => G (t, y)) hG isCompact_univ

/-- The squares of the norms of the slices of a smooth path are continuous in the time. -/
theorem continuous_fieldNorm_sq {z : ℝ → Field Y} (hz : IsSmoothFamily z) (k : ℕ) :
    Continuous fun t => fieldNorm e k (z t) ^ 2 := by
  refine Continuous.congr (continuous_finsetSum (Finset.range (k + 1)) fun l _ =>
    continuous_integral_frameVolume he
      ((continuous_derivNormSq_family he l (F := fun t => (z t).2) hz.2).add
        (continuous_finsetSum Finset.univ fun i _ => continuous_derivNormSq_family he l
          (F := fun t y => (z t).1 y i) (hz.form_apply i)))) fun t => ?_
  rw [fieldNorm, Real.sq_sqrt (Finset.sum_nonneg fun l _ => integral_nonneg fun y =>
    add_nonneg (derivNormSq_nonneg _ _ _) (Finset.sum_nonneg fun i _ => derivNormSq_nonneg _ _ _))]
  rfl

/-- The `L²_j` norm of the rescaled spinor is at most the rescaled `L²_k` norm, for `j ≤ k`. -/
theorem fieldNorm_scale_le (r : ℝ) {x : Field Y} (hx : IsSmoothField x) {j k : ℕ} (hjk : j ≤ k) :
    fieldNorm e j (0, r • x.2) ≤ |r| * fieldNorm e k x := by
  have h0 : ∀ l, Continuous fun y => derivNormSq e l x.2 y := fun l =>
    (continuous_derivNormSq_family he l (F := fun _ => x.2)
      (hx.2.comp contMDiff_snd)).comp (Continuous.prodMk_right (0 : ℝ))
  have h1 : ∀ l i, Continuous fun y => derivNormSq e l (fun p => x.1 p i) y := fun l i =>
    (continuous_derivNormSq_family he l (F := fun _ p => x.1 p i)
      ((contMDiff_pi_space.1 hx.1 i).comp contMDiff_snd)).comp (Continuous.prodMk_right (0 : ℝ))
  have hz : ∀ i : Fin 3, (fun p : Y => (0 : Y → Fin 3 → ℝ) p i) = fun _ => (0 : ℝ) := fun _ => rfl
  rw [fieldNorm, fieldNorm, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg r)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun l _ => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hjk))
      fun l _ _ => mul_nonneg (sq_nonneg r) (integral_nonneg fun y => add_nonneg
        (derivNormSq_nonneg _ _ _) (Finset.sum_nonneg fun i _ => derivNormSq_nonneg _ _ _)))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun y => add_nonneg (derivNormSq_nonneg _ _ _)
    (Finset.sum_nonneg fun i _ => derivNormSq_nonneg _ _ _))
    ((integrable_frameVolume he ((h0 l).add (continuous_finsetSum _ fun i _ => h1 l i))).const_mul
      _) (ae_of_all _ fun y => ?_)
  simp only [derivNormSq_const_smul he l r hx.2, hz, derivNormSq_const_zero,
    Finset.sum_const_zero, add_zero, mul_add]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg r)
    (Finset.sum_nonneg fun i _ => derivNormSq_nonneg _ _ _))

/-- The `L²_k` norm of the rescaled spinor part of a path is at most the rescaled norm. -/
theorem pathNormNat_scale_le (r : ℝ) {z : ℝ → Field Y} (hz : IsSmoothFamily z) (k : ℕ) :
    pathNormNat e k (fun t => (0, r • (z t).2)) ≤ |r| * pathNormNat e k z := by
  have ht : ∀ j t, timeDeriv j (fun t => ((0, r • (z t).2) : Field Y)) t =
      (0, r • (timeDeriv j z t).2) := fun j t => by
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
    · cases j <;> simp [timeDeriv]
    · simp [timeDeriv]
  rw [pathNormNat, pathNormNat, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg r)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj := isSmoothFamily_timeDeriv hz j
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => sq_nonneg _)
    ((continuous_fieldNorm_sq he hj _).const_mul _).integrableOn_Icc (ae_of_all _ fun t => ?_)
  have hx : IsSmoothField (timeDeriv j z t) :=
    ⟨hj.1.comp ((contMDiff_const (c := t)).prodMk contMDiff_id),
      hj.2.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)⟩
  simp only [ht]
  rw [← sq_abs r, ← mul_pow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (fieldNorm_scale_le he r hx le_rfl) 2

/-- The scalar product is at most the mean of the squares of the norms of order zero. -/
theorem fieldInner_le_half_add {a b : Field Y} (ha : IsSmoothField a) (hb : IsSmoothField b) :
    fieldInner e a b ≤ (fieldNorm e 0 a ^ 2 + fieldNorm e 0 b ^ 2) / 2 := by
  have hN : ∀ {x : Field Y}, IsSmoothField x →
      Integrable (fun y => ‖x.2 y‖ ^ 2 + ∑ i, x.1 y i ^ 2) (frameVolume e) := fun hx =>
    integrable_frameVolume he ((hx.2.continuous.norm.fun_pow 2).add
      (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hx.1.continuous).pow 2))
  rw [fieldNorm_zero_sq, fieldNorm_zero_sq, ← integral_add (hN ha) (hN hb), ← integral_div,
    fieldInner]
  refine integral_mono (integrable_frameVolume he ((ha.2.continuous.inner hb.2.continuous).add
    (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp ha.1.continuous).mul
        ((continuous_apply i).comp hb.1.continuous)))))
    (((hN ha).add (hN hb)).div_const 2) fun y => ?_
  have h := real_inner_le_norm (a.2 y) (b.2 y)
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (‖a.2 y‖ - ‖b.2 y‖), sq_nonneg (a.1 y 0 - b.1 y 0),
    sq_nonneg (a.1 y 1 - b.1 y 1), sq_nonneg (a.1 y 2 - b.1 y 2), sq_nonneg (a.1 y 0),
    sq_nonneg (a.1 y 1), sq_nonneg (a.1 y 2), sq_nonneg (b.1 y 0), sq_nonneg (b.1 y 1),
    sq_nonneg (b.1 y 2)]

/-- Pairings with the paths of the unit ball of `L²_k` are bounded. -/
theorem bddAbove_pathPairing {z : ℝ → Field Y} (hz : IsSmoothFamily z) (k : ℕ) :
    BddAbove {r : ℝ | ∃ w : ℝ → Field Y, IsSmoothFamily w ∧ tsupport w ⊆ Ioo 0 1 ∧
      pathNormNat e k w ≤ 1 ∧ r = pathPairing e z w} := by
  refine ⟨((∫ t in Icc (0 : ℝ) 1, fieldNorm e 0 (z t) ^ 2) + 1) / 2, ?_⟩
  rintro r ⟨w, hw, -, hn, rfl⟩
  have hP : Continuous fun t => fieldInner e (z t) (w t) := continuous_integral_frameVolume he
    (G := fun p => ⟪(z p.1).2 p.2, (w p.1).2 p.2⟫ + 1 / 4 * ∑ i, (z p.1).1 p.2 i * (w p.1).1 p.2 i)
    ((hz.2.continuous.inner hw.2.continuous).add (continuous_const.mul (continuous_finsetSum _
      fun i _ => (hz.form_apply i).continuous.mul (hw.form_apply i).continuous)))
  have hsl : ∀ {x : ℝ → Field Y}, IsSmoothFamily x → ∀ t, IsSmoothField (x t) := fun hx t =>
    ⟨hx.1.comp ((contMDiff_const (c := t)).prodMk contMDiff_id),
      hx.2.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)⟩
  have hw1 : ∫ t in Icc (0 : ℝ) 1, fieldNorm e 0 (w t) ^ 2 ≤ 1 := by
    rw [pathNormNat, Real.sqrt_le_one] at hn
    refine le_trans (le_trans ?_ (Finset.single_le_sum (f := fun j => ∫ t in Icc (0 : ℝ) 1,
      fieldNorm e (k - j) (timeDeriv j w t) ^ 2) (fun j _ => integral_nonneg fun t => sq_nonneg _)
      (Finset.mem_range.2 k.succ_pos))) hn
    simp only [Nat.sub_zero, show ∀ t, timeDeriv 0 w t = w t from fun t => by simp [timeDeriv]]
    refine integral_mono_of_nonneg (ae_of_all _ fun t => sq_nonneg _)
      (continuous_fieldNorm_sq he hw k).integrableOn_Icc (ae_of_all _ fun t => ?_)
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ?_) 2
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ k.zero_le))
      fun l _ _ => integral_nonneg fun y => add_nonneg (derivNormSq_nonneg _ _ _)
        (Finset.sum_nonneg fun i _ => derivNormSq_nonneg _ _ _)
  refine (setIntegral_mono_on hP.integrableOn_Icc (((continuous_fieldNorm_sq he hz 0).add
    (continuous_fieldNorm_sq he hw 0)).div_const 2).integrableOn_Icc measurableSet_Icc
    fun t _ => fieldInner_le_half_add he (hsl hz t) (hsl hw t)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_div, integral_add (continuous_fieldNorm_sq he hz 0).integrableOn_Icc
    (continuous_fieldNorm_sq he hw 0).integrableOn_Icc]
  linarith

/-- The dual norm of the rescaled spinor part of a path is at most the rescaled dual norm. -/
theorem dualPathNorm_scale_le (r : ℝ) {z : ℝ → Field Y} (hz : IsSmoothFamily z) (k : ℕ) :
    dualPathNorm e k (fun t => (0, r • (z t).2)) ≤ |r| * dualPathNorm e k z := by
  have hb := bddAbove_pathPairing he hz k
  set S := {r : ℝ | ∃ w : ℝ → Field Y, IsSmoothFamily w ∧ tsupport w ⊆ Ioo 0 1 ∧
    pathNormNat e k w ≤ 1 ∧ r = pathPairing e z w}
  set s : ℝ := if 0 ≤ r then 1 else -1
  have hs : |s| = 1 := by simp only [s]; split <;> simp
  have hr : |r| * s = r := by
    simp only [s]; split
    · rw [abs_of_nonneg ‹_›, mul_one]
    · rw [abs_of_neg (lt_of_not_ge ‹_›)]; ring
  refine Real.sSup_le ?_ (mul_nonneg (abs_nonneg r) ?_)
  · rintro v ⟨w, hw, hsupp, hn, rfl⟩
    have hw' : IsSmoothFamily fun t => ((0, s • (w t).2) : Field Y) :=
      ⟨contMDiff_const, (contMDiff_const (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (I' := 𝓘(ℝ, ℝ)) (c := s)).smul hw.2⟩
    have hmem : pathPairing e z (fun t => (0, s • (w t).2)) ∈ S := by
      have h0 : ((0, s • (0 : Field Y).2) : Field Y) = 0 :=
        Prod.ext rfl (funext fun y => by simp)
      exact ⟨_, hw', (tsupport_comp_subset (g := fun x : Field Y => (0, s • x.2)) h0 w).trans hsupp,
        (pathNormNat_scale_le he s hw k).trans (by rw [hs, one_mul]; exact hn), rfl⟩
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_csSup hb hmem) (abs_nonneg r))
    simp only [pathPairing, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [fieldInner, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Pi.smul_apply, inner_smul_left, inner_smul_right, Pi.zero_apply, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, ← mul_assoc, hr, RCLike.conj_to_real]
  · exact Real.sSup_nonneg' ⟨_, ⟨0, ⟨contMDiff_const, contMDiff_const⟩, by simp [tsupport],
      (by simp [pathNormNat, timeDeriv, fieldNorm, derivNormSq_const_zero]), rfl⟩,
      by simp [pathPairing, fieldInner]⟩

end MonopoleFloer
