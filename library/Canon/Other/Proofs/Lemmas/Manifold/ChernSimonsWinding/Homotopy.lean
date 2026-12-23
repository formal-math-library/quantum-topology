import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons.Stokes
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Homotopy invariance of the invariant of a pure gauge connection

The Chern–Simons invariant of `g⁻¹ dg` is additive in `g`. For a smooth family `g_s` the form of
`g_a⁻¹ g_b` is of the order of `b - a` and the density is cubic in it, so cutting the interval
into `N` steps bounds the difference of the ends by a constant over `N ^ 2`.

## Main statements

* `Canon.IsGaugeTransformation.isChernSimonsInvariant_mul`
* `Canon.IsGaugeTransformation.chernSimons_eq_of_family`
-/

noncomputable section

open Set Filter MeasureTheory Module Matrix
open scoped Manifold Topology ContDiff

namespace Canon

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {o : ManifoldOrientation I M} {n : ℕ}

namespace IsGaugeTransformation

/-- The invariant of a pure gauge connection is additive. -/
theorem isChernSimonsInvariant_mul {g h : M → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsGaugeTransformation I g) (hh : IsGaugeTransformation I h) {a b : ℝ}
    (ha : IsChernSimonsInvariant o (gaugeTransform g (0 : MatrixOneForm I M n)) a)
    (hb : IsChernSimonsInvariant o (gaugeTransform h (0 : MatrixOneForm I M n)) b) :
    IsChernSimonsInvariant o
      (gaugeTransform (fun x ↦ g x * h x) (0 : MatrixOneForm I M n)) (a + b) := by
  rw [gaugeTransform_mul hg hh]
  exact ha.gaugeTransform hh hb

end IsGaugeTransformation

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- In coordinates the pure gauge connection of `g` is the form `gᴴ dg`. -/
theorem IsGaugeTransformation.density_gaugeTransform_zero {g : M → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsGaugeTransformation I g) {U : Set (Fin 3 → ℝ)} {p : (Fin 3 → ℝ) → M}
    (hp : IsPositiveParametrisation o U p) {t : Fin 3 → ℝ} (ht : t ∈ U) :
    chernSimonsDensity ((gaugeTransform g (0 : MatrixOneForm I M n)).pullback p) t =
      -(1 / 3) * ∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℝ) *
        (Matrix.trace (pureGauge (g ∘ p) t (coordinateVector (π 0)) *
          pureGauge (g ∘ p) t (coordinateVector (π 1)) *
          pureGauge (g ∘ p) t (coordinateVector (π 2)))).re := by
  have h : (gaugeTransform g (0 : MatrixOneForm I M n)).pullback p =ᶠ[𝓝 t] pureGauge (g ∘ p) :=
    eventually_of_mem (hp.isOpen.mem_nhds ht) fun z hz ↦ funext fun v ↦ by
      rw [IsGaugeTransformation.pullback_gaugeTransform hg hp _ hz, gaugeTransformed]
      simp [MatrixOneForm.pullback]
  rw [chernSimonsDensity_congr h]
  exact chernSimonsDensity_pureGauge (g := g ∘ p)
    (fun i j ↦ ((hg.contDiffOn_comp hp i j).contDiffAt (hp.isOpen.mem_nhds ht)).of_le
      (WithTop.coe_le_coe.2 le_top)) (Eventually.of_forall fun z ↦ hg.conjTranspose_mul _)

/-- The entries of a triple product of matrices with entries at most `c` bound its trace. -/
theorem abs_re_trace_mul_mul_le {c : ℝ} (hc : 0 ≤ c) {X Y Z : Matrix (Fin n) (Fin n) ℂ}
    (hX : ∀ i j, ‖X i j‖ ≤ c) (hY : ∀ i j, ‖Y i j‖ ≤ c) (hZ : ∀ i j, ‖Z i j‖ ≤ c) :
    |(Matrix.trace (X * Y * Z)).re| ≤ n ^ 3 * c ^ 3 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  refine (norm_sum_le_of_le _ fun i _ ↦ norm_sum_le_of_le _ fun j _ ↦ norm_sum_le_of_le _ fun l _ ↦
    show ‖X i l * Y l j * Z j i‖ ≤ c * c * c from ?_).trans ?_
  · rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (hX _ _) (hY _ _) (norm_nonneg _) hc) (hZ _ _) (norm_nonneg _)
      (mul_nonneg hc hc)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)

namespace IsGaugeTransformation

variable {F : ℝ → M → Matrix (Fin n) (Fin n) ℂ}

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The form of `g_a⁻¹ g_b` of a smooth family is of the order of `b - a` on compact sets. -/
theorem exists_norm_pureGauge_le (hF : ∀ s, IsGaugeTransformation I (F s))
    (hsm : ∀ i j, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × M ↦ F q.1 q.2 i j)
    {U K : Set (Fin 3 → ℝ)} {p : (Fin 3 → ℝ) → M} (hp : IsPositiveParametrisation o U p)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ k i j,
      ‖pureGauge ((fun x ↦ (F a x)ᴴ * F b x) ∘ p) t (coordinateVector k) i j‖ ≤ C * |b - a| := by
  classical
  set S : Set (ℝ × ℝ × (Fin 3 → ℝ)) := {q | q.2.2 ∈ U} with hSdef
  have hS : IsOpen S := hp.isOpen.preimage (continuous_snd.comp continuous_snd)
  have hsm' : ∀ i j, ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 3 → ℝ) ↦ F q.1 (p q.2) i j)
      {q | q.2 ∈ U} := fun i j ↦ by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) (𝓘(ℝ, ℝ).prod I) ∞
        (fun q : ℝ × (Fin 3 → ℝ) ↦ (q.1, p q.2)) {q | q.2 ∈ U} :=
      contDiff_fst.contMDiff.contMDiffOn.prodMk
        (hp.contMDiffOn.comp contDiff_snd.contMDiff.contMDiffOn fun q hq ↦ hq)
    exact ((hsm i j).comp_contMDiffOn h1).contDiffOn
  -- the entries of `g_aᴴ g_b`
  set Φ : Fin n → Fin n → ℝ × ℝ × (Fin 3 → ℝ) → ℂ :=
    fun i j q ↦ ((F q.1 (p q.2.2))ᴴ * F q.2.1 (p q.2.2)) i j with hΦdef
  have hΦ : ∀ i j, ContDiffOn ℝ ∞ (Φ i j) S := fun i j ↦ by
    simp only [hΦdef, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact ContDiffOn.sum fun l _ ↦ (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn
        ((hsm' l i).comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
          fun q hq ↦ hq)).mul
      ((hsm' l j).comp ((contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_snd.comp contDiff_snd)).contDiffOn fun q hq ↦ hq)
  -- the entries of its form
  set φ : Fin 3 → Fin n → Fin n → ℝ × ℝ × (Fin 3 → ℝ) → ℂ :=
    fun k i j q ↦ ∑ l, (starRingEnd ℂ) (Φ l i q) * fderiv ℝ (Φ l j) q (0, 0, coordinateVector k)
    with hφdef
  have hφ : ∀ k i j, ContDiffOn ℝ ∞ (φ k i j) S := fun k i j ↦
    ContDiffOn.sum fun l _ ↦ (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn
      (hΦ l i)).mul (((hΦ l j).fderiv_of_isOpen hS (by simp)).clm_apply contDiffOn_const)
  have heq : ∀ a b, ∀ t ∈ U, ∀ k i j,
      pureGauge ((fun x ↦ (F a x)ᴴ * F b x) ∘ p) t (coordinateVector k) i j =
        φ k i j (a, b, t) := fun a b t ht k i j ↦ by
    rw [pureGauge, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ congrArg₂ (· * ·) rfl ?_
    have hd : HasFDerivAt (Φ l j) (fderiv ℝ (Φ l j) (a, b, t)) (a, b, t) :=
      (((hΦ l j).contDiffAt (hS.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt
    have hin : HasFDerivAt (fun z : Fin 3 → ℝ ↦ ((a, b, z) : ℝ × ℝ × (Fin 3 → ℝ)))
        ((0 : (Fin 3 → ℝ) →L[ℝ] ℝ).prod ((0 : (Fin 3 → ℝ) →L[ℝ] ℝ).prod (.id ℝ _))) t :=
      (hasFDerivAt_const a t).prodMk (f₂ := fun z ↦ (b, z))
        ((hasFDerivAt_const b t).prodMk (f₂ := fun z ↦ z) (hasFDerivAt_id t))
    have h := hd.comp t hin
    exact (congrArg (fun L ↦ L (coordinateVector k)) h.fderiv :)
  have hdiag : ∀ a, ∀ t ∈ U, ∀ k i j, φ k i j (a, a, t) = 0 := fun a t ht k i j ↦ by
    rw [← heq a a t ht, pureGauge]
    simp [(hF a).conjTranspose_mul, matrixDeriv]
  -- the mean value inequality in the second parameter
  set L : Set (ℝ × ℝ × (Fin 3 → ℝ)) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ K)
  have hLS : L ⊆ S := fun q hq ↦ hKU hq.2.2
  have hbound : ∀ k i j, ∃ C, ∀ q ∈ L, ‖fderiv ℝ (φ k i j) q (0, 1, 0)‖ ≤ C := fun k i j ↦
    (isCompact_Icc.prod (isCompact_Icc.prod hK)).exists_bound_of_continuousOn
      ((((hφ k i j).continuousOn_fderiv_of_isOpen hS (by simp)).clm_apply continuousOn_const).mono
        hLS)
  choose C hC using hbound
  refine ⟨∑ k, ∑ i, ∑ j, max (C k i j) 0,
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      le_max_right _ _, fun t ht a ha b hb k i j ↦ ?_⟩
  rw [heq a b t (hKU ht)]
  have hle : max (C k i j) 0 ≤ ∑ k, ∑ i, ∑ j, max (C k i j) 0 :=
    le_trans (le_trans (Finset.single_le_sum (f := fun j ↦ max (C k i j) 0)
      (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ j))
      (Finset.single_le_sum (f := fun i ↦ ∑ j, max (C k i j) 0)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) (Finset.mem_univ i)))
      (Finset.single_le_sum (f := fun k ↦ ∑ i, ∑ j, max (C k i j) 0)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
        (Finset.mem_univ k))
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ φ k i j (a, s, t))
      (fderiv ℝ (φ k i j) (a, s, t) (0, 1, 0)) (Icc 0 1) s := fun s hs ↦ by
    have hin : HasDerivAt (fun s : ℝ ↦ ((a, s, t) : ℝ × ℝ × (Fin 3 → ℝ))) (0, 1, 0) s :=
      (hasDerivAt_const s a).prodMk ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
    have hd : HasFDerivAt (φ k i j) (fderiv ℝ (φ k i j) (a, s, t)) (a, s, t) :=
      (((hφ k i j).contDiffAt (hS.mem_nhds (hKU ht : ((a, s, t) : ℝ × ℝ × (Fin 3 → ℝ)) ∈ S)))
        |>.differentiableAt (by simp)).hasFDerivAt
    exact (hd.comp_hasDerivAt s hin).hasDerivWithinAt
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hder
    (fun s hs ↦ (hC k i j _ ⟨ha, hs, ht⟩).trans ((le_max_left _ _).trans hle)) ha hb
  simpa [hdiag a t (hKU ht), Real.norm_eq_abs] using h

omit [I.Boundaryless] [CompactSpace M] in
/-- The invariants of `g_a⁻¹ g_b` of a smooth family are cubic in `b - a`. -/
theorem exists_abs_chernSimons_le (hF : ∀ s, IsGaugeTransformation I (F s))
    (hsm : ∀ i j, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × M ↦ F q.1 q.2 i j)
    {e : ℝ} (he : IsChernSimonsInvariant o (gaugeTransform (F 0) (0 : MatrixOneForm I M n)) e) :
    ∃ C : ℝ, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ d,
      IsChernSimonsInvariant o
        (gaugeTransform (fun x ↦ (F a x)ᴴ * F b x) (0 : MatrixOneForm I M n)) d →
      |d| ≤ C * |b - a| ^ 3 := by
  obtain ⟨-, -, m, U, p, ρ, hU, hρ, h1, -⟩ := he
  have hcpt : ∀ i, IsCompact (U i ∩ p i ⁻¹' tsupport (ρ i)) := fun i ↦
    (hU i).isCompact_preimage (hρ i).1 (hρ i).2
  choose C hC0 hC using fun i ↦ exists_norm_pureGauge_le hF hsm (hU i) (hcpt i) inter_subset_left
  choose R hR using fun i ↦ (hcpt i).exists_bound_of_continuousOn
    ((ρ i).continuous.comp_continuousOn ((hU i).contMDiffOn.continuousOn.mono inter_subset_left))
  refine ⟨1 / (8 * Real.pi ^ 2) * ∑ i, R i * (2 * n ^ 3 * C i ^ 3) *
    volume.real (U i ∩ p i ⁻¹' tsupport (ρ i)), fun a ha b hb d hd ↦ ?_⟩
  rw [hd.eq_sum hU hρ h1, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [chernSimonsIntegral, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / (8 * Real.pi ^ 2) by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hU i).isOpen.measurableSet
    (inter_subset_left (t := p i ⁻¹' tsupport (ρ i))) fun t ht ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ ht.2 ⟨ht.1, h⟩, zero_mul],
    ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (hcpt i).measure_lt_top
    (C := R i * (2 * n ^ 3 * C i ^ 3 * |b - a| ^ 3)) fun t ht ↦ ?_).trans_eq (by ring)
  rw [norm_mul]
  refine mul_le_mul (hR i t ht) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hR i t ht))
  rw [((hF a).conjTranspose.mul (hF b)).density_gaugeTransform_zero (hU i) ht.1,
    Real.norm_eq_abs, abs_mul, abs_of_neg (by norm_num : -(1 / 3 : ℝ) < 0), neg_neg]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (g := fun _ ↦ (n : ℝ) ^ 3 * (C i * |b - a|) ^ 3) fun π _ ↦ ?_))
      (by norm_num)).trans_eq ?_
  · rw [abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.units_natAbs, Nat.cast_one, Int.cast_one,
      one_mul]
    exact abs_re_trace_mul_mul_le (mul_nonneg (hC0 i) (abs_nonneg _)) (hC i t ht a ha b hb _)
      (hC i t ht a ha b hb _) (hC i t ht a ha b hb _)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      Nat.factorial]
    norm_num
    ring

/-- **Homotopy invariance**: the ends of a smooth family of gauge transformations give pure
gauge connections of one invariant. -/
theorem chernSimons_eq_of_family (h3 : finrank ℝ E = 3)
    (hF : ∀ s, IsGaugeTransformation I (F s))
    (hsm : ∀ i j, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × M ↦ F q.1 q.2 i j)
    {a b : ℝ} (ha : IsChernSimonsInvariant o (gaugeTransform (F 0) (0 : MatrixOneForm I M n)) a)
    (hb : IsChernSimonsInvariant o (gaugeTransform (F 1) (0 : MatrixOneForm I M n)) b) :
    a = b := by
  obtain ⟨C, hC⟩ := exists_abs_chernSimons_le hF hsm ha
  have hex : ∀ g : M → Matrix (Fin n) (Fin n) ℂ, IsGaugeTransformation I g →
      ∃ d, IsChernSimonsInvariant o (gaugeTransform g (0 : MatrixOneForm I M n)) d := fun g hg ↦
    (existsUnique_isChernSimonsInvariant o h3 ha.1
      (hg.isSUConnection_gaugeTransform isSUConnection_zero)).exists
  have key : ∀ N : ℕ, 0 < N → |b - a| ≤ C / (N : ℝ) ^ 2 := fun N hN ↦ by
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    set s : ℕ → ℝ := fun k ↦ (k : ℝ) / N
    have hs : ∀ k ≤ N, s k ∈ Icc (0 : ℝ) 1 := fun k hk ↦
      ⟨by positivity, (div_le_one hN').2 (Nat.cast_le.2 hk)⟩
    choose v hv using fun k ↦ hex (F (s k)) (hF _)
    have hv0 : v 0 = a := by
      refine (hv 0).unique ?_
      convert ha using 4
      simp [s]
    have hvN : v N = b := by
      refine (hv N).unique ?_
      convert hb using 4
      simp [s, hN'.ne']
    have step : ∀ k < N, |v (k + 1) - v k| ≤ C / (N : ℝ) ^ 3 := fun k hk ↦ by
      obtain ⟨d, hd⟩ := hex _ ((hF (s k)).conjTranspose.mul (hF (s (k + 1))))
      have h := isChernSimonsInvariant_mul (hF (s k))
        ((hF (s k)).conjTranspose.mul (hF (s (k + 1)))) (hv k) hd
      rw [show (fun x ↦ F (s k) x * ((F (s k) x)ᴴ * F (s (k + 1)) x)) = F (s (k + 1)) from
        funext fun x ↦ by rw [← mul_assoc, (hF _).mul_conjTranspose, one_mul]] at h
      rw [(hv (k + 1)).unique h, add_sub_cancel_left]
      refine (hC _ (hs k hk.le) _ (hs (k + 1) hk) d hd).trans_eq ?_
      rw [show s (k + 1) - s k = 1 / N by simp [s]; ring, abs_of_pos (by positivity)]
      ring
    rw [← hvN, ← hv0, ← Finset.sum_range_sub v N]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k hk ↦ step k (Finset.mem_range.1 hk))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  by_contra hne
  have h0 : 0 < |b - a| := abs_pos.2 (sub_ne_zero.2 fun e ↦ hne e.symm)
  obtain ⟨N, hN⟩ := exists_nat_gt (|C| / |b - a|)
  rw [div_lt_iff₀ h0] at hN
  have h1 : (1 : ℝ) ≤ (N + 1 : ℕ) := Nat.one_le_cast.2 N.succ_pos
  have h2 := key (N + 1) N.succ_pos
  rw [le_div_iff₀ (by positivity)] at h2
  push_cast at h1 h2
  nlinarith [le_abs_self C, mul_nonneg h0.le (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2 + N)]

end IsGaugeTransformation

end Canon

end
