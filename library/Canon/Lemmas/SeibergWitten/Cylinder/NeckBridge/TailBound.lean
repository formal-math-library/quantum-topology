/-
Integrals over the tail of an end from the energy in its coordinates.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.End

/-!
# Tails of ends

A field on a region flat up to rotation is a combination, with the direction as coefficients, of
its reading in the turned frame, so it and its derivatives along the frame are bounded by the
energy density of the reading once the derivative of the direction is bounded, with a universal
factor.  The part of the end beyond a depth is covered by the images of the
pieces of length two of a period, so geometrically small energies on them give a small square
integral over that part.

## Main results

* `SeibergWitten.Cylinder.exists_sq_le_energyDensity`: the pointwise bounds.
* `SeibergWitten.Cylinder.IsRotatedFlatRegion.setLIntegral_tail_le`: the tail.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix ENNReal
open Set Filter Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- A vector is a combination, with coefficients those of a horizontal unit vector, of fixed
linear maps of its turn. -/
private theorem exists_unturn : ∃ L₀ L₁ L₂ : C₇ →L[ℝ] C₇, ∀ n : Fin 3 → ℝ, n 2 = 0 →
    ∑ i, n i ^ 2 = 1 → ∀ w : C₇,
      w = n 0 • L₀ (rotQ (axisTurn n) w.1, axisTurn n *ᵥ w.2) +
        n 1 • L₁ (rotQ (axisTurn n) w.1, axisTurn n *ᵥ w.2) +
        L₂ (rotQ (axisTurn n) w.1, axisTurn n *ᵥ w.2) := by
  refine ⟨LinearMap.toContinuousLinearMap
      { toFun := fun w => (imQ ![w.1.imI, w.1.imJ, 0], ![w.2 0, w.2 1, 0])
        map_add' := fun v w => ?_, map_smul' := fun c w => ?_ },
    LinearMap.toContinuousLinearMap
      { toFun := fun w => (imQ ![-w.1.imJ, w.1.imI, 0], ![-w.2 1, w.2 0, 0])
        map_add' := fun v w => ?_, map_smul' := fun c w => ?_ },
    LinearMap.toContinuousLinearMap
      { toFun := fun w => ((w.1.re : ℍ[ℝ]) + imQ ![0, 0, w.1.imK], ![0, 0, w.2 2])
        map_add' := fun v w => ?_, map_smul' := fun c w => ?_ }, fun n h2 h1 w => ?_⟩
  case refine_7 =>
    rw [Fin.sum_univ_three, h2] at h1
    refine Prod.ext ?_ (funext fun i => ?_)
    · ext <;> simp [rotQ, axisTurn, imVec, Matrix.mulVec, dotProduct, imQ_re, imQ_imI, imQ_imJ,
        imQ_imK, Fin.sum_univ_three]
      · linear_combination -w.1.imI * h1
      · linear_combination -w.1.imJ * h1
    · fin_cases i <;> simp [axisTurn, dotProduct, Fin.sum_univ_three]
      · linear_combination -w.2 0 * h1
      · linear_combination -w.2 1 * h1
  all_goals
    refine Prod.ext ?_ (funext fun i => ?_)
    · ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      all_goals ring
    · fin_cases i <;> simp
      all_goals ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M}

/-- The reading of a difference. -/
theorem flatReading_sub (p q : M → C₇) (x : M) :
    flatReading he u (fun z => p z - q z) x = flatReading he u p x - flatReading he u q x := by
  refine Prod.ext ?_ ?_
  swap
  · simp only [flatReading, Prod.snd_sub]
    exact Matrix.mulVec_sub _ _ _
  simp only [flatReading, Prod.fst_sub]
  rw [sub_eq_add_neg, ← neg_one_smul ℝ (q x).1, rotQ_add, rotQ_smul, neg_one_smul, ← sub_eq_add_neg]

/-- **A field and its derivatives are bounded by the energy density of its reading.** -/
theorem exists_sq_le_energyDensity (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : Fin 3 → (x : M) → TangentSpace I x)
      (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (U : Set M) (K : ℝ),
    0 ≤ K →
    ∀ (O : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → M), IsOpen O →
    ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) I ∞ Φ O → IsRotatedFlatRegion he u U → MapsTo Φ O U →
    (∀ y ∈ O, ∀ k,
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) = flatField he u k (Φ y)) →
    ∀ p : M → C₇, ∀ y ∈ O,
      (∀ k, ‖fderiv ℝ (fun z => direction he u (Φ z)) y (Pi.single k 1)‖ ≤ K) →
      MDifferentiableAt I 𝓘(ℝ, C₇) p (Φ y) →
      DifferentiableAt ℝ (fun z => flatReading he u p (Φ z)) y →
      ‖p (Φ y)‖ ^ 2 ≤ C * (1 + K) ^ 2 *
          energyDensity (fun z => flatReading he u p (Φ z)) y ∧
        ∀ i, ‖frameDeriv e i p (Φ y)‖ ^ 2 ≤ C * (1 + K) ^ 2 *
          energyDensity (fun z => flatReading he u p (Φ z)) y := by
  obtain ⟨L₀, L₁, L₂, hL⟩ := exists_unturn
  set S := ‖L₀‖ + ‖L₁‖ + ‖L₂‖
  refine ⟨36 * S ^ 2, by positivity, fun e he u U K hK O Φ hO hΦ h hΦU hΦd p y hy hn hp hW => ?_⟩
  set W := fun z => flatReading he u p (Φ z)
  set n := fun z => direction he u (Φ z)
  set x := Φ y
  have hx : x ∈ U := hΦU hy
  have hnd : DifferentiableAt ℝ n y :=
    (contMDiffAt_iff_contDiffAt.1 (((h.contMDiffOn_direction.comp hΦ hΦU).contMDiffAt
      (hO.mem_nhds hy)))).differentiableAt (by simp)
  have hn1 : ∀ j, |n y j| ≤ 1 := fun j => (sq_le_one_iff_abs_le_one _).1
    ((Finset.single_le_sum (f := fun i => n y i ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ j)).trans (h.sum_direction_sq x hx).le)
  have hrep : ∀ z ∈ O, p (Φ z) = n z 0 • L₀ (W z) + n z 1 • L₁ (W z) + L₂ (W z) := fun z hz =>
    hL _ (h.direction_two _ (hΦU hz)) (h.sum_direction_sq _ (hΦU hz)) (p (Φ z))
  set N := ‖W y‖ + ∑ k, ‖fderiv ℝ W y (Pi.single k 1)‖
  have hN : N ^ 2 ≤ 4 * energyDensity W y := by
    have h0 := norm_sq_le_pairing (W y)
    have hk := fun k => norm_sq_le_pairing (fderiv ℝ W y (Pi.single k 1))
    simp only [N, energyDensity, Fin.sum_univ_three]
    nlinarith [hk 0, hk 1, hk 2, sq_nonneg (‖W y‖ - ‖fderiv ℝ W y (Pi.single 0 1)‖),
      sq_nonneg (‖W y‖ - ‖fderiv ℝ W y (Pi.single 1 1)‖),
      sq_nonneg (‖W y‖ - ‖fderiv ℝ W y (Pi.single 2 1)‖),
      sq_nonneg (‖fderiv ℝ W y (Pi.single 0 1)‖ - ‖fderiv ℝ W y (Pi.single 1 1)‖),
      sq_nonneg (‖fderiv ℝ W y (Pi.single 0 1)‖ - ‖fderiv ℝ W y (Pi.single 2 1)‖),
      sq_nonneg (‖fderiv ℝ W y (Pi.single 1 1)‖ - ‖fderiv ℝ W y (Pi.single 2 1)‖)]
  have hWN : ‖W y‖ ≤ N := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hS : 0 ≤ S := by positivity
  have hN0 : 0 ≤ N := by positivity
  have hcomb : ∀ (a b : ℝ) (v : C₇), |a| ≤ 1 → |b| ≤ 1 →
      ‖a • L₀ v + b • L₁ v + L₂ v‖ ≤ S * ‖v‖ := fun a b v ha hb => by
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul, add_mul]
    exact add_le_add (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) ha).trans (L₀.le_opNorm v))
      ((mul_le_of_le_one_left (norm_nonneg _) hb).trans (L₁.le_opNorm v))) (L₂.le_opNorm v)
  have hfin : ∀ t : ℝ, 0 ≤ t → t ≤ 3 * ((1 + K) * (S * N)) →
      t ^ 2 ≤ 36 * S ^ 2 * (1 + K) ^ 2 * energyDensity W y := fun t ht htle =>
    (pow_le_pow_left₀ ht htle 2).trans (le_of_le_of_eq
      ((le_of_eq (by ring : (3 * ((1 + K) * (S * N))) ^ 2 = 9 * S ^ 2 * (1 + K) ^ 2 * N ^ 2)).trans
        (mul_le_mul_of_nonneg_left hN (by positivity))) (by ring))
  refine ⟨hfin _ (norm_nonneg _) ?_, fun i => hfin _ (norm_nonneg _) ?_⟩
  · rw [hrep y hy]
    refine ((hcomb _ _ _ (hn1 0) (hn1 1)).trans (mul_le_mul_of_nonneg_left hWN hS)).trans ?_
    nlinarith [mul_nonneg hS hN0, mul_nonneg hK (mul_nonneg hS hN0)]
  have hev : (fun z => p (Φ z)) =ᶠ[𝓝 y] fun z => n z 0 • L₀ (W z) + n z 1 • L₁ (W z) + L₂ (W z) :=
    eventually_of_mem (hO.mem_nhds hy) hrep
  have hnj : ∀ j, HasFDerivAt (fun z => n z j)
      ((ContinuousLinearMap.proj j).comp (fderiv ℝ n y)) y := fun j =>
    (hasFDerivAt_pi'.1 hnd.hasFDerivAt) j
  have hd : ∀ k, ‖fderiv ℝ (fun z => p (Φ z)) y (Pi.single k 1)‖ ≤ (1 + K) * (S * N) := fun k => by
    have hD : HasFDerivAt (fun z => n z 0 • L₀ (W z) + n z 1 • L₁ (W z) + L₂ (W z)) _ y :=
      (((hnj 0).smul (L₀.hasFDerivAt.comp y hW.hasFDerivAt)).fun_add
        ((hnj 1).smul (L₁.hasFDerivAt.comp y hW.hasFDerivAt))).fun_add
          (L₂.hasFDerivAt.comp y hW.hasFDerivAt)
    rw [hev.fderiv_eq, hD.fderiv]
    set v := fderiv ℝ W y (Pi.single k 1)
    set c := fderiv ℝ n y (Pi.single k 1)
    have hv : ‖v‖ ≤ N := (Finset.single_le_sum (f := fun k => ‖fderiv ℝ W y (Pi.single k 1)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ k)).trans
        (le_add_of_nonneg_left (norm_nonneg _))
    have hc : ∀ j, |c j| ≤ K := fun j =>
      ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm c j)).trans (hn k)
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Function.comp_apply]
    calc _ = ‖(n y 0 • L₀ v + n y 1 • L₁ v + L₂ v) + (c 0 • L₀ (W y) + c 1 • L₁ (W y))‖ := by
          congr 1; abel
      _ ≤ S * ‖v‖ + (K * (‖L₀‖ * ‖W y‖) + K * (‖L₁‖ * ‖W y‖)) := by
          refine (norm_add_le _ _).trans (add_le_add (hcomb _ _ _ (hn1 0) (hn1 1))
            ((norm_add_le _ _).trans ?_))
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact add_le_add (mul_le_mul (hc 0) (L₀.le_opNorm _) (norm_nonneg _) hK)
            (mul_le_mul (hc 1) (L₁.le_opNorm _) (norm_nonneg _) hK)
      _ ≤ (1 + K) * (S * N) := by
          nlinarith [mul_le_mul_of_nonneg_left hv hS, mul_le_mul_of_nonneg_left hWN (mul_nonneg hK
            (add_nonneg (norm_nonneg L₀) (norm_nonneg L₁))), mul_nonneg (mul_nonneg hK
            (norm_nonneg L₂)) hN0]
  obtain ⟨hA, -⟩ := axisTurn_orthogonal (h.direction_two x hx) (h.sum_direction_sq x hx)
  set A := axisTurn (direction he u x)
  have hA1 : ∀ k, |A k i| ≤ 1 := fun k => by
    have := congrFun (congrFun hA k) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at this
    refine (sq_le_one_iff_abs_le_one _).1 (le_of_le_of_eq ?_ this)
    rw [pow_two]
    exact Finset.single_le_sum (f := fun j => A k j * A k j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  have hei : e i x = ∑ k, A k i • flatField he u k x := by
    simp only [flatField, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    have h2 : Aᵀ * A = 1 := mul_eq_one_comm.1 hA
    have : ∀ j, ∑ k, A k i * A k j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun j => by
      rw [← h2]; rfl
    rw [Finset.sum_congr rfl fun j _ => congrArg (fun t => t • e j x) (this j)]
    simp [Matrix.one_apply]
  have hfd : ∀ k, fderiv ℝ (fun z => p (Φ z)) y (Pi.single k 1) =
      mfderiv I 𝓘(ℝ, C₇) p x (flatField he u k x) := fun k => by
    rw [← mfderiv_eq_fderiv, show (fun z => p (Φ z)) = p ∘ Φ from rfl,
      mfderiv_comp y hp ((hΦ.contMDiffAt (hO.mem_nhds hy)).mdifferentiableAt (by simp))]
    exact congrArg (mfderiv I 𝓘(ℝ, C₇) p x) (hΦd y hy k)
  calc ‖frameDeriv e i p x‖ = ‖∑ k, A k i • fderiv ℝ (fun z => p (Φ z)) y (Pi.single k 1)‖ := by
        unfold frameDeriv
        rw [hei, map_sum]
        refine congrArg (‖·‖) (Finset.sum_congr rfl fun k _ => ?_)
        rw [hfd k]
        exact map_smul _ _ _
    _ ≤ ∑ _k : Fin 3, (1 + K) * (S * N) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hA1 k)).trans (hd k))
    _ = 3 * ((1 + K) * (S * N)) := by simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [T2Space M]

/-- **The tail of an end**: the part of the end beyond `a` is covered by the images of the
pieces of length two of a period, so a function whose integrals over them in coordinates are
geometrically small has small integral over it. -/
theorem IsRotatedFlatRegion.setLIntegral_tail_le (h : IsRotatedFlatRegion he u U)
    {Φ : (Fin 3 → ℝ) → M} (hΦ : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) I ∞ Φ {y | 0 < y 2})
    (hΦU : MapsTo Φ {y | 0 < y 2} U)
    (hΦd : ∀ y : Fin 3 → ℝ, 0 < y 2 → ∀ k,
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) = flatField he u k (Φ y))
    (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (hA : ∀ y, A y 2 = y 2)
    (hper : ∀ (k : ℤ × ℤ) (y : Fin 3 → ℝ), 0 < y 2 → Φ (y + A ![(k.1 : ℝ), k.2, 0]) = Φ y)
    {N : ℕ} (hinj : ∀ y z : Fin 3 → ℝ, 0 < y 2 → 0 < z 2 → Φ y = Φ z →
      |(z - y) 0| * N ≤ 1 → |(z - y) 1| * N ≤ 1 → z = y)
    {a : ℝ} (ha : 0 < a) {g : M → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in Φ '' {y | a ≤ y 2}, g x ∂frameVolume e ≤
      ∑' m : ℕ, ENNReal.ofReal |(A : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det| *
        ∫⁻ y in neckBox (a + 2 * m) (a + 2 * m + 2), g (Φ (A y)) := by
  set O : Set (Fin 3 → ℝ) := {y | 0 < y 2}
  have hO : IsOpen O := isOpen_lt continuous_const (continuous_apply 2)
  have hcov : Φ '' {y | a ≤ y 2} ⊆
      ⋃ m : ℕ, Φ '' (A '' neckBox (a + 2 * m) (a + 2 * m + 2)) := by
    rintro _ ⟨y, hy, rfl⟩
    set s := A.symm y
    set s' : Fin 3 → ℝ := ![Int.fract (s 0), Int.fract (s 1), s 2] with hs'
    have hs : s' = s + ![((-⌊s 0⌋ : ℤ) : ℝ), (-⌊s 1⌋ : ℤ), 0] := by
      funext j
      fin_cases j <;> simp [hs', Int.fract, sub_eq_add_neg]
    have h2 : s 2 = y 2 := by rw [← hA s]; simp [s]
    refine mem_iUnion.2 ⟨⌊(y 2 - a) / 2⌋₊, A s', ⟨s', mem_neckBox.2 ⟨?_, ?_, ?_⟩, rfl⟩, ?_⟩
    · exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    · exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    · have h1 := Nat.floor_le (show 0 ≤ (y 2 - a) / 2 by
        linarith [show a ≤ y 2 from hy])
      have h3 := Nat.lt_floor_add_one ((y 2 - a) / 2)
      rw [show s' 2 = s 2 from rfl, h2]
      constructor <;> linarith
    · rw [hs, map_add, show A s = y from A.apply_symm_apply y]
      exact hper (-⌊s 0⌋, -⌊s 1⌋) y (ha.trans_le hy)
  refine (lintegral_mono_set hcov).trans ((lintegral_iUnion_le _ _).trans
    (ENNReal.tsum_le_tsum fun m => ?_))
  set S := neckBox (a + 2 * m) (a + 2 * m + 2)
  have hSO : A '' S ⊆ O := by
    rintro _ ⟨y, hy, rfl⟩
    show 0 < A y 2
    rw [hA]
    linarith [(mem_neckBox.1 hy).2.2.1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hSc : IsCompact (A '' S) := isCompact_Icc.image A.continuous
  obtain ⟨R, hR⟩ := hSc.isBounded.exists_norm_le
  obtain ⟨P, hP, hBP, hPi⟩ := exists_injOn_cover (Φ := Φ) (B := A '' S) (k := ⌈2 * R * N⌉₊)
    (fun y hy z hz => hinj y z (hSO hy) (hSO hz)) (p := -R) (q := -R) fun y hy => by
      have := fun j => abs_le.1 ((Real.norm_eq_abs _).symm.trans_le
        ((norm_le_pi_norm y j).trans (hR y hy)))
      exact ⟨⟨by linarith [(this 0).1], le_trans (mul_le_mul_of_nonneg_right
          (by linarith [(this 0).2]) (Nat.cast_nonneg N)) (Nat.le_ceil _)⟩,
        by linarith [(this 1).1], le_trans (mul_le_mul_of_nonneg_right
          (by linarith [(this 1).2]) (Nat.cast_nonneg N)) (Nat.le_ceil _)⟩
  obtain ⟨Am, hAm, hAmf⟩ := h.exists_matrix_flatField
  have hle := frameVolume_restrict_image_le_map he hO
    (fun y hy => (hΦ.contMDiffAt (hO.mem_nhds hy)).mdifferentiableAt (by simp)) hAm
    (fun y hy i => (hΦd y hy i).trans (hAmf _ (hΦU hy) i)) hSc.measurableSet hSO hP hBP hPi
  refine (lintegral_mono' hle le_rfl).trans ?_
  rw [lintegral_map' hg.aemeasurable ((hΦ.continuousOn.mono hSO).aemeasurable hSc.measurableSet),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (show MeasurableSet S from measurableSet_Icc)
      (fun y _ => A.hasFDerivAt.hasFDerivWithinAt) A.injective.injOn,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end SeibergWitten.Cylinder
