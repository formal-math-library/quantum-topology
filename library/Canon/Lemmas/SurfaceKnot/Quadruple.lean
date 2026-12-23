/-
The rays of the four triple lines through a quadruple point.
-/
import Canon.Lemmas.SurfaceKnot.TripleLine
import Canon.Lemmas.SurfaceKnot.SheetSide

/-!
# Quadruple points

Near a quadruple point that is passed at non-zero speed, a point on three of the four sheets at a
time other than that of the quadruple point lies on a known side of the omitted sheet, and the
signs of the four triple points alternate up to these sides and a common sign.

## Main results

* `SurfaceKnot.Family.IsGenericAt.exists_raySide`: the sides and the signs.
-/

noncomputable section

open scoped RealInnerProductSpace
open Set Filter Topology

namespace SurfaceKnot

/-- The alternating sum of four vectors of three-space weighted by the determinants of the other
three vanishes. -/
theorem sum_det₃_smul (n : Fin 4 → E3) :
    ∑ k : Fin 4, ((-1) ^ (k : ℕ) *
      det₃ (n (k.succAbove 0)) (n (k.succAbove 1)) (n (k.succAbove 2))) • n k = 0 := by
  ext i
  simp only [Fin.sum_univ_four, det₃, Matrix.det_fin_three, PiLp.add_apply, PiLp.smul_apply,
    PiLp.zero_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul]
  simp only [show (0 : Fin 4).succAbove 0 = 1 from rfl, show (0 : Fin 4).succAbove 1 = 2 from rfl,
    show (0 : Fin 4).succAbove 2 = 3 from rfl, show (1 : Fin 4).succAbove 0 = 0 from rfl,
    show (1 : Fin 4).succAbove 1 = 2 from rfl, show (1 : Fin 4).succAbove 2 = 3 from rfl,
    show (2 : Fin 4).succAbove 0 = 0 from rfl, show (2 : Fin 4).succAbove 1 = 1 from rfl,
    show (2 : Fin 4).succAbove 2 = 3 from rfl, show (3 : Fin 4).succAbove 0 = 0 from rfl,
    show (3 : Fin 4).succAbove 1 = 1 from rfl, show (3 : Fin 4).succAbove 2 = 2 from rfl,
    show ((0 : Fin 4) : ℕ) = 0 from rfl, show ((1 : Fin 4) : ℕ) = 1 from rfl,
    show ((2 : Fin 4) : ℕ) = 2 from rfl, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  fin_cases i <;> simp <;> ring

/-- Where all but one of finitely many functions of the time and a point vanish, the last one has
a known sign, if a combination of their derivatives is a multiple of the time and the others fix
the point. -/
theorem eventually_mul_pos_of_forall_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {f : ι → ℝ × E → ℝ} {D : ι → ℝ × E →L[ℝ] ℝ}
    {q₀ : ℝ × E} (hf : ∀ i, HasFDerivAt (f i) (D i) q₀) (h₀ : ∀ i, f i q₀ = 0) {μ : ι → ℝ} {Δ : ℝ}
    (hsum : ∀ v, ∑ i, μ i * D i v = v.1 * Δ) (hΔ : Δ ≠ 0) {k : ι}
    (hinj : ∀ η, (∀ j, j ≠ k → D j (0, η) = 0) → η = 0) :
    ∀ᶠ q in 𝓝 q₀, (∀ j, j ≠ k → f j q = 0) → q.1 ≠ q₀.1 →
      0 < (q.1 - q₀.1) * Δ * (μ k * f k q) := by
  classical
  let L : E →L[ℝ] ι → ℝ := ContinuousLinearMap.pi fun j =>
    if j = k then 0 else (D j).comp (ContinuousLinearMap.inr ℝ ℝ E)
  obtain ⟨K, -, hK⟩ := L.injective_iff_antilipschitz.1 ((injective_iff_map_eq_zero L).2 fun η hη =>
    hinj η fun j hj => by simpa [L, hj] using congr_fun hη j)
  set B := ∑ i, |D i (1, 0)| with hB
  set W := 2 * (K : ℝ) * B + 2 with hW
  set C := ∑ i, |μ i| with hC
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hε1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, (K : ℝ) * ε ≤ 1 / 2 :=
    nhdsWithin_le_nhds ((((continuous_const (y := (K : ℝ))).mul continuous_id).tendsto' 0 0
      (by simp)).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
  have hε2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, C * ε * W < |Δ| :=
    nhdsWithin_le_nhds (((((continuous_const (y := C)).mul continuous_id).mul
      (continuous_const (y := W))).tendsto' 0 0 (by simp)).eventually_lt_const (abs_pos.2 hΔ))
  obtain ⟨ε, ⟨hεK, hεW⟩, hε' : 0 < ε⟩ := ((hε1.and hε2).and eventually_mem_nhdsWithin).exists
  have hε : 0 < ε := hε'
  have hrem : ∀ i, ∀ᶠ q in 𝓝 q₀, |f i q - D i (q - q₀)| ≤ ε * ‖q - q₀‖ := fun i =>
    ((hf i).isLittleO.def hε).mono fun q hq => by simpa [h₀ i] using hq
  filter_upwards [eventually_all.2 hrem] with q hq hzero hne
  obtain ⟨τ, η, hv⟩ : ∃ τ η, q - q₀ = (τ, η) := ⟨_, _, rfl⟩
  have hτe : q.1 - q₀.1 = τ := congrArg Prod.fst hv
  have hτ : 0 < |τ| := abs_pos.2 (hτe ▸ sub_ne_zero.2 hne)
  rw [hv] at hq
  have hN : ‖(τ, η)‖ ≤ |τ| + ‖η‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have hsplit : ∀ j, D j (τ, η) = τ * D j (1, 0) + D j (0, η) := fun j => by
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    simp
  have hL : ‖L η‖ ≤ B * |τ| + ε * ‖(τ, η)‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    rcases eq_or_ne j k with rfl | hj
    · simp [L]; positivity
    · have h2 := hq j
      rw [hzero j hj, zero_sub, abs_neg, hsplit] at h2
      have h3 : |τ * D j (1, 0)| ≤ B * |τ| := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => |D i (1, 0)|)
          (fun i _ => abs_nonneg _) (Finset.mem_univ j)) (abs_nonneg _)
      have h4 := abs_sub (τ * D j (1, 0) + D j (0, η)) (τ * D j (1, 0))
      rw [add_sub_cancel_left] at h4
      simp only [L, ContinuousLinearMap.pi_apply, if_neg hj, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, Real.norm_eq_abs]
      linarith
  have hη : ‖η‖ ≤ K * ‖L η‖ := by simpa using hK.le_mul_dist η 0
  have hη' : ‖η‖ ≤ (W - 1) * |τ| := by
    have h1 := hη.trans (mul_le_mul_of_nonneg_left hL K.2)
    have h2 : (K : ℝ) * ε * ‖(τ, η)‖ ≤ 1 / 2 * (|τ| + ‖η‖) :=
      mul_le_mul hεK hN (norm_nonneg _) (by norm_num)
    rw [hW]
    nlinarith
  have hmain : |μ k * f k q - τ * Δ| < |τ * Δ| := by
    have h1 : μ k * f k q = ∑ i, μ i * f i q :=
      (Finset.sum_eq_single (f := fun i => μ i * f i q) k
        (fun j _ hj => by simp [hzero j hj]) (by simp)).symm
    have h2 : τ * Δ = ∑ i, μ i * D i (τ, η) := (hsum (τ, η)).symm
    rw [h1, abs_mul τ Δ]
    conv_lhs => rw [h2, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt
      ((Finset.sum_le_sum (g := fun i => |μ i| * (ε * (W * |τ|))) fun i _ => ?_).trans_lt ?_)
    · rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left ((hq i).trans (mul_le_mul_of_nonneg_left
        (hN.trans (by linarith)) hε.le)) (abs_nonneg _)
    · rw [← Finset.sum_mul, show C * (ε * (W * |τ|)) = |τ| * (C * ε * W) by ring]
      exact mul_lt_mul_of_pos_left hεW hτ
  rw [hτe]
  have h1 := sq_lt_sq.2 hmain
  nlinarith [sq_nonneg (μ k * f k q)]

namespace Family

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} {e : Family A} {t : ℝ} {d : M}

/-- A vector orthogonal to the normal of an immersed point is a projected tangent vector. -/
theorem exists_shadowDeriv_eq (hd : e.IsImmersedAt t d) {η : E3}
    (h : ⟪e.normal t d, η⟫ = 0) : ∃ z, e.shadowDeriv t d z = η := by
  obtain ⟨Φ, hΦ⟩ := e.sheetMap_equiv hd
  have h1 := hΦ (Φ.symm (0, η))
  rw [Φ.apply_symm_apply] at h1
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
  simp only at h2 h3
  rw [← h2] at h3
  have hD : ∀ w, fderiv ℝ (e.chartShadow d) (t, A.chart d d) (0, w) = e.shadowDeriv t d w :=
    fun w => by rw [e.shadowDeriv_eq]; rfl
  rw [hD] at h3
  have h4 := congrArg (fun v => ⟪e.normal t d, v⟫) h3
  simp only [inner_add_right, real_inner_smul_right, inner_normal_shadowDeriv, h, zero_add] at h4
  rw [(mul_eq_zero.1 h4.symm).resolve_right (real_inner_self_pos.2
    ((e.isImmersedAt_iff t d).1 hd)).ne', zero_smul, add_zero] at h3
  exact ⟨_, h3.symm⟩

/-- The sheet moves with the velocity of its point. -/
theorem SheetData.deriv_velocity (S : e.SheetData t d) {D : ℝ × E3 →L[ℝ] ℝ}
    (hD : HasStrictFDerivAt S.side D (t, e.shadow t d)) : D (1, e.shadowVelocity t d) = 0 := by
  have hv : HasDerivAt (fun τ => e.shadow τ d) (e.shadowVelocity t d) t := by
    have h := ((e.hasStrictFDerivAt_chartShadow (p := (t, A.chart d d))
      ((A.chart d).map_source (A.mem_source d))).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (A.chart d d)))
    exact DifferentiableAt.hasDerivAt ((h.congr_of_eventuallyEq (.of_forall fun s => by
      simp [chartShadow, chartMap, shadow,
        (A.chart d).left_inv (A.mem_source d)])).differentiableAt)
  have h1 : HasDerivAt (fun τ => S.side (τ, e.shadow τ d)) (D (1, e.shadowVelocity t d)) t :=
    hD.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hv)
  have h2 : (fun τ => S.side (τ, e.shadow τ d)) =ᶠ[𝓝 t] fun _ => 0 :=
    ((continuous_id.prodMk continuous_const).tendsto' t (t, d) rfl).eventually
      (S.eventually_point.mono fun p hp => hp.2.1)
  exact h1.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h2)

/-- **The sides and signs at a quadruple point.** -/
theorem IsGenericAt.exists_raySide (hgen : e.IsGenericAt t) {s : Fin 4 → M}
    (hs : e.IsMultiple t s) (himm : ∀ i, e.IsImmersedAt t (s i)) :
    ∃ κ : ℤ, ∃ a : Fin 4 → Bool,
      (∀ k : Fin 4, e.tripleSign t (s ∘ k.succAbove) =
        κ * ((-1) ^ (k : ℕ) * if a k then 1 else -1)) ∧
      ∀ᶠ q in 𝓝 (t, e.shadow t (s 0)), ∀ k,
        (∀ j, j ≠ k → (e.sheetData t (himm j)).side q = 0) → q.1 ≠ t →
          decide (0 < (e.sheetData t (himm k)).side q) = if t < q.1 then a k else !a k := by
  set x₀ := e.shadow t (s 0)
  set n := fun i => e.normal t (s i) with hn
  have hder : ∀ i, ∃ (D : ℝ × E3 →L[ℝ] ℝ) (c : ℝ), 0 < c ∧
      HasStrictFDerivAt (e.sheetData t (himm i)).side D (t, x₀) ∧
      (∀ η, D (0, η) = c * ⟪n i, η⟫) ∧ D (1, e.shadowVelocity t (s i)) = 0 := fun i => by
    obtain ⟨D, c, hc, hD, hDη⟩ := (e.sheetData t (himm i)).side_deriv
    exact ⟨D, c, hc, (show x₀ = e.shadow t (s i) from hs.2 0 i) ▸ hD, hDη, SheetData.deriv_velocity _ hD⟩
  choose D c hc hD hDη hDv using hder
  have hsplit : ∀ i (v : ℝ × E3), D i v = v.1 * D i (1, 0) + c i * ⟪n i, v.2⟫ := fun i v => by
    have e1 : v = v.1 • ((1 : ℝ), (0 : E3)) + ((0 : ℝ), v.2) := by ext <;> simp
    conv_lhs => rw [e1, map_add, map_smul, hDη]
    rfl
  set T := fun k : Fin 4 => det₃ (n (k.succAbove 0)) (n (k.succAbove 1)) (n (k.succAbove 2))
  have hT : ∀ k, T k ≠ 0 := by
    intro k
    have hperm : ∀ a : Fin 3 → Fin 4, Function.Injective a →
        det₃ (n (a 0)) (n (a 1)) (n (a 2)) ≠ 0 := fun a ha => by
      obtain ⟨b, -, hb⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne
        (Finset.subset_univ (Finset.image a Finset.univ)) fun h => by
          simpa [Finset.card_image_of_injective _ ha] using congrArg Finset.card h)
      have hb' : ∀ i, a i ≠ b := fun i h => hb (Finset.mem_image.2 ⟨i, Finset.mem_univ _, h⟩)
      exact hgen.quadruple_triple (s ∘ Fin.snoc a b) ⟨hs.1.comp (Fin.snoc_injective_iff.2
        ⟨ha, fun ⟨i, hi⟩ => hb' i hi⟩), fun i j => hs.2 _ _⟩
    exact hperm _ Fin.succAbove_right_injective
  set μ := fun k : Fin 4 => (-1) ^ (k : ℕ) * T k with hμ
  have hμ0 : ∀ k, μ k ≠ 0 := fun k => mul_ne_zero (pow_ne_zero _ (by norm_num)) (hT k)
  set Δ := ∑ k, μ k / c k * D k (1, 0) with hΔ
  have hsum : ∀ v : ℝ × E3, ∑ k, μ k / c k * D k v = v.1 * Δ := fun v => by
    have hlin : ∑ k, μ k * ⟪n k, v.2⟫ = 0 := by
      have := congrArg (fun u => ⟪u, v.2⟫) (sum_det₃_smul n)
      simpa [sum_inner, real_inner_smul_left, hμ, T] using this
    rw [hΔ, Finset.mul_sum, ← add_zero (∑ k, v.1 * (μ k / c k * D k (1, 0))), ← hlin,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := (hc k).ne'
    rw [hsplit k v]
    field_simp
  have hnspan : ∀ k η, (∀ j, j ≠ k → ⟪n j, η⟫ = 0) → η = 0 := fun k η hη =>
    eq_zero_of_inner_eq_zero (hT k) (hη _ (Fin.succAbove_ne k 0))
      (hη _ (Fin.succAbove_ne k 1)) (hη _ (Fin.succAbove_ne k 2))
  have hΔ0 : Δ ≠ 0 := by
    intro h0
    let L : E3 →ₗ[ℝ] Fin 3 → ℝ := LinearMap.pi fun i =>
      (innerSL ℝ (n ((0 : Fin 4).succAbove i))).toLinearMap
    have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun η hη =>
      hnspan 0 η fun j hj => by
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
        exact congr_fun hη i
    obtain ⟨η, hη⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hL
      fun i => -(D ((0 : Fin 4).succAbove i) (1, 0)) / c ((0 : Fin 4).succAbove i)
    have hz : ∀ j, D j (1, η) = 0 := by
      have hne : ∀ j, j ≠ 0 → D j (1, η) = 0 := fun j hj => by
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
        have h1 : ⟪n ((0 : Fin 4).succAbove i), η⟫ =
            -(D ((0 : Fin 4).succAbove i) (1, 0)) / c ((0 : Fin 4).succAbove i) := congr_fun hη i
        have := (hc ((0 : Fin 4).succAbove i)).ne'
        rw [hsplit, h1]
        field_simp
        ring
      intro j
      rcases eq_or_ne j 0 with rfl | hj
      · have h1 := hsum (1, η)
        rw [h0, mul_zero, Finset.sum_eq_single 0 (fun k _ hk => by rw [hne k hk, mul_zero])
          (by simp)] at h1
        exact (mul_eq_zero.1 h1).resolve_left (div_ne_zero (hμ0 0) (hc 0).ne')
      · exact hne j hj
    have hplane : ∀ i, ∃ z, e.shadowDeriv t (s i) z = η - e.shadowVelocity t (s i) := fun i =>
      exists_shadowDeriv_eq (himm i) (by
        have h1 := hDη i (η - e.shadowVelocity t (s i))
        rw [show ((0 : ℝ), η - e.shadowVelocity t (s i)) =
          (1, η) - (1, e.shadowVelocity t (s i)) by simp, map_sub, hz, hDv, sub_self] at h1
        exact (mul_eq_zero.1 h1.symm).resolve_left (hc i).ne')
    choose z hz' using hplane
    exact hgen.quadruple_speed s hs z fun i j => by rw [hz', hz', sub_add_cancel, sub_add_cancel]
  -- the signs
  refine ⟨-(SignType.sign Δ : ℤ), fun k => decide (0 < μ k * Δ), fun k => ?_, ?_⟩
  · show (SignType.sign (det₃ (n (k.succAbove 2)) (n (k.succAbove 1)) (n (k.succAbove 0))) : ℤ) = _
    rw [det₃_reverse]
    change (SignType.sign (-T k) : ℤ) = _
    rw [Left.sign_neg, SignType.coe_neg, neg_mul, neg_inj]
    have hk : (SignType.sign (μ k * Δ) : ℤ) = if 0 < μ k * Δ then 1 else -1 := by
      rcases lt_or_gt_of_ne (mul_ne_zero (hμ0 k) hΔ0) with h | h
      · simp [sign_neg h, not_lt.2 h.le]
      · simp [sign_pos h, h]
    simp only [decide_eq_true_eq]
    rw [← hk, hμ, sign_mul, sign_mul, SignType.coe_mul, SignType.coe_mul]
    have h2 : (SignType.sign Δ : ℤ) * (SignType.sign Δ : ℤ) = 1 := by
      rcases lt_or_gt_of_ne hΔ0 with h | h <;> simp [sign_neg, sign_pos, h]
    have h3 : (-1 : ℤ) ^ (k : ℕ) * (SignType.sign ((-1 : ℝ) ^ (k : ℕ)) : ℤ) = 1 := by
      rcases Nat.even_or_odd (k : ℕ) with hk | hk <;> simp [hk.neg_one_pow]
    linear_combination -(SignType.sign (T k) : ℤ) * (-1 : ℤ) ^ (k : ℕ) *
      (SignType.sign ((-1 : ℝ) ^ (k : ℕ)) : ℤ) * h2 - (SignType.sign (T k) : ℤ) * h3
  -- the sides
  refine eventually_all.2 fun k => ?_
  have h₀ : ∀ i, (e.sheetData t (himm i)).side (t, x₀) = 0 := fun i => by
    rw [show x₀ = e.shadow t (s i) from hs.2 0 i]; exact SheetData.side_self _
  filter_upwards [eventually_mul_pos_of_forall_eq_zero (μ := fun i => μ i / c i) (k := k)
    (fun i => (hD i).hasFDerivAt) h₀ hsum hΔ0 fun η hη => hnspan k η fun j hj => by
      have h1 := hη j hj
      rw [hDη] at h1
      exact (mul_eq_zero.1 h1).resolve_left (hc j).ne'] with q hq hzero hne
  have h1 := hq hzero hne
  set f := (e.sheetData t (himm k)).side q
  have h2 : 0 < (q.1 - t) * (μ k * Δ) * f := by
    have h3 : (q.1 - t) * (μ k * Δ) * f = (q.1 - t) * Δ * (μ k / c k * f) * c k := by
      have := (hc k).ne'
      field_simp
    rw [h3]
    exact mul_pos h1 (hc k)
  rcases lt_or_gt_of_ne hne with h | h <;>
    rcases lt_or_gt_of_ne (mul_ne_zero (hμ0 k) hΔ0) with h4 | h4
  · have : 0 < f := pos_of_mul_pos_right h2 (mul_pos_of_neg_of_neg (sub_neg.2 h) h4).le
    simp [h.not_gt, h4.not_gt, this]
  · have : f < 0 := neg_of_mul_pos_right h2 (mul_neg_of_neg_of_pos (sub_neg.2 h) h4).le
    simp [h.not_gt, h4, this.not_gt]
  · have : f < 0 := neg_of_mul_pos_right h2 (mul_neg_of_pos_of_neg (sub_pos.2 h) h4).le
    simp [h, h4.not_gt, this.not_gt]
  · have : 0 < f := pos_of_mul_pos_right h2 (mul_pos (sub_pos.2 h) h4).le
    simp [h, h4, this]

end Family

end SurfaceKnot
