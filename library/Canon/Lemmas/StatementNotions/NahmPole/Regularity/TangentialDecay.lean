/-
Decay from weighted masses of the derivatives along the boundary.
-/
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.NormalDerivatives
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.Polarization
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.WeightMass
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.Window

/-!
# Decay of the derivatives along the boundary

Let the derivatives of `U` along vectors of the boundary have finite mass of weight `λ`, and let
`U` have the bounds of the scaling.  At height `y` a value is, up to a high difference, a
combination of the values at `y + i S`; averaged over `S` in an interval of length `y ^ (1 + η)`
these are bounded by the mixed derivative along the boundary over the slab between them.  So all
the derivatives along the boundary are `O(y ^ σ)` for each `σ < λ`.

## Main results

* `KapustinWitten.StatementNotions.isTangentialUpTo_of_weightMass`: the decay.
-/

open MeasureTheory Set Filter Topology Finset NahmPole
open scoped ContDiff fwdDiff

noncomputable section

namespace KapustinWitten.StatementNotions

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {lam σ : ℝ} {K Ω : Set Coord}

omit [NormedSpace ℝ F] in
/-- A function bounded by a multiple of one of finite mass has finite mass. -/
theorem weightMass_ne_top_of_le {G : Type*} [NormedAddCommGroup G] (hK : MeasurableSet K)
    {v : Coord → F} {g : Coord → G} {C : ℝ} (h : ∀ z ∈ K ∩ upperPart, ‖v z‖ ≤ C * ‖g z‖)
    (hg : weightMass lam K g ≠ ⊤) : weightMass lam K v ≠ ⊤ := by
  have h1 : weightMass lam K v ≤ weightMass lam K fun z => C * ‖g z‖ :=
    weightMass_mono hK fun z hz => (h z hz).trans (le_abs_self _)
  rw [weightMass_const_mul] at h1
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) h1
  exact ne_top_of_le_ne_top hg (weightMass_mono hK fun z _ => (norm_norm _).le)

omit [NormedSpace ℝ F] in
/-- A finite sum of functions of finite mass has finite mass. -/
theorem weightMass_sum_ne_top (hK : MeasurableSet K) {ι : Type*} (t : Finset ι)
    {v : ι → Coord → F} (hc : ∀ i ∈ t, ContinuousOn (v i) (K ∩ upperPart))
    (h : ∀ i ∈ t, weightMass lam K (v i) ≠ ⊤) :
    weightMass lam K (fun z => ∑ i ∈ t, v i z) ≠ ⊤ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [weightMass]
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
      (weightMass_add_le hK (hc i (Finset.mem_insert_self _ _)) _)
    · exact ENNReal.mul_ne_top (by simp) (h i (Finset.mem_insert_self _ _))
    · exact ENNReal.mul_ne_top (by simp) (ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
        fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The derivatives along single vectors of the boundary give all those along the boundary. -/
theorem weightMass_conormalDeriv_ne_top (hΩ : IsOpen Ω) {U : Coord → F}
    (hU : ∀ z ∈ Ω ∩ upperPart, ContDiffAt ℝ ∞ U z)
    (h : ∀ w : Coord, w 3 = 0 → ∀ (j : ℕ) (K : Set Coord), IsCompact K → K ⊆ Ω →
      weightMass lam K (dirIter w j U) ≠ ⊤)
    (l : List (Fin 3)) {K : Set Coord} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    weightMass lam K (conormalDeriv (l.map Fin.castSucc) U) ≠ ⊤ := by
  induction l using List.reverseRecOn generalizing U with
  | nil => exact h 0 rfl 0 K hK hKΩ
  | append_singleton l i ih =>
    simp only [List.map_append, List.map_cons, List.map_nil, conormalDeriv_append]
    rw [show conormalDeriv [i.castSucc] U = fun z => fderiv ℝ U z (Pi.single i.castSucc 1) from
      funext (conormalDeriv_castSucc i U)]
    have hO : IsOpen (Ω ∩ upperPart) := hΩ.inter isOpen_upperPart
    refine ih (fun z hz => ((hU z hz).fderiv_right le_rfl).clm_apply contDiffAt_const)
      fun w hw j K' hK' hK'Ω => ?_
    set e : Coord := Pi.single i.castSucc 1 with he
    obtain ⟨t, a, ha⟩ := exists_eq_sum_dirIter hO hU w e j
    have hsub : K' ∩ upperPart ⊆ Ω ∩ upperPart := inter_subset_inter_left _ hK'Ω
    have hw' : ∀ s : ℝ, (w + s • e) 3 = 0 := fun s => by
      simp [he, hw, show (3 : Fin 4) ≠ i.castSucc from (Fin.castSucc_lt_last i).ne']
    refine weightMass_ne_top_of_le (C := 1) hK'.measurableSet (fun z hz => ?_)
      (weightMass_sum_ne_top hK'.measurableSet t
        (v := fun s z => a s • dirIter (w + s • e) (j + 1) U z)
        (fun s _ => continuousOn_of_forall_continuousAt fun z hz =>
          (contDiffAt_tangentialDeriv (hU z (hsub hz)) _).continuousAt.const_smul (a s))
        fun s _ => weightMass_ne_top_of_le hK'.measurableSet
          (fun z _ => (norm_smul (a s) _).le) (h _ (hw' s) (j + 1) K' hK' hK'Ω))
    rw [one_mul, ha (hsub hz)]

/-- A product with a cut-off keeps the finite masses along the boundary. -/
theorem weightMass_cutoff_ne_top (hΩ : IsOpen Ω) {χ : Coord → ℝ} {v : Coord → F}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ⊆ Ω)
    (hv : ∀ z ∈ Ω ∩ upperPart, ContDiffAt ℝ ∞ v z)
    (h : ∀ (l : List (Fin 3)) (K : Set Coord), IsCompact K → K ⊆ Ω →
      weightMass lam K (conormalDeriv (l.map Fin.castSucc) v) ≠ ⊤)
    (l : List (Fin 3)) {K : Set Coord} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    weightMass lam K (conormalDeriv (l.map Fin.castSucc) fun z => χ z • v z) ≠ ⊤ := by
  induction l using List.reverseRecOn generalizing χ v with
  | nil =>
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hχ.continuous.continuousOn
    exact weightMass_ne_top_of_le hK.measurableSet (fun z hz => (norm_smul _ _).trans_le
      (mul_le_mul_of_nonneg_right (hC z hz.1) (norm_nonneg _))) (h [] K hK hKΩ)
  | append_singleton l i ih =>
    have hO : IsOpen (Ω ∩ upperPart) := hΩ.inter isOpen_upperPart
    set p : Coord := Pi.single i.castSucc 1
    set χ' : Coord → ℝ := fun z => fderiv ℝ χ z p
    have hχ' : ContDiff ℝ ∞ χ' := (hχ.fderiv_right le_rfl).clm_apply contDiff_const
    have hsupp : tsupport χ' ⊆ tsupport χ :=
      tsupport_fderiv_apply_subset ℝ p
    have hs : ∀ {θ : Coord → ℝ} {u : Coord → F}, ContDiff ℝ ∞ θ →
        (∀ z ∈ Ω ∩ upperPart, ContDiffAt ℝ ∞ u z) →
        ∀ z ∈ Ω ∩ upperPart, ContDiffAt ℝ ∞ (fun w => θ w • u w) z :=
      fun hθ hu z hz => hθ.contDiffAt.smul (hu z hz)
    have hv' : ∀ z ∈ Ω ∩ upperPart, ContDiffAt ℝ ∞ (conormalDeriv [i.castSucc] v) z :=
      fun z hz => contDiffAt_conormalDeriv (hv z hz) _
    have he : EqOn (conormalDeriv ((l ++ [i]).map Fin.castSucc) fun z => χ z • v z)
        (fun z => conormalDeriv (l.map Fin.castSucc) (fun w => χ' w • v w) z +
          conormalDeriv (l.map Fin.castSucc) (fun w => χ w • conormalDeriv [i.castSucc] v w) z)
        (Ω ∩ upperPart) := fun z hz => by
      simp only [List.map_append, List.map_cons, List.map_nil, conormalDeriv_append]
      rw [conormalDeriv_congr hO (g := fun w => χ' w • v w + χ w • conormalDeriv [i.castSucc] v w)
        (fun w hw => ?_) _ hz, conormalDeriv_add hO (hs hχ' hv) (hs hχ hv') _ hz]
      simp only [conormalDeriv_castSucc]
      rw [fderiv_fun_smul ((hχ.differentiable (by simp)) w)
        ((hv w hw).differentiableAt (by simp))]
      simp [χ', p, add_comm]
    have hsub : K ∩ upperPart ⊆ Ω ∩ upperPart := inter_subset_inter_left _ hKΩ
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2
        ⟨ENNReal.mul_ne_top (by simp)
          (ih hχ' (hχc.of_isClosed_subset (isClosed_tsupport _) hsupp) (hsupp.trans hχΩ) hv h),
        ENNReal.mul_ne_top (by simp) (ih hχ hχc hχΩ hv' fun l' K' hK' hK'Ω => ?_)⟩)
      ((weightMass_mono hK.measurableSet fun z hz => (congrArg norm (he (hsub hz))).le).trans
        (weightMass_add_le hK.measurableSet (continuousOn_of_forall_continuousAt fun z hz =>
          (contDiffAt_conormalDeriv (hs hχ' hv z (hsub hz)) _).continuousAt) _))
    simpa only [List.map_append, List.map_cons, List.map_nil, conormalDeriv_append] using
      h (l' ++ [i]) K' hK' hK'Ω

/-- An integral over a dilated and translated variable. -/
theorem lintegral_add_mul_le {G : ℝ → ENNReal} (hG : Measurable G) {k : ℝ} (hk : 1 ≤ k) (y : ℝ) :
    ∫⁻ S, G (y + k * S) ≤ ∫⁻ s, G s := by
  have h := lintegral_map (μ := volume) (f := fun u => G (y + u))
    (hG.comp (measurable_const_add y)) (measurable_const_mul k)
  rw [← h, Real.map_volume_mul_left (by linarith), lintegral_smul_measure,
    lintegral_add_left_eq_self, smul_eq_mul]
  refine (mul_le_mul_left ?_ _).trans_eq (one_mul _)
  rw [ENNReal.ofReal_le_one, abs_inv, abs_of_pos (by linarith)]
  exact inv_le_one_of_one_le₀ hk

/-- Young's inequality with a weight. -/
theorem le_weight_sq_add {a w P κ : ℝ} (ha : 0 ≤ a) (hw : 0 < w) (hP : w⁻¹ ≤ P) (hκ : 0 < κ) :
    a ≤ κ * (w * a ^ 2) + P / κ := by
  have h1 : a ≤ κ * (w * a ^ 2) + w⁻¹ / κ := by
    have e : κ * (w * a ^ 2) + w⁻¹ / κ - a = ((κ * w * a - 1) ^ 2 + κ * w * a) / (κ * w) := by
      field_simp
      ring
    have : 0 ≤ ((κ * w * a - 1) ^ 2 + κ * w * a) / (κ * w) := by positivity
    linarith
  exact h1.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hP hκ.le))

variable [CompleteSpace F]

/-- **Pointwise decay.** -/
theorem exists_norm_le_of_weightMass (hΩ : IsOpen Ω) {v : Coord → F}
    (hv : ∀ z ∈ Ω ∩ upperPart, ContDiffAt ℝ ∞ v z)
    (hmass : ∀ (l : List (Fin 3)) (K : Set Coord), IsCompact K → K ⊆ Ω →
      weightMass lam K (conormalDeriv (l.map Fin.castSucc) v) ≠ ⊤)
    {b : ℝ} (hb : b ≤ 0) (hcrude : ∀ (m : ℕ) (K : Set Coord), IsCompact K → K ⊆ Ω →
      ∃ C : ℝ, ∀ z ∈ K ∩ upperPart, ‖dirIter (Pi.single 3 1) m v z‖ ≤ C * z 3 ^ (b - m))
    (hσ : σ < lam) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, ∀ z ∈ K ∩ upperPart, ‖v z‖ ≤ C * z 3 ^ σ := by
  classical
  -- the cut-off and the constants
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  set K' := Metric.cthickening δ K
  have hK' : IsCompact K' := hK.cthickening
  obtain ⟨χ, hχ, hχc, hχΩ, -, N₀, -, hK'N, hχ1⟩ := DiracSystem.exists_cutoff hK' hΩ hδΩ
  set g : Coord → F := fun z => χ z • v z
  have hgs : ∀ x : Coord, 0 < x 3 → ContDiffAt ℝ ∞ g x := fun x hx =>
    IsTangentiallyIntegrable.contDiffAt_smul
      (t := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)
      (fun y hy hy' => hv y ⟨hy, hy'⟩) hχ hχΩ hx
  obtain ⟨R, hR⟩ := IsCompact.exists_bound_of_continuousOn hχc continuousOn_id
  have hg0 : ∀ x : Coord, 0 < x 3 → (∃ j, R < x j) → g x = 0 := fun x _ ⟨j, hj⟩ => by
    have : x ∉ tsupport χ := fun h =>
      (((le_abs_self _).trans (norm_le_pi_norm x j)).trans (hR x h)).not_gt hj
    simp [g, image_eq_zero_of_notMem_tsupport this]
  set η := lam - σ with hη
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 ((σ - b) / η))
  have hM1 : (1 : ℝ) < M := lt_of_le_of_lt (le_max_left _ _) hM
  have hMη : σ - b < M * η := by
    rw [← div_lt_iff₀ (by linarith)]
    exact lt_of_le_of_lt (le_max_right _ _) hM
  obtain ⟨Ccr, hcr⟩ := hcrude M K' hK' hδΩ
  have hmT := weightMass_cutoff_ne_top hΩ hχ hχc hχΩ hv hmass [0, 1, 2] hχc hχΩ
  set m := (weightMass lam (tsupport χ) (conormalDeriv ([0, 1, 2].map Fin.castSucc) g)).toReal
  set c := max (1 : ℝ) ((1 + 2 * M) ^ (2 * lam + 1)) with hc
  set D : Coord → ENNReal := {y : Coord | 0 < y 3}.indicator fun y =>
    ‖NahmPole.tangentialDeriv (fun j => Pi.single j (1 : ℝ)) ([0, 1, 2] : List (Fin 4)) g y‖ₑ
  have hD : Measurable D := by
    simp only [D, ← piecewise_eq_indicator]
    exact (ContinuousOn.enorm (continuousOn_of_forall_continuousAt fun y hy =>
      (contDiffAt_tangentialDeriv (hgs y hy) _).continuousAt)).measurable_piecewise
        (g := fun _ => (0 : ENNReal)) continuousOn_const
          (isOpen_lt continuous_const (continuous_apply (3 : Fin 4))).measurableSet
  set y₁ := min 1 (δ / (2 * M)) with hy₁
  have hy₁0 : 0 < y₁ := lt_min one_pos (by positivity)
  obtain ⟨B, hB⟩ := (hK.inter_right (isClosed_le continuous_const
    (continuous_apply (3 : Fin 4)))).exists_bound_of_continuousOn
      (f := fun z => ‖v z‖ * z 3 ^ (-σ)) (s := K ∩ {z : Coord | y₁ ≤ z 3})
      (continuousOn_of_forall_continuousAt fun z hz =>
        (hv z ⟨hKΩ hz.1, hy₁0.trans_le hz.2⟩).continuousAt.norm.mul
          ((continuous_apply 3).continuousAt.rpow_const
            (Or.inl (hy₁0.trans_le hz.2 : (0 : ℝ) < z 3).ne')))
  set N := ∑ i ∈ range M, (M.choose (i + 1) : ℝ)
  set C₂ := m + c * ((2 * |R|) ^ 3 * (2 * M))
  refine ⟨max B (2 ^ M * max Ccr 0 + N * C₂), fun z hz => ?_⟩
  have hy : 0 < z 3 := hz.2
  set y := z 3 with hydef
  rcases le_or_gt y₁ y with hfar | hnear
  · have h := (le_abs_self _).trans (hB z ⟨hz.1, hfar⟩)
    rw [← hydef, Real.rpow_neg hy.le, ← div_eq_mul_inv,
      div_le_iff₀ (Real.rpow_pos_of_pos hy _)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hy.le _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hy.le _))
  have hy1 : y ≤ 1 := hnear.le.trans (min_le_left _ _)
  set S₀ := y ^ (1 + η) with hS₀
  have hS₀0 : 0 < S₀ := Real.rpow_pos_of_pos hy _
  have hS₀y : S₀ ≤ y := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hy hy1 (show (1 : ℝ) ≤ 1 + η by linarith)
  set e₃ : Coord := Pi.single 3 1
  have hline : ∀ r ∈ Icc (0 : ℝ) (2 * M * S₀),
      z + r • e₃ ∈ K' ∩ upperPart ∧ (z + r • e₃) 3 = y + r := fun r hr => by
    have e : (z + r • e₃) 3 = y + r := by simp [e₃, hydef]
    refine ⟨⟨Metric.mem_cthickening_of_dist_le _ z _ _ hz.1 ?_, ?_⟩, e⟩
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Pi.norm_single, norm_one, mul_one,
        Real.norm_eq_abs, abs_of_nonneg hr.1]
      refine hr.2.trans ((mul_le_mul_of_nonneg_left hS₀y (by positivity)).trans ?_)
      have := hnear.le.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    · show 0 < (z + r • e₃) 3
      rw [e]
      linarith [hr.1]
  -- the values at the nodes bound the value
  have hnode : ∀ S ∈ Icc S₀ (2 * S₀), ‖v z‖ ≤ 2 ^ M * max Ccr 0 * y ^ σ +
      ∑ i ∈ range M, (M.choose (i + 1) : ℝ) * ‖g (z + (((i : ℝ) + 1) * S) • e₃)‖ := by
    intro S hS
    have hS0 : 0 < S := hS₀0.trans_le hS.1
    set f : ℕ → ℝ → F := fun p r => dirIter e₃ p v (z + r • e₃)
    have hmem : ∀ r ∈ Icc (0 : ℝ) (0 + M * S), r ∈ Icc (0 : ℝ) (2 * M * S₀) := fun r hr =>
      ⟨hr.1, hr.2.trans (by nlinarith [hS.2])⟩
    have hΔ : ‖Δ_[S]^[M] (f 0) 0‖ ≤ 2 ^ M * max Ccr 0 * y ^ σ := by
      refine (norm_fwdDiff_iter_le hS0.le M f 0 (B := max Ccr 0 * y ^ (b - M))
        (fun p _ r hr => hasDerivAt_dirIter (hv _ ⟨hδΩ (hline r (hmem r hr)).1.1,
          (hline r (hmem r hr)).1.2⟩) p)
        fun r hr => ?_).trans ?_
      · refine (hcr _ (hline r (hmem r hr)).1).trans (mul_le_mul (le_max_left _ _) ?_
          (Real.rpow_nonneg (le_of_lt (hline r (hmem r hr)).1.2) _) (le_max_right _ _))
        rw [(hline r (hmem r hr)).2]
        exact Real.rpow_le_rpow_of_nonpos hy (by linarith [hr.1])
          (by linarith [Nat.cast_nonneg (α := ℝ) M])
      · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS0.le hS.2 M)
          (by positivity)).trans ?_
        rw [mul_pow, hS₀, ← Real.rpow_natCast (y ^ (1 + η)) M, ← Real.rpow_mul hy.le,
          mul_mul_mul_comm, ← Real.rpow_add hy]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hy hy1 ?_)
          (by positivity)
        nlinarith
    set r : F := ∑ i ∈ range M,
      ((-1 : ℤ) ^ (M - (i + 1)) * M.choose (i + 1)) • f 0 ((i + 1 : ℕ) • S)
    have hexp : Δ_[S]^[M] (f 0) 0 = r + ((-1 : ℤ) ^ M) • v z := by
      rw [fwdDiff_iter_eq_sum_shift, Finset.sum_range_succ']
      simp [r, f, dirIter, NahmPole.tangentialDeriv]
    have hle : ‖v z‖ ≤ ‖Δ_[S]^[M] (f 0) 0‖ + ‖r‖ := by
      have e : ‖((-1 : ℤ) ^ M) • v z‖ = ‖v z‖ := by
        rcases neg_one_pow_eq_or ℤ M with h | h <;> simp [h]
      rw [← e, show ((-1 : ℤ) ^ M) • v z = Δ_[S]^[M] (f 0) 0 - r by rw [hexp]; abel]
      exact norm_sub_le _ _
    refine hle.trans (add_le_add hΔ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)))
    have hi' : (i : ℝ) + 1 ≤ M := by exact_mod_cast Finset.mem_range.1 hi
    have hz' := (hline (((i : ℝ) + 1) * S) ⟨by positivity, by nlinarith [hS.2]⟩).1.1
    rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul]
    simp [f, dirIter, NahmPole.tangentialDeriv, g, hχ1 _ (hK'N hz'), nsmul_eq_mul]
  -- the average over the nodes
  set I := Icc y (y + 2 * M * S₀)
  set L : ℝ → ENNReal := fun s =>
    lmarginal (fun _ => volume) ({0, 1, 2} : Finset (Fin 4)) D (Function.update z 3 s)
  have hLm : Measurable L :=
    (hD.lmarginal (fun _ => volume)).comp (measurable_update z)
  have hslice : ∀ r : ℝ, 0 < y + r →
      ENNReal.ofReal ‖g (z + r • e₃)‖ ≤ L (y + r) := fun r hr => by
    have e : z + r • e₃ = Function.update z 3 (y + r) := by
      funext j
      rcases eq_or_ne j (3 : Fin 4) with rfl | hj
      · simp [e₃, hydef]
      · simp [e₃, hj]
    rw [ofReal_norm, e]
    exact enorm_le_lmarginal_mixed hgs hg0 (l := [0, 1, 2]) (by decide) (by simpa using hr)
  set D' : Coord → ENNReal := {p : Coord | p 3 ∈ I}.indicator D
  have hI3 : MeasurableSet {p : Coord | p 3 ∈ I} := measurable_pi_apply 3 measurableSet_Icc
  have hnodes : ∀ i ∈ range M, ∫⁻ S in Icc S₀ (2 * S₀),
      ENNReal.ofReal ‖g (z + (((i : ℝ) + 1) * S) • e₃)‖ ≤ ∫⁻ p, D' p := fun i hi => by
    have hi' : (i : ℝ) + 1 ≤ M := by exact_mod_cast Finset.mem_range.1 hi
    calc ∫⁻ S in Icc S₀ (2 * S₀), ENNReal.ofReal ‖g (z + (((i : ℝ) + 1) * S) • e₃)‖
        ≤ ∫⁻ S in Icc S₀ (2 * S₀), I.indicator L (y + ((i : ℝ) + 1) * S) :=
          setLIntegral_mono' measurableSet_Icc fun S hS => by
            have hS0 : 0 ≤ S := hS₀0.le.trans hS.1
            rw [indicator_of_mem (show y + ((i : ℝ) + 1) * S ∈ I from
              ⟨le_add_of_nonneg_right (by positivity), by nlinarith [hS.2]⟩)]
            exact hslice _ (by positivity)
      _ ≤ ∫⁻ S, I.indicator L (y + ((i : ℝ) + 1) * S) := setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ s, I.indicator L s :=
          lintegral_add_mul_le (hLm.indicator measurableSet_Icc) (by simp) y
      _ ≤ ∫⁻ s, lmarginal (fun _ => volume) ({0, 1, 2} : Finset (Fin 4)) D'
            (Function.update z 3 s) := lintegral_mono fun s => by
          by_cases hs : s ∈ I
          · rw [indicator_of_mem hs]
            refine le_of_eq (lintegral_congr fun p => (indicator_of_mem ?_ _).symm)
            show Function.updateFinset (Function.update z 3 s) _ p (3 : Fin 4) ∈ I
            rw [Function.updateFinset]
            simpa using hs
          · simp [indicator_of_notMem hs]
      _ = ∫⁻ p, D' p := by
          have h := lmarginal_insert (μ := fun _ : Fin 4 => (volume : Measure ℝ)) D'
            (hD.indicator hI3)
            (i := 3) (s := ({0, 1, 2} : Finset (Fin 4))) (by decide) z
          rw [show insert 3 ({0, 1, 2} : Finset (Fin 4)) = Finset.univ by decide, lmarginal_univ]
            at h
          exact h.symm
  -- the slab
  set κ := y ^ (lam + 1 + η / 2) with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos hy _
  have hI : I ⊆ Icc y ((1 + 2 * M) * y) := Icc_subset_Icc le_rfl (by nlinarith)
  set T := tsupport χ
  set Q := Set.univ.pi fun j : Fin 4 => if j = 3 then I else Icc (-|R|) |R|
  have hQ : volume Q = ENNReal.ofReal ((2 * |R|) ^ 3 * (2 * M * S₀)) := by
    rw [volume_pi_pi, Fin.prod_univ_four]
    simp only [show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
      show (2 : Fin 4) ≠ 3 by decide, if_false, if_pos, I, Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (by linarith [abs_nonneg R]),
      ← ENNReal.ofReal_mul (by nlinarith [abs_nonneg R]),
      ← ENNReal.ofReal_mul (by nlinarith [abs_nonneg R, mul_self_nonneg (R)])]
    congr 1
    ring
  have hslab : ∫⁻ p, D' p ≤ ENNReal.ofReal (C₂ * (S₀ * y ^ σ)) := by
    have hpt : ∀ p, D' p ≤ (T ∩ upperPart).indicator (fun p => ENNReal.ofReal κ * ENNReal.ofReal
        (p 3 ^ (-2 * lam - 1) * ‖conormalDeriv ([0, 1, 2].map Fin.castSucc) g p‖ ^ 2)) p +
        Q.indicator (fun _ => ENNReal.ofReal (c * y ^ (2 * lam + 1) / κ)) p := fun p => by
      by_cases hpI : p ∈ {p : Coord | p 3 ∈ I}
      swap
      · simp [D', indicator_of_notMem hpI]
      have hp3 : 0 < p 3 := hy.trans_le hpI.1
      simp only [D', indicator_of_mem hpI]
      rw [show D p = _ from indicator_of_mem (show p ∈ {y : Coord | 0 < y 3} from hp3) _]
      by_cases hpT : p ∈ T
      swap
      · have h0 : g =ᶠ[𝓝 p] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hpT] with q hq
          simp [g, image_eq_zero_of_notMem_tsupport hq]
        obtain ⟨O, hOs, hOo, hpO⟩ := _root_.mem_nhds_iff.1 h0
        rw [tangentialDeriv_congr hOo (g := fun _ => (0 : F)) hOs _ hpO, tangentialDeriv_zero]
        simp
      have hpQ : p ∈ Q := fun j _ => by
        simp only []
        split_ifs with hj
        · subst hj
          exact hpI
        · exact abs_le.1 ((norm_le_pi_norm p j).trans ((hR p hpT).trans (le_abs_self R)))
      rw [indicator_of_mem (show p ∈ T ∩ upperPart from ⟨hpT, hp3⟩), indicator_of_mem hpQ,
        ← ofReal_norm, ← ENNReal.ofReal_mul hκ0.le, ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hconv : NahmPole.tangentialDeriv (fun j => Pi.single j (1 : ℝ))
          ([0, 1, 2] : List (Fin 4)) g p =
          conormalDeriv ([0, 1, 2].map Fin.castSucc) g p := by
        simp [NahmPole.tangentialDeriv, conormalDeriv, show (0 : Fin 4) ≠ 3 by decide,
          show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide]
      rw [hconv]
      refine le_weight_sq_add (norm_nonneg _) (Real.rpow_pos_of_pos hp3 _) ?_ hκ0
      rw [← Real.rpow_neg hp3.le, show -(-2 * lam - 1) = 2 * lam + 1 by ring]
      rcases le_or_gt 0 (2 * lam + 1) with hl | hl
      · refine (Real.rpow_le_rpow hp3.le (hI hpI).2 hl).trans ?_
        rw [Real.mul_rpow (by positivity) hy.le]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hy.le _)
      · exact (Real.rpow_le_rpow_of_nonpos hy hpI.1 hl.le).trans
          (le_mul_of_one_le_left (Real.rpow_nonneg hy.le _) (le_max_left _ _))
    have hT : MeasurableSet (T ∩ upperPart) :=
      (isClosed_tsupport χ).measurableSet.inter isOpen_upperPart.measurableSet
    have hQm : MeasurableSet Q := MeasurableSet.univ_pi fun j => by
      split_ifs <;> exact measurableSet_Icc
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_right _ (measurable_const.indicator hQm), lintegral_indicator hT,
      lintegral_indicator hQm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      setLIntegral_const, hQ]
    change ENNReal.ofReal κ * weightMass lam T _ + _ ≤ _
    rw [← ENNReal.ofReal_toReal (a := weightMass lam T
        (conormalDeriv ([0, 1, 2].map Fin.castSucc) g)) hmT, ← ENNReal.ofReal_mul hκ0.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk : κ ≤ S₀ * y ^ σ := by
      rw [hκ, hS₀, ← Real.rpow_add hy]
      exact Real.rpow_le_rpow_of_exponent_ge hy hy1 (by linarith)
    have he : c * y ^ (2 * lam + 1) / κ * ((2 * |R|) ^ 3 * (2 * M * S₀)) =
        c * ((2 * |R|) ^ 3 * (2 * M)) * κ := by
      have e1 : y ^ (2 * lam + 1) * S₀ = κ * κ := by
        rw [hS₀, hκ, ← Real.rpow_add hy, ← Real.rpow_add hy]
        ring_nf
      field_simp
      linear_combination c * |R| ^ 3 * e1
    rw [he]
    calc κ * m + c * ((2 * |R|) ^ 3 * (2 * M)) * κ = C₂ * κ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)
  -- integrate
  have hint : ENNReal.ofReal ‖v z‖ * ENNReal.ofReal S₀ ≤
      ENNReal.ofReal (2 ^ M * max Ccr 0 * y ^ σ) * ENNReal.ofReal S₀ +
        ∑ i ∈ range M, ENNReal.ofReal (M.choose (i + 1)) * ∫⁻ p, D' p := by
    have hvol : volume (Icc S₀ (2 * S₀)) = ENNReal.ofReal S₀ := by
      rw [Real.volume_Icc]; congr 1; ring
    calc ENNReal.ofReal ‖v z‖ * ENNReal.ofReal S₀
        = ∫⁻ _ in Icc S₀ (2 * S₀), ENNReal.ofReal ‖v z‖ := by rw [setLIntegral_const, hvol]
      _ ≤ ∫⁻ S in Icc S₀ (2 * S₀), (ENNReal.ofReal (2 ^ M * max Ccr 0 * y ^ σ) +
            ∑ i ∈ range M, ENNReal.ofReal (M.choose (i + 1)) *
              ENNReal.ofReal ‖g (z + (((i : ℝ) + 1) * S) • e₃)‖) :=
          setLIntegral_mono' measurableSet_Icc fun S hS => by
            refine (ENNReal.ofReal_le_ofReal (hnode S hS)).trans_eq ?_
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
            exact congrArg _ (Finset.sum_congr rfl fun i _ =>
              ENNReal.ofReal_mul (Nat.cast_nonneg _))
      _ ≤ _ := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, hvol,
            lintegral_finsetSum' _ fun i _ => ?_]
          · gcongr with i hi
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact mul_le_mul_right (hnodes i hi) _
          · refine ((ContinuousOn.aemeasurable ?_ measurableSet_Icc).ennreal_ofReal).const_mul _
            refine continuousOn_of_forall_continuousAt fun S hS => ?_
            have h3 : 0 < (z + (((i : ℝ) + 1) * S) • e₃) 3 := by
              have : 0 ≤ S := hS₀0.le.trans hS.1
              simp [e₃, ← hydef]
              positivity
            exact (ContinuousAt.comp
              (f := fun S : ℝ => z + (((i : ℝ) + 1) * S) • e₃) (hgs _ h3).continuousAt
              (continuousAt_const.add
                ((continuousAt_const.mul continuousAt_id).smul continuousAt_const))).norm
  have hfin := hint.trans (add_le_add le_rfl
    (Finset.sum_le_sum fun i _ => mul_le_mul_right hslab _))
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => Nat.cast_nonneg _,
    ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfin
  rw [show 2 ^ M * max Ccr 0 * y ^ σ * S₀ + N * (C₂ * (S₀ * y ^ σ)) =
    (2 ^ M * max Ccr 0 + N * C₂) * y ^ σ * S₀ by ring] at hfin
  exact le_of_mul_le_mul_right hfin hS₀0

/-- **Decay of all derivatives along the boundary.** -/
theorem isTangentialUpTo_of_weightMass (hΩ : IsOpen Ω) {U : Coord → F}
    (hU : IsScaled (-1) Ω U) (hmass : ∀ w : Coord, w 3 = 0 → ∀ (j : ℕ) (K : Set Coord),
      IsCompact K → K ⊆ Ω → weightMass lam K (dirIter w j U) ≠ ⊤) (hσ : σ < lam) :
    IsTangentialUpTo 0 σ Ω U := by
  have hO : IsOpen (Ω ∩ upperPart) := hΩ.inter isOpen_upperPart
  have hUs : ∀ z ∈ Ω ∩ upperPart, ContDiffAt ℝ ∞ U z := fun z hz =>
    hU.1.contDiffAt (hO.mem_nhds hz)
  have hm := weightMass_conormalDeriv_ne_top hΩ hUs hmass
  intro l
  have hls : ∀ z ∈ Ω ∩ upperPart, ContDiffAt ℝ ∞ (conormalDeriv (l.map Fin.castSucc) U) z :=
    fun z hz => contDiffAt_conormalDeriv (hUs z hz) _
  refine ⟨hls, fun k hk Q hQ hQΩ => ?_⟩
  obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hk)
  simp only [conormalDeriv]
  refine exists_norm_le_of_weightMass hΩ hls (fun l' Q' hQ' hQ'Ω => ?_)
    (b := -1 - (l.length : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) l.length])
    (fun m Q' hQ' hQ'Ω => ?_) hσ hQ hQΩ
  · have e : ∀ l' : List (Fin 3), conormalDeriv ((l' ++ l).map Fin.castSucc) U =
        conormalDeriv (l'.map Fin.castSucc) (conormalDeriv (l.map Fin.castSucc) U) := fun l' => by
      induction l' with
      | nil => rfl
      | cons i l' ih => simp only [List.cons_append, List.map_cons, conormalDeriv, ih]
    rw [← e]
    exact hm _ hQ' hQ'Ω
  · obtain ⟨C, hC⟩ := hU.2 (List.replicate m 3 ++ l.map Fin.castSucc) Q' hQ' hQ'Ω
    have e : ∀ m, dirIter (Pi.single 3 1) m (conormalDeriv (l.map Fin.castSucc) U) =
        partialDeriv (List.replicate m 3 ++ l.map Fin.castSucc) U := fun m => by
      induction m with
      | zero =>
        show conormalDeriv (l.map Fin.castSucc) U = partialDeriv (l.map Fin.castSucc) U
        clear hls hC
        induction l with
        | nil => rfl
        | cons i l ih =>
          funext z
          simp [partialDeriv, conormalDeriv, ih,
            show (i.castSucc : Fin 4) ≠ 3 from (Fin.castSucc_lt_last i).ne]
      | succ m ih =>
        funext z
        show fderiv ℝ (dirIter (Pi.single 3 1) m _) z _ = _
        rw [ih]
        rfl
    refine ⟨C, fun z hz => ?_⟩
    rw [e]
    refine (hC z hz).trans_eq ?_
    simp [sub_sub, add_comm]

end KapustinWitten.StatementNotions

end
