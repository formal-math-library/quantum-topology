/-
Constrained quadratic systems at a pole and their pointwise bounds along the boundary.
-/
import Canon.Lemmas.Analysis.NahmPole.WeightedEstimate
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.Differences
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.Window

/-!
# Constrained systems

A constrained system is `P (∂_y U + y⁻¹ A U + ∑ a_j ∂_j U + L U + Q (U, U) + y⁻¹ f) = 0` for a
solution with the bounds of the scaling, small against the pole, for which `P` fixes `A U`.  By
interpolation every `(y ∂_w) ^ p U` along the boundary is nearly as small as `U`, and a difference
times `y` gains a power of the step.

## Main definitions

* `KapustinWitten.StatementNotions.poleOperator`: the principal part in coordinates.
* `KapustinWitten.StatementNotions.IsConstrainedSystem`: the systems.

## Main results

* `KapustinWitten.StatementNotions.exists_height_line_bound`: interpolation at the height `y`.
* `KapustinWitten.StatementNotions.IsConstrainedSystem.exists_dirIter_bound`: the smallness of the
  derivatives along the boundary.
* `KapustinWitten.StatementNotions.IsConstrainedSystem.exists_height_difference_bound`: the gain.
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace fwdDiff

noncomputable section

namespace KapustinWitten.StatementNotions

/-- The principal part at a pole in coordinates, `∂_y u + y⁻¹ A u + ∑ a_j ∂_j u`. -/
abbrev poleOperator {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : F →L[ℝ] F)
    (a : Fin 3 → Coord → F →L[ℝ] F) : (Coord → F) → Coord → F :=
  NahmPole.poleSystem (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)
    (Pi.single 3 1) (fun j : Fin 3 => Pi.single j.castSucc 1) A a

section Lines

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A compact set has a compact neighbourhood of uniform width in an open set around it. -/
theorem exists_translates {K W : Set Coord} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ K' : Set Coord, IsCompact K' ∧ K' ⊆ W ∧ K ⊆ K' ∧
      ∃ r > (0 : ℝ), ∀ z ∈ K, ∀ b : Coord, ‖b‖ ≤ r → z + b ∈ K' := by
  obtain ⟨r, hr, hrW⟩ := hK.exists_cthickening_subset_open hW hKW
  refine ⟨_, hK.cthickening, hrW, Metric.self_subset_cthickening K, r, hr, fun z hz b hb =>
    Metric.mem_cthickening_of_dist_le _ z _ _ hz ?_⟩
  rwa [dist_eq_norm, add_sub_cancel_left]

/-- The iterates along a vector compose. -/
theorem dirIter_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : E) (p q : ℕ)
    (f : E → F) : dirIter w p (dirIter w q f) = dirIter w (p + q) f := by
  induction p with
  | zero => simp [dirIter, NahmPole.tangentialDeriv]
  | succ p ih =>
    funext x
    rw [show p + 1 + q = (p + q) + 1 by omega]
    show fderiv ℝ (dirIter w p (dirIter w q f)) x w = fderiv ℝ (dirIter w (p + q) f) x w
    rw [ih]

/-- Iterated differences commute with the derivatives along a vector. -/
theorem dirIter_fwdDiff_iter {O : Set Coord} (hO : IsOpen O) {U : Coord → F}
    (hU : ContDiffOn ℝ ∞ U O) (w h : Coord) (j p : ℕ) {z : Coord}
    (hz : ∀ k ≤ j, z + k • h ∈ O) :
    dirIter w p (Δ_[h]^[j] U) z = Δ_[h]^[j] (dirIter w p U) z := by
  induction p generalizing z with
  | zero => simp [dirIter, NahmPole.tangentialDeriv]
  | succ p ih =>
    have hev : ∀ᶠ y in 𝓝 z, ∀ k ≤ j, y + k • h ∈ O := by
      have : ∀ k ∈ Finset.range (j + 1), ∀ᶠ y in 𝓝 z, y + k • h ∈ O := fun k hk =>
        ((continuous_id.add continuous_const).tendsto z).eventually
          (hO.mem_nhds (hz k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))))
      filter_upwards [(Finset.range (j + 1)).eventually_all.2 this] with y hy k hk
      exact hy k (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    show fderiv ℝ (dirIter w p (Δ_[h]^[j] U)) z w =
      Δ_[h]^[j] (fun y => fderiv ℝ (dirIter w p U) y w) z
    rw [EventuallyEq.fderiv_eq (hev.mono fun y hy => ih hy),
      (hasFDerivAt_fwdDiff_iter h j fun k hk => (NahmPole.contDiffAt_tangentialDeriv
        (hU.contDiffAt (hO.mem_nhds (hz k hk))) _).differentiableAt (by simp)).fderiv]
    exact (fwdDiff_iter_clm h (ContinuousLinearMap.apply ℝ F w) j _ z).symm

/-- **Interpolation at height `y`**: the derivative along `w` times `y`, and differences up to
the distance `S y` times `y`, are bounded by values at multiples of `S y` and the scaled derivative
of order `M`. -/
theorem exists_height_line_bound (M : ℕ) (hM : 2 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Coord → F) (z w : Coord) (S B : ℝ), 0 < z 3 → 0 < S →
      (∀ r ∈ Icc 0 (M * S * z 3), ContDiffAt ℝ ∞ v (z + r • w)) →
      (∀ r ∈ Icc 0 (M * S * z 3), z 3 ^ M * ‖dirIter w M v (z + r • w)‖ ≤ B) →
      z 3 * ‖fderiv ℝ v z w‖ ≤
          C / S * ((∑ i ∈ Finset.range M, ‖v (z + (i * S * z 3) • w)‖) + S ^ M * B) ∧
        ∀ h ∈ Icc 0 (S * z 3), z 3 * ‖v (z + h • w) - v z‖ ≤
          C * h / S * ((∑ i ∈ Finset.range M, ‖v (z + (i * S * z 3) • w)‖) + S ^ M * B) := by
  obtain ⟨C, hC, hint⟩ := exists_norm_sub_le_sum (F := F) M hM
  refine ⟨C, hC, fun v z w S B hy hS hsm hb => ?_⟩
  set y := z 3
  set f : ℕ → ℝ → F := fun q r => y ^ q • dirIter w q v (z + (r * y) • w)
  have hmem : ∀ r ∈ Icc (0 : ℝ) (M * S), r * y ∈ Icc 0 (M * S * y) := fun r hr =>
    ⟨mul_nonneg hr.1 hy.le, mul_le_mul_of_nonneg_right hr.2 hy.le⟩
  have hd : ∀ p < M, ∀ r ∈ Icc (0 : ℝ) (M * S), HasDerivAt (f p) (f (p + 1) r) r :=
    fun p _ r hr => by
      have h1 := ((hasDerivAt_dirIter (w := w) (hsm _ (hmem r hr)) p).scomp r
        ((hasDerivAt_id r).mul_const y)).const_smul (y ^ p)
      simpa [f, smul_smul, pow_succ, Function.comp_def, Pi.smul_def] using h1
  have hB : ∀ r ∈ Icc (0 : ℝ) (M * S), ‖f M r‖ ≤ B := fun r hr => by
    rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos hy]
    exact hb _ (hmem r hr)
  obtain ⟨h1, h2⟩ := hint f S B hS hd hB
  have h0 : ∀ r, f 0 r = v (z + (r * y) • w) := fun r => by
    simp [f, dirIter, NahmPole.tangentialDeriv]
  simp only [h0] at h1 h2
  constructor
  · rw [show f 1 0 = y • fderiv ℝ v z w by simp [f, dirIter, NahmPole.tangentialDeriv],
      norm_smul, Real.norm_eq_abs, abs_of_pos hy] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ hS, mul_comm]
    exact h2
  · intro h hh
    have ht : h / (S * y) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hh.1 (mul_nonneg hS.le hy.le), div_le_one_of_le₀ hh.2 (mul_nonneg hS.le hy.le)⟩
    have hne : S * y ≠ 0 := mul_ne_zero hS.ne' hy.ne'
    have h3 := h1 _ ht
    rw [show h / (S * y) * S * y = h by field_simp, zero_mul, zero_smul, add_zero] at h3
    refine (mul_le_mul_of_nonneg_left h3 hy.le).trans_eq ?_
    field_simp

/-- The bounds of the scaling hold for the derivatives along any fixed vector. -/
theorem IsScaled.exists_dirIter_bound {Ω : Set Coord} (hΩ : IsOpen Ω) (w : Coord) (p : ℕ) :
    ∀ {s : ℝ} {f : Coord → F}, IsScaled s Ω f → ∀ K, IsCompact K → K ⊆ Ω →
      ∃ C : ℝ, ∀ z ∈ K ∩ upperPart, ‖dirIter w p f z‖ ≤ C * z 3 ^ (s - p) := by
  induction p with
  | zero =>
    intro s f hf K hK hKΩ
    obtain ⟨C, hC⟩ := hf.2 [] K hK hKΩ
    exact ⟨C, fun z hz => by simpa [dirIter, NahmPole.tangentialDeriv, partialDeriv] using hC z hz⟩
  | succ p ih =>
    intro s f hf K hK hKΩ
    have hO := hΩ.inter isOpen_upperPart
    set g : Fin 4 → Coord → F := fun μ y => fderiv ℝ f y (Pi.single μ 1)
    have hg : ∀ μ, IsScaled (s - 1) Ω (g μ) := fun μ => by
      refine ⟨(hf.1.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const, fun l K hK hKΩ => ?_⟩
      have happ : ∀ l : List (Fin 4), partialDeriv l (g μ) = partialDeriv (l ++ [μ]) f := by
        intro l
        induction l with
        | nil => rfl
        | cons ν l ih => simp only [List.cons_append, partialDeriv, ih]
      obtain ⟨C, hC⟩ := hf.2 (l ++ [μ]) K hK hKΩ
      refine ⟨C, fun z hz => ?_⟩
      rw [happ, show s - 1 - (l.length : ℝ) = s - ((l ++ [μ]).length : ℝ) by simp; ring]
      exact hC z hz
    choose C hC using fun μ => ih (hg μ) K hK hKΩ
    refine ⟨∑ μ, |w μ| * C μ, fun z hz => ?_⟩
    have hzO : z ∈ Ω ∩ upperPart := ⟨hKΩ hz.1, hz.2⟩
    have hexp : EqOn (dirIter w (p + 1) f) (fun y => ∑ μ, w μ • dirIter w p (g μ) y)
        (Ω ∩ upperPart) := by
      have h1 : dirIter w (p + 1) f = dirIter w p (fun y => fderiv ℝ f y w) := by
        rw [← dirIter_add w p 1]
        rfl
      have h2 : EqOn (fun y => fderiv ℝ f y w) (fun y => ∑ μ, w μ • g μ y) (Ω ∩ upperPart) :=
        fun y _ => by
          show fderiv ℝ f y w = _
          conv_lhs => rw [pi_eq_sum_univ' w]
          simp [g]
      rw [h1]
      refine (NahmPole.tangentialDeriv_congr hO h2 _).trans ?_
      have key : ∀ (q : ℕ), EqOn (dirIter w q fun y => ∑ μ, w μ • g μ y)
          (fun y => ∑ μ, w μ • dirIter w q (g μ) y) (Ω ∩ upperPart) := by
        intro q
        induction q with
        | zero => exact fun y _ => rfl
        | succ q ihq =>
          intro y hy
          show fderiv ℝ (dirIter w q fun y => ∑ μ, w μ • g μ y) y w = _
          rw [(ihq.eventuallyEq_of_mem (hO.mem_nhds hy)).fderiv_eq, fderiv_fun_sum fun μ _ =>
            ((NahmPole.contDiffAt_tangentialDeriv ((hg μ).1.contDiffAt (hO.mem_nhds hy))
              _).differentiableAt (by simp)).fun_const_smul (w μ)]
          simp only [sum_apply]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [fderiv_fun_const_smul ((NahmPole.contDiffAt_tangentialDeriv
            ((hg μ).1.contDiffAt (hO.mem_nhds hy)) _).differentiableAt (by simp))]
          rfl
      exact key p
    rw [hexp hzO, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [show s - ((p + 1 : ℕ) : ℝ) = s - 1 - p by push_cast; ring]
    exact hC μ z hz

end Lines

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A solution, with the bounds of the scaling and `O(y ^ (ε - 1))`, of a quadratic system with a
pole that is known after a symmetric projection fixing `A U`. -/
structure IsConstrainedSystem (Ω : Set Coord) (ε : ℝ) (A P : F →L[ℝ] F)
    (a : Fin 3 → Coord → F →L[ℝ] F) (L : Coord → F →L[ℝ] F) (Q : F →L[ℝ] F →L[ℝ] F)
    (f U : Coord → F) : Prop where
  isOpen : IsOpen Ω
  exponent : 0 < ε
  exponent_le : ε ≤ 1
  pole_symm : ∀ p q, ⟪A p, q⟫ = ⟪p, A q⟫
  pole_le : ∀ p, ‖p‖ ≤ ‖A p‖
  proj_symm : ∀ p q, ⟪P p, q⟫ = ⟪p, P q⟫
  symbol : ∀ j, ContDiffOn ℝ ∞ (a j) Ω
  symbol_symm : ∀ j, ∀ z ∈ Ω, ∀ p q, ⟪A (a j z p), q⟫ = ⟪p, A (a j z q)⟫
  linear : ContDiffOn ℝ ∞ L Ω
  source : ContDiffOn ℝ ∞ f Ω
  scaled : IsScaled (-1) Ω U
  bound : ∀ K, IsCompact K → K ⊆ Ω → ∃ C : ℝ, ∀ z ∈ K ∩ upperPart, ‖U z‖ ≤ C * z 3 ^ (ε - 1)
  equation : ∀ z ∈ Ω ∩ upperPart,
    P (poleOperator A a U z + L z (U z) + Q (U z) (U z) + (z 3)⁻¹ • f z) = 0
  constraint : ∀ z ∈ Ω ∩ upperPart, P (A (U z)) = A (U z)

namespace IsConstrainedSystem

variable {Ω : Set Coord} {ε : ℝ} {A P : F →L[ℝ] F} {a : Fin 3 → Coord → F →L[ℝ] F}
  {L : Coord → F →L[ℝ] F} {Q : F →L[ℝ] F →L[ℝ] F} {f U : Coord → F} {K : Set Coord}

/-- The solution is smooth above the boundary. -/
theorem contDiffAt (h : IsConstrainedSystem Ω ε A P a L Q f U) {z : Coord}
    (hz : z ∈ Ω ∩ upperPart) : ContDiffAt ℝ ∞ U z :=
  h.scaled.1.contDiffAt ((h.isOpen.inter isOpen_upperPart).mem_nhds hz)

/-- **Smallness of the derivatives along the boundary**: `y ^ p ∂_w ^ p U = O(y ^ (b - 1))` for
every `b < ε`. -/
theorem exists_dirIter_bound (h : IsConstrainedSystem Ω ε A P a L Q f U) {w : Coord}
    (hw : w 3 = 0) (p : ℕ) :
    ∀ {b : ℝ}, b < ε → ∀ K, IsCompact K → K ⊆ Ω → ∃ C : ℝ, 0 ≤ C ∧
      ∀ z ∈ K ∩ upperPart, z 3 ^ p * ‖dirIter w p U z‖ ≤ C * z 3 ^ (b - 1) := by
  induction p with
  | zero =>
    intro b hb K hK hKΩ
    obtain ⟨C, hC⟩ := h.bound K hK hKΩ
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuous_apply (3 : Fin 4)).continuousOn
    refine ⟨max C 0 * (|B|) ^ (ε - b), by positivity, fun z hz => ?_⟩
    have hy : 0 < z 3 := hz.2
    simp only [pow_zero, one_mul, dirIter, List.replicate_zero, NahmPole.tangentialDeriv]
    refine (hC z hz).trans ?_
    rw [mul_assoc, show z 3 ^ (ε - 1) = z 3 ^ (ε - b) * z 3 ^ (b - 1) by
      rw [← Real.rpow_add hy]; ring_nf]
    refine mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hy.le _))
      (by positivity) (le_max_right _ _)
    exact Real.rpow_le_rpow hy.le (((le_abs_self _).trans (hB z hz.1)).trans (le_abs_self _))
      (by linarith)
  | succ p ih =>
    intro b hb K hK hKΩ
    set η := (ε - b) / 2 with hηdef
    have hη : 0 < η := by linarith
    obtain ⟨M, hM⟩ := exists_nat_gt ((|b| / η + 1) + 2)
    have hM2 : 2 ≤ M := by
      have h0 : (0 : ℝ) ≤ |b| / η + 1 := by positivity
      exact_mod_cast (show (2 : ℝ) ≤ M by linarith)
    obtain ⟨K', hK', hK'Ω, hKK', r, hr, htr⟩ := exists_translates hK h.isOpen hKΩ
    obtain ⟨C₁, hC₁0, hC₁⟩ := ih (b := b + η) (by linarith) K' hK' hK'Ω
    obtain ⟨C₂, hC₂⟩ := IsScaled.exists_dirIter_bound h.isOpen w (M + p) h.scaled K' hK' hK'Ω
    obtain ⟨C₃, hC₃0, hline⟩ := exists_height_line_bound (F := F) M hM2
    set y₀ := min 1 (r / (M * (‖w‖ + 1))) with hy₀
    have hy₀p : 0 < y₀ := lt_min one_pos (by positivity)
    have hfar : IsCompact (K ∩ {z : Coord | y₀ ≤ z 3}) :=
      hK.inter_right (isClosed_le continuous_const (continuous_apply 3))
    obtain ⟨B, hB⟩ := hfar.exists_bound_of_continuousOn
      (f := fun z => z 3 ^ (p + 1) * ‖dirIter w (p + 1) U z‖ * z 3 ^ (1 - b))
      (continuousOn_of_forall_continuousAt fun z hz =>
        (((continuous_apply 3).continuousAt.pow _).mul
          (NahmPole.contDiffAt_tangentialDeriv
            (h.contDiffAt ⟨hKΩ hz.1, hy₀p.trans_le hz.2⟩) _).continuousAt.norm).mul
          ((continuous_apply 3).continuousAt.rpow_const (Or.inl (hy₀p.trans_le hz.2).ne')))
    refine ⟨max (C₃ * ((M : ℝ) * C₁ + |C₂|)) |B|, le_max_of_le_right (abs_nonneg _),
      fun z hz => ?_⟩
    have hy : 0 < z 3 := hz.2
    rcases le_or_gt y₀ (z 3) with hge | hlt
    · have hbd := hB z ⟨hz.1, hge⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hbd
      have e : z 3 ^ (1 - b) * z 3 ^ (b - 1) = 1 := by rw [← Real.rpow_add hy]; simp
      calc z 3 ^ (p + 1) * ‖dirIter w (p + 1) U z‖
          = z 3 ^ (p + 1) * ‖dirIter w (p + 1) U z‖ * z 3 ^ (1 - b) * z 3 ^ (b - 1) := by
            rw [mul_assoc (z 3 ^ (p + 1) * _), e, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right ((hbd.trans (le_abs_self _)).trans (le_max_right _ _))
            (Real.rpow_nonneg hy.le _)
    have hy1 : z 3 ≤ 1 := hlt.le.trans (min_le_left _ _)
    set S := z 3 ^ η with hS
    have hS0 : 0 < S := Real.rpow_pos_of_pos hy _
    have hS1 : S ≤ 1 := Real.rpow_le_one hy.le hy1 hη.le
    have hpt : ∀ u ∈ Icc (0 : ℝ) (M * S * z 3), z + u • w ∈ K' ∩ upperPart := fun u hu => by
      refine ⟨htr z hz.1 _ ?_, show 0 < (z + u • w) 3 by simp [hw, hy]⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
      calc u * ‖w‖ ≤ M * 1 * y₀ * (‖w‖ + 1) :=
            mul_le_mul (hu.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hS1 (Nat.cast_nonneg M))
              hlt.le hy.le (by positivity))) (by linarith) (norm_nonneg _) (by positivity)
        _ ≤ M * 1 * (r / (M * (‖w‖ + 1))) * (‖w‖ + 1) := by gcongr; exact min_le_right _ _
        _ = r := by
          have : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
          field_simp
    obtain ⟨hder, -⟩ := hline (dirIter w p U) z w S (|C₂| * z 3 ^ (-1 - p : ℝ)) hy hS0
      (fun u hu => NahmPole.contDiffAt_tangentialDeriv
        (h.contDiffAt ⟨hK'Ω (hpt u hu).1, (hpt u hu).2⟩) _)
      fun u hu => by
        rw [dirIter_add]
        have h3 : (z + u • w) 3 = z 3 := by simp [hw]
        refine (mul_le_mul_of_nonneg_left ((hC₂ _ (hpt u hu)).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (le_of_lt (hpt u hu).2) _)))
          (by positivity)).trans_eq ?_
        rw [h3, mul_left_comm, ← Real.rpow_natCast (z 3) M, ← Real.rpow_add hy]
        push_cast
        ring_nf
    have hval : ∀ i ∈ Finset.range M,
        z 3 ^ p * ‖dirIter w p U (z + (i * S * z 3) • w)‖ ≤ C₁ * z 3 ^ (b + η - 1) := fun i hi => by
      have hiM : (i : ℝ) ≤ M := Nat.cast_le.2 (Finset.mem_range.1 hi).le
      have := hC₁ _ (hpt (i * S * z 3) ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg i) hS0.le) hy.le,
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hiM hS0.le) hy.le⟩)
      simpa [hw] using this
    have hstep : z 3 ^ (p + 1) * ‖dirIter w (p + 1) U z‖ ≤ C₃ / S *
        ((∑ i ∈ Finset.range M, z 3 ^ p * ‖dirIter w p U (z + (i * S * z 3) • w)‖) +
          z 3 ^ p * (S ^ M * (|C₂| * z 3 ^ (-1 - p : ℝ)))) := by
      have := mul_le_mul_of_nonneg_left hder (pow_nonneg hy.le p)
      rw [← mul_assoc, ← pow_succ] at this
      refine this.trans_eq ?_
      rw [← Finset.mul_sum]
      ring
    have hsum : ∑ i ∈ Finset.range M, z 3 ^ p * ‖dirIter w p U (z + (i * S * z 3) • w)‖ ≤
        M * (C₁ * z 3 ^ (b + η - 1)) := (Finset.sum_le_sum hval).trans_eq (by simp)
    refine hstep.trans ((mul_le_mul_of_nonneg_left (add_le_add hsum le_rfl)
      (by positivity)).trans ?_)
    have e1 : z 3 ^ (b + η - 1) = S * z 3 ^ (b - 1) := by
      rw [hS, ← Real.rpow_add hy]; ring_nf
    have e2 : z 3 ^ p * (S ^ M * (|C₂| * z 3 ^ (-1 - p : ℝ))) ≤
        |C₂| * (S * z 3 ^ (b - 1)) := by
      rw [show z 3 ^ p * (S ^ M * (|C₂| * z 3 ^ (-1 - p : ℝ))) =
        |C₂| * (S ^ M * (z 3 ^ p * z 3 ^ (-1 - p : ℝ))) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [hS, ← Real.rpow_natCast (z 3) p, ← Real.rpow_natCast (z 3 ^ η) M, ← Real.rpow_mul hy.le,
        ← Real.rpow_add hy, ← Real.rpow_add hy, ← Real.rpow_add hy]
      refine Real.rpow_le_rpow_of_exponent_ge hy hy1 ?_
      have hb' : |b| + η ≤ η * ((M : ℝ) - 1) := by
        have h0 : |b| / η + 1 ≤ (M : ℝ) - 1 := by linarith
        have := mul_le_mul_of_nonneg_left h0 hη.le
        rw [mul_add, mul_div_cancel₀ _ hη.ne', mul_one] at this
        exact this
      nlinarith [le_abs_self b]
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl e2) (by positivity)).trans ?_
    rw [e1]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hy.le _))
    field_simp

/-- **A difference times `y` gains a power of the step.** -/
theorem exists_height_difference_bound (h : IsConstrainedSystem Ω ε A P a L Q f U) {w : Coord}
    (hw : w 3 = 0) (j : ℕ) (hj : 1 ≤ j) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ K ∩ upperPart,
      z 3 * ‖Δ_[s • w]^[j] U z‖ ≤ C * s ^ (ε / (1 + ε)) := by
  obtain ⟨K', hK', hK'Ω, -, r, hr, htr⟩ := exists_translates hK h.isOpen hKΩ
  obtain ⟨C₀, hC₀⟩ := h.bound K' hK' hK'Ω
  obtain ⟨C₁, hC₁⟩ := IsScaled.exists_dirIter_bound h.isOpen w 1 h.scaled K' hK' hK'Ω
  set θ := ε / (1 + ε) with hθ
  have h1ε : 0 < 1 + ε := by linarith [h.exponent]
  refine ⟨2 ^ (j - 1) * (2 * |C₀| + |C₁|), by positivity, ?_⟩
  have hlim : Tendsto (fun s : ℝ => (j : ℝ) * ‖s • w‖) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => (j : ℝ) * ‖s • w‖) (𝓝 0) (𝓝 ((j : ℝ) * ‖(0 : ℝ) • w‖)) :=
      (by fun_prop : Continuous fun s : ℝ => (j : ℝ) * ‖s • w‖).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  filter_upwards [hlim.eventually (ge_mem_nhds hr), eventually_mem_nhdsWithin] with s hsr hs
  intro z hz
  have hs0 : 0 < s := hs
  have hy : 0 < z 3 := hz.2
  have hpt : ∀ u ∈ Icc (0 : ℝ) (j * s), z + u • w ∈ K' ∩ upperPart := fun u hu => by
    refine ⟨htr z hz.1 _ (le_trans ?_ hsr), show 0 < (z + u • w) 3 by simp [hw, hy]⟩
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu.1,
      abs_of_pos hs0, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Function.iterate_succ_apply]
  have hstep : ∀ k ≤ i,
      z 3 * ‖Δ_[s • w] U (z + k • (s • w))‖ ≤ (2 * |C₀| + |C₁|) * s ^ θ := by
    intro k hk
    set x := z + k • (s • w) with hx
    have hxe : x = z + ((k : ℝ) * s) • w := by
      rw [hx, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have hki : (k : ℝ) ≤ i := Nat.cast_le.2 hk
    have hx3 : x 3 = z 3 := by simp [hxe, hw]
    have hmemI : ∀ u ∈ Icc (0 : ℝ) s, x + u • w ∈ K' ∩ upperPart := fun u hu => by
      rw [hxe, add_assoc, ← add_smul]
      refine hpt _ ⟨by have := hu.1; positivity, ?_⟩
      push_cast
      nlinarith [hu.2]
    have hval : ∀ u ∈ Icc (0 : ℝ) s, ‖U (x + u • w)‖ ≤ |C₀| * z 3 ^ (ε - 1) := fun u hu =>
      (hC₀ _ (hmemI u hu)).trans (by
        rw [show (x + u • w) 3 = z 3 by simp [hx3, hw]]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hy.le _))
    rcases le_or_gt (z 3) (s ^ (1 + ε)⁻¹) with hle | hgt
    · have h2 : ‖Δ_[s • w] U x‖ ≤ 2 * |C₀| * z 3 ^ (ε - 1) := by
        refine (norm_sub_le _ _).trans ?_
        have e0 := hval 0 (left_mem_Icc.2 hs0.le)
        have e1 := hval s (right_mem_Icc.2 hs0.le)
        rw [zero_smul, add_zero] at e0
        linarith
      calc z 3 * ‖Δ_[s • w] U x‖ ≤ z 3 * (2 * |C₀| * z 3 ^ (ε - 1)) :=
            mul_le_mul_of_nonneg_left h2 hy.le
        _ = 2 * |C₀| * z 3 ^ ε := by rw [Real.rpow_sub_one hy.ne']; field_simp
        _ ≤ 2 * |C₀| * (s ^ (1 + ε)⁻¹) ^ ε :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.le hle h.exponent.le) (by positivity)
        _ = 2 * |C₀| * s ^ θ := by rw [← Real.rpow_mul hs0.le, hθ, inv_mul_eq_div]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _))
            (Real.rpow_nonneg hs0.le _)
    · have hd : ∀ u ∈ Icc (0 : ℝ) s,
          HasDerivWithinAt (fun u => U (x + u • w)) (dirIter w 1 U (x + u • w)) (Icc 0 s) u :=
        fun u hu => by
          simpa [dirIter, NahmPole.tangentialDeriv] using (hasDerivAt_dirIter (w := w)
            (h.contDiffAt ⟨hK'Ω (hmemI u hu).1, (hmemI u hu).2⟩) 0).hasDerivWithinAt
      have hb : ∀ u ∈ Icc (0 : ℝ) s,
          ‖dirIter w 1 U (x + u • w)‖ ≤ |C₁| * z 3 ^ (-2 : ℝ) := fun u hu =>
        (hC₁ _ (hmemI u hu)).trans (by
          rw [show (x + u • w) 3 = z 3 by simp [hx3, hw],
            show (-1 : ℝ) - ((1 : ℕ) : ℝ) = -2 by norm_num]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hy.le _))
      have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc _ _)
        (left_mem_Icc.2 hs0.le) (right_mem_Icc.2 hs0.le)
      rw [zero_smul, add_zero, sub_zero, Real.norm_eq_abs, abs_of_pos hs0] at h2
      calc z 3 * ‖Δ_[s • w] U x‖ ≤ z 3 * (|C₁| * z 3 ^ (-2 : ℝ) * s) :=
            mul_le_mul_of_nonneg_left h2 hy.le
        _ = |C₁| * (s * (z 3)⁻¹) := by
            rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.rpow_add hy, Real.rpow_neg_one]
            field_simp
        _ ≤ |C₁| * (s * (s ^ (1 + ε)⁻¹)⁻¹) := by gcongr
        _ = |C₁| * s ^ θ := by
            rw [← Real.rpow_neg hs0.le, ← Real.rpow_one_add' hs0.le]
            · congr 2
              rw [hθ]
              field_simp
              ring
            · rw [ne_eq, add_neg_eq_zero]
              intro he
              have := congrArg (fun u => u * (1 + ε)) he
              simp only [inv_mul_cancel₀ h1ε.ne', one_mul] at this
              linarith [h.exponent]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
            (Real.rpow_nonneg hs0.le _)
  refine (mul_le_mul_of_nonneg_left (norm_fwdDiff_iter_le_sum _ _ i z) hy.le).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun k hk => le_of_eq_of_le (mul_left_comm _ _ _)
    (mul_le_mul_of_nonneg_left (hstep k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
      (Nat.cast_nonneg _))).trans_eq ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  ring

end IsConstrainedSystem

end KapustinWitten.StatementNotions

end
