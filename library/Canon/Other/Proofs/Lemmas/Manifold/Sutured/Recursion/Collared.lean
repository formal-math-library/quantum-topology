import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.CollarExistence

/-!
# A sheet map that is constant along a collar

A flow that raises the height at unit speed and keeps the imaginary part near the sheet, and the
suture function near the sutures, gives a collar of the edge. The sheet map carried back along it
near the edge has the same sheet and class and is constant along the short lines of the collar.

## Main definitions

* `Canon.Sutured.Piece.IsCollarTurn`

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_collarTurn`
-/

noncomputable section

open Set Function Filter Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- `ψ` is `φ` made constant along the lines of length `η` of the collar given by the flow `Φ`,
whose foot is `Φ (-height) ·`. -/
structure IsCollarTurn (P : Piece N) (φ ψ : N → ℂ) (Φ : ℝ → N → N) (η : ℝ) : Prop where
  pos : 0 < η
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ
  contMDiff_flow : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × N => Φ p.1 p.2
  map_zero : ∀ x, Φ 0 x = x
  map_add : ∀ s t x, Φ (s + t) x = Φ s (Φ t x)
  norm_eq_one : ∀ y ∈ P.side, ‖ψ y‖ = 1
  eq_one_iff : ∀ y ∈ P.side, ψ y = 1 ↔ φ y = 1
  eventually_im : ∀ y ∈ P.side, φ y = 1 → ∀ᶠ z in 𝓝 y, (ψ z).im = (φ z).im
  exists_lift : ∃ α : N → ℝ, ContinuousOn α P.side ∧
    ∀ y ∈ P.side, Complex.exp (α y * Complex.I) * φ y = ψ y
  collar : ∀ y ∈ P.side, P.height y ≤ η →
    Φ (-P.height y) y ∈ P.edge ∧ ψ y = φ (Φ (-P.height y) y)
  line : ∀ x ∈ P.edge, ∀ t ∈ Icc 0 η, P.height (Φ t x) = t
  eventually_foot : ∀ x ∈ P.edge, ∀ᶠ y in 𝓝 x,
    Φ (-P.height y) y ∈ P.edge ∧ ψ y = φ (Φ (-P.height y) y)
  eventually_sign : ∀ x ∈ P.edge, |P.sign x| < η →
    ∀ᶠ y in 𝓝 x, P.sign (Φ (-P.height y) y) = P.sign y

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Piece N} {φ : N → ℂ}

/-- A sheet map can be made constant along a collar. -/
theorem IsSheet.exists_collarTurn (hφ : P.IsSheet φ) :
    ∃ ψ Φ η, P.IsCollarTurn φ ψ Φ η := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨δ, hδ, hδ1, hind⟩ := hφ.exists_pos_independent
  obtain ⟨Φ, X, V, hΦ, hV, hEV, hX⟩ := hφ.exists_adapted_flow hδ1 (z := fun _ => 0)
    contMDiff_const (r := 1)
    (fun x _ h => absurd h (by simpa using hδ1)) hind P.isCompact_edge subset_rfl 1 0 0
  obtain ⟨K, hK, hEK, hKV⟩ := exists_compact_between P.isCompact_edge hV hEV
  set u : N → ℝ := fun y => (φ y).im
  set v : N → ℝ := fun y => (φ y).re
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := hφ.contMDiff_im
  have hv : Continuous v := Complex.continuous_re.comp hφ.contMDiff.continuous
  have hh := P.isCompactSide.contMDiff
  obtain ⟨η₀, hη₀, hη₀P⟩ := exists_pos_forall_abs_le
    ((eventually_forall_mem_flow hΦ hK hV hKV).and <|
      (eventually_forall_abs_sub_lt hΦ hK hu.continuous (show 0 < δ / 4 by positivity)).and <|
      (eventually_forall_abs_sub_lt hΦ hK hv (show (0 : ℝ) < 1 / 4 by norm_num)).and
        (eventually_forall_abs_sub_lt hΦ hK P.continuous_sign (show 0 < δ / 4 by positivity)))
  obtain ⟨e, he, heK⟩ : ∃ e > 0, ∀ y ∈ P.side, P.height y < e → y ∈ interior K := by
    rcases (P.side \ interior K).eq_empty_or_nonempty with h | hne
    · exact ⟨1, one_pos, fun y hy _ => not_not.1 fun hc => h.le ⟨hy, hc⟩⟩
    obtain ⟨y₀, hy₀, hmin⟩ := (P.isCompactSide.isCompact.diff isOpen_interior).exists_isMinOn hne
      P.continuous_height.continuousOn
    exact ⟨P.height y₀, (show 0 ≤ P.height y₀ from hy₀.1).lt_of_ne fun h => hy₀.2 (hEK h.symm),
      fun y hy hlt => not_not.1 fun hc => (show P.height y₀ ≤ P.height y from hmin ⟨hy, hc⟩).not_gt
        hlt⟩
  set η := min (min η₀ e) δ / 4
  have hη : 0 < η := by positivity
  have hηdef : η = min (min η₀ e) δ / 4 := rfl
  have hm := min_le_left (min η₀ e) δ
  have hηη : 2 * η ≤ η₀ := by linarith [hm.trans (min_le_left η₀ e), hηdef]
  have hηe : 2 * η < e := by linarith [hm.trans (min_le_right η₀ e), hηdef]
  have hηδ : 4 * η ≤ δ := by linarith [min_le_right (min η₀ e) δ, hηdef]
  -- orbits of short times from the compact neighbourhood
  have hV' : ∀ {y}, y ∈ K → ∀ {τ}, |τ| ≤ η₀ → ∀ r ∈ uIcc 0 τ, Φ r y ∈ V :=
    fun {y} hy {τ} hτ r hr =>
    (hη₀P r ((abs_le_abs_of_mem_uIcc_zero hr).trans hτ)).1 _ hy
  have hheight : ∀ {y}, y ∈ K → ∀ {τ}, |τ| ≤ η₀ → P.height (Φ τ y) = P.height y + τ :=
    fun {y} hy {τ} hτ => by
      rw [hΦ.apply_eq_add_mul hh (c := 1) fun r hr => (hX _ (hV' hy hτ r hr)).1, one_mul]
  have hsign : ∀ {y}, y ∈ K → |P.sign y| ≤ δ / 2 → ∀ {τ}, |τ| ≤ η₀ →
      P.sign (Φ τ y) = P.sign y := fun {y} hy hs {τ} hτ => by
    rw [hΦ.apply_eq_add_mul P.contMDiff_sign (c := 0) fun r hr => (hX _ (hV' hy hτ r hr)).2.2.1 ?_,
      zero_mul, add_zero]
    have := (hη₀P r ((abs_le_abs_of_mem_uIcc_zero hr).trans hτ)).2.2.2 y hy
    rw [abs_le] at hs
    rw [abs_lt] at this ⊢
    constructor <;> linarith
  have hconst : ∀ {y}, y ∈ K → |u y| ≤ δ / 2 → 1 / 2 ≤ v y → ∀ {τ}, |τ| ≤ η₀ →
      u (Φ τ y) = u y ∧ 0 < v (Φ τ y) := fun {y} hy hs hre {τ} hτ => by
    have hsmall : ∀ r ∈ uIcc 0 τ, |u (Φ r y)| < δ ∧ 0 < v (Φ r y) := fun r hr => by
      obtain ⟨-, h1, h2, -⟩ := hη₀P r ((abs_le_abs_of_mem_uIcc_zero hr).trans hτ)
      have h1' := abs_lt.1 (h1 y hy)
      have h2' := abs_lt.1 (h2 y hy)
      exact ⟨abs_lt.2 ⟨by linarith [(abs_le.1 hs).1], by linarith [(abs_le.1 hs).2]⟩, by linarith⟩
    refine ⟨?_, (hsmall τ right_mem_uIcc).2⟩
    rw [hΦ.apply_eq_add_mul hu (c := 0) fun r hr => (hX _ (hV' hy hτ r hr)).2.1 (hsmall r hr).1
      (hsmall r hr).2, zero_mul, add_zero]
  -- the cut-off
  set χ : ℝ → ℝ := fun t =>
    smoothTransition ((2 * η - t) / η) * smoothTransition ((2 * η + t) / η)
  have hχ : ContDiff ℝ ∞ χ :=
    (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const η)).mul
      (smoothTransition.contDiff.comp ((contDiff_const.add contDiff_id).div_const η))
  have hχ1 : ∀ t, |t| ≤ η → χ t = 1 := fun t ht => by
    rw [abs_le] at ht
    simp only [χ]
    rw [smoothTransition.one_of_one_le ((one_le_div hη).2 (by linarith)),
      smoothTransition.one_of_one_le ((one_le_div hη).2 (by linarith)), one_mul]
  have hχ0 : ∀ t, 2 * η ≤ t → χ t = 0 := fun t ht => by
    simp only [χ]
    rw [smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le), zero_mul]
  have hχI : ∀ t, χ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
      mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
        (smoothTransition.le_one _)⟩
  have hχη : ∀ t, |-(χ t * t)| ≤ η₀ := fun t => by
    rw [abs_neg, abs_mul, abs_of_nonneg (hχI t).1]
    rcases le_or_gt |t| (2 * η) with h | h
    · exact (mul_le_of_le_one_left (abs_nonneg t) (hχI t).2).trans (h.trans hηη)
    · have : χ t = 0 := by
        rcases lt_abs.1 h with h' | h'
        · exact hχ0 t h'.le
        · simp only [χ]
          rw [smoothTransition.zero_of_nonpos (x := (2 * η + t) / η)
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le), mul_zero]
      simp [this, hη₀.le]
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => φ (Φ (-(χ (P.height y) * P.height y)) y) :=
    hφ.contMDiff.comp (hΦ.contMDiff.comp
      (((hχ.contMDiff.comp hh).mul hh).neg.prodMk contMDiff_id))
  -- on the piece the map moves little and keeps the value one
  have hside : ∀ y ∈ P.side, Φ (-(χ (P.height y) * P.height y)) y ∈ P.side := fun y hy => by
    rcases le_or_gt (2 * η) (P.height y) with h | h
    · rwa [hχ0 _ h, zero_mul, neg_zero, hΦ.map_zero]
    have hyK := interior_subset (heK y hy (h.trans hηe))
    show 0 ≤ P.height _
    rw [hheight hyK (hχη _)]
    linarith [mul_le_of_le_one_left (show 0 ≤ P.height y from hy) (hχI (P.height y)).2]
  have hnear : ∀ y ∈ P.side, φ (Φ (-(χ (P.height y) * P.height y)) y) = φ y ∨
      (y ∈ K ∧ |-(χ (P.height y) * P.height y)| ≤ η₀) := fun y hy => by
    rcases le_or_gt (2 * η) (P.height y) with h | h
    · exact Or.inl (by rw [hχ0 _ h, zero_mul, neg_zero, hΦ.map_zero])
    · exact Or.inr ⟨interior_subset (heK y hy (h.trans hηe)), hχη _⟩
  have hfoot : ∀ y ∈ interior K, |P.height y| ≤ η → Φ (-P.height y) y ∈ P.edge ∧
      φ (Φ (-(χ (P.height y) * P.height y)) y) = φ (Φ (-P.height y) y) := fun y hy h => by
    refine ⟨?_, by rw [hχ1 _ h, one_mul]⟩
    show P.height _ = 0
    rw [hheight (interior_subset hy) (by rw [abs_neg]; linarith), add_neg_cancel]
  refine ⟨_, Φ, η, hη, hψ, hΦ.contMDiff, hΦ.map_zero, hΦ.map_add,
    fun y hy => hφ.norm_eq_one _ (hside y hy), fun y hy => ⟨fun h1 => ?_, fun h1 => ?_⟩,
    fun y hy h1 => ?_, ?_, fun y hy h => hfoot y (heK y hy (by linarith))
      (by rwa [abs_of_nonneg (show 0 ≤ P.height y from hy)]),
    fun x hx t ht => ?_, fun x hx => ?_, fun x hx hs => ?_⟩
  · rcases hnear y hy with h | ⟨hyK, hτ⟩
    · rwa [h] at h1
    obtain ⟨-, hdu, hdv, -⟩ := hη₀P _ hτ
    have hu' := abs_lt.1 (hdu y hyK)
    have hv' := abs_lt.1 (hdv y hyK)
    simp only [u, v, h1, Complex.one_im, Complex.one_re] at hu' hv'
    have hc := (hconst hyK (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith) hτ).1
    simp only [u, h1, Complex.one_im] at hc
    exact hφ.eq_one_of_im_eq_zero hy hc.symm (by linarith)
  · rcases hnear y hy with h | ⟨hyK, hτ⟩
    · rw [h, h1]
    obtain ⟨hc, hp⟩ := hconst hyK (by simp [u, h1]; linarith) (by simp [v, h1]; norm_num) hτ
    exact hφ.eq_one_of_im_eq_zero (hside y hy) (by simpa [u, h1] using hc) hp.le
  · rcases le_or_gt (P.height y) (2 * η) with h | h
    · have hu0 : |u y| < δ / 2 := by simp [u, h1, hδ]
      have hv0 : 1 / 2 < v y := by simp [v, h1]; norm_num
      filter_upwards [isOpen_interior.mem_nhds (heK y hy (h.trans_lt hηe)),
        (isOpen_lt hu.continuous.abs continuous_const).mem_nhds hu0,
        (isOpen_lt continuous_const hv).mem_nhds hv0] with z hz hz1 hz2
      exact (hconst (interior_subset hz) (le_of_lt hz1) (le_of_lt hz2) (hχη _)).1
    · filter_upwards [(isOpen_lt continuous_const P.continuous_height).mem_nhds h] with z hz
      rw [hχ0 _ (le_of_lt hz), zero_mul, neg_zero, hΦ.map_zero]
  · set g : N → ℂ := fun y =>
      φ (Φ (-(χ (P.height y) * P.height y)) y) * starRingEnd ℂ (φ y)
    have hn : ∀ y ∈ P.side, ‖g y‖ = 1 ∧ 0 < (g y).re := fun y hy => by
      refine ⟨by simp [g, hφ.norm_eq_one _ (hside y hy), hφ.norm_eq_one y hy], ?_⟩
      have hy1 : (φ y).re * (φ y).re + (φ y).im * (φ y).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hφ.norm_eq_one y hy, one_pow]
      rcases hnear y hy with h | ⟨hyK, hτ⟩
      · simp only [g, h, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        linarith
      obtain ⟨-, hdu, hdv, -⟩ := hη₀P _ hτ
      have h1 := abs_lt.1 (hdu y hyK)
      have h2 := abs_lt.1 (hdv y hyK)
      simp only [g, Complex.mul_re, Complex.conj_re, Complex.conj_im, u, v] at h1 h2 ⊢
      have hz := hφ.norm_eq_one _ (hside y hy)
      have hz1 : (φ (Φ (-(χ (P.height y) * P.height y)) y)).re *
          (φ (Φ (-(χ (P.height y) * P.height y)) y)).re +
          (φ (Φ (-(χ (P.height y) * P.height y)) y)).im *
          (φ (Φ (-(χ (P.height y) * P.height y)) y)).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
      nlinarith [hδ1]
    refine ⟨fun y => Complex.arg (g y), fun y hy => ?_, fun y hy => ?_⟩
    · exact ContinuousAt.comp_continuousWithinAt
        (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hn y hy).2)))
        ((hψ.continuous.mul (Complex.continuous_conj.comp hφ.contMDiff.continuous)
          ).continuousWithinAt)
    · have h1 := Complex.norm_mul_exp_arg_mul_I (g y)
      rw [(hn y hy).1, Complex.ofReal_one, one_mul] at h1
      rw [h1, mul_assoc, Complex.conj_mul', hφ.norm_eq_one y hy]
      simp
  · have h0 : P.height x = 0 := hx
    rw [hheight (interior_subset (hEK hx)) (by rw [abs_of_nonneg ht.1]; linarith [ht.2]), h0,
      zero_add]
  · filter_upwards [isOpen_interior.mem_nhds (hEK hx),
      (isOpen_lt P.continuous_height.abs continuous_const).mem_nhds
        (show |P.height x| < η by simp [show P.height x = 0 from hx, hη])] with y hy hy'
    exact hfoot y hy hy'.le
  · filter_upwards [isOpen_interior.mem_nhds (hEK hx),
      (isOpen_lt P.continuous_height.abs continuous_const).mem_nhds
        (show |P.height x| < η by simp [show P.height x = 0 from hx, hη]),
      (isOpen_lt P.continuous_sign.abs continuous_const).mem_nhds
        (show |P.sign x| < δ / 2 by linarith)] with y hy hy' hy''
    exact hsign (interior_subset hy) (le_of_lt hy'')
      (by rw [abs_neg]; linarith [show |P.height y| < η from hy'])

end Canon.Sutured.Piece

end
