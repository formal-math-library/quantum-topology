import Canon.Other.Proofs.Lemmas.Manifold.KeepingFlow
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.CollarExistence
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.SignedLevel

/-!
# Fields at the crossing of a level and a sheet

Near a sheet a flow moves the imaginary part of the sheet map, near a level transversal to it a
flow moves the level function, and near the edge a field raises the height; each keeps the other
two functions still where these are small.

## Main definitions

* `Canon.Sutured.Piece.CrossingFrame`

## Main results

* `Canon.Sutured.Piece.IsSignedLevel.nonempty_crossingFrame`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- Fields that move the imaginary part of a sheet map, a level function and the height, each
keeping the other two where these are small, with the flows of the first two. -/
structure CrossingFrame (P : Piece N) (φ : N → ℂ) (g : N → ℝ) where
  /-- What is small for the functions that are kept. -/
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius ≤ 1 / 4
  /-- How far the fields reach. -/
  reach : ℝ
  reach_pos : 0 < reach
  reach_le : 8 * reach ≤ radius
  /-- The flow across the sheet. -/
  sheetFlow : ℝ → N → N
  /-- The field across the sheet. -/
  sheetField : N → EuclideanSpace ℝ (Fin 3)
  isFlowOf_sheetFlow : IsFlowOf sheetFlow sheetField
  /-- The flow across the level. -/
  levelFlow : ℝ → N → N
  /-- The field across the level. -/
  levelField : N → EuclideanSpace ℝ (Fin 3)
  isFlowOf_levelFlow : IsFlowOf levelFlow levelField
  /-- The field into the piece. -/
  heightField : N → EuclideanSpace ℝ (Fin 3)
  /-- The speeds. -/
  speed : ℝ
  one_le_speed : 1 ≤ speed
  abs_im_le : ∀ z ∈ P.side, |mvfderiv (𝓡 3) (fun y => (φ y).im) z (levelField z)| ≤ speed ∧
    |mvfderiv (𝓡 3) (fun y => (φ y).im) z (heightField z)| ≤ speed
  abs_gauge_le : ∀ z ∈ P.side, |mvfderiv (𝓡 3) (cutGauge φ) z (levelField z)| ≤ speed ∧
    |mvfderiv (𝓡 3) (cutGauge φ) z (heightField z)| ≤ speed
  abs_level_le : ∀ z ∈ P.side, |mvfderiv (𝓡 3) g z (sheetField z)| ≤ speed ∧
    |mvfderiv (𝓡 3) g z (heightField z)| ≤ speed
  sheet_deriv : ∀ z ∈ P.side, 0 ≤ (φ z).re → |(φ z).im| ≤ 4 * reach →
    mvfderiv (𝓡 3) (fun y => (φ y).im) z (sheetField z) = 1 ∧
      (|g z| ≤ radius → mvfderiv (𝓡 3) g z (sheetField z) = 0) ∧
      (P.height z ≤ radius → mvfderiv (𝓡 3) P.height z (sheetField z) = 0)
  level_deriv : ∀ z ∈ P.side, |g z| ≤ 4 * reach →
    mvfderiv (𝓡 3) g z (levelField z) = 1 ∧
      (|(φ z).im| ≤ radius → 0 ≤ (φ z).re →
        mvfderiv (𝓡 3) (fun y => (φ y).im) z (levelField z) = 0) ∧
      (P.height z ≤ radius → mvfderiv (𝓡 3) P.height z (levelField z) = 0)
  height_deriv : ∀ z ∈ P.side, P.height z ≤ 4 * reach →
    mvfderiv (𝓡 3) P.height z (heightField z) = 1 ∧
      (|(φ z).im| ≤ radius → 0 ≤ (φ z).re →
        mvfderiv (𝓡 3) (fun y => (φ y).im) z (heightField z) = 0) ∧
      (|g z| ≤ radius → mvfderiv (𝓡 3) g z (heightField z) = 0)
  sheet_orbit : ∀ z ∈ P.side, 0 ≤ (φ z).re → |(φ z).im| ≤ 2 * reach → ∀ s, |s| ≤ 2 * reach →
    sheetFlow s z ∈ P.side ∧ 0 < (φ (sheetFlow s z)).re ∧
      (φ (sheetFlow s z)).im = (φ z).im + s ∧
      (|g z| ≤ radius / 2 → g (sheetFlow s z) = g z) ∧ |g (sheetFlow s z) - g z| ≤ radius / 4 ∧
      (P.height z ≤ radius / 2 → P.height (sheetFlow s z) = P.height z) ∧
      |P.height (sheetFlow s z) - P.height z| ≤ radius / 4
  level_orbit : ∀ z ∈ P.side, |g z| ≤ 2 * reach → ∀ t, |t| ≤ 2 * reach →
    levelFlow t z ∈ P.side ∧ g (levelFlow t z) = g z + t ∧
      (|(φ z).im| ≤ radius / 2 → 0 ≤ (φ z).re → φ (levelFlow t z) = φ z) ∧
      |(φ (levelFlow t z)).im - (φ z).im| ≤ radius / 4 ∧
      |(φ (levelFlow t z)).re - (φ z).re| ≤ radius / 4 ∧
      (P.height z ≤ radius / 2 → P.height (levelFlow t z) = P.height z) ∧
      |P.height (levelFlow t z) - P.height z| ≤ radius / 4

variable [T2Space N] [SigmaCompactSpace N] {P : Piece N} {φ : N → ℂ} {g : N → ℝ}

omit [T2Space N] [SigmaCompactSpace N] in
/-- Along a flow with compactly many starting points a smooth function has bounded speed. -/
private theorem exists_abs_mvfderiv_le {Φ : ℝ → N → N} {X : N → EuclideanSpace ℝ (Fin 3)}
    (hΦ : IsFlowOf Φ X) {q : N → ℝ} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q) {K : Set N}
    (hK : IsCompact K) : ∀ᶠ B in atTop, ∀ z ∈ K, |mvfderiv (𝓡 3) q z (X z)| ≤ B := by
  obtain ⟨B, hB⟩ := exists_speed_bound (F := fun _ s x => q (Φ s x))
    (hq.comp (hΦ.contMDiff.comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd))) hK
  filter_upwards [eventually_ge_atTop (max B 0)] with B' hB' z hz
  refine le_trans ?_ hB'
  have hd : HasDerivAt (fun r => q (Φ r z)) (mvfderiv (𝓡 3) q z (X z)) 0 := by
    have h := hasDerivAt_comp_integralCurve (hΦ.isIntegralCurve z) (g := q) (s := 0)
      ((hq _).mdifferentiableAt (by simp))
    exact h.congr_deriv (by rw [hΦ.map_zero]; rfl)
  have h := hd.hasFDerivAt.le_of_lip' (C := max B 0) (le_max_right _ _) ?_
  · simpa using h
  filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with r hr
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (hB z hz 0 (by norm_num) r hr 0 (by norm_num)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [SigmaCompactSpace N] in
/-- Points of a compact set where a function is at most a small number lie in an open set that
holds those where it is not positive. -/
private theorem eventually_forall_le_mem {K V : Set N} (hK : IsCompact K) {l : N → ℝ}
    (hl : Continuous l) (hV : IsOpen V) (h : ∀ z ∈ K, l z ≤ 0 → z ∈ V) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ z ∈ K, l z ≤ τ → z ∈ V := by
  rcases (K \ V).eq_empty_or_nonempty with he | hne
  · exact Eventually.of_forall fun τ z hz _ => by_contra fun h => (he.le ⟨hz, h⟩ :)
  obtain ⟨y, hy, hmin⟩ := (hK.diff hV).exists_isMinOn hne hl.continuousOn
  have hy0 : 0 < l y := lt_of_not_ge fun h' => hy.2 (h y hy.1 h')
  filter_upwards [eventually_lt_nhds hy0] with τ hτ z hz hlz
  exact by_contra fun hzV => ((hmin ⟨hz, hzV⟩ : l y ≤ l z).trans hlz).not_gt hτ

/-- The fields exist where a signed level is transversal to a sheet. -/
theorem IsSignedLevel.nonempty_crossingFrame (hg : P.IsSignedLevel g) (hφ : P.IsSheet φ)
    (htr : ∀ x ∈ P.sheet φ, g x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, g y)) x)) :
    Nonempty (P.CrossingFrame φ g) := by
  set u : N → ℝ := fun y => (φ y).im
  set H := P.height
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := hφ.contMDiff_im
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H := P.isCompactSide.contMDiff
  have hG := hg.contMDiff
  have hD : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (cutGauge φ) := contMDiff_cutGauge hφ.contMDiff
  have hre : Continuous fun y => (φ y).re :=
    Complex.continuous_re.comp hφ.contMDiff.continuous
  have hd : ∀ {q : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q → ∀ y,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) q y := fun hq y => (hq y).mdifferentiableAt (by simp)
  set w : N → ℝ := fun y => max |u y| (-(φ y).re)
  have hw : Continuous w := hu.continuous.abs.max hre.neg
  have hwle : ∀ {y : N} {a : ℝ}, |u y| ≤ a → 0 ≤ (φ y).re → w y ≤ a := fun {y a} h1 h2 =>
    max_le h1 (by linarith [(abs_nonneg (u y)).trans h1])
  have hone : ∀ y ∈ P.side, w y ≤ 0 → φ y = 1 := fun y hy hwy => by
    have h1 := (le_max_left |u y| (-(φ y).re)).trans hwy
    have h2 : -(φ y).re ≤ 0 := (le_max_right |u y| (-(φ y).re)).trans hwy
    exact hφ.eq_one_of_im_eq_zero hy (abs_nonpos_iff.1 h1) (by linarith)
  -- the triple at the common zeros
  have htri : ∀ y, H y = 0 → g y = 0 → φ y = 1 → ∀ a b c : ℝ, ∃ v,
      mvfderiv (𝓡 3) u y v = a ∧ mvfderiv (𝓡 3) g y v = b ∧ mvfderiv (𝓡 3) H y v = c :=
    fun y h1 h2 h3 => (surjective_mfderiv_triple_iff (hd hu y) (hd hG y) (hd hH y)).1
      (hg.surjective_triple hφ h1 h2 h3)
  set S := P.sheet φ
  set T := P.side ∩ g ⁻¹' {0}
  have hSc : IsCompact S := hφ.isCompact_sheet
  have hE : IsCompact P.edge := P.isCompact_edge
  have e₁ := exists_pos_surjective_mfderiv (hu.prodMk_space hG) hSc hG.continuous.abs
    fun y hy h => htr y hy (abs_nonpos_iff.1 h)
  have e₂ := exists_pos_surjective_mfderiv (hu.prodMk_space hH) hSc hH.continuous fun y hy h =>
    surjective_mfderiv_swap_pair (hd hu y) (hd hH y)
      (hφ.transverse y (le_antisymm h hy.1) hy.2)
  have e₃ := exists_pos_surjective_mfderiv ((hu.prodMk_space hG).prodMk_space hH) hSc
    (hG.continuous.abs.max hH.continuous) fun y hy h =>
      hg.surjective_triple hφ (le_antisymm ((le_max_right |g y| (H y)).trans h) hy.1)
        (abs_nonpos_iff.1 ((le_max_left _ (H y)).trans h)) hy.2
  have e₄ := exists_pos_surjective_mfderiv (hG.prodMk_space hu) hg.isCompact hw fun y hy h =>
    surjective_mfderiv_swap_pair (hd hG y) (hd hu y) (htr y ⟨hy.1, hone y hy.1 h⟩ hy.2)
  have e₅ := exists_pos_surjective_mfderiv (hG.prodMk_space hH) hg.isCompact hH.continuous
    fun y hy h => surjective_mfderiv_swap_pair (hd hG y) (hd hH y)
      (hg.transverse y (le_antisymm h hy.1) hy.2)
  have e₆ := exists_pos_surjective_mfderiv ((hG.prodMk_space hu).prodMk_space hH) hg.isCompact
    (hw.max hH.continuous) fun y hy h => by
      have h0 := le_antisymm ((le_max_right (w y) (H y)).trans h) hy.1
      refine (surjective_mfderiv_triple_iff (hd hG y) (hd hu y) (hd hH y)).2 fun a b c => ?_
      obtain ⟨v, h1, h2, h3⟩ :=
        htri y h0 hy.2 (hone y hy.1 ((le_max_left _ (H y)).trans h)) b a c
      exact ⟨v, h2, h1, h3⟩
  have e₇ := exists_pos_surjective_mfderiv (hH.prodMk_space hu) hE hw fun y hy h =>
    hφ.transverse y hy (hone y (show 0 ≤ H y from hy.ge) h)
  have e₈ := exists_pos_surjective_mfderiv (hH.prodMk_space hG) hE hG.continuous.abs
    fun y hy h => hg.transverse y hy (abs_nonpos_iff.1 h)
  have e₉ := exists_pos_surjective_mfderiv ((hH.prodMk_space hu).prodMk_space hG) hE
    (hw.max hG.continuous.abs) fun y hy h => by
      refine (surjective_mfderiv_triple_iff (hd hH y) (hd hu y) (hd hG y)).2 fun a b c => ?_
      obtain ⟨v, h1, h2, h3⟩ := htri y hy (abs_nonpos_iff.1 ((le_max_right (w y) _).trans h))
        (hone y (show 0 ≤ H y from hy.ge) ((le_max_left _ |g y|).trans h)) b c a
      exact ⟨v, h3, h1, h2⟩
  obtain ⟨τ₀, hτ₀, hall⟩ := exists_pos_forall_abs_le ((((((((e₁.and e₂).and e₃).and e₄).and e₅).and
    e₆).and e₇).and e₈).and e₉)
  set τ := min τ₀ (1 / 4)
  have hτ : 0 < τ := lt_min hτ₀ (by norm_num)
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨k₁, k₂⟩, k₃⟩, k₄⟩, k₅⟩, k₆⟩, k₇⟩, k₈⟩, k₉⟩ :=
    hall τ (by rw [abs_of_pos hτ]; exact min_le_left _ _)
  set A₁ : Set N := {y | |g y| ≤ τ}
  set A₂ : Set N := {y | H y ≤ τ}
  set A₃ : Set N := {y | |u y| ≤ τ ∧ 0 ≤ (φ y).re}
  have hA₁ : IsClosed A₁ := isClosed_le hG.continuous.abs continuous_const
  have hA₂ : IsClosed A₂ := isClosed_le hH.continuous continuous_const
  have hA₃ : IsClosed A₃ :=
    (isClosed_le hu.continuous.abs continuous_const).inter (isClosed_le continuous_const hre)
  obtain ⟨Φs, Xs, Vs, hΦs, hVs, hSV, hXs⟩ := exists_flow_keeping hu hG hH hSc hA₁ hA₂
    (fun y hy => hφ.regular y hy.1 hy.2) (fun y hy h => k₁ y hy h) (fun y hy h => k₂ y hy h)
    fun y hy h h' => k₃ y hy (max_le h h')
  obtain ⟨Φl, Xl, Vl, hΦl, hVl, hTV, hXl⟩ := exists_flow_keeping hG hu hH hg.isCompact hA₃ hA₂
    (fun y hy => hg.regular y hy.1 hy.2) (fun y hy h => k₄ y hy (hwle h.1 h.2))
    (fun y hy h => k₅ y hy h) fun y hy h h' => k₆ y hy (max_le (hwle h.1 h.2) h')
  obtain ⟨Φh, Xh, Vh, hΦh, hVh, hEV, hXh⟩ := exists_flow_keeping hH hu hG hE hA₃ hA₁
    (fun y hy => P.isCompactSide.regular y hy) (fun y hy h => k₇ y hy (hwle h.1 h.2))
    (fun y hy h => k₈ y hy h) fun y hy h h' => k₉ y hy (max_le (hwle h.1 h.2) h')
  have hside := P.isCompact_side
  obtain ⟨a, ha, hnear⟩ := exists_pos_forall_abs_le
    (((eventually_forall_le_mem hside hw hVs fun z hz h => hSV ⟨hz, hone z hz h⟩).and
      (eventually_forall_le_mem hside hG.continuous.abs hVl
        fun z hz h => hTV ⟨hz, abs_nonpos_iff.1 h⟩)).and
      (eventually_forall_le_mem hside hH.continuous hVh fun z hz h => hEV (le_antisymm h hz)))
  obtain ⟨⟨ns, nl⟩, nh⟩ := hnear a (abs_of_pos ha).le
  set Ks := P.side ∩ {z | w z ≤ a}
  set Kl := P.side ∩ {z | |g z| ≤ a}
  have hKs : IsCompact Ks := hside.inter_right (isClosed_le hw continuous_const)
  have hKl : IsCompact Kl := hside.inter_right (isClosed_le hG.continuous.abs continuous_const)
  have hq : (0 : ℝ) < τ / 4 := by linarith
  obtain ⟨b, hb, hshort⟩ := exists_pos_forall_abs_le
    ((((eventually_forall_mem_flow hΦs hKs hVs fun z hz => ns z hz.1 hz.2).and
      (eventually_forall_abs_sub_lt hΦs hKs hG.continuous hq)).and
      ((eventually_forall_abs_sub_lt hΦs hKs hH.continuous hq).and
        (eventually_forall_abs_sub_lt hΦs hKs hre hq))).and
    (((eventually_forall_mem_flow hΦl hKl hVl fun z hz => nl z hz.1 hz.2).and
      (eventually_forall_abs_sub_lt hΦl hKl hu.continuous hq)).and
      ((eventually_forall_abs_sub_lt hΦl hKl hH.continuous hq).and
        (eventually_forall_abs_sub_lt hΦl hKl hre hq))))
  set r := min (min a b) τ / 16
  have hr : 0 < r := by positivity
  have hr' : 4 * r ≤ a ∧ 2 * r ≤ b ∧ 16 * r ≤ τ := by
    have h1 := (min_le_left (min a b) τ).trans (min_le_left a b)
    have h2 := (min_le_left (min a b) τ).trans (min_le_right a b)
    have h3 := min_le_right (min a b) τ
    refine ⟨?_, ?_, ?_⟩ <;> simp only [r] <;> linarith
  have hsq : ∀ z ∈ P.side, (φ z).re * (φ z).re + u z * u z = 1 := fun z hz => by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hφ.norm_eq_one z hz, one_pow]
  obtain ⟨C, hC, hC1⟩ := (((((exists_abs_mvfderiv_le hΦl hu hside).and
    (exists_abs_mvfderiv_le hΦh hu hside)).and ((exists_abs_mvfderiv_le hΦl hD hside).and
    (exists_abs_mvfderiv_le hΦh hD hside))).and ((exists_abs_mvfderiv_le hΦs hG hside).and
    (exists_abs_mvfderiv_le hΦh hG hside))).and (eventually_ge_atTop (1 : ℝ))).exists
  obtain ⟨⟨hCu, hCD⟩, hCg⟩ := hC
  refine ⟨{
    radius := τ
    radius_pos := hτ
    radius_le := min_le_right _ _
    reach := r
    reach_pos := hr
    reach_le := by linarith [hr'.2.2]
    sheetFlow := Φs
    sheetField := Xs
    isFlowOf_sheetFlow := hΦs
    levelFlow := Φl
    levelField := Xl
    isFlowOf_levelFlow := hΦl
    heightField := Xh
    speed := C
    one_le_speed := hC1
    abs_im_le := fun z hz => ⟨hCu.1 z hz, hCu.2 z hz⟩
    abs_gauge_le := fun z hz => ⟨hCD.1 z hz, hCD.2 z hz⟩
    abs_level_le := fun z hz => ⟨hCg.1 z hz, hCg.2 z hz⟩
    sheet_deriv := fun z hz h1 h2 => ?_
    level_deriv := fun z hz h => ?_
    height_deriv := fun z hz h => ?_
    sheet_orbit := fun z hz h1 h2 s hs => ?_
    level_orbit := fun z hz h t ht => ?_ }⟩
  · exact hXs z (ns z hz (hwle (h2.trans hr'.1) h1))
  · obtain ⟨x1, x2, x3⟩ := hXl z (nl z hz (h.trans hr'.1))
    exact ⟨x1, fun h1 h2 => x2 ⟨h1, h2⟩, x3⟩
  · obtain ⟨x1, x2, x3⟩ := hXh z (nh z hz (h.trans hr'.1))
    exact ⟨x1, fun h1 h2 => x2 ⟨h1, h2⟩, x3⟩
  · have hzK : z ∈ Ks := ⟨hz, hwle (by linarith) h1⟩
    have hall' : ∀ q ∈ uIcc 0 s, Φs q z ∈ Vs ∧ |g (Φs q z) - g z| < τ / 4 ∧
        |H (Φs q z) - H z| < τ / 4 ∧ |(φ (Φs q z)).re - (φ z).re| < τ / 4 := fun q hq' => by
      obtain ⟨⟨⟨p1, p2⟩, p3, p4⟩, -⟩ :=
        hshort q (((abs_le_abs_of_mem_uIcc_zero hq').trans hs).trans hr'.2.1)
      exact ⟨p1 z hzK, p2 z hzK, p3 z hzK, p4 z hzK⟩
    obtain ⟨-, q2, q3, q4⟩ := hall' s right_mem_uIcc
    have hus : u (Φs s z) = u z + s := by
      simpa using hΦs.apply_eq_add_mul hu (c := 1) fun q hq' => (hXs _ (hall' q hq').1).1
    have hg' : |g z| ≤ τ / 2 → g (Φs s z) = g z := fun hgz => by
      simpa using hΦs.apply_eq_add_mul hG (c := 0) fun q hq' =>
        (hXs _ (hall' q hq').1).2.1 (show |g (Φs q z)| ≤ τ by
          linarith [abs_sub_abs_le_abs_sub (g (Φs q z)) (g z), (hall' q hq').2.1])
    have hH' : H z ≤ τ / 2 → H (Φs s z) = H z := fun hHz => by
      simpa using hΦs.apply_eq_add_mul hH (c := 0) fun q hq' =>
        (hXs _ (hall' q hq').1).2.2 (show H (Φs q z) ≤ τ by
          linarith [(abs_le.1 (hall' q hq').2.2.1.le).2])
    have hz' : Φs s z ∈ P.side := by
      show 0 ≤ H (Φs s z)
      rcases le_or_gt (H z) (τ / 2) with hle | hgt
      · rw [hH' hle]; exact hz
      · linarith [(abs_le.1 q3.le).1]
    refine ⟨hz', ?_, hus, hg', q2.le, hH', q3.le⟩
    have h2' : 2 * r ≤ 1 / 4 := by linarith [hr'.2.2, min_le_right τ₀ (1 / 4 : ℝ)]
    nlinarith [hsq z hz, abs_le.1 h2, (abs_le.1 q4.le).1, min_le_right τ₀ (1 / 4 : ℝ)]
  · have hzK : z ∈ Kl := ⟨hz, show |g z| ≤ a by linarith⟩
    have hall' : ∀ q ∈ uIcc 0 t, Φl q z ∈ Vl ∧ |u (Φl q z) - u z| < τ / 4 ∧
        |H (Φl q z) - H z| < τ / 4 ∧ |(φ (Φl q z)).re - (φ z).re| < τ / 4 := fun q hq' => by
      obtain ⟨-, ⟨p1, p2⟩, p3, p4⟩ :=
        hshort q (((abs_le_abs_of_mem_uIcc_zero hq').trans ht).trans hr'.2.1)
      exact ⟨p1 z hzK, p2 z hzK, p3 z hzK, p4 z hzK⟩
    obtain ⟨-, q2, q3, q4⟩ := hall' t right_mem_uIcc
    have hgt' : g (Φl t z) = g z + t := by
      simpa using hΦl.apply_eq_add_mul hG (c := 1) fun q hq' => (hXl _ (hall' q hq').1).1
    have hH' : H z ≤ τ / 2 → H (Φl t z) = H z := fun hHz => by
      simpa using hΦl.apply_eq_add_mul hH (c := 0) fun q hq' =>
        (hXl _ (hall' q hq').1).2.2 (show H (Φl q z) ≤ τ by
          linarith [(abs_le.1 (hall' q hq').2.2.1.le).2])
    have hside' : ∀ q ∈ uIcc 0 t, Φl q z ∈ P.side := fun q hq' => by
      show 0 ≤ H (Φl q z)
      rcases le_or_gt (H z) (τ / 2) with hle | hgt
      · have : H (Φl q z) = H z := by
          simpa using hΦl.apply_eq_add_mul hH (c := 0) fun p hp =>
            have hp' := uIcc_subset_uIcc_left hq' hp
            (hXl _ (hall' p hp').1).2.2 (show H (Φl p z) ≤ τ by
              linarith [(abs_le.1 (hall' p hp').2.2.1.le).2])
        rw [this]; exact hz
      · linarith [(abs_le.1 (hall' q hq').2.2.1.le).1]
    refine ⟨hside' t right_mem_uIcc, hgt', fun h1 h2 => ?_, q2.le, q4.le, hH', q3.le⟩
    have hτ4 : τ ≤ 1 / 4 := min_le_right _ _
    have hpos : ∀ q ∈ uIcc 0 t, 0 ≤ (φ (Φl q z)).re := fun q hq' => by
      nlinarith [hsq z hz, abs_le.1 h1, (abs_le.1 (hall' q hq').2.2.2.le).1]
    have hu' : u (Φl t z) = u z := by
      simpa using hΦl.apply_eq_add_mul hu (c := 0) fun q hq' =>
        (hXl _ (hall' q hq').1).2.1 ⟨show |u (Φl q z)| ≤ τ by
          linarith [abs_sub_abs_le_abs_sub (u (Φl q z)) (u z), (hall' q hq').2.1],
          hpos q hq'⟩
    refine Complex.ext ?_ hu'
    have e1 := hsq z hz
    have e2 := hsq _ (hside' t right_mem_uIcc)
    rw [hu'] at e2
    nlinarith [hpos t right_mem_uIcc]

end Canon.Sutured.Piece

end
