import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.GeneralPosition

/-!
# Crossing sheets

A sheet and a turn of it that crosses it. In a band about the first the angle of the second is
the signed turn plus the turning function, constant along the orbits near the crossings and of
constant sign of sine elsewhere. Conjugation turns the slab upside down.

## Main definitions

* `Canon.Sutured.IsCrossingTurn`, `Canon.Sutured.IsCrossingTurn.Band`
* `Canon.Sutured.PiecesNonpos`, `Canon.Sutured.SlabNonpos`

## Main results

* `Canon.Sutured.IsCrossingTurn.nonempty_band`, `Canon.Sutured.IsCrossingTurn.eventually_slab`
* `Canon.Sutured.IsCrossingTurn.sin_sign_iff`
* `Canon.Sutured.IsTautSlab.conj`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A sheet and a turn of it that is a sheet crossing it transversally. -/
structure IsCrossingTurn (φ : N → ℂ) (u : N → ℝ) : Prop where
  isCircleSheet : IsCircleSheet φ
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u
  isCircleSheet_turn : IsCircleSheet (turn φ u)
  crosses : Crosses φ (turn φ u)

/-- No piece of the first sheet cut along the second has positive Euler characteristic. -/
def PiecesNonpos (φ : N → ℂ) (u : N → ℝ) : Prop :=
  ∀ σ : ℝ, σ = 1 ∨ σ = -1 → EulerNonpos ({x | φ x = 1} ∩ {x | 0 ≤ σ * sin (π * u x)})

/-- In thin enough slabs no part of the turned sheet has positive Euler characteristic. -/
def SlabNonpos (φ : N → ℂ) (u : N → ℝ) : Prop :=
  ∀ᶠ η in 𝓝[>] (0 : ℝ),
    EulerNonpos ({x | turn φ u x = 1} ∩ {x | turnWidth η ≤ Complex.normSq (φ x - 1)})

theorem sheetTurn_eq_nearTurn {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) (hre : 1 / 4 ≤ z.re) :
    sheetTurn z = nearTurn z + if z.im < 0 then 1 else 0 := by
  rw [nearTurn_eq hre, sheetTurn_eq_signedTurn hz h1 (by linarith)]

theorem nearTurn_neg_iff {z : ℂ} (hre : 1 / 4 ≤ z.re) : nearTurn z < 0 ↔ z.im < 0 := by
  rw [nearTurn_eq hre, signedTurn, div_lt_iff₀ two_pi_pos, zero_mul, arctan_lt_zero,
    div_lt_iff₀ (by linarith), zero_mul]

theorem nearTurn_conj (z : ℂ) : nearTurn (conj z) = -nearTurn z := by
  simp [nearTurn, signedTurn, neg_div, arctan_neg]

/-- In the right half the squared distance from one is given by the signed turn. -/
theorem normSq_sub_one_eq_turnWidth {z : ℂ} (hz : ‖z‖ = 1) (hre : 1 / 4 ≤ z.re) :
    Complex.normSq (z - 1) = turnWidth (nearTurn z) := by
  conv_lhs => rw [← exp_signedTurn hz (by linarith : 0 < z.re)]
  rw [normSq_sub_one (Circle.norm_coe _), Circle.coe_exp, Complex.exp_ofReal_mul_I_re, turnWidth,
    nearTurn_eq hre]

theorem turnWidth_le_turnWidth_iff {s η : ℝ} (hs : |s| ≤ 1 / 2) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    turnWidth s ≤ turnWidth η ↔ |s| ≤ η := by
  have hc : cos (2 * π * s) = cos (2 * π * |s|) := by
    rcases abs_choice s with h | h <;> rw [h]
    rw [mul_neg, cos_neg]
  have hm : ∀ t ∈ Icc (0 : ℝ) (1 / 2), 2 * π * t ∈ Icc (0 : ℝ) π := fun t ht =>
    ⟨mul_nonneg two_pi_pos.le ht.1, by nlinarith [pi_pos, ht.2]⟩
  rw [turnWidth, turnWidth, hc]
  refine ⟨fun h => le_of_mul_le_mul_left ((strictAntiOn_cos.le_iff_ge (hm η ⟨h0, h1⟩)
    (hm |s| ⟨abs_nonneg s, hs⟩)).1 (by linarith)) two_pi_pos, fun h => ?_⟩
  linarith [(strictAntiOn_cos.le_iff_ge (hm η ⟨h0, h1⟩) (hm |s| ⟨abs_nonneg s, hs⟩)).2
    (mul_le_mul_of_nonneg_left h two_pi_pos.le)]

/-- Numbers between the same two integers have sines of the same sign. -/
theorem sin_mul_sin_pos {s t : ℝ} {k : ℤ} (hs : s ∈ Ioo (k : ℝ) (k + 1))
    (ht : t ∈ Ioo (k : ℝ) (k + 1)) : 0 < sin (π * s) * sin (π * t) := by
  have h : ∀ r ∈ Ioo (k : ℝ) (k + 1), 0 < sin (π * (r - k)) := fun r hr =>
    sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (sub_pos.2 hr.1)) (by nlinarith [pi_pos, hr.2])
  have he : ∀ r : ℝ, sin (π * r) = (-1) ^ k * sin (π * (r - k)) := fun r => by
    rw [show π * r = π * (r - k) + k * π by ring, sin_add_int_mul_pi]
  rw [he s, he t, mul_mul_mul_comm, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul,
    zpow_mul]
  simpa using mul_pos (h s hs) (h t ht)

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Off the first sheet the turned map is the exponential of the sum of the turns. -/
theorem turn_eq_exp_sheetTurn {φ : N → ℂ} {u : N → ℝ} {x : N} (hn : ‖φ x‖ = 1)
    (hx : φ x ≠ 1) : turn φ u x = (Circle.exp (2 * π * (sheetTurn (φ x) + u x)) : ℂ) := by
  rw [mul_add, Circle.exp_add, Circle.coe_mul, exp_sheetTurn hn hx]
  rfl

theorem coe_exp_eq_one_iff {t : ℝ} :
    (Circle.exp (2 * π * t) : ℂ) = 1 ↔ sin (π * t) = 0 := by
  rw [sin_eq_zero_iff, Circle.coe_eq_one, Circle.exp_eq_one]
  exact exists_congr fun n => ⟨fun h => by linear_combination (-(1 : ℝ) / 2) * h,
    fun h => by linear_combination (-2 : ℝ) * h⟩

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem conj_turn (φ : N → ℂ) (u : N → ℝ) :
    turn (fun x => conj (φ x)) (fun x => -u x) = fun x => conj (turn φ u x) := by
  funext x
  show conj (φ x) * (Circle.exp (2 * π * -u x) : ℂ) =
    conj (φ x * (Circle.exp (2 * π * u x) : ℂ))
  rw [show 2 * π * -u x = -(2 * π * u x) by ring, Circle.exp_neg, Circle.coe_inv_eq_conj,
    (starRingEnd ℂ).map_mul]

theorem IsTautSlab.conj {φ : N → ℂ} (hφ : ∀ x, ‖φ x‖ = 1) (ht : IsTautSlab φ) :
    IsTautSlab fun x => conj (φ x) := by
  obtain ⟨ε, hε, h⟩ := ht
  have hn : ∀ x, Complex.normSq (conj (φ x) - 1) = Complex.normSq (φ x - 1) := fun x => by
    rw [← Complex.normSq_conj, map_sub, Complex.conj_conj, map_one]
  have hone : {x | conj (φ x) = 1} = {x | φ x = 1} :=
    Set.ext fun x => (map_eq_one_iff _ (starRingEnd ℂ).injective :)
  refine ⟨min ε 1, lt_min hε one_pos, fun δ hδ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  rw [hone]
  rw [show {x | δ ≤ Complex.normSq (conj (φ x) - 1)} = {x | δ ≤ Complex.normSq (φ x - 1)} from
    Set.ext fun x => by simp only [mem_ofPred_eq, hn]]
  simp only [hn]
  refine ⟨h1, h2, fun g hg hreg hedge hfree => ?_⟩
  have hz : (fun x => -g x) ⁻¹' {0} = g ⁻¹' {0} := Set.ext fun x => by simp
  have := h3 (fun x => -g x) hg.neg (fun x hx h0 hd => hreg x hx (neg_eq_zero.1 h0) ?_)
    (fun x hx => ⟨neg_ne_zero.2 (hedge x hx).1, ?_⟩) (hz ▸ hfree)
  · rwa [hz] at this
  · have hd' := ((hg x).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt.neg.mfderiv
    rw [show (fun y => -g y) = -g from rfl, hd'] at hd
    exact neg_eq_zero.1 hd
  · have h4 := (hedge x hx).2
    rw [Complex.conj_im, neg_lt_zero] at h4
    have hsq := Complex.normSq_apply (φ x - 1)
    rw [show Complex.normSq (φ x - 1) = δ from hx, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, sub_zero] at hsq
    have hnφ := hn x
    have him : (φ x).im ≠ 0 := fun h0 => by
      rw [h0, mul_zero, add_zero] at hsq
      have hb := Complex.normSq_apply (φ x)
      rw [h0, mul_zero, add_zero, Complex.normSq_eq_norm_sq, hφ x, one_pow] at hb
      nlinarith [hδ.1, hδ.2.trans (min_le_right ε 1), sq_nonneg ((φ x).re - 1)]
    exact ⟨fun hg0 => lt_of_le_of_ne (not_lt.1 fun hlt => by linarith [h4.2 hlt])
      him, fun h0 => neg_pos.2 (lt_of_le_of_ne (not_lt.1 fun hlt => by
        linarith [h4.1 hlt]) (hedge x hx).1)⟩

/-- The conjugate pair crosses too. -/
theorem IsCrossingTurn.conj {φ : N → ℂ} {u : N → ℝ} (h : IsCrossingTurn φ u) :
    IsCrossingTurn (fun x => conj (φ x)) (fun x => -u x) := by
  refine ⟨h.isCircleSheet.conj, h.contMDiff.neg,
    conj_turn φ u ▸ h.isCircleSheet_turn.conj, fun x hx hx' q => ?_⟩
  rw [conj_turn] at hx' ⊢
  obtain ⟨v, hv⟩ := h.crosses x ((map_eq_one_iff _ (starRingEnd ℂ).injective).1 hx)
    ((map_eq_one_iff _ (starRingEnd ℂ).injective).1 hx')
    (-(show ℝ × ℝ from q).1, -(show ℝ × ℝ from q).2)
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have d1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x :=
    (Complex.imCLM.contMDiff.comp h.isCircleSheet.contMDiff).mdifferentiableAt hd0
  have d2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (turn φ u y).im) x :=
    (Complex.imCLM.contMDiff.comp h.isCircleSheet_turn.contMDiff).mdifferentiableAt hd0
  have e1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => ((starRingEnd ℂ) (φ y)).im) x _ :=
    d1.hasMFDerivAt.neg.congr_of_eventuallyEq (Eventually.of_forall fun y => Complex.conj_im _)
  have e2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => ((starRingEnd ℂ) (turn φ u y)).im) x _ :=
    d2.hasMFDerivAt.neg.congr_of_eventuallyEq (Eventually.of_forall fun y => Complex.conj_im _)
  have h1 := (mfderiv_pair_apply d1 d2 v).symm.trans hv
  refine ⟨v, (mfderiv_pair_apply e1.mdifferentiableAt e2.mdifferentiableAt v).trans ?_⟩
  rw [e1.mfderiv, e2.mfderiv]
  refine Prod.ext ?_ ?_
  · show -(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x v) = _
    rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x v) = _ from
      congrArg Prod.fst h1]
    exact neg_neg _
  · show -(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (turn φ u y).im) x v) = _
    rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (turn φ u y).im) x v) = _ from
      congrArg Prod.snd h1]
    exact neg_neg _

namespace IsCrossingTurn

variable {φ : N → ℂ} {u : N → ℝ} (h : IsCrossingTurn φ u)
include h


theorem contMDiff_angle : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => nearTurn (φ x) + u x :=
  (contMDiff_nearTurn h.isCircleSheet.contMDiff).add h.contMDiff

variable [IsManifold (𝓡 3) ∞ N]

omit h in
/-- A band about the first sheet adapted to the angle of the second. -/
abbrev Band (_h : IsCrossingTurn φ u) : Type :=
  CrossingBand {x | 3 / 4 < (φ x).re} (fun x => nearTurn (φ x))
    (fun x => nearTurn (φ x) + u x)

omit [IsManifold (𝓡 3) ∞ N] in
theorem mem_sheet_iff {x : N} :
    x ∈ {x | 3 / 4 < (φ x).re} ∧ nearTurn (φ x) = 0 ↔ φ x = 1 :=
  Set.ext_iff.1 h.isCircleSheet.nearTurn_level.1 x

theorem nonempty_band [T2Space N] [CompactSpace N] : Nonempty h.Band := by
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hG := contMDiff_nearTurn h.isCircleSheet.contMDiff
  obtain ⟨hlev, hreg⟩ := h.isCircleSheet.nearTurn_level
  refine nonempty_crossingBand
    (isOpen_lt continuous_const (Complex.continuous_re.comp h.isCircleSheet.contMDiff.continuous))
    hG h.contMDiff_angle
    (hlev ▸ (isClosed_eq h.isCircleSheet.contMDiff.continuous continuous_const).isCompact)
    (fun x hx h0 => hreg x (h.mem_sheet_iff.1 ⟨hx, h0⟩)) fun x hx h0 n hn q => ?_
  have hx1 := h.mem_sheet_iff.1 ⟨hx, h0⟩
  set a := (show ℝ × ℝ from q).1
  set b := (show ℝ × ℝ from q).2
  obtain ⟨v, hv⟩ := h.crosses.surjective_angle h.isCircleSheet.contMDiff h.contMDiff hx1 (n := n)
    (by rw [← hn, h0, zero_add]) ((2 * π * a, b - a) : ℝ × ℝ)
  have hi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x :=
    (Complex.imCLM.contMDiff.comp h.isCircleSheet.contMDiff).mdifferentiableAt hd0
  have h1 := (mfderiv_pair_apply hi ((h.contMDiff x).mdifferentiableAt hd0) v).symm.trans hv
  have e1 := mfderiv_im_of_angle (f := φ) (θ := fun y => nearTurn (φ y)) (n := 0)
    ((hG x).mdifferentiableAt hd0) (eventually_of_mem ((isOpen_lt continuous_const
      (Complex.continuous_re.comp h.isCircleSheet.contMDiff.continuous)).mem_nhds hx)
      fun y (hy : 3 / 4 < (φ y).re) => by
        rw [nearTurn_eq (by linarith),
          exp_signedTurn (h.isCircleSheet.norm_eq_one y) (by linarith)])
    (by rw [h0, Int.cast_zero]) v
  have hA : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => nearTurn (φ y)) x v) = a :=
    mul_left_cancel₀ two_pi_pos.ne' (e1.symm.trans (congrArg Prod.fst h1))
  refine ⟨v, (mfderiv_pair_apply ((hG x).mdifferentiableAt hd0)
    ((h.contMDiff_angle x).mdifferentiableAt hd0) v).trans (Prod.ext hA ?_)⟩
  have hdd := (((hG x).mdifferentiableAt hd0).hasMFDerivAt.add
    ((h.contMDiff x).mdifferentiableAt hd0).hasMFDerivAt).mfderiv
  rw [show (fun y => nearTurn (φ y) + u y) = (fun y => nearTurn (φ y)) + u from rfl, hdd]
  show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => nearTurn (φ y)) x v) +
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x v) = b
  rw [hA, show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x v) = b - a from congrArg Prod.snd h1]
  ring

omit [IsManifold (𝓡 3) ∞ N] in
/-- In the right half the angle gives the turned map. -/
theorem turn_eq_one_iff_sin {x : N} (hx : 1 / 4 ≤ (φ x).re) :
    turn φ u x = 1 ↔ sin (π * (nearTurn (φ x) + u x)) = 0 := by
  rw [turn_eq_exp h.isCircleSheet.norm_eq_one hx, coe_exp_eq_one_iff]

omit [IsManifold (𝓡 3) ∞ N] in
/-- At the turned sheet in the right half the angle is regular. -/
theorem mfderiv_angle_ne_zero {x : N} (hre : 1 / 4 < (φ x).re) (hx : turn φ u x = 1) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => nearTurn (φ y) + u y) x ≠ 0 := fun h0 => by
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 ((h.turn_eq_one_iff_sin hre.le).1 hx)
  refine h.isCircleSheet_turn.regular x hx (ContinuousLinearMap.ext
    fun (v : EuclideanSpace ℝ (Fin 3)) => ?_)
  have e := mfderiv_im_of_angle (f := turn φ u) (θ := fun y => nearTurn (φ y) + u y) (n := n)
    ((h.contMDiff_angle x).mdifferentiableAt (by simp)) (eventually_of_mem ((isOpen_lt
      continuous_const (Complex.continuous_re.comp h.isCircleSheet.contMDiff.continuous)).mem_nhds
        hre) fun y hy => turn_eq_exp h.isCircleSheet.norm_eq_one (le_of_lt hy))
    (mul_left_cancel₀ pi_pos.ne' (by linarith)) v
  rw [h0] at e
  exact e.trans (mul_zero _)

/-- Thin slabs about the sheet lie in the band and are cut out there by the signed turn. -/
theorem eventually_slab [CompactSpace N] (b : h.Band) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ η < b.radius ∧ η < 1 / 8 ∧ ∀ x,
      (Complex.normSq (φ x - 1) ≤ turnWidth η ↔ x ∈ b.band ∧ |nearTurn (φ x)| ≤ η) ∧
      (Complex.normSq (φ x - 1) = turnWidth η ↔ x ∈ b.band ∧ |nearTurn (φ x)| = η) := by
  obtain ⟨δ, hδ, hw⟩ := h.isCircleSheet.exists_width b.isOpen_band fun x hx =>
    (b.mem_band_zero (h.mem_sheet_iff.2 hx).1 (h.mem_sheet_iff.2 hx).2).1
  have hev : ∀ᶠ η in 𝓝 (0 : ℝ), turnWidth η < δ ∧ η < b.radius ∧ η < 1 / 8 :=
    (tendsto_turnWidth.eventually (eventually_lt_nhds hδ)).and
      ((eventually_lt_nhds b.radius_pos).and (eventually_lt_nhds (by norm_num)))
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with η hη (h0 : 0 < η)
  obtain ⟨h1, h2, h3⟩ := hη
  refine ⟨h0, h2, h3, fun x => ?_⟩
  have key : x ∈ b.band → (Complex.normSq (φ x - 1) ≤ turnWidth η ↔ |nearTurn (φ x)| ≤ η) ∧
      (Complex.normSq (φ x - 1) = turnWidth η ↔ |nearTurn (φ x)| = η) := fun hb => by
    have hre : 3 / 4 < (φ x).re := b.band_subset hb
    have hab : |nearTurn (φ x)| ≤ 1 / 2 := by
      rw [nearTurn_eq (by linarith)]
      exact abs_le.2 ⟨by linarith [(signedTurn_mem_Ioo (φ x)).1],
        by linarith [(signedTurn_mem_Ioo (φ x)).2]⟩
    rw [normSq_sub_one_eq_turnWidth (h.isCircleSheet.norm_eq_one x) (by linarith)]
    refine ⟨turnWidth_le_turnWidth_iff hab h0.le (by linarith), fun he => ?_, fun he => ?_⟩
    · refine le_antisymm ((turnWidth_le_turnWidth_iff hab h0.le (by linarith)).1 he.le) ?_
      have hη' : |η| ≤ 1 / 2 := by rw [abs_of_pos h0]; linarith
      have hc : turnWidth |nearTurn (φ x)| = turnWidth (nearTurn (φ x)) := by
        rcases abs_choice (nearTurn (φ x)) with e | e <;> simp [e, turnWidth]
      have := (turnWidth_le_turnWidth_iff hη' (abs_nonneg _) hab).1 (by rw [hc, he])
      rwa [abs_of_pos h0] at this
    · rw [← he]
      rcases abs_choice (nearTurn (φ x)) with e | e <;> simp [e, turnWidth]
  have hin : Complex.normSq (φ x - 1) ≤ turnWidth η → x ∈ b.band := fun hn =>
    hw x (hn.trans h1.le)
  exact ⟨⟨fun hn => ⟨hin hn, (key (hin hn)).1.1 hn⟩, fun hx => (key hx.1).1.2 hx.2⟩,
    ⟨fun hn => ⟨hin hn.le, (key (hin hn.le)).2.1 hn⟩, fun hx => (key hx.1).2.2 hx.2⟩⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- Along an orbit of the band the sine of the angle keeps its sign. -/
theorem sin_sign_iff [IsManifold (𝓡 3) ∞ N] (b : h.Band) {z : N} (hz : z ∈ b.band) (σ : ℝ) :
    0 ≤ σ * sin (π * (nearTurn (φ z) + u z)) ↔ 0 ≤ σ * sin (π * u (b.foot z)) := by
  have hfoot : nearTurn (φ (b.foot z)) = 0 := (b.foot_mem z hz).2
  set v := u (b.foot z)
  set w := nearTurn (φ z) + u z
  have hΘ : nearTurn (φ (b.foot z)) + u (b.foot z) = v := by rw [hfoot, zero_add]
  by_cases hn : ∃ n : ℤ, |v + n| < b.margin
  · obtain ⟨n, hn⟩ := hn
    have : w = v := (b.eq_of_small z hz n (hΘ.symm ▸ hn)).trans hΘ
    rw [this]
  push Not at hn
  have hs : ∀ n : ℤ, 0 < (w + n) * (v + n) := fun n => by
    have := b.same_sign z hz n (hΘ.symm ▸ hn n)
    rwa [show nearTurn (φ (levelFoot b.flow (fun x => nearTurn (φ x)) z)) +
      u (levelFoot b.flow (fun x => nearTurn (φ x)) z) = v from hΘ] at this
  have hv0 : ∀ n : ℤ, v ≠ n := fun n e => by
    have := hs (-n)
    rw [e] at this
    simp at this
  have hv : v ∈ Ioo (⌊v⌋ : ℝ) (⌊v⌋ + 1) :=
    ⟨lt_of_le_of_ne (Int.floor_le v) (hv0 _).symm, Int.lt_floor_add_one v⟩
  have hw : w ∈ Ioo (⌊v⌋ : ℝ) (⌊v⌋ + 1) := by
    have h1 := hs (-⌊v⌋)
    have h2 := hs (-(⌊v⌋ + 1))
    push_cast at h1 h2
    refine ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  have hp := sin_mul_sin_pos hw hv
  constructor <;> intro hσ <;> by_contra hlt <;> push Not at hlt <;>
    nlinarith [mul_neg_of_neg_of_pos hlt hp, sq_nonneg σ, mul_pos hp hp,
      sq_nonneg (sin (π * w)), sq_nonneg (sin (π * v))]

end IsCrossingTurn

end Canon.Sutured

end
