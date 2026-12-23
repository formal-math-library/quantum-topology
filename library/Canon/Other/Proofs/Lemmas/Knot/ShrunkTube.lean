import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior
import Canon.Other.Proofs.Lemmas.Topology.Shrinking
import Canon.Other.Proofs.Manifold.Tube

/-!
# Shrinking a tube

A tube is carried onto the thinner tubes about the same core by homeomorphisms of the space
supported near it.
-/

noncomputable section

open Set Topology Metric

namespace Canon

/-- A tube is carried onto each thinner tube about its core by a homeomorphism of the space. -/
theorem IsTube.exists_homeomorph_shrink {X : Type*} [TopologicalSpace X] [T2Space X]
    {τ : SolidTorus → X} (hτ : IsTube τ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ H : X ≃ₜ X, ∀ (p : SolidTorus) (q : SolidTorus), q.1 = p.1 →
      (q.2 : ℂ) = (r : ℂ) * (p.2 : ℂ) → H (τ p) = τ q := by
  obtain ⟨f, hf, hfτ⟩ := hτ
  let k : ℝ → ℝ := fun t => max r (min 1 ((2 - r) - 2 * (1 - r) / max t 1))
  let k' : ℝ → ℝ := fun s => min (1 / r) (max 1 ((1 + 2 * (1 - r) / max s r) / (2 - r)))
  have hk : Continuous k := continuous_const.max (continuous_const.min (continuous_const.sub
    (continuous_const.div (continuous_id.max continuous_const) fun t =>
      (lt_of_lt_of_le one_pos (le_max_right t 1)).ne')))
  have hk' : Continuous k' := continuous_const.min (continuous_const.max ((continuous_const.add
    (continuous_const.div (continuous_id.max continuous_const) fun s =>
      (lt_of_lt_of_le hr0 (le_max_right s r)).ne')).div_const _))
  have hkk : ∀ t, 0 ≤ t → k' (k t * t) * k t = 1 := by
    intro t ht
    have h2 : 0 < 2 - r := by linarith
    rcases le_total t 1 with h | h
    · have hkt : k t = r := by
        simp only [k, max_eq_right h, div_one]
        rw [show 2 - r - 2 * (1 - r) = r by ring, min_eq_right hr1, max_self]
      have hk't : k' (r * t) = 1 / r := by
        have hmax : max (r * t) r = r := max_eq_right (by nlinarith)
        simp only [k', hmax]
        rw [show (1 + 2 * (1 - r) / r) / (2 - r) = 1 / r by field_simp; ring]
        rw [max_eq_right ((one_le_div hr0).2 hr1), min_self]
      rw [hkt, hk't, one_div, inv_mul_cancel₀ hr0.ne']
    · rcases le_total t 2 with h' | h'
      · have hkt : k t = (2 - r) - 2 * (1 - r) / t := by
          simp only [k, max_eq_left h]
          have e : (2 - r) - 2 * (1 - r) / t = ((2 - r) * t - 2 * (1 - r)) / t := by
            field_simp
          rw [min_eq_right (by rw [e, div_le_one (by linarith)]; nlinarith),
            max_eq_right (by rw [e, le_div_iff₀ (by linarith)]; nlinarith)]
        have hm : k t * t = (2 - r) * t - 2 * (1 - r) := by rw [hkt]; field_simp
        have hlo : r ≤ (2 - r) * t - 2 * (1 - r) := by nlinarith
        have hk't : k' (k t * t) = t / (k t * t) := by
          simp only [k', hm, max_eq_left hlo]
          have hpos : 0 < (2 - r) * t - 2 * (1 - r) := lt_of_lt_of_le hr0 hlo
          rw [show (1 + 2 * (1 - r) / ((2 - r) * t - 2 * (1 - r))) / (2 - r) =
            t / ((2 - r) * t - 2 * (1 - r)) by field_simp; ring]
          rw [max_eq_right ((one_le_div hpos).2 (by nlinarith)),
            min_eq_right (by rw [div_le_div_iff₀ hpos hr0]; nlinarith)]
        have : 0 < k t * t := hm ▸ lt_of_lt_of_le hr0 hlo
        rw [hk't, div_mul_eq_mul_div, mul_comm t, div_self this.ne']
      · have ht' : max t 1 = t := max_eq_left h
        have hkt : k t = 1 := by
          simp only [k, ht']
          rw [min_eq_left (by
            rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
            nlinarith), max_eq_right hr1]
        have hk't : k' (1 * t) = 1 := by
          simp only [k', one_mul, max_eq_left (hr1.trans h)]
          rw [max_eq_left (by
            rw [div_le_one h2, ← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
            nlinarith), min_eq_right ((one_le_div hr0).2 hr1)]
        rw [hkt, hk't, one_mul]
  have hkpos : ∀ t, 0 < k t := fun t => lt_of_lt_of_le hr0 (le_max_left _ _)
  have hk'pos : ∀ s, 0 < k' s := fun s =>
    lt_min (by positivity) (lt_of_lt_of_le one_pos (le_max_left _ _))
  let F : (ℝ → ℝ) → Circle × ℂ → Circle × ℂ := fun g p => (p.1, ((g ‖p.2‖ : ℝ) : ℂ) * p.2)
  have hF : ∀ g, Continuous g → Continuous (F g) := fun g hg => by fun_prop
  have hleft : ∀ p, F k' (F k p) = p := fun p => Prod.ext rfl (by
    show ((k' ‖((k ‖p.2‖ : ℝ) : ℂ) * p.2‖ : ℝ) : ℂ) * (((k ‖p.2‖ : ℝ) : ℂ) * p.2) = p.2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hkpos _), ← mul_assoc,
      ← Complex.ofReal_mul, hkk _ (norm_nonneg _), Complex.ofReal_one, one_mul])
  have hinj : Function.Injective (F k') := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    refine Prod.ext h1 ?_
    have hn := congrArg norm h2
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hk'pos _)] at hn
    have mono : StrictMonoOn (fun s => k' s * s) (Ici 0) := fun a ha b hb hab => by
      have ha' : (0 : ℝ) ≤ a := ha
      simp only [k', min_mul_of_nonneg _ _ ha', min_mul_of_nonneg _ _ (ha'.trans hab.le),
        max_mul_of_nonneg _ _ ha', max_mul_of_nonneg _ _ (ha'.trans hab.le)]
      refine min_lt_min (mul_lt_mul_of_pos_left hab (by positivity)) (max_lt_max (by linarith) ?_)
      have h2 : 0 < 2 - r := by linarith
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right h2, add_mul, add_mul]
      have : 2 * (1 - r) / max a r * a ≤ 2 * (1 - r) / max b r * b := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
          div_le_div_iff₀ (lt_max_of_lt_right hr0) (lt_max_of_lt_right hr0)]
        have key : a * max b r ≤ b * max a r := by
          rcases le_total a r with h | h
          · rw [max_eq_right h]
            rcases le_total b r with h' | h'
            · rw [max_eq_right h']
              exact mul_le_mul_of_nonneg_right hab.le hr0.le
            · rw [max_eq_left h', mul_comm b r]
              exact mul_le_mul_of_nonneg_right h (ha'.trans hab.le)
          · rw [max_eq_left h, max_eq_left (h.trans hab.le), mul_comm]
        nlinarith [mul_le_mul_of_nonneg_left key (show (0 : ℝ) ≤ 2 * (1 - r) by linarith)]
      linarith
    have he := mono.injOn (norm_nonneg p.2) (norm_nonneg q.2) hn
    simp only [F, he] at h2
    exact mul_left_cancel₀ (by exact_mod_cast (hk'pos _).ne') h2
  let φ : Circle × ℂ ≃ₜ Circle × ℂ :=
    { toFun := F k
      invFun := F k'
      left_inv := hleft
      right_inv := fun p => hinj (hleft _)
      continuous_toFun := hF k hk
      continuous_invFun := hF k' hk' }
  have hsupp : ∀ p ∉ (univ : Set Circle) ×ˢ closedBall (0 : ℂ) 2, φ p = p := fun p hp => by
    have hp' : 2 < ‖p.2‖ := by simpa using hp
    refine Prod.ext rfl ?_
    show ((k ‖p.2‖ : ℝ) : ℂ) * p.2 = p.2
    have hk1 : k ‖p.2‖ = 1 := by
      simp only [k, max_eq_left (show (1 : ℝ) ≤ ‖p.2‖ by linarith)]
      rw [min_eq_left (by
        rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
        nlinarith), max_eq_right hr1]
    rw [hk1, Complex.ofReal_one, one_mul]
  obtain ⟨H, hH, -⟩ := exists_homeomorph_extend hf φ (isCompact_univ.prod (isCompact_closedBall 0 2))
    hsupp
  refine ⟨H, fun p q h1 h2 => ?_⟩
  rw [hfτ, hH, hfτ]
  refine congrArg f (Prod.ext h1.symm ?_)
  show ((k ‖(p.2 : ℂ)‖ : ℝ) : ℂ) * (p.2 : ℂ) = (q.2 : ℂ)
  have hkp : k ‖(p.2 : ℂ)‖ = r := by
    simp only [k, max_eq_right (mem_closedBall_zero_iff.1 p.2.2), div_one]
    rw [show 2 - r - 2 * (1 - r) = r by ring, min_eq_right hr1, max_self]
  rw [hkp, h2]

end Canon

end
