/-
The turning of curves of the upper half-plane that join two cusps.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.LogFamily
import Canon.Lemmas.Teichmuller.FrameEntry

/-!
# The sign of a curve between two cusps

A curve of the upper half-plane that runs from one cusp to another has a sign.  Follow the
secants from a long one near the first end to a short one there, along the curve, and from a short
one near the second end to a long one: the lower entries of the first and of the last frame, in
the coordinates of the two cusps, are compared.  A curve without double points has the sign `1`.

## Main definitions

* `Skein.RogerYang.Classical.IsArcSign`: the sign of a curve between two cusps.

## Main statements

* `Skein.RogerYang.Classical.isArcSign_one`: curves without double points have the sign `1`.
-/

open scoped MatrixGroups
open UpperHalfPlane Set Topology Filter Teichmuller

noncomputable section

namespace Skein.RogerYang.Classical

/-- The sign `e` of the curve `c` from the cusp of the coordinate `g₀` at the filter `l₀` to the
cusp of the coordinate `g₁` at the filter `l₁`: the frames of the secants are followed from times
`a < a'` near the first end to close times, along the curve, and on to times `b' < b` near the
second end. -/
def IsArcSign (l₀ l₁ : Filter ℝ) (c : ℝ → ℍ) (g₀ g₁ : SL(2, ℝ)) (e : ℤˣ) : Prop :=
  ∀ᶠ a' in l₀, ∀ᶠ a in l₀, ∀ᶠ b' in l₁, ∀ᶠ b in l₁, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∃ V₀ D V₁ M : SL(2, ℝ),
      IsFrameLiftOn (fun _ => c a) (fun t => secantDir (c a) (c t)) (a + ε) a' V₀ ∧
      IsFrameLiftOn c (fun t => secantDir (c t) (c (t + ε))) a b' D ∧
      IsFrameLiftOn (fun _ => c b') (fun t => secantDir (c b') (c t)) (b' + ε) b V₁ ∧
      CarriesFrame M UpperHalfPlane.I Complex.I (c a) (secantDir (c a) (c (a + ε))) ∧
      0 < ((e : ℤ) : ℝ) * ((g₀⁻¹ * g₁) 1 0 * (g₀⁻¹ * (V₀ * M)) 1 0 *
        (g₁⁻¹ * (V₁ * (D * M))) 1 1)

/-- The sign of a curve depends on the cusps of its two ends alone, not on their coordinates. -/
theorem IsArcSign.of_coord {l₀ l₁ : Filter ℝ} {c : ℝ → ℍ} {g₀ g₁ g₀' g₁' : SL(2, ℝ)} {e : ℤˣ}
    (h : IsArcSign l₀ l₁ c g₀ g₁ e) (h₀ : (g₀'⁻¹ * g₀) 1 0 = 0) (h₁ : (g₁'⁻¹ * g₁) 1 0 = 0) :
    IsArcSign l₀ l₁ c g₀' g₁' e := by
  set P := g₀'⁻¹ * g₀ with hP
  set Q := g₁'⁻¹ * g₁ with hQ
  have hrow : ∀ {A : SL(2, ℝ)}, A 1 0 = 0 → ∀ (X : SL(2, ℝ)) i, (A * X) 1 i = A 1 1 * X 1 i :=
    fun hA X i => by simp [Matrix.mul_apply, Fin.sum_univ_two, hA]
  have hcol : ∀ W : SL(2, ℝ), (W * Q⁻¹) 1 0 = W 1 0 * Q 1 1 := fun W => by
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, h₁]
  have hne : ∀ {A : SL(2, ℝ)}, A 1 0 = 0 → A 1 1 ≠ 0 := fun {A} hA e => by
    simpa [hA, e] using sl2_det A
  have key : ∀ X Y : SL(2, ℝ), (g₀'⁻¹ * g₁') 1 0 * (g₀'⁻¹ * X) 1 0 * (g₁'⁻¹ * Y) 1 1 =
      (P 1 1 * Q 1 1) ^ 2 * ((g₀⁻¹ * g₁) 1 0 * (g₀⁻¹ * X) 1 0 * (g₁⁻¹ * Y) 1 1) := fun X Y => by
    rw [show g₀'⁻¹ * g₁' = P * (g₀⁻¹ * g₁ * Q⁻¹) by simp [hP, hQ, mul_assoc],
      show g₀'⁻¹ * X = P * (g₀⁻¹ * X) by simp [hP, mul_assoc],
      show g₁'⁻¹ * Y = Q * (g₁⁻¹ * Y) by simp [hQ, mul_assoc], hrow h₀, hrow h₀, hrow h₁,
      hcol]
    ring
  refine h.mono fun a' h => h.mono fun a h => h.mono fun b' h => h.mono fun b h => h.mono ?_
  rintro ε ⟨V₀, D, V₁, M, k₀, k₁, k₂, k₃, hpos⟩
  refine ⟨V₀, D, V₁, M, k₀, k₁, k₂, k₃, ?_⟩
  have hP0 := hne h₀
  have hQ0 := hne h₁
  rw [key, mul_left_comm]
  exact mul_pos (by positivity) hpos

/-- A curve that runs into another cusp stays low in the coordinate `g₀` away from its start. -/
theorem exists_im_le_of_tendsto {c : ℝ → ℍ} {g₀ g₁ : SL(2, ℝ)} (hc : ContinuousOn c (Ioo 0 1))
    (h₁ : Tendsto (fun t => g₁⁻¹ • c t) (𝓝[<] 1) atImInfty) (hA : (g₀⁻¹ * g₁) 1 0 ≠ 0) {δ : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) 1) : ∃ B, ∀ t ∈ Ico δ 1, (g₀⁻¹ • c t).im ≤ B := by
  set A := g₀⁻¹ * g₁
  have hT : Tendsto (fun t => (g₁⁻¹ • c t).im) (𝓝[<] 1) atTop :=
    (tendsto_comap (f := UpperHalfPlane.im)).comp h₁
  obtain ⟨s, hs, hsub⟩ := mem_nhdsLT_iff_exists_Ico_subset.1
    (hT.eventually (eventually_ge_atTop (1 / (A 1 0) ^ 2)))
  have hs' : max δ s < 1 := max_lt hδ.2 hs
  have hmax : ContinuousOn (fun t => (g₀⁻¹ • c t).im) (Icc δ (max δ s)) :=
    UpperHalfPlane.continuous_im.comp_continuousOn ((continuous_const_smul _).comp_continuousOn
      (hc.mono fun t ht => ⟨hδ.1.trans_le ht.1, ht.2.trans_lt hs'⟩))
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hmax
  refine ⟨max B 1, fun t ht => ?_⟩
  by_cases hts : t ≤ max δ s
  · exact (hB ⟨t, ⟨ht.1, hts⟩, rfl⟩).trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  have h1 : 1 / (A 1 0) ^ 2 ≤ (g₁⁻¹ • c t).im :=
    hsub ⟨(le_max_right _ _).trans (not_le.1 hts).le, ht.2⟩
  rw [show g₀⁻¹ • c t = A • g₁⁻¹ • c t by simp only [A, mul_smul, smul_inv_smul], sl2_smul_im]
  set z := g₁⁻¹ • c t
  have hA2 : 0 < (A 1 0) ^ 2 := by positivity
  rw [div_le_iff₀ hA2] at h1
  have hz := z.im_pos
  rw [div_le_one (by nlinarith [sq_nonneg (A 1 0 * z.re + A 1 1)])]
  nlinarith [sq_nonneg (A 1 0 * z.re + A 1 1)]

/-- **Curves without double points** between two cusps have the sign `1`. -/
theorem isArcSign_one {c : ℝ → ℍ} {g₀ g₁ : SL(2, ℝ)} (hc : ContinuousOn c (Ioo 0 1))
    (hinj : InjOn c (Ioo 0 1)) (h₀ : Tendsto (fun t => g₀⁻¹ • c t) (𝓝[>] 0) atImInfty)
    (h₁ : Tendsto (fun t => g₁⁻¹ • c t) (𝓝[<] 1) atImInfty) (hA : (g₀⁻¹ * g₁) 1 0 ≠ 0) :
    IsArcSign (𝓝[>] 0) (𝓝[<] 1) c g₀ g₁ 1 := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a' ha'
  obtain ⟨B₀, hB₀⟩ := exists_im_le_of_tendsto hc h₁ hA ha'
  filter_upwards [Ioo_mem_nhdsGT ha'.1, ((tendsto_comap (f := UpperHalfPlane.im)).comp
    h₀).eventually (eventually_gt_atTop B₀)] with a ha hhigh₀
  obtain ⟨B₂, hB₂⟩ := exists_secant_corner hA (g₁⁻¹ • c a)
  filter_upwards [Ioo_mem_nhdsLT ha'.2] with b' hb'
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := a) (b := b')).bddAbove_image
    (f := fun t => (g₁⁻¹ • c t).im) (UpperHalfPlane.continuous_im.comp_continuousOn
      ((continuous_const_smul _).comp_continuousOn
        (hc.mono fun t ht => ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb'.2⟩)))
  filter_upwards [Ioo_mem_nhdsLT hb'.2, ((tendsto_comap (f := UpperHalfPlane.im)).comp
    h₁).eventually (eventually_gt_atTop (max B₁ B₂))] with b hb hhigh₁
  filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.2 ha.2) (sub_pos.2 hb.1))] with ε hε
  obtain ⟨hε₀, hε₁⟩ := lt_min_iff.1 hε.2
  -- the frames of all secants
  let K : Set (ℝ × ℝ) := {q | q.1 ∈ Icc a b' ∧ q.1 + ε ≤ q.2 ∧ q.2 ≤ b}
  have hKI : ∀ q ∈ K, q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 ∧ q.1 < q.2 :=
    fun q ⟨h1, h2, h3⟩ => ⟨⟨ha.1.trans_le h1.1, h1.2.trans_lt hb'.2⟩,
      ⟨by linarith [h1.1, hε.1, ha.1], h3.trans_lt hb.2⟩, by linarith [hε.1]⟩
  have hKc : IsCompact K := by
    refine (isCompact_Icc.prod (isCompact_Icc (a := a) (b := b))).of_isClosed_subset ?_
      fun q ⟨h1, h2, h3⟩ => ⟨h1, by linarith [h1.1, hε.1], h3⟩
    exact (isClosed_Icc.preimage continuous_fst).inter ((isClosed_le (by fun_prop)
      continuous_snd).inter (isClosed_le continuous_snd continuous_const))
  have hKv : Convex ℝ K := by
    refine ((convex_Icc a b').linear_preimage (LinearMap.fst ℝ ℝ ℝ)).inter ?_
    rintro ⟨x, y⟩ ⟨h1, h2⟩ ⟨x', y'⟩ ⟨h1', h2'⟩ r s hr hs hrs
    obtain rfl : r = 1 - s := eq_sub_of_add_eq hrs
    change (1 - s) * x + s * x' + ε ≤ (1 - s) * y + s * y' ∧ (1 - s) * y + s * y' ≤ b
    simp only at h1 h2 h1' h2'
    constructor <;> nlinarith
  have hz : ContinuousOn (fun q : ℝ × ℝ => c q.1) K :=
    hc.comp continuousOn_fst fun q hq => (hKI q hq).1
  obtain ⟨G, hG, H⟩ := exists_continuousOn_carriesFrame hKc hKv hz
    (v := fun q : ℝ × ℝ => secantDir (c q.1) (c q.2))
    (continuousOn_secantDir hz (hc.comp continuousOn_snd fun q hq => (hKI q hq).2.1))
    fun q hq => secantDir_ne_zero fun e =>
      (hKI q hq).2.2.ne' (hinj (hKI q hq).2.1 (hKI q hq).1 e)
  obtain ⟨R, hR⟩ : ∃ R, CarriesFrame R UpperHalfPlane.I Complex.I UpperHalfPlane.I 1 :=
    ⟨_, (carriesFrame_frame UpperHalfPlane.I (Real.pi / 2) one_pos (v := Complex.I) (by
      push_cast
      rw [Complex.exp_pi_div_two_mul_I, one_mul])).inv⟩
  have hI : ∀ q ∈ K, CarriesFrame (G q * R) UpperHalfPlane.I Complex.I (c q.1)
      (secantDir (c q.1) (c q.2)) := fun q hq => hR.mul (H q hq)
  have hGR : ContinuousOn (fun q => G q * R) K := hG.mul continuousOn_const
  have hab : a ≤ b' := (ha.2.trans hb'.1).le
  have k₀ : ∀ t ∈ Icc (a + ε) b, (a, t) ∈ K := fun t ht => ⟨⟨le_rfl, hab⟩, ht⟩
  have k₁ : ∀ t ∈ Icc a b', (t, b) ∈ K := fun t ht => ⟨ht, by linarith [ht.2], le_rfl⟩
  have k₂ : ∀ t ∈ Icc a b', (t, t + ε) ∈ K := fun t ht => ⟨ht, le_rfl, by linarith [ht.2]⟩
  have k₃ : ∀ t ∈ Icc (b' + ε) b, (b', t) ∈ K := fun t ht => ⟨⟨hab, le_rfl⟩, ht⟩
  have hb'ε : b' + ε ≤ b := by linarith
  have ha'ε : a + ε ≤ a' := by linarith
  have ha'b : a' ≤ b := (hb'.1.trans hb.1).le
  refine ⟨G (a, a') * (G (a, a + ε))⁻¹, G (b', b' + ε) * (G (a, a + ε))⁻¹,
    G (b', b) * (G (b', b' + ε))⁻¹, G (a, a + ε) * R,
    isFrameLiftOn_of_continuousOn_carriesFrame hG H (γ := fun t => (a, t)) ha'ε (by fun_prop)
      fun t ht => k₀ t ⟨ht.1, ht.2.trans ha'b⟩,
    isFrameLiftOn_of_continuousOn_carriesFrame hG H (γ := fun t => (t, t + ε)) hab (by fun_prop) k₂,
    isFrameLiftOn_of_continuousOn_carriesFrame hG H (γ := fun t => (b', t)) hb'ε (by fun_prop) k₃,
    hI _ (k₂ a ⟨le_rfl, hab⟩), ?_⟩
  simp only [inv_mul_cancel_left, mul_assoc]
  -- the signs along the two sides
  have p₂ := entry_mul_pos_of_continuousOn ha'b
    (hGR.comp (f := fun t : ℝ => (a, t)) (by fun_prop) fun t ht => k₀ t ⟨ha'ε.trans ht.1, ht.2⟩)
    g₀⁻¹ (i := 1) (k := 0) fun t ht =>
      ((hI _ (k₀ t ⟨ha'ε.trans ht.1, ht.2⟩)).mul
        (carriesFrame_secantDir g₀⁻¹ _ _)).secant_ne_zero_of_im_lt
        ((hB₀ t ⟨ht.1, ht.2.trans_lt hb.2⟩).trans_lt hhigh₀)
  have p₃ := entry_mul_pos_of_continuousOn hab
    (hGR.comp (f := fun t : ℝ => (t, b)) (by fun_prop) k₁) g₁⁻¹ (i := 1) (k := 1) fun t ht =>
      ((hI _ (k₁ t ht)).mul (carriesFrame_secantDir g₁⁻¹ _ _)).secant_ne_zero_of_lt_im
        ((hB₁ ⟨t, ht, rfl⟩).trans_lt ((le_max_left _ _).trans_lt hhigh₁))
  have p₅ := hB₂ _ _ ((hI _ (k₁ a ⟨le_rfl, hab⟩)).mul (carriesFrame_secantDir g₁⁻¹ _ _))
    ((le_max_right _ _).trans_lt hhigh₁)
  rw [show g₀⁻¹ * g₁ * (g₁⁻¹ * (G (a, b) * R)) = g₀⁻¹ * (G (a, b) * R) by simp [mul_assoc]] at p₅
  simp only [Function.comp_apply] at p₂ p₃
  have q : 0 < (g₀⁻¹ * g₁) 1 0 * (g₀⁻¹ * (G (a, a') * R)) 1 0 * (g₁⁻¹ * (G (b', b) * R)) 1 1 *
      ((g₀⁻¹ * (G (a, b) * R)) 1 0 * (g₁⁻¹ * (G (a, b) * R)) 1 1) ^ 2 :=
    lt_of_lt_of_eq (mul_pos (mul_pos p₂ p₃) p₅) (by ring)
  simpa [mul_assoc] using pos_of_mul_pos_left q (sq_nonneg _)

end Skein.RogerYang.Classical
