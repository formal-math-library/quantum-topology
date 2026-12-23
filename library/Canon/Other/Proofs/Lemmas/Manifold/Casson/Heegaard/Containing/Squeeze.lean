import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Squeezing the long arc of a circle into a short one

An isotopy of the circle which fixes a short arc about `1` and carries the complement of a longer
such arc into an arc about a given angle, as short as required.

## Main results

* `Canon.CassonHeegaard.exists_circle_squeeze`
-/

noncomputable section

open Set Function
open scoped Real unitInterval

namespace Canon.CassonHeegaard

/-- A number cut off to the unit interval. -/
private def clip (y : ℝ) : ℝ := max 0 (min 1 y)

private theorem monotone_clip : Monotone clip := fun _ _ h =>
  max_le_max le_rfl (min_le_min le_rfl h)

private theorem clip_of_nonpos {y : ℝ} (h : y ≤ 0) : clip y = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

private theorem clip_of_one_le {y : ℝ} (h : 1 ≤ y) : clip y = 1 := by
  rw [clip, min_eq_left h, max_eq_right zero_le_one]

private theorem continuous_clip : Continuous clip :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem clip_sub_le {x y : ℝ} (h : x ≤ y) : clip y - clip x ≤ y - x := by
  have h1 : clip y ≤ clip x + (y - x) := by
    simp only [clip]
    rcases le_total 0 (min 1 x) with hx | hx
    · rw [max_eq_right hx]
      exact max_le (by linarith) (by
        rcases le_total 1 x with h1 | h1
        · rw [min_eq_left h1]; linarith [min_le_left 1 y]
        · rw [min_eq_right h1]; linarith [min_le_right 1 y])
    · rw [max_eq_left hx]
      have : x ≤ 0 := by
        by_contra h0
        exact absurd hx (not_le.2 (lt_min one_pos (not_le.1 h0)))
      exact max_le (by linarith) (by linarith [min_le_right 1 y])
  linarith

/-- The angles at which the cosine is at least that of `s`. -/
private theorem notMem_Ioo_of_cos_le {s x : ℝ} (hs : 0 ≤ s)
    (h : Real.cos s ≤ Real.cos x) : x ∉ Ioo s (2 * π - s) := by
  rintro ⟨h1, h2⟩
  rcases le_total x π with hx | hx
  · exact absurd h (not_le.2 (Real.cos_lt_cos_of_nonneg_of_le_pi hs hx h1))
  · rw [← Real.cos_two_pi_sub x] at h
    exact absurd h (not_le.2 (Real.cos_lt_cos_of_nonneg_of_le_pi hs (by linarith) (by linarith)))

/-- The angles at which the cosine is at most that of `s`. -/
private theorem mem_Icc_of_le_cos {s x : ℝ} (hs : s ≤ π) (hx : x ∈ Icc 0 (2 * π))
    (h : Real.cos x ≤ Real.cos s) : x ∈ Icc s (2 * π - s) := by
  constructor <;> by_contra hlt
  · exact absurd h (not_le.2 (Real.cos_lt_cos_of_nonneg_of_le_pi hx.1 hs (not_le.1 hlt)))
  · rw [← Real.cos_two_pi_sub x] at h
    exact absurd h (not_le.2 (Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [hx.2]) hs
      (by linarith [not_le.1 hlt])))

/-- An isotopy of the circle from the identity which fixes the points of angle at most `s₀` and
carries those of angle at least `s₁` to within `δ` of the angle `a`. -/
theorem exists_circle_squeeze {s₀ s₁ a δ : ℝ} (hs₀ : 0 < s₀) (h01 : s₀ < s₁) (hs₁ : s₁ < π)
    (hδ : 0 < δ) (ha : s₁ ≤ a - δ) (ha' : a + δ ≤ 2 * π - s₁) :
    ∃ G : Circle × I ≃ₜ Circle × I, (∀ q, (G q).2 = q.2) ∧ (∀ z, G (z, 0) = (z, 0)) ∧
      (∀ (z : Circle) (l : I), Real.cos s₀ ≤ (z : ℂ).re → G (z, l) = (z, l)) ∧
      ∀ z : Circle, (z : ℂ).re ≤ Real.cos s₁ →
        ∃ y ∈ Icc (a - δ) (a + δ), (G (z, 1)).1 = Circle.exp y := by
  set L := 2 * π - 2 * s₁
  have hL : 0 < L := by linarith
  set k₁ := a - δ - s₁
  set k₂ := 2 * δ - L
  set k₃ := 2 * π - s₁ - a - δ
  have hk₁ : 0 ≤ k₁ := by linarith
  have hk₃ : 0 ≤ k₃ := by linarith
  set c₁ : ℝ → ℝ := fun x => clip ((x - s₀) / (s₁ - s₀))
  set c₂ : ℝ → ℝ := fun x => clip ((x - s₁) / L)
  set c₃ : ℝ → ℝ := fun x => clip ((x - (2 * π - s₁)) / (s₁ - s₀))
  set F : ℝ → ℝ := fun x => k₁ * c₁ x + k₂ * c₂ x + k₃ * c₃ x with hF
  have hd : 0 < s₁ - s₀ := sub_pos.2 h01
  have hFc : Continuous F := by
    have h : ∀ c d : ℝ, Continuous fun x : ℝ => clip ((x - c) / d) := fun c d =>
      continuous_clip.comp ((continuous_id.sub continuous_const).div_const d)
    exact ((continuous_const.mul (h _ _)).add (continuous_const.mul (h _ _))).add
      (continuous_const.mul (h _ _))
  have hlow : ∀ x, x ≤ s₀ → F x = 0 := fun x hx => by
    simp only [F, c₁, c₂, c₃,
      clip_of_nonpos (div_nonpos_of_nonpos_of_nonneg (show x - s₀ ≤ 0 by linarith) hd.le),
      clip_of_nonpos (div_nonpos_of_nonpos_of_nonneg (show x - s₁ ≤ 0 by linarith) hL.le),
      clip_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (show x - (2 * π - s₁) ≤ 0 by linarith) hd.le)]
    ring
  have hhigh : ∀ x, 2 * π - s₀ ≤ x → F x = 0 := fun x hx => by
    simp only [F, c₁, c₂, c₃,
      clip_of_one_le ((one_le_div hd).2 (show s₁ - s₀ ≤ x - s₀ by linarith)),
      clip_of_one_le ((one_le_div hL).2 (show L ≤ x - s₁ by simp only [L]; linarith)),
      clip_of_one_le ((one_le_div hd).2 (show s₁ - s₀ ≤ x - (2 * π - s₁) by linarith))]
    simp only [k₁, k₂, k₃, L]
    ring
  set W : I → ℝ → ℝ := fun l x => x + l * F x
  have hW : ∀ l, StrictMono (W l) := fun l x y hxy => by
    have h₁ : c₁ x ≤ c₁ y := monotone_clip (by gcongr)
    have h₃ : c₃ x ≤ c₃ y := monotone_clip (by gcongr)
    have h₂ : c₂ x ≤ c₂ y := monotone_clip (by gcongr)
    have h₂' : (c₂ y - c₂ x) * L ≤ y - x := by
      rw [← le_div_iff₀ hL]
      refine (clip_sub_le (by gcongr)).trans_eq ?_
      ring
    have hl := l.2.1
    have hl' := l.2.2
    -- only the middle coefficient may be negative, and it is above `-L`
    have e₁ : 0 ≤ (l : ℝ) * (k₁ * (c₁ y - c₁ x)) :=
      mul_nonneg hl (mul_nonneg hk₁ (sub_nonneg.2 h₁))
    have e₃ : 0 ≤ (l : ℝ) * (k₃ * (c₃ y - c₃ x)) :=
      mul_nonneg hl (mul_nonneg hk₃ (sub_nonneg.2 h₃))
    have e₂ : -(y - x) < (l : ℝ) * (k₂ * (c₂ y - c₂ x)) := by
      rcases h₂.eq_or_lt with he | hlt
      · rw [he, sub_self, mul_zero, mul_zero]
        linarith
      · have : -((c₂ y - c₂ x) * L) < (l : ℝ) * (k₂ * (c₂ y - c₂ x)) := by
          nlinarith [mul_pos hδ (sub_pos.2 hlt), mul_nonneg (sub_nonneg.2 hl')
            (mul_nonneg hL.le (sub_nonneg.2 hlt.le)), mul_nonneg hl
            (mul_nonneg hδ.le (sub_nonneg.2 hlt.le))]
        linarith
    simp only [W, F]
    linarith
  have hW0 : ∀ l, W l 0 = 0 := fun l => by simp [W, hlow 0 hs₀.le]
  have hW1 : ∀ l, W l (2 * π) = 2 * π := fun l => by simp [W, hhigh (2 * π) (by linarith)]
  -- the shift as a function on the circle
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  set u : Circle → ℝ := fun z => AddCircle.liftIco (2 * π) 0 F (AddCircle.homeomorphCircle'.symm z)
  have hF0 : F 0 = F (0 + 2 * π) := by
    rw [zero_add, hlow 0 hs₀.le, hhigh (2 * π) (by linarith)]
  have huc : Continuous u :=
    (AddCircle.liftIco_continuous hF0 hFc.continuousOn).comp
      AddCircle.homeomorphCircle'.symm.continuous
  have hu : ∀ x ∈ Icc 0 (2 * π), u (Circle.exp x) = F x := by
    intro x hx
    have e : AddCircle.homeomorphCircle'.symm (Circle.exp x) = (x : AddCircle (2 * π)) := by
      rw [← AddCircle.homeomorphCircle'_apply_mk, Homeomorph.symm_apply_apply]
    simp only [u, e]
    rcases hx.2.eq_or_lt with rfl | hlt
    · rw [AddCircle.coe_period, ← QuotientAddGroup.mk_zero,
        AddCircle.liftIco_coe_apply ⟨le_rfl, by simp [Real.pi_pos]⟩]
      simpa using hF0
    · exact AddCircle.liftIco_coe_apply ⟨hx.1, by simpa using hlt⟩
  have hsurj : ∀ z : Circle, ∃ x ∈ Ico (0 : ℝ) (2 * π), Circle.exp x = z := fun z => by
    obtain ⟨q, rfl⟩ := AddCircle.homeomorphCircle'.surjective z
    obtain ⟨⟨x, hx⟩, rfl⟩ := (AddCircle.equivIco (2 * π) 0).symm.surjective q
    exact ⟨x, ⟨hx.1, by simpa using hx.2⟩, (AddCircle.homeomorphCircle'_apply_mk x).symm⟩
  have hinjE : InjOn Circle.exp (Ico (0 : ℝ) (2 * π)) := fun x hx y hy e => by
    rw [← AddCircle.homeomorphCircle'_apply_mk, ← AddCircle.homeomorphCircle'_apply_mk] at e
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (by simpa using hx) (by simpa using hy)).1
      (AddCircle.homeomorphCircle'.injective e)
  set g : Circle × I → Circle × I := fun q => (q.1 * Circle.exp (q.2 * u q.1), q.2)
  have hg : ∀ x ∈ Icc 0 (2 * π), ∀ l, g (Circle.exp x, l) = (Circle.exp (W l x), l) :=
    fun x hx l => by simp only [g, W, hu x hx, Circle.exp_add]
  have hgc : Continuous g := by fun_prop
  have hbij : Bijective g := by
    refine ⟨fun ⟨z, l⟩ ⟨z', l'⟩ e => ?_, fun ⟨z, l⟩ => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := hsurj z
      obtain ⟨y, hy, rfl⟩ := hsurj z'
      rw [hg x (Ico_subset_Icc_self hx), hg y (Ico_subset_Icc_self hy), Prod.mk.injEq] at e
      obtain ⟨e, rfl⟩ := e
      have hmem : ∀ x ∈ Ico (0 : ℝ) (2 * π), W l x ∈ Ico 0 (2 * π) := fun x hx =>
        ⟨(hW0 l).ge.trans ((hW l).monotone hx.1), (hW l hx.2).trans_eq (hW1 l)⟩
      rw [(hW l).injective (hinjE (hmem x hx) (hmem y hy) e)]
    · obtain ⟨y, hy, rfl⟩ := hsurj z
      obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc Real.two_pi_pos.le
        (continuous_id.add (continuous_const.mul hFc)).continuousOn
        (show y ∈ Icc (W l 0) (W l (2 * π)) by rw [hW0, hW1]; exact Ico_subset_Icc_self hy)
      exact ⟨(Circle.exp x, l), by rw [hg x hx]; exact congrArg (fun t => (Circle.exp t, l)) hxy⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hbij) hgc, fun _ => rfl,
    fun z => ?_, fun z l hz => ?_, fun z hz => ?_⟩
  · show g (z, 0) = (z, 0)
    simp [g]
  · obtain ⟨x, hx, rfl⟩ := hsurj z
    have hx' := notMem_Ioo_of_cos_le hs₀.le (x := x)
      (by simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using hz)
    show g (Circle.exp x, l) = (Circle.exp x, l)
    rw [hg x (Ico_subset_Icc_self hx)]
    rcases le_or_gt x s₀ with h | h
    · simp [W, hlow x h]
    · simp [W, hhigh x (not_lt.1 fun h' => hx' ⟨h, h'⟩)]
  · obtain ⟨x, hx, rfl⟩ := hsurj z
    obtain ⟨h1, h2⟩ := mem_Icc_of_le_cos hs₁.le (Ico_subset_Icc_self hx)
      (by simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using hz)
    refine ⟨W 1 x, ⟨?_, ?_⟩, congrArg Prod.fst (hg x (Ico_subset_Icc_self hx) 1)⟩
    · refine le_of_eq_of_le ?_ ((hW 1).monotone h1)
      simp only [W, F, c₁, c₂, c₃, Icc.coe_one,
        clip_of_one_le ((one_le_div hd).2 (show s₁ - s₀ ≤ s₁ - s₀ from le_rfl)),
        clip_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_self s₁).le hL.le),
        clip_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (show s₁ - (2 * π - s₁) ≤ 0 by linarith) hd.le), k₁]
      ring
    · refine le_of_le_of_eq ((hW 1).monotone h2) ?_
      simp only [W, F, c₁, c₂, c₃, Icc.coe_one,
        clip_of_one_le ((one_le_div hd).2 (show s₁ - s₀ ≤ 2 * π - s₁ - s₀ by linarith)),
        clip_of_one_le ((one_le_div hL).2 (show L ≤ 2 * π - s₁ - s₁ by simp only [L]; linarith)),
        clip_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_self (2 * π - s₁)).le hd.le), k₁, k₂]
      simp only [L]
      ring

end Canon.CassonHeegaard

end
