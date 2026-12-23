import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.CrossingTurn

/-!
# The competitors of a crossing pair

In the slab off a sheet the angle `θ = a + u + i` of a turned sheet, `a` the turn of the first,
is put into a function that is negative on the lower edge, positive on the upper one and a positive
multiple of `θ` in between. Its zeros are a part of the turned sheet between two graphs over parts
of the first sheet. Conjugation turns the picture upside down.

## Main definitions

* `Canon.Sutured.softSign`, `Canon.Sutured.slabProfile`
* `Canon.Sutured.competitor`, `Canon.Sutured.competitorLevel`

## Main results

* `Canon.Sutured.IsCrossingTurn.nonempty_lower_homeomorph`
* `Canon.Sutured.IsCrossingTurn.surjective_junction`
* `Canon.Sutured.IsCrossingTurn.mfderiv_competitor_ne_zero`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.Sutured

/-! ### The two profiles -/

/-- An odd smooth step from `-1`, up to `-1`, to `1`, from `1` on. -/
def softSign (t : ℝ) : ℝ := 2 * smoothTransition ((t + 1) / 2) - 1

/-- A smooth step from `-2` at `η₁` to zero between `η` and `1 - η` and to `2` at `1 - η₁`. -/
def slabProfile (η₁ η a : ℝ) : ℝ :=
  -2 + 2 * smoothTransition ((a - η₁) / (η - η₁)) +
    2 * smoothTransition ((a - 1 + η) / (η - η₁))

theorem contDiff_softSign : ContDiff ℝ ∞ softSign :=
  (contDiff_const.mul (smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const

theorem softSign_of_one_le {t : ℝ} (h : 1 ≤ t) : softSign t = 1 := by
  rw [softSign, smoothTransition.one_of_one_le (by linarith)]
  norm_num

theorem softSign_of_le_neg_one {t : ℝ} (h : t ≤ -1) : softSign t = -1 := by
  rw [softSign, smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

theorem abs_softSign_le (t : ℝ) : |softSign t| ≤ 1 := by
  have := smoothTransition.nonneg ((t + 1) / 2)
  have := smoothTransition.le_one ((t + 1) / 2)
  rw [softSign, abs_le]
  constructor <;> linarith

theorem softSign_neg (t : ℝ) : softSign (-t) = -softSign t := by
  have h : smoothTransition ((-t + 1) / 2) = 1 - smoothTransition ((t + 1) / 2) := by
    have hd := smoothTransition.pos_denom ((t + 1) / 2)
    rw [smoothTransition, smoothTransition, show 1 - (-t + 1) / 2 = (t + 1) / 2 by ring,
      show 1 - (t + 1) / 2 = (-t + 1) / 2 by ring, add_comm (expNegInvGlue ((-t + 1) / 2))]
    rw [show 1 - (t + 1) / 2 = (-t + 1) / 2 by ring] at hd
    field_simp
    ring
  rw [softSign, softSign, h]
  ring

theorem softSign_pos {t : ℝ} (h : 0 < t) : 0 < softSign t := by
  rcases le_or_gt 1 t with h1 | h1
  · rw [softSign_of_one_le h1]
    exact one_pos
  · have := smoothTransition_strictMonoOn
      (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num)
      (show (t + 1) / 2 ∈ Icc (0 : ℝ) 1 by constructor <;> linarith) (by linarith)
    rw [smoothTransition_half] at this
    rw [softSign]
    linarith

theorem softSign_zero : softSign 0 = 0 := by
  rw [softSign, zero_add, smoothTransition_half]
  norm_num

theorem softSign_nonneg_iff {t : ℝ} : 0 ≤ softSign t ↔ 0 ≤ t := by
  refine ⟨fun h => not_lt.1 fun ht => ?_, fun h => ?_⟩
  · have := softSign_pos (neg_pos.2 ht)
    rw [softSign_neg] at this
    linarith
  · rcases h.eq_or_lt with rfl | h
    · rw [softSign_zero]
    · exact (softSign_pos h).le

theorem softSign_eq_zero_iff {t : ℝ} : softSign t = 0 ↔ t = 0 := by
  refine ⟨fun h => le_antisymm ?_ (softSign_nonneg_iff.1 h.ge), fun h => h ▸ softSign_zero⟩
  exact neg_nonneg.1 (softSign_nonneg_iff.1 (by rw [softSign_neg, h, neg_zero]))

theorem hasDerivAt_softSign (t : ℝ) :
    HasDerivAt softSign (deriv smoothTransition ((t + 1) / 2)) t := by
  have h := HasDerivAt.comp t
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) ((t + 1) / 2)).hasDerivAt
    (((hasDerivAt_id t).add_const 1).div_const 2)
  exact ((h.const_mul 2).sub_const 1).congr_deriv (by ring)

theorem slabProfile_one_sub {η₁ η : ℝ} (h : η₁ < η) (a : ℝ) :
    slabProfile η₁ η (1 - a) = -slabProfile η₁ η a := by
  have key : ∀ x, smoothTransition (1 - x) = 1 - smoothTransition x := fun x => by
    have hd := smoothTransition.pos_denom x
    rw [smoothTransition, smoothTransition, sub_sub_cancel, add_comm (expNegInvGlue (1 - x))]
    field_simp
    ring
  have hne : η - η₁ ≠ 0 := by linarith
  rw [slabProfile, slabProfile,
    show (1 - a - η₁) / (η - η₁) = 1 - (a - 1 + η) / (η - η₁) by field_simp; ring,
    show (1 - a - 1 + η) / (η - η₁) = 1 - (a - η₁) / (η - η₁) by field_simp; ring, key, key]
  ring

section

variable {η₁ η a : ℝ}

theorem slabProfile_of_le (h : η₁ < η) (ha : a ≤ 1 - η) :
    slabProfile η₁ η a = -2 + 2 * smoothTransition ((a - η₁) / (η - η₁)) := by
  rw [slabProfile, smoothTransition.zero_of_nonpos (x := (a - 1 + η) / (η - η₁))
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero, add_zero]

theorem slabProfile_eq_zero (h : η₁ < η) (ha : a ∈ Icc η (1 - η)) : slabProfile η₁ η a = 0 := by
  rw [slabProfile_of_le h ha.2, smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith [ha.1]))]
  norm_num

theorem slabProfile_left (h : η₁ < η) (h' : η < 1 / 2) : slabProfile η₁ η η₁ = -2 := by
  rw [slabProfile_of_le h (by linarith), sub_self, zero_div, smoothTransition.zero]
  norm_num

theorem strictMonoOn_slabProfile (h : η₁ < η) (h' : η < 1 / 2) :
    StrictMonoOn (slabProfile η₁ η) (Icc η₁ η) := fun x hx y hy hxy => by
  have hd : 0 < η - η₁ := by linarith
  have hm : ∀ z ∈ Icc η₁ η, (z - η₁) / (η - η₁) ∈ Icc (0 : ℝ) 1 := fun z hz =>
    ⟨div_nonneg (by linarith [hz.1]) hd.le, (div_le_one hd).2 (by linarith [hz.2])⟩
  have := smoothTransition_strictMonoOn (hm x hx) (hm y hy)
    ((div_lt_div_iff_of_pos_right hd).2 (by linarith))
  rw [slabProfile_of_le h (by linarith [hx.2]), slabProfile_of_le h (by linarith [hy.2])]
  linarith

theorem contDiff_slabProfile : ContDiff ℝ ∞ (slabProfile η₁ η) :=
  (contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)))).add (contDiff_const.mul
      (smoothTransition.contDiff.comp
        (((contDiff_id.sub contDiff_const).add contDiff_const).div_const _)))

/-- The slope of the profile below the middle. -/
theorem hasDerivAt_slabProfile (h : η₁ < η) (ha : a ≤ 1 - η) :
    HasDerivAt (slabProfile η₁ η)
      (2 / (η - η₁) * deriv smoothTransition ((a - η₁) / (η - η₁))) a := by
  have hd : ∀ x, HasDerivAt smoothTransition (deriv smoothTransition x) x := fun x =>
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) x).hasDerivAt
  have h1 := ((hd _).comp a (((hasDerivAt_id a).sub_const η₁).div_const (η - η₁))).const_mul 2
  have h2 := ((hd _).comp a
    ((((hasDerivAt_id a).sub_const 1).add_const η).div_const (η - η₁))).const_mul 2
  have h0 : deriv smoothTransition ((a - 1 + η) / (η - η₁)) = 0 :=
    deriv_smoothTransition_eq_zero
      (Or.inl (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  refine ((h1.const_add (-2)).add h2).congr_deriv ?_
  simp only [id_eq, h0]
  ring

/-- An inverse of the rise of the profile to zero. -/
theorem exists_inverse_slabProfile (h : η₁ < η) (h' : η < 1 / 2) :
    ∃ τ : ℝ → ℝ, Continuous τ ∧ (∀ s, τ s ∈ Icc η₁ η) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, slabProfile η₁ η (τ s) = -s) ∧
      ∀ t ∈ Icc η₁ η, τ (-slabProfile η₁ η t) = t := by
  have hm := strictMonoOn_slabProfile h h'
  have hη : slabProfile η₁ η η = 0 := slabProfile_eq_zero h ⟨le_rfl, by linarith⟩
  have hη₁ := slabProfile_left h h'
  have hmem : ∀ t : Icc η₁ η, slabProfile η₁ η t ∈ Icc (-2 : ℝ) 0 := fun t =>
    ⟨hη₁ ▸ hm.monotoneOn (left_mem_Icc.2 h.le) t.2 t.2.1,
      hη ▸ hm.monotoneOn t.2 (right_mem_Icc.2 h.le) t.2.2⟩
  let f : Icc η₁ η → Icc (-2 : ℝ) 0 := fun t => ⟨_, hmem t⟩
  have hf : Continuous f :=
    (contDiff_slabProfile.continuous.comp continuous_subtype_val).subtype_mk _
  have hb : Bijective f := by
    refine ⟨fun s t e => Subtype.ext (hm.injOn s.2 t.2 (congrArg Subtype.val e)), fun s => ?_⟩
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc h.le contDiff_slabProfile.continuous.continuousOn
      (show (s : ℝ) ∈ Icc (slabProfile η₁ η η₁) (slabProfile η₁ η η) by rw [hη₁, hη]; exact s.2)
    exact ⟨⟨t, ht⟩, Subtype.ext he⟩
  let e : Icc η₁ η ≃ₜ Icc (-2 : ℝ) 0 :=
    hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb)
  have hle : (-2 : ℝ) ≤ 0 := by norm_num
  refine ⟨fun s => e.symm (projIcc (-2) 0 hle (-s)), continuous_subtype_val.comp
    (e.symm.continuous.comp ((continuous_projIcc (h := hle)).comp continuous_neg)),
    fun s => (e.symm _).2, fun s hs => ?_, fun t ht => ?_⟩
  · have := congrArg Subtype.val (e.apply_symm_apply (projIcc (-2) 0 hle (-s)))
    simp only [projIcc_of_mem hle (x := -s) ⟨by linarith [hs.2], by linarith [hs.1]⟩] at this ⊢
    exact this
  · simp only [neg_neg, projIcc_of_mem _ (hmem ⟨t, ht⟩)]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨t, ht⟩)

end

/-! ### The turn -/

theorem sheetTurn_conj (z : ℂ) : sheetTurn (conj z) = 1 - sheetTurn z := by
  simp only [sheetTurn, sheetSlope, Complex.conj_im, Complex.conj_re, neg_div, arctan_neg]
  ring

/-- Off one the squared distance from one is given by the turn. -/
theorem normSq_sub_one_eq_turnWidth_sheetTurn {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) :
    Complex.normSq (z - 1) = turnWidth (sheetTurn z) := by
  conv_lhs => rw [← exp_sheetTurn hz h1]
  rw [normSq_sub_one (Circle.norm_coe _), Circle.coe_exp, Complex.exp_ofReal_mul_I_re, turnWidth]

theorem normSq_conj_sub_one (z : ℂ) :
    Complex.normSq (conj z - 1) = Complex.normSq (z - 1) := by
  rw [← Complex.normSq_conj, map_sub, Complex.conj_conj, map_one]

/-! ### The competitors -/

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The turn of the first map, cut off within `η / 2` of one. -/
def slabTurn (φ : N → ℂ) (η : ℝ) : N → ℝ := fun x => farTurn (turnWidth (η / 2)) (φ x)

/-- The profile of the slab plus the soft sign of the angle of the turned map. -/
def competitor (φ : N → ℂ) (u : N → ℝ) (κ η : ℝ) (i : ℤ) : N → ℝ := fun x =>
  slabProfile (η / 2) η (slabTurn φ η x) + softSign ((slabTurn φ η x + u x + i) / κ)

/-- The zeros of a competitor in the slab of width `η / 2`. -/
def competitorLevel (φ : N → ℂ) (u : N → ℝ) (κ η : ℝ) (i : ℤ) : Set N :=
  {x | turnWidth (η / 2) ≤ Complex.normSq (φ x - 1)} ∩ competitor φ u κ η i ⁻¹' {0}

theorem contMDiff_slabTurn {φ : N → ℂ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) (η : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (slabTurn φ η) :=
  (contDiff_farTurn _).contMDiff.comp hφ

theorem contMDiff_competitor {φ : N → ℂ} {u : N → ℝ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) (κ η : ℝ) (i : ℤ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (competitor φ u κ η i) :=
  (contDiff_slabProfile.contMDiff.comp (contMDiff_slabTurn hφ η)).add
    (contDiff_softSign.contMDiff.comp
      ((((contMDiff_slabTurn hφ η).add hu).add contMDiff_const).div_const _))

section

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

variable {φ : N → ℂ} {u : N → ℝ} {κ η : ℝ} {i : ℤ}

/-- In the slab the cut off turn is the turn, between `η / 2` and `1 - η / 2`. -/
theorem slabTurn_of_le (hn : ∀ x, ‖φ x‖ = 1) (h0 : 0 < η) (h1 : η < 1 / 2) {x : N}
    (hx : turnWidth (η / 2) ≤ Complex.normSq (φ x - 1)) :
    φ x ≠ 1 ∧ slabTurn φ η x = sheetTurn (φ x) ∧
      slabTurn φ η x ∈ Icc (η / 2) (1 - η / 2) := by
  obtain ⟨h, h'⟩ := (turnWidth_le_normSq_sub_one_iff (hn x) (by linarith) (by linarith)).1 hx
  have he : slabTurn φ η x = sheetTurn (φ x) :=
    farTurn_eq (turnWidth_pos (by linarith) (by linarith)) (hn x) hx
  exact ⟨h, he, he ▸ h'⟩

/-- The slab of width `η` is that of width `η / 2` less its two collars. -/
theorem slab_iff (hn : ∀ x, ‖φ x‖ = 1) (h0 : 0 < η) (h1 : η < 1 / 2) {x : N} :
    turnWidth η ≤ Complex.normSq (φ x - 1) ↔
      turnWidth (η / 2) ≤ Complex.normSq (φ x - 1) ∧ slabTurn φ η x ∈ Icc η (1 - η) := by
  constructor
  · intro hx
    obtain ⟨hne, h⟩ := (turnWidth_le_normSq_sub_one_iff (hn x) h0 h1).1 hx
    have hx' := (turnWidth_le_normSq_sub_one_iff (hn x) (η := η / 2) (by linarith) (by linarith)).2
      ⟨hne, by linarith [h.1], by linarith [h.2]⟩
    exact ⟨hx', (slabTurn_of_le hn h0 h1 hx').2.1 ▸ h⟩
  · rintro ⟨hx, h⟩
    obtain ⟨hne, he, -⟩ := slabTurn_of_le hn h0 h1 hx
    exact (turnWidth_le_normSq_sub_one_iff (hn x) h0 h1).2 ⟨hne, he ▸ h⟩

/-- The conjugate pair has the opposite competitors. -/
theorem competitor_conj (hn : ∀ x, ‖φ x‖ = 1) (h0 : 0 < η) (h1 : η < 1 / 2) {x : N}
    (hx : turnWidth (η / 2) ≤ Complex.normSq (φ x - 1)) :
    competitor (fun y => conj (φ y)) (fun y => -u y) κ η (-(i + 1)) x =
        -competitor φ u κ η i x ∧
      slabTurn (fun y => conj (φ y)) η x = 1 - slabTurn φ η x := by
  have hn' : ∀ y, ‖conj (φ y)‖ = 1 := fun y => by rw [Complex.norm_conj, hn]
  have he : slabTurn (fun y => conj (φ y)) η x = 1 - slabTurn φ η x := by
    rw [(slabTurn_of_le hn' h0 h1 ((normSq_conj_sub_one (φ x)).symm ▸ hx)).2.1,
      (slabTurn_of_le hn h0 h1 hx).2.1, sheetTurn_conj]
  refine ⟨?_, he⟩
  have harg : (1 - slabTurn φ η x + -u x + ((-(i + 1) : ℤ) : ℝ)) / κ =
      -((slabTurn φ η x + u x + i) / κ) := by
    push_cast
    ring
  rw [competitor, competitor, he, slabProfile_one_sub (by linarith), harg, softSign_neg, neg_add]

theorem competitorLevel_conj (hn : ∀ x, ‖φ x‖ = 1) (h0 : 0 < η) (h1 : η < 1 / 2) :
    competitorLevel (fun y => conj (φ y)) (fun y => -u y) κ η (-(i + 1)) =
      competitorLevel φ u κ η i := by
  ext x
  simp only [competitorLevel, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff,
    normSq_conj_sub_one]
  refine and_congr_right fun hx => ?_
  rw [(competitor_conj hn h0 h1 hx).1, neg_eq_zero]

/-- Between the collars the zeros are those of the angle. -/
theorem competitor_eq_zero_iff (hκ : 0 < κ) (h0 : 0 < η) {x : N}
    (ha : slabTurn φ η x ∈ Icc η (1 - η)) :
    competitor φ u κ η i x = 0 ↔ slabTurn φ η x + u x + i = 0 := by
  rw [competitor, slabProfile_eq_zero (by linarith) ha, zero_add, softSign_eq_zero_iff,
    div_eq_zero_iff, or_iff_left hκ.ne']

end

namespace IsCrossingTurn

variable [IsManifold (𝓡 3) ∞ N] {φ : N → ℂ} {u : N → ℝ} (h : IsCrossingTurn φ u) (b : h.Band)
  {κ η : ℝ} {i : ℤ}
include h

/-- The soft sign of the angle is constant along the orbits of the band. -/
theorem softSign_foot (hκ : 0 < κ) (hκm : κ ≤ b.margin / 2) {z : N} (hz : z ∈ b.band) :
    softSign ((nearTurn (φ z) + u z + i) / κ) = softSign ((u (b.foot z) + i) / κ) := by
  have hv : nearTurn (φ (b.foot z)) + u (b.foot z) = u (b.foot z) := by
    rw [show nearTurn (φ (b.foot z)) = 0 from (b.foot_mem z hz).2, zero_add]
  by_cases hm : |u (b.foot z) + i| < b.margin
  · rw [b.eq_of_small z hz i (hv.symm ▸ hm :), show levelFoot b.flow (fun x => nearTurn (φ x)) z
      = b.foot z from rfl, hv]
  rw [not_lt] at hm
  have h1 := b.same_sign z hz i (hv.symm ▸ hm :)
  have h2 := b.half_margin_le z hz i (hv.symm ▸ hm :)
  rw [show levelFoot b.flow (fun x => nearTurn (φ x)) z = b.foot z from rfl, hv] at h1
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [abs_of_pos ha] at h2
    rw [abs_of_pos hb] at hm
    rw [softSign_of_one_le ((one_le_div hκ).2 (by linarith)),
      softSign_of_one_le ((one_le_div hκ).2 (by linarith [b.margin_pos]))]
  · rw [abs_of_neg ha] at h2
    rw [abs_of_neg hb] at hm
    rw [softSign_of_le_neg_one ((div_le_iff₀ hκ).2 (by linarith)),
      softSign_of_le_neg_one ((div_le_iff₀ hκ).2 (by linarith [b.margin_pos]))]

/-- The collar of the slab above the sheet is the part of the band with small positive turn. -/
theorem collar_iff (hh : 0 < η) (h8 : η < 1 / 8)
    (hslab : ∀ x, Complex.normSq (φ x - 1) ≤ turnWidth η ↔
      x ∈ b.band ∧ |nearTurn (φ x)| ≤ η) (x : N) :
    turnWidth (η / 2) ≤ Complex.normSq (φ x - 1) ∧ slabTurn φ η x ≤ η ↔
      x ∈ b.band ∧ nearTurn (φ x) ∈ Icc (η / 2) η := by
  have hn := h.isCircleSheet.norm_eq_one
  constructor
  · rintro ⟨hx, ha⟩
    obtain ⟨hne, he, hmem⟩ := slabTurn_of_le hn hh (by linarith) hx
    rw [he] at ha hmem
    obtain ⟨hb, ht⟩ := (hslab x).1 (by
      rw [normSq_sub_one_eq_turnWidth_sheetTurn (hn x) hne]
      exact (turnWidth_le_turnWidth_iff (abs_le.2 ⟨by linarith [hmem.1], by linarith⟩) hh.le
        (by linarith)).2 (abs_le.2 ⟨by linarith [hmem.1], ha⟩))
    have hre : 3 / 4 < (φ x).re := b.band_subset hb
    have heq := sheetTurn_eq_nearTurn (hn x) hne (by linarith)
    have ht' := abs_le.1 ht
    split_ifs at heq with him
    · linarith [ht'.1]
    · rw [add_zero] at heq
      exact ⟨hb, heq ▸ ⟨hmem.1, ha⟩⟩
  · rintro ⟨hb, ht⟩
    have hre : 3 / 4 < (φ x).re := b.band_subset hb
    have hne : φ x ≠ 1 := fun e => by
      rw [e, nearTurn_eq (by norm_num), signedTurn_one] at ht
      linarith [ht.1]
    have heq := sheetTurn_eq_nearTurn (hn x) hne (by linarith)
    rw [if_neg (fun him => by linarith [(nearTurn_neg_iff (by linarith)).2 him, ht.1]),
      add_zero] at heq
    have hx := (turnWidth_le_normSq_sub_one_iff (hn x) (η := η / 2) (by linarith) (by linarith)).2
      ⟨hne, heq.symm ▸ ⟨ht.1, by linarith [ht.2]⟩⟩
    exact ⟨hx, ((slabTurn_of_le hn hh (by linarith) hx).2.1.trans heq).trans_le ht.2⟩

/-- In the collar the cut off turn is the signed turn. -/
theorem slabTurn_eq_nearTurn (hh : 0 < η) (h8 : η < 1 / 8) {x : N} (hb : x ∈ b.band)
    (ht : η / 2 ≤ nearTurn (φ x)) (ht' : nearTurn (φ x) ≤ 1 / 4) :
    slabTurn φ η x = nearTurn (φ x) := by
  have hn := h.isCircleSheet.norm_eq_one
  have hre : 3 / 4 < (φ x).re := b.band_subset hb
  have hne : φ x ≠ 1 := fun e => by
    rw [e, nearTurn_eq (by norm_num), signedTurn_one] at ht
    linarith
  have heq := sheetTurn_eq_nearTurn (hn x) hne (by linarith)
  rw [if_neg (fun him => by linarith [(nearTurn_neg_iff (by linarith)).2 him]), add_zero] at heq
  rw [(slabTurn_of_le hn hh (by linarith) ((turnWidth_le_normSq_sub_one_iff (hn x)
    (by linarith) (by linarith)).2 ⟨hne, heq.symm ▸ ⟨ht, by linarith⟩⟩)).2.1, heq]

/-- The zeros below `η` are a graph over the part of the first sheet where the angle is not
negative. -/
theorem nonempty_lower_homeomorph [T2Space N] [CompactSpace N] (hκ : 0 < κ)
    (hκm : κ ≤ b.margin / 2) (hh : 0 < η) (h8 : η < 1 / 8) (hr : η < b.radius)
    (hslab : ∀ x, Complex.normSq (φ x - 1) ≤ turnWidth η ↔
      x ∈ b.band ∧ |nearTurn (φ x)| ≤ η) :
    Nonempty (↥(competitorLevel φ u κ η i ∩ {x | slabTurn φ η x ≤ η}) ≃ₜ
      ↥({x | φ x = 1} ∩ {x | 0 ≤ u x + i})) := by
  obtain ⟨τ, hτc, hτm, hτr, hτl⟩ :=
    exists_inverse_slabProfile (η₁ := η / 2) (η := η) (by linarith) (by linarith)
  let g : N → ℝ := fun p => τ (softSign ((u p + i) / κ))
  have hg : ∀ p, |g p| < b.radius := fun p => by
    rw [abs_of_pos (lt_of_lt_of_le (half_pos hh) (hτm _).1)]
    exact (hτm _).2.trans_lt hr
  have hset : competitorLevel φ u κ η i ∩ {x | slabTurn φ η x ≤ η} =
      {z | z ∈ b.band ∧ b.foot z ∈ {x | φ x = 1} ∩ {x | 0 ≤ u x + i} ∧
        nearTurn (φ z) = g (b.foot z)} := by
    ext z
    constructor
    · rintro ⟨⟨hz, hz0 : competitor φ u κ η i z = 0⟩, ha⟩
      obtain ⟨hb, ht⟩ := (h.collar_iff b hh h8 hslab z).1 ⟨hz, ha⟩
      have he := h.slabTurn_eq_nearTurn b hh h8 hb ht.1 (by linarith [ht.2])
      rw [competitor, he, h.softSign_foot b hκ hκm hb] at hz0
      have hL : slabProfile (η / 2) η (nearTurn (φ z)) ≤ 0 := by
        have := (strictMonoOn_slabProfile (η₁ := η / 2) (η := η) (by linarith)
          (by linarith)).monotoneOn ht (right_mem_Icc.2 (by linarith)) ht.2
        rwa [slabProfile_eq_zero (η₁ := η / 2) (η := η) (a := η) (by linarith)
          ⟨le_rfl, by linarith⟩] at this
      refine ⟨hb, ⟨h.mem_sheet_iff.1 (b.foot_mem z hb), ?_⟩, ?_⟩
      · show 0 ≤ u (b.foot z) + i
        refine le_of_mul_le_mul_right ?_ (inv_pos.2 hκ)
        rw [zero_mul, ← div_eq_mul_inv]
        exact softSign_nonneg_iff.1 (by linarith)
      · show _ = τ _
        rw [show softSign ((u (b.foot z) + i) / κ) = -slabProfile (η / 2) η (nearTurn (φ z)) by
          linarith, hτl _ ht]
    · rintro ⟨hb, ⟨-, hp : 0 ≤ u (b.foot z) + i⟩, ht⟩
      have hmem : nearTurn (φ z) ∈ Icc (η / 2) η := ht ▸ hτm _
      obtain ⟨hz, ha⟩ := (h.collar_iff b hh h8 hslab z).2 ⟨hb, hmem⟩
      refine ⟨⟨hz, show competitor φ u κ η i z = 0 from ?_⟩, ha⟩
      rw [competitor, h.slabTurn_eq_nearTurn b hh h8 hb hmem.1 (by linarith [hmem.2]),
        h.softSign_foot b hκ hκm hb, ht, hτr _ ⟨softSign_nonneg_iff.2 (div_nonneg hp hκ.le),
          (le_abs_self _).trans (abs_softSign_le _)⟩, neg_add_cancel]
  rw [hset]
  exact b.nonempty_homeomorph_graph
    ((isClosed_eq h.isCircleSheet.contMDiff.continuous continuous_const).inter
      (isClosed_le continuous_const (h.contMDiff.continuous.add continuous_const))).isCompact
    (fun p hp => h.mem_sheet_iff.2 hp.1)
    (hτc.comp (contDiff_softSign.continuous.comp
      ((h.contMDiff.continuous.add continuous_const).div_const κ))).continuousOn
    (fun p _ => hg p)

/-- In the open collar the competitor is read off the signed turn and the angle. -/
theorem hasMFDerivAt_collar (hh : 0 < η) (h8 : η < 1 / 8) {x : N} (hb : x ∈ b.band)
    (ht : η / 2 < nearTurn (φ x)) (ht' : nearTurn (φ x) ≤ η) (v : EuclideanSpace ℝ (Fin 3)) :
    slabTurn φ η =ᶠ[𝓝 x] (fun y => nearTurn (φ y)) ∧
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (competitor φ u κ η i) x v) =
      2 / (η - η / 2) * deriv smoothTransition ((nearTurn (φ x) - η / 2) / (η - η / 2)) *
          (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => nearTurn (φ y)) x v) +
        deriv smoothTransition (((nearTurn (φ x) + u x + i) / κ + 1) / 2) / κ *
          (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => nearTurn (φ y) + u y) x v) := by
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hG := contMDiff_nearTurn h.isCircleSheet.contMDiff
  have hev : slabTurn φ η =ᶠ[𝓝 x] fun y => nearTurn (φ y) := by
    filter_upwards [b.isOpen_band.mem_nhds hb, hG.continuous.continuousAt.eventually
      (eventually_gt_nhds ht), hG.continuous.continuousAt.eventually
      (eventually_lt_nhds (show nearTurn (φ x) < 1 / 4 by linarith))] with y hy h1 h2
    exact h.slabTurn_eq_nearTurn b hh h8 hy h1.le h2.le
  refine ⟨hev, ?_⟩
  have hA := (hasDerivAt_slabProfile (η₁ := η / 2) (η := η) (a := nearTurn (φ x)) (by linarith)
    (by linarith)).hasFDerivAt.hasMFDerivAt.comp x ((hG x).mdifferentiableAt hd0).hasMFDerivAt
  have hq : HasDerivAt (fun s : ℝ => softSign ((s + i) / κ))
      (deriv smoothTransition (((nearTurn (φ x) + u x + i) / κ + 1) / 2) / κ)
      (nearTurn (φ x) + u x) := by
    refine ((hasDerivAt_softSign _).comp (nearTurn (φ x) + u x)
      (((hasDerivAt_id _).add_const (i : ℝ)).div_const κ)).congr_deriv ?_
    simp only [id_eq]
    ring
  have hB := hq.hasFDerivAt.hasMFDerivAt.comp x
    ((h.contMDiff_angle x).mdifferentiableAt hd0).hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (competitor φ u κ η i) x _ :=
    (hA.add hB).congr_of_eventuallyEq (hev.mono fun y hy => by
      simp only [competitor, hy, Pi.add_apply, Function.comp_apply])
  rw [h2.mfderiv]
  show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => nearTurn (φ y)) x v) * _ +
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => nearTurn (φ y) + u y) x v) * _ = _
  ring

/-- Where the collar meets the middle the zeros are cut transversally by the turn. -/
theorem surjective_junction [CompactSpace N] (hκ : 0 < κ) (hκm : κ ≤ b.margin / 2) (hh : 0 < η)
    (h8 : η < 1 / 8)
    (hslab : ∀ x, Complex.normSq (φ x - 1) ≤ turnWidth η ↔
      x ∈ b.band ∧ |nearTurn (φ x)| ≤ η)
    {x : N} (hx : turnWidth (η / 2) ≤ Complex.normSq (φ x - 1)) (ha : slabTurn φ η x = η)
    (h0 : competitor φ u κ η i x = 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => (slabTurn φ η y - η, competitor φ u κ η i y)) x) := by
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨hb, ht⟩ := (h.collar_iff b hh h8 hslab x).1 ⟨hx, ha.le⟩
  have he : nearTurn (φ x) = η :=
    (h.slabTurn_eq_nearTurn b hh h8 hb ht.1 (by linarith [ht.2])).symm.trans ha
  have hθ : nearTurn (φ x) + u x + i = 0 := by
    have h1 := (competitor_eq_zero_iff (i := i) hκ hh (x := x)
      (u := u) ⟨ha.ge, by linarith⟩).1 h0
    rwa [ha, ← he] at h1
  have hfoot : |nearTurn (φ (b.foot x)) + u (b.foot x) + i| < b.margin := by
    by_contra hm
    have := b.half_margin_le x hb i (not_lt.1 hm)
    rw [hθ, abs_zero] at this
    linarith [b.margin_pos]
  have hre : 3 / 4 < (φ x).re := b.band_subset hb
  have hturn : turn φ u x = 1 := by
    rw [h.turn_eq_one_iff_sin (by linarith)]
    exact sin_eq_zero_iff.2 ⟨-i, by push_cast; linear_combination (-π) * hθ⟩
  have hG := (contMDiff_nearTurn h.isCircleSheet.contMDiff x).mdifferentiableAt hd0
  have hsur := b.surjective_pair hb hfoot hG ((h.contMDiff_angle x).mdifferentiableAt hd0)
    (h.mfderiv_angle_ne_zero (by linarith) hturn)
  intro w
  set p := (show ℝ × ℝ from w)
  obtain ⟨v, hv⟩ := hsur ((p.1, κ / 2 * p.2) : ℝ × ℝ)
  have h1 := (mfderiv_pair_apply hG ((h.contMDiff_angle x).mdifferentiableAt hd0) v).symm.trans hv
  obtain ⟨hev, hD⟩ := h.hasMFDerivAt_collar b (κ := κ) (i := i) hh h8 hb (by linarith)
    (by linarith [ht.2]) v
  have hS : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => slabTurn φ η y - η) x _ :=
    (hG.hasMFDerivAt.congr_of_eventuallyEq hev).sub (hasMFDerivAt_const η x)
  refine ⟨v, (mfderiv_pair_apply hS.mdifferentiableAt ((contMDiff_competitor
    h.isCircleSheet.contMDiff h.contMDiff κ η i x).mdifferentiableAt hd0) v).trans
    (Prod.ext ?_ ?_)⟩
  · rw [hS.mfderiv]
    show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => nearTurn (φ y)) x v) - 0 = p.1
    rw [sub_zero]
    exact congrArg Prod.fst h1
  · refine hD.trans ?_
    rw [hθ, he, div_self (by linarith : η - η / 2 ≠ 0),
      deriv_smoothTransition_eq_zero (Or.inr le_rfl), zero_div, zero_add,
      smoothTransition_hasDerivAt_half.deriv, mul_zero, zero_mul, zero_add]
    refine (congrArg (2 / κ * ·) (congrArg Prod.snd h1)).trans ?_
    field_simp

omit b [IsManifold (𝓡 3) ∞ N] in
/-- Between the collars the zeros are regular. -/
theorem mfderiv_competitor_middle [CompactSpace N] (hκ : 0 < κ) (hh : 0 < η) (h8 : η < 1 / 8)
    {x : N} (hx : turnWidth (η / 2) ≤ Complex.normSq (φ x - 1))
    (ha : slabTurn φ η x ∈ Ioo η (1 - η)) (h0 : competitor φ u κ η i x = 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (competitor φ u κ η i) x ≠ 0 := by
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hn := h.isCircleSheet.norm_eq_one
  have hS := contMDiff_slabTurn h.isCircleSheet.contMDiff η
  have hθ := (competitor_eq_zero_iff hκ hh ⟨ha.1.le, ha.2.le⟩).1 h0
  have hlt : turnWidth (η / 2) < Complex.normSq (φ x - 1) := by
    refine lt_of_lt_of_le ?_ ((slab_iff hn hh (by linarith)).2 ⟨hx, ha.1.le, ha.2.le⟩)
    refine lt_of_not_ge fun hle => ?_
    have := (turnWidth_le_turnWidth_iff (s := η) (η := η / 2)
      (by rw [abs_of_pos hh]; linarith) (by linarith) (by linarith)).1 hle
    rw [abs_of_pos hh] at this
    linarith
  have hnear : ∀ᶠ y in 𝓝 x, turnWidth (η / 2) < Complex.normSq (φ y - 1) ∧
      slabTurn φ η y ∈ Ioo η (1 - η) :=
    ((Complex.continuous_normSq.comp (h.isCircleSheet.contMDiff.continuous.sub
      continuous_const)).continuousAt.eventually (eventually_gt_nhds hlt)).and
      (hS.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds ha))
  have hangle : ∀ᶠ y in 𝓝 x,
      turn φ u y = (Circle.exp (2 * π * (slabTurn φ η y + u y)) : ℂ) :=
    hnear.mono fun y hy => by
      obtain ⟨hne, he, -⟩ := slabTurn_of_le hn hh (by linarith) hy.1.le
      rw [he, turn_eq_exp_sheetTurn (hn y) hne]
  have hΘ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => slabTurn φ η y + u y) x :=
    ((hS.add h.contMDiff) x).mdifferentiableAt hd0
  have hone : turn φ u x = 1 := by
    rw [hangle.self_of_nhds, coe_exp_eq_one_iff, sin_eq_zero_iff]
    exact ⟨-i, by push_cast; linear_combination (-π) * hθ⟩
  intro hzero
  refine h.isCircleSheet_turn.regular x hone (ContinuousLinearMap.ext
    fun (v : EuclideanSpace ℝ (Fin 3)) => ?_)
  have e := mfderiv_im_of_angle hΘ hangle (n := -i) (by push_cast; linarith) v
  have hq : HasDerivAt (fun s : ℝ => softSign ((s + i) / κ)) (2 / κ)
      (slabTurn φ η x + u x) := by
    refine ((hasDerivAt_softSign _).comp (slabTurn φ η x + u x)
      (((hasDerivAt_id _).add_const (i : ℝ)).div_const κ)).congr_deriv ?_
    simp only [id_eq, hθ, zero_div, zero_add, smoothTransition_hasDerivAt_half.deriv]
    ring
  have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (competitor φ u κ η i) x _ :=
    (hq.hasFDerivAt.hasMFDerivAt.comp x hΘ.hasMFDerivAt).congr_of_eventuallyEq
      (hnear.mono fun y hy => by
        simp only [competitor, slabProfile_eq_zero (by linarith : η / 2 < η)
          ⟨hy.2.1.le, hy.2.2.le⟩, zero_add, Function.comp_apply])
  rw [h2.mfderiv] at hzero
  have h3 : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => slabTurn φ η y + u y) x v) * (2 / κ) =
      0 := congrArg (fun f : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => f v) hzero
  rw [(mul_eq_zero.1 h3).resolve_right (div_ne_zero two_ne_zero hκ.ne'), mul_zero] at e
  exact e

/-- Below the middle the zeros are regular, and none is on the edge. -/
theorem mfderiv_competitor_lower [CompactSpace N] (hκ : 0 < κ) (hκm : κ ≤ b.margin / 2)
    (hh : 0 < η) (h8 : η < 1 / 8)
    (hslab : ∀ x, Complex.normSq (φ x - 1) ≤ turnWidth η ↔
      x ∈ b.band ∧ |nearTurn (φ x)| ≤ η)
    {x : N} (hx : turnWidth (η / 2) ≤ Complex.normSq (φ x - 1)) (ha : slabTurn φ η x ≤ η)
    (h0 : competitor φ u κ η i x = 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (competitor φ u κ η i) x ≠ 0 := by
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨hb, ht⟩ := (h.collar_iff b hh h8 hslab x).1 ⟨hx, ha⟩
  have he := h.slabTurn_eq_nearTurn b hh h8 hb ht.1 (by linarith [ht.2])
  have hlo : η / 2 < nearTurn (φ x) := lt_of_le_of_ne ht.1 fun e => by
    rw [competitor, he, ← e, slabProfile_left (by linarith) (by linarith)] at h0
    linarith [(abs_le.1 (abs_softSign_le ((η / 2 + u x + i) / κ))).2]
  intro hzero
  rcases ht.2.eq_or_lt with hη | hη
  · obtain ⟨v, hv⟩ := h.surjective_junction b hκ hκm hh h8 hslab hx (he.trans hη) h0
      ((0 : ℝ), (1 : ℝ))
    have := (mfderiv_pair_apply (((contMDiff_slabTurn h.isCircleSheet.contMDiff η).sub
      contMDiff_const) x |>.mdifferentiableAt hd0) ((contMDiff_competitor
      h.isCircleSheet.contMDiff h.contMDiff κ η i x).mdifferentiableAt hd0) v).symm.trans hv
    rw [hzero] at this
    exact zero_ne_one (α := ℝ) (congrArg Prod.snd this)
  obtain ⟨-, hD⟩ := h.hasMFDerivAt_collar b (κ := κ) (i := i) hh h8 hb hlo ht.2 (b.field x)
  rw [hzero] at hD
  rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => nearTurn (φ y)) x (b.field x)) = 1 from
    b.field_fst x hb, mul_one] at hD
  have hpos : 0 < 2 / (η - η / 2) *
      deriv smoothTransition ((nearTurn (φ x) - η / 2) / (η - η / 2)) :=
    mul_pos (div_pos two_pos (by linarith)) (deriv_smoothTransition_pos
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).2 (by linarith)))
  by_cases hm : |nearTurn (φ (b.foot x)) + u (b.foot x) + i| < b.margin
  · rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => nearTurn (φ y) + u y) x (b.field x)) = 0
      from b.field_snd x hb i hm, mul_zero, add_zero] at hD
    exact hpos.ne hD
  have h2 := b.half_margin_le x hb i (not_lt.1 hm)
  rw [deriv_smoothTransition_eq_zero
    (x := ((nearTurn (φ x) + u x + i) / κ + 1) / 2), zero_div, zero_mul, add_zero] at hD
  · exact hpos.ne hD
  rcases le_abs'.1 h2 with h3 | h3
  · exact Or.inl (by linarith [(div_le_iff₀ hκ).2 (show nearTurn (φ x) + u x + i ≤ -1 * κ by
      linarith)])
  · exact Or.inr (by linarith [(one_le_div hκ).2 (show κ ≤ nearTurn (φ x) + u x + i by linarith)])

/-- All zeros in the slab are regular. -/
theorem mfderiv_competitor_ne_zero [CompactSpace N] (b' : h.conj.Band) (hκ : 0 < κ)
    (hκm : κ ≤ b.margin / 2) (hκm' : κ ≤ b'.margin / 2) (hh : 0 < η) (h8 : η < 1 / 8)
    (hslab : ∀ x, Complex.normSq (φ x - 1) ≤ turnWidth η ↔
      x ∈ b.band ∧ |nearTurn (φ x)| ≤ η)
    (hslab' : ∀ x, Complex.normSq (conj (φ x) - 1) ≤ turnWidth η ↔
      x ∈ b'.band ∧ |nearTurn (conj (φ x))| ≤ η)
    {x : N} (hx : turnWidth (η / 2) ≤ Complex.normSq (φ x - 1))
    (h0 : competitor φ u κ η i x = 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (competitor φ u κ η i) x ≠ 0 := by
  rcases le_or_gt (slabTurn φ η x) η with ha | ha
  · exact h.mfderiv_competitor_lower b hκ hκm hh h8 hslab hx ha h0
  rcases lt_or_ge (slabTurn φ η x) (1 - η) with ha' | ha'
  · exact h.mfderiv_competitor_middle hκ hh h8 hx ⟨ha, ha'⟩ h0
  have hn := h.isCircleSheet.norm_eq_one
  obtain ⟨hc, hs⟩ := competitor_conj (u := u) (κ := κ) (i := i) hn hh (by linarith) hx
  have hx' : turnWidth (η / 2) ≤ Complex.normSq (conj (φ x) - 1) := by
    rwa [normSq_conj_sub_one]
  have hd := h.conj.mfderiv_competitor_lower b' hκ hκm' hh h8 hslab' (i := -(i + 1)) hx'
    (by rw [hs]; linarith) (by rw [hc, h0, neg_zero])
  have hlt : turnWidth (η / 2) < Complex.normSq (φ x - 1) := by
    refine lt_of_le_of_ne hx fun e => ?_
    obtain ⟨hne, he, hmem⟩ := slabTurn_of_le hn hh (by linarith) hx
    rw [competitor, hs, show 1 - slabTurn φ η x = η / 2 from ?_] at hc
    · rw [h0, neg_zero, slabProfile_left (by linarith) (by linarith)] at hc
      linarith [(abs_le.1 (abs_softSign_le
        ((η / 2 + -u x + ((-(i + 1) : ℤ) : ℝ)) / κ))).2]
    rw [normSq_sub_one_eq_turnWidth_sheetTurn (hn x) hne, ← he] at e
    have h1 : |1 - slabTurn φ η x| ≤ η / 2 := by
      refine (turnWidth_le_turnWidth_iff (abs_le.2 ⟨by linarith [hmem.2], by linarith⟩)
        (by linarith) (by linarith)).1 ?_
      rw [e, turnWidth, turnWidth, show 2 * π * (1 - slabTurn φ η x) =
        2 * π - 2 * π * slabTurn φ η x by ring, cos_two_pi_sub]
    linarith [(abs_le.1 h1).2, hmem.2]
  have hev : competitor (fun y => conj (φ y)) (fun y => -u y) κ η (-(i + 1)) =ᶠ[𝓝 x]
      -competitor φ u κ η i := ((Complex.continuous_normSq.comp
      (h.isCircleSheet.contMDiff.continuous.sub continuous_const)).continuousAt.eventually
      (eventually_gt_nhds hlt)).mono
    fun y hy => (competitor_conj hn hh (by linarith) hy.le).1
  rw [hev.mfderiv_eq, mfderiv_neg] at hd
  exact fun e => hd (neg_eq_zero.2 e)

end IsCrossingTurn

end Canon.Sutured

end
