import Canon.Models.BridgeTrefoil.Statement

noncomputable section

open Function Set Real

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace BridgeTrefoil

open TrefoilR3

/-- The rotation factor `e^{-iθ}` times `e^{iθ}` is `1`. -/
theorem exp_neg_mul_exp (θ : ℝ) : (Circle.exp (-θ) : ℂ) * (Circle.exp θ : ℂ) = 1 := by
  rw [← Circle.coe_mul, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, Circle.coe_one]

/-- The horizontal part of the point with horizontal part `w` is `w`. -/
theorem horiz_lift3 (w : ℂ) (c : ℝ) : horiz (lift3 w c) = w := Complex.ext rfl rfl

/-- The height of the point with height `c` is `c`. -/
theorem lift3_two (w : ℂ) (c : ℝ) : lift3 w c 2 = c := rfl

/-- The point with a continuously varying horizontal part and height varies continuously. -/
theorem continuous_lift3 {X : Type*} [TopologicalSpace X] {F : X → ℂ} {G : X → ℝ}
    (hF : Continuous F) (hG : Continuous G) : Continuous fun x => lift3 (F x) (G x) := by
  unfold lift3
  fun_prop

/-- (4a) holds: a continuous angle of the chord of a pair of arcs gives a homeomorphism of `ℝ³`
carrying the two arcs onto the lens of the chord widths. -/
theorem holds_owed_4a_level_isometries : owed_4a_level_isometries := by
  intro p₁ p₂ a b α hpair hα hrel
  obtain ⟨hab, h1, h2, ha, hb, -⟩ := hpair
  have hmid : ContinuousOn (chordMid p₁ p₂) (Icc a b) := (h1.add h2).div_const 2
  let pr : ℝ → ℝ := fun c => (projIcc a b hab.le c : ℝ)
  have hpr : Continuous pr := continuous_subtype_val.comp continuous_projIcc
  have hprI : ∀ c, pr c ∈ Icc a b := fun c => (projIcc a b hab.le c).2
  have hprc : ∀ c ∈ Icc a b, pr c = c := fun c hc =>
    congrArg Subtype.val (projIcc_of_mem hab.le hc)
  let M : ℝ → ℂ := fun c => chordMid p₁ p₂ (pr c)
  let A : ℝ → ℝ := fun c => α (pr c)
  have hM : Continuous M := hmid.comp_continuous hpr hprI
  have hA : Continuous A := hα.comp_continuous hpr hprI
  have hG : Continuous fun x : ℝ³ => x 2 := (EuclideanSpace.proj (2 : Fin 3)).continuous
  have hE : ∀ s : ℝ, Continuous fun x : ℝ³ => (Circle.exp (s * A (x 2)) : ℂ) := fun s =>
    continuous_subtype_val.comp (Circle.exp.continuous.comp
      (continuous_const.mul (hA.comp hG)))
  have hh : Continuous horiz := by
    have e : horiz = fun x : ℝ³ => ((x 0 : ℝ) : ℂ) + ((x 1 : ℝ) : ℂ) * Complex.I :=
      funext fun x => Complex.ext (by simp [horiz]) (by simp [horiz])
    rw [e]
    fun_prop
  let F : ℝ³ → ℝ³ := fun x =>
    lift3 ((Circle.exp ((-1) * A (x 2)) : ℂ) * (horiz x - M (x 2))) (x 2)
  let G : ℝ³ → ℝ³ := fun y => lift3 ((Circle.exp (1 * A (y 2)) : ℂ) * horiz y + M (y 2)) (y 2)
  have hF2 : ∀ x, F x 2 = x 2 := fun x => rfl
  have hG2 : ∀ y, G y 2 = y 2 := fun y => rfl
  have hFh : ∀ x, horiz (F x) = (Circle.exp ((-1) * A (x 2)) : ℂ) * (horiz x - M (x 2)) :=
    fun x => horiz_lift3 _ _
  have hGh : ∀ y, horiz (G y) = (Circle.exp (1 * A (y 2)) : ℂ) * horiz y + M (y 2) :=
    fun y => horiz_lift3 _ _
  have hGF : ∀ x, G (F x) = x := by
    intro x
    show lift3 ((Circle.exp (1 * A (F x 2)) : ℂ) * horiz (F x) + M (F x 2)) (F x 2) = x
    rw [hF2, hFh, ← mul_assoc, neg_one_mul, one_mul, mul_comm (Circle.exp (A (x 2)) : ℂ),
      exp_neg_mul_exp, one_mul, sub_add_cancel, lift3_horiz]
  have hFG : ∀ y, F (G y) = y := by
    intro y
    show lift3 ((Circle.exp ((-1) * A (G y 2)) : ℂ) * (horiz (G y) - M (G y 2))) (G y 2) = y
    rw [hG2, hGh, add_sub_cancel_right, ← mul_assoc, neg_one_mul, one_mul, exp_neg_mul_exp,
      one_mul, lift3_horiz]
  let Φ : ℝ³ ≃ₜ ℝ³ :=
    { toFun := F
      invFun := G
      left_inv := hGF
      right_inv := hFG
      continuous_toFun := continuous_lift3 ((hE (-1)).mul (hh.sub (hM.comp hG))) hG
      continuous_invFun := continuous_lift3 (((hE 1).mul hh).add (hM.comp hG)) hG }
  have hkey : ∀ c ∈ Icc a b,
      (Circle.exp (-α c) : ℂ) * (p₂ c - p₁ c) = (chordWidth p₁ p₂ c : ℂ) := by
    intro c hc
    rcases eq_or_lt_of_le hc.1 with hca | hca
    · rw [← hca]
      simp [chordWidth, ha]
    rcases eq_or_lt_of_le hc.2 with hcb | hcb
    · rw [hcb]
      simp [chordWidth, hb]
    rw [hrel c ⟨hca, hcb⟩, mul_comm (chordWidth p₁ p₂ c : ℂ), ← mul_assoc, exp_neg_mul_exp,
      one_mul]
  have hΦ : ∀ (w : ℂ) (c : ℝ), c ∈ Icc a b →
      Φ (lift3 w c) = lift3 ((Circle.exp (-α c) : ℂ) * (w - chordMid p₁ p₂ c)) c := by
    intro w c hc
    show lift3 ((Circle.exp ((-1) * α (pr c)) : ℂ) * (horiz (lift3 w c) - chordMid p₁ p₂ (pr c)))
      c = _
    rw [hprc c hc, horiz_lift3, neg_one_mul]
  refine ⟨Φ, ?_⟩
  simp only [arcsSet, lensSet, image_union, image_image]
  congr 1
  · refine image_congr fun c hc => ?_
    rw [hΦ _ _ hc]
    congr 1
    have e : p₁ c - chordMid p₁ p₂ c = -((p₂ c - p₁ c) / 2) := by
      unfold chordMid
      ring
    rw [e, mul_neg, mul_div_assoc', hkey c hc]
  · refine image_congr fun c hc => ?_
    rw [hΦ _ _ hc]
    congr 1
    have e : p₂ c - chordMid p₁ p₂ c = (p₂ c - p₁ c) / 2 := by
      unfold chordMid
      ring
    rw [e, mul_div_assoc', hkey c hc]

end BridgeTrefoil
