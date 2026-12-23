import Canon.Other.Proofs.Lemmas.CharacterVariety.TwistKnot.Band

/-!
# The clasp of a twist knot

The two relations at the clasp of `J(2, l)` say that the meridian `x` and its image at the end of
the band generate with the relation `w ^ n a = b w ^ n`, where `n = l / 2` for even `l` and
`-(l / 2)` for odd `l`, and they turn the product of the lower turns into the longitude.
-/

namespace Canon.CharacterVariety.TwistKnot

variable {G : Type*} [Group G]

/-- The exponent of the relation of `J(2, l)`. -/
def relationExponent (l : ℤ) : ℤ := if Even l then l / 2 else -(l / 2)

/-- The relations at the two crossings of the clasp, of which `x` and `y` are the lower meridians
that arrive at the first crossing of the band. -/
def ClaspRelations (l : ℤ) (x y : G) : Prop :=
  (Even l → bandSnd x y l = x⁻¹ * bandFst x y l * x ∧
    x = (bandSnd x y l)⁻¹ * y * bandSnd x y l) ∧
  (Odd l → bandSnd x y l = x * bandFst x y l * x⁻¹ ∧
    x = bandFst x y l * y * (bandFst x y l)⁻¹)

/-- The clasp relations of an even twist give the relation and the longitude. -/
theorem claspRelations_two_mul {t : ℤ} {x y : G} (h : ClaspRelations (2 * t) x y) :
    x * y⁻¹ = word x (bandFst x y (2 * t)) ∧
      word x (bandFst x y (2 * t)) ^ t * x =
        bandFst x y (2 * t) * word x (bandFst x y (2 * t)) ^ t ∧
      x ^ (t + t + 2) * ((bandSnd x y (2 * t))⁻¹ *
          (bandTurnSnd x y (2 * t) * (x⁻¹ * bandTurnFst x y (2 * t)))) =
        longitude t x (bandFst x y (2 * t)) := by
  obtain ⟨h1, h2⟩ := h.1 (even_two_mul t)
  have e1 : 2 * t / 2 = t := by omega
  have e2 : (2 * t + 1) / 2 = t := by omega
  obtain ⟨b, hb⟩ : ∃ b, bandFst x y (2 * t) = b := ⟨_, rfl⟩
  rw [h1, hb] at h2
  have hy : y = x⁻¹ * b * x * x * (x⁻¹ * b * x)⁻¹ := by
    conv_rhs => arg 1; arg 2; rw [h2]
    group
  have hQ : x * y⁻¹ = word x b := by
    rw [hy, word]
    group
  have hW : word x b ^ t * x = b * word x b ^ t := by
    simp only [← hb, bandFst, e1] at hQ ⊢
    rw [← hQ]
    group
  refine ⟨hb.symm ▸ hQ, hb.symm ▸ hW, ?_⟩
  have hyt : y ^ (-t) = (x⁻¹ * b * x) * x ^ (-t) * (x⁻¹ * b * x)⁻¹ := by
    rw [hy]
    simp only [conj_zpow]
  have hbW : b⁻¹ * word x b ^ t = word x b ^ t * x⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, hW, inv_mul_cancel_left]
  simp only [h1, hb, bandTurnFst, bandTurnSnd, e1, e2, hQ, hyt]
  calc x ^ (t + t + 2) * ((x⁻¹ * b * x)⁻¹ * (x⁻¹ * b * x * x ^ (-t) * (x⁻¹ * b * x)⁻¹ *
        word x b ^ (-t) * (x⁻¹ * (word x b ^ t * x ^ (-t)))))
      = x ^ (t + 1) * (b⁻¹ * x * (word x b ^ t)⁻¹ * x⁻¹ * b) *
          (b⁻¹ * word x b ^ t) * x ^ (-t) := by group
    _ = x ^ (t + 1) * (word b x ^ t * word x b ^ t) * x⁻¹ * x ^ (-t) := by
        rw [hbW, ← word_swap_zpow]; group
    _ = x ^ (t + 1) * longitude t x b * x ^ (-(t + 1)) := by rw [longitude]; group
    _ = longitude t x b := by
        rw [((commute_longitude hW).zpow_right (t + 1)).symm.eq]; group

/-- The clasp relations of an odd twist give the relation and, conjugated, the inverse of the
longitude. -/
theorem claspRelations_two_mul_add_one {t : ℤ} {x y : G} (h : ClaspRelations (2 * t + 1) x y) :
    x * y⁻¹ = word (bandFst x y (2 * t + 1)) x ∧
      word (bandFst x y (2 * t + 1)) x ^ (-t) * bandFst x y (2 * t + 1) =
        x * word (bandFst x y (2 * t + 1)) x ^ (-t) ∧
      (x * y⁻¹) ^ t * (x ^ (t + (t + 1) - 2) * (bandFst x y (2 * t + 1) *
          (bandTurnSnd x y (2 * t + 1) * (x * bandTurnFst x y (2 * t + 1))))) *
            ((x * y⁻¹) ^ t)⁻¹ =
        (longitude (-t) (bandFst x y (2 * t + 1)) x)⁻¹ := by
  obtain ⟨h1, h2⟩ := h.2 (odd_two_mul_add_one t)
  have e1 : (2 * t + 1) / 2 = t := by omega
  have e2 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
  obtain ⟨a, ha⟩ : ∃ a, bandFst x y (2 * t + 1) = a := ⟨_, rfl⟩
  rw [ha] at h2
  have hy : y = a⁻¹ * x * a := by
    conv_rhs => arg 1; arg 2; rw [h2]
    group
  have hQ : x * y⁻¹ = word a x := by
    rw [hy, word]
    group
  have hW : word a x ^ (-t) * a = x * word a x ^ (-t) := by
    simp only [← ha, bandFst, e1] at hQ ⊢
    rw [← hQ]
    group
  refine ⟨ha.symm ▸ hQ, ha.symm ▸ hW, ?_⟩
  have hyt : y ^ (-(t + 1)) = a⁻¹ * x ^ (-(t + 1)) * a := by
    have := conj_zpow (i := -(t + 1)) (a := a⁻¹) (b := x)
    rw [inv_inv] at this
    rw [hy, this]
  have hx : ∀ k : ℤ, word a x ^ t * x ^ k * (word a x ^ t)⁻¹ = a ^ k := fun k => by
    rw [← conj_zpow]
    congr 1
    rw [zpow_neg] at hW
    rw [mul_assoc, ← hW, mul_inv_cancel_left]
  have hsw := word_swap_zpow a x (-t)
  rw [zpow_neg (word a x), inv_inv] at hsw
  simp only [ha, bandTurnFst, bandTurnSnd, e1, e2, hQ, hyt]
  calc word a x ^ t * (x ^ (t + (t + 1) - 2) * (a * (a⁻¹ * x ^ (-(t + 1)) * a *
        word a x ^ (-(t + 1)) * (x * (word a x ^ t * x ^ (-t)))))) * (word a x ^ t)⁻¹
      = word a x ^ t * x ^ (t - 2) * (word a x ^ t)⁻¹ * (word a x ^ t * a * (word a x ^ t)⁻¹ *
          ((word a x)⁻¹ * x)) * (word a x ^ t * x ^ (-t) * (word a x ^ t)⁻¹) := by group
    _ = a ^ (t - 2) * (word a x ^ t * a * (word a x ^ t)⁻¹ * ((word a x)⁻¹ * x)) * a ^ (-t) := by
        rw [hx, hx]
    _ = a ^ (t - 2) * (a * (longitude (-t) a x)⁻¹ * a) * a ^ (-t) := by
        have hax : word a x ^ t * x = a * word a x ^ t := by
          rw [zpow_neg] at hW
          rw [← mul_inv_eq_iff_eq_mul, mul_assoc, ← hW, mul_inv_cancel_left]
        rw [longitude, mul_inv_rev, hsw, zpow_neg (word a x), inv_inv,
          show (word a x)⁻¹ * x = a⁻¹ * x * a by simp only [word]; group]
        simp only [mul_inv_rev, inv_inv, ← mul_assoc]
        rw [show a ^ (t - 2) * a * word a x ^ t * x⁻¹ = a ^ (t - 2) * word a x ^ t by
          rw [mul_assoc _ a, ← hax]; group]
    _ = a ^ (t - 1) * (longitude (-t) a x)⁻¹ * a ^ (-(t - 1)) := by group
    _ = (longitude (-t) a x)⁻¹ := by
        rw [(((commute_longitude hW).inv_left).zpow_right (t - 1)).symm.eq]; group

/-- Two elements with the relation give the clasp relations. -/
theorem exists_claspRelations (l : ℤ) {a b : G}
    (h : word a b ^ relationExponent l * a = b * word a b ^ relationExponent l) :
    ∃ x y : G, ClaspRelations l x y ∧ x * y⁻¹ = word a b ∧
      (Even l → x = a ∧ bandFst x y l = b) ∧ (Odd l → x = b ∧ bandFst x y l = a) := by
  rcases Int.even_or_odd' l with ⟨t, rfl | rfl⟩
  · have e1 : 2 * t / 2 = t := by omega
    have e2 : (2 * t + 1) / 2 = t := by omega
    rw [relationExponent, if_pos (even_two_mul t), e1] at h
    have hQ : a * ((word a b)⁻¹ * a)⁻¹ = word a b := by group
    have hb : word a b ^ t * a * (word a b ^ t)⁻¹ = b := by rw [h, mul_inv_cancel_right]
    have hyN : word a b ^ t * ((word a b)⁻¹ * a) * (word a b ^ t)⁻¹ = a⁻¹ * b * a := by
      rw [show word a b ^ t * ((word a b)⁻¹ * a) * (word a b ^ t)⁻¹ =
        (word a b)⁻¹ * (word a b ^ t * a * (word a b ^ t)⁻¹) by group, hb, word]
      group
    have ho : ¬ Odd (2 * t) := Int.not_odd_iff_even.2 (even_two_mul t)
    refine ⟨a, (word a b)⁻¹ * a, ⟨fun _ => ?_, fun h' => (ho h').elim⟩, hQ,
      fun _ => ⟨rfl, by simp only [bandFst, e1, hQ, hb]⟩, fun h' => (ho h').elim⟩
    simp only [bandFst, bandSnd, e1, e2, hQ, hb, hyN, true_and]
    simp only [word]
    group
  · have e1 : (2 * t + 1) / 2 = t := by omega
    have e2 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
    have he : ¬ Even (2 * t + 1) := Int.not_even_iff_odd.2 (odd_two_mul_add_one t)
    rw [relationExponent, if_neg he, e1, zpow_neg] at h
    have hQ : b * ((word a b)⁻¹ * b)⁻¹ = word a b := by group
    have ha : word a b ^ t * b * (word a b ^ t)⁻¹ = a := by
      rw [mul_assoc, ← h, mul_inv_cancel_left]
    have hyN : word a b ^ (t + 1) * ((word a b)⁻¹ * b) * (word a b ^ (t + 1))⁻¹ =
        b * a * b⁻¹ := by
      rw [show word a b ^ (t + 1) * ((word a b)⁻¹ * b) * (word a b ^ (t + 1))⁻¹ =
        (word a b ^ t * b * (word a b ^ t)⁻¹) * (word a b)⁻¹ by group, ha, word]
      group
    refine ⟨b, (word a b)⁻¹ * b, ⟨fun h' => (he h').elim, fun _ => ?_⟩, hQ,
      fun h' => (he h').elim, fun _ => ⟨rfl, by simp only [bandFst, e1, hQ, ha]⟩⟩
    simp only [bandFst, bandSnd, e1, e2, hQ, ha, hyN, true_and]
    simp only [word]
    group

end Canon.CharacterVariety.TwistKnot
