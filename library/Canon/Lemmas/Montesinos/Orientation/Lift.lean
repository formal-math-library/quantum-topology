import Canon.Lemmas.Montesinos.Orientation.Cochain
import Mathlib.Analysis.Real.Sqrt

/-!
# Lifts of projective transformations to the fibred boundary

A permutation of `X × ℝ` is *over* a projective transformation `L` when it acts by `L` on `X` and
multiplies the height `τ` by the sign of `det L`.  These permutations form a group; over each `L`
they are a family with one real parameter, every one over an involution with `det L < 0` is an
involution, and every one with `det L < 0` fixes exactly two points.

## Main results

* `FibredBoundary.lift`, `FibredBoundary.IsOver.eq_lift`: the permutations over `L`.
* `FibredBoundary.lift_mul_lift_self`: lifts of reversing involutions are involutions.
* `FibredBoundary.IsReversing.exists_fixed_pair`: a reversing permutation fixes exactly two
  points.
-/

noncomputable section

open CrossRatioCocycle (area)
open scoped LinearAlgebra.Projectivization

namespace FibredBoundary

/-- A repeated first point makes the orientation zero. -/
theorem orientation_self_left (x y : Line) : orientation x x y = 0 := by
  have := orientation_swap01 x x y
  linarith

/-- A repeated last point makes the orientation zero. -/
theorem orientation_self_right (x y : Line) : orientation x y y = 0 := by
  have := orientation_swap12 x y y
  linarith

variable (κ : ℝ) (ξ : Line)

/-- A permutation of the fibred boundary over the projective transformation of `L`: it acts by
`L` on the line and multiplies the height by the sign of the factor of `L`. -/
def IsOver (g : Equiv.Perm (Line × ℝ)) (L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) : Prop :=
  (∀ p, (g p).1 = L • p.1) ∧ ∀ p q, tau κ ξ (g p) (g q) = sgn (areaFactor L) * tau κ ξ p q

/-- A permutation over an orientation reversing projective transformation. -/
def IsReversing (g : Equiv.Perm (Line × ℝ)) : Prop :=
  ∃ L, IsOver κ ξ g L ∧ areaFactor L < 0

/-- Composites are over composites. -/
theorem IsOver.mul {g g' : Equiv.Perm (Line × ℝ)} {L L' : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ}
    (h : IsOver κ ξ g L) (h' : IsOver κ ξ g' L') : IsOver κ ξ (g * g') (L * L') :=
  ⟨fun p => by rw [Equiv.Perm.mul_apply, h.1, h'.1, mul_smul],
    fun p q => by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h.2, h'.2, areaFactor_mul, sgn_mul]
      ring⟩

/-- The identity is over the identity. -/
theorem isOver_one : IsOver κ ξ 1 1 :=
  ⟨fun p => by rw [Equiv.Perm.one_apply, one_smul], fun p q => by
    simp [areaFactor_one, sgn]⟩

/-- Inverses are over inverses. -/
theorem IsOver.inv {g : Equiv.Perm (Line × ℝ)} {L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ}
    (h : IsOver κ ξ g L) : IsOver κ ξ g⁻¹ L⁻¹ := by
  refine ⟨fun p => ?_, fun p q => ?_⟩
  · have := h.1 (g⁻¹ p)
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
    rw [this, inv_smul_smul, Equiv.Perm.inv_def]
  · have e := h.2 (g⁻¹ p) (g⁻¹ q)
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at e ⊢
    rw [e, ← mul_assoc, ← sgn_mul, ← areaFactor_mul, inv_mul_cancel, areaFactor_one]
    simp [sgn]

/-- The group of the permutations over projective transformations. -/
def group : Subgroup (Equiv.Perm (Line × ℝ)) where
  carrier := {g | ∃ L, IsOver κ ξ g L}
  one_mem' := ⟨1, isOver_one κ ξ⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.mul κ ξ h'⟩
  inv_mem' := fun ⟨_, h⟩ => ⟨_, h.inv κ ξ⟩

/-- The cochain is invariant under the group. -/
theorem IsOver.cochain_eq {g : Equiv.Perm (Line × ℝ)} {L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ}
    (h : IsOver κ ξ g L) (a b c d : Line × ℝ) :
    cochain κ ξ (g a) (g b) (g c) (g d) = cochain κ ξ a b c d :=
  cochain_map κ ξ L g h.1 h.2 a b c d

/-- The permutation over `L` with parameter `c`. -/
def lift (L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (c : ℝ) : Equiv.Perm (Line × ℝ) where
  toFun p := (L • p.1,
    sgn (areaFactor L) * p.2 + c - κ / 2 * orientation ξ (L • ξ) (L • p.1))
  invFun p := (L⁻¹ • p.1,
    sgn (areaFactor L) * (p.2 - c + κ / 2 * orientation ξ (L • ξ) p.1))
  left_inv p := by
    have h := sgn_mul_self (areaFactor_ne_zero L)
    rw [sgn_mul] at h
    refine Prod.ext (inv_smul_smul L p.1) ?_
    dsimp only
    linear_combination p.2 * h
  right_inv p := by
    have h := sgn_mul_self (areaFactor_ne_zero L)
    rw [sgn_mul] at h
    refine Prod.ext (smul_inv_smul L p.1) ?_
    dsimp only
    rw [smul_inv_smul]
    linear_combination (p.2 - c + κ / 2 * orientation ξ (L • ξ) p.1) * h

/-- The value of a lift. -/
theorem lift_apply (L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (c : ℝ) (p : Line × ℝ) :
    lift κ ξ L c p = (L • p.1,
      sgn (areaFactor L) * p.2 + c - κ / 2 * orientation ξ (L • ξ) (L • p.1)) :=
  rfl

/-- A lift is over its transformation. -/
theorem isOver_lift (L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (c : ℝ) : IsOver κ ξ (lift κ ξ L c) L := by
  refine ⟨fun p => rfl, fun p q => ?_⟩
  simp only [tau, lift_apply]
  have h1 := orientation_cocycle ξ (L • ξ) (L • p.1) (L • q.1)
  have h2 := orientation_smul L ξ p.1 q.1
  linear_combination (-κ / 2) * h1 + κ / 2 * h2

/-- Every permutation over `L` is one of the lifts. -/
theorem IsOver.eq_lift {g : Equiv.Perm (Line × ℝ)} {L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ}
    (h : IsOver κ ξ g L) : g = lift κ ξ L (g (ξ, 0)).2 := by
  ext1 p
  have e := h.2 (ξ, 0) p
  simp only [tau, h.1, orientation_self_left] at e
  refine Prod.ext (h.1 p) ?_
  rw [lift_apply]
  dsimp only
  linear_combination e

/-- The translation of the fibres. -/
def translation (s : ℝ) : Equiv.Perm (Line × ℝ) :=
  (Equiv.refl Line).prodCongr (Equiv.addRight s)

/-- The value of a translation. -/
theorem translation_apply (s : ℝ) (p : Line × ℝ) : translation s p = (p.1, p.2 + s) :=
  rfl

/-- Translations are over the identity. -/
theorem isOver_translation (s : ℝ) : IsOver κ ξ (translation s) 1 :=
  ⟨fun p => by rw [one_smul]; rfl, fun p q => by
    simp only [tau, translation_apply, areaFactor_one, sgn, sign_one, SignType.coe_one]
    ring⟩

/-- Translations add. -/
theorem translation_mul (s t : ℝ) : translation s * translation t = translation (s + t) := by
  ext1 p
  rw [Equiv.Perm.mul_apply, translation_apply, translation_apply, translation_apply]
  exact Prod.ext rfl (by dsimp only; ring)

/-- A permutation over `L` conjugates a translation to the translation by the sign times it. -/
theorem IsOver.mul_translation {g : Equiv.Perm (Line × ℝ)} {L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ}
    (h : IsOver κ ξ g L) (s : ℝ) :
    g * translation s = translation (sgn (areaFactor L) * s) * g := by
  ext1 p
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, translation_apply, translation_apply,
    h.eq_lift, lift_apply, lift_apply]
  exact Prod.ext rfl (by dsimp only; ring)

/-- A permutation over a preserving transformation that fixes every point of the line is a
translation of the fibres. -/
theorem IsOver.eq_translation {g : Equiv.Perm (Line × ℝ)} {L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ}
    (h : IsOver κ ξ g L) (hL : ∀ x : Line, L • x = x) (hd : 0 < areaFactor L) :
    g = translation (g (ξ, 0)).2 := by
  ext1 p
  conv_lhs => rw [h.eq_lift]
  rw [lift_apply, translation_apply, hL, hL, orientation_self_left, sgn, sign_pos hd,
    SignType.coe_one]
  exact Prod.ext rfl (by dsimp only; ring)

/-- **Lifts of reversing involutions are involutions.** -/
theorem lift_mul_lift_self (L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (hL : ∀ x : Line, L • L • x = x)
    (hd : areaFactor L < 0) (c : ℝ) : lift κ ξ L c * lift κ ξ L c = 1 := by
  have hs : sgn (areaFactor L) = -1 := by rw [sgn, sign_neg hd, SignType.coe_neg_one]
  ext1 p
  rw [Equiv.Perm.mul_apply, lift_apply, lift_apply, Equiv.Perm.one_apply]
  refine Prod.ext (hL p.1) ?_
  dsimp only
  have h := orientation_smul L ξ (L • ξ) p.1
  rw [hs, hL, orientation_swap01 ξ (L • ξ) (L • p.1)] at h
  rw [hs, hL]
  linear_combination (-κ / 2) * h

/-- Three points of the line with nonzero orientation. -/
theorem exists_orientation_ne_zero : ∃ x y z : Line, orientation x y z ≠ 0 := by
  refine ⟨.mk ℝ ((1, 0) : ℝ × ℝ) (by simp), .mk ℝ ((0, 1) : ℝ × ℝ) (by simp),
    .mk ℝ ((1, 1) : ℝ × ℝ) (by simp), ?_⟩
  set x : Line := .mk ℝ ((1, 0) : ℝ × ℝ) (by simp)
  set y : Line := .mk ℝ ((0, 1) : ℝ × ℝ) (by simp)
  set z : Line := .mk ℝ ((1, 1) : ℝ × ℝ) (by simp)
  obtain ⟨r, hr⟩ := Projectivization.exists_smul_eq_mk_rep ℝ ((1, 0) : ℝ × ℝ) (by simp)
  obtain ⟨s, hs⟩ := Projectivization.exists_smul_eq_mk_rep ℝ ((0, 1) : ℝ × ℝ) (by simp)
  obtain ⟨t, ht⟩ := Projectivization.exists_smul_eq_mk_rep ℝ ((1, 1) : ℝ × ℝ) (by simp)
  simp only [orientation, x, y, z, ← hr, ← hs, ← ht, area, Units.smul_def, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, sgn]
  rcases lt_or_gt_of_ne (show ((r : ℝ) * r) * ((s : ℝ) * s) * ((t : ℝ) * t) ≠ 0 by simp) with h | h
  · rw [sign_neg (by linarith)]; simp
  · rw [sign_pos (by linarith)]; simp

/-- The identity is not reversing. -/
theorem not_isReversing_one : ¬ IsReversing κ ξ 1 := by
  rintro ⟨L, hL, hd⟩
  obtain ⟨x, y, z, h⟩ := exists_orientation_ne_zero
  have hx : ∀ x : Line, L • x = x := fun x => (hL.1 (x, 0)).symm
  have e := orientation_smul L x y z
  rw [hx, hx, hx, sgn, sign_neg hd, SignType.coe_neg_one] at e
  exact h (by linarith)

/-- A conjugate of a reversing permutation is reversing. -/
theorem IsReversing.conj {m g : Equiv.Perm (Line × ℝ)} (hm : IsReversing κ ξ m)
    (hg : g ∈ group κ ξ) : IsReversing κ ξ (g * m * g⁻¹) := by
  obtain ⟨L, hL, hd⟩ := hm
  obtain ⟨L', hL'⟩ := hg
  refine ⟨_, (hL'.mul κ ξ hL).mul κ ξ (hL'.inv κ ξ), ?_⟩
  rw [areaFactor_mul, areaFactor_mul, mul_right_comm, ← areaFactor_mul, mul_inv_cancel,
    areaFactor_one, one_mul]
  exact hd

/-- A reversing permutation inverts the translations. -/
theorem IsReversing.mul_translation {m : Equiv.Perm (Line × ℝ)} (hm : IsReversing κ ξ m) (s : ℝ) :
    m * translation s = translation (-s) * m := by
  obtain ⟨L, hL, hd⟩ := hm
  rw [hL.mul_translation, sgn, sign_neg hd, SignType.coe_neg_one, neg_one_mul]

/-- Two vectors with vanishing determinant give one point. -/
theorem mk_eq_of_area_eq_zero {u v : ℝ × ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (h : area u v = 0) :
    Projectivization.mk ℝ u hu = Projectivization.mk ℝ v hv := by
  rw [Projectivization.mk_eq_mk_iff']
  simp only [area] at h
  by_cases h1 : v.1 = 0
  · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h1 h2)
    refine ⟨u.2 / v.2, Prod.ext ?_ ?_⟩
    · rw [h1, mul_zero, sub_zero, mul_eq_zero] at h
      simp [h.resolve_right h2, h1]
    · simp [h2]
  · refine ⟨u.1 / v.1, Prod.ext (by simp [h1]) ?_⟩
    simp only [Prod.smul_snd, smul_eq_mul]
    field_simp
    linarith

/-- An orientation reversing automorphism of the plane has two eigenvalues of opposite sign. -/
theorem exists_eigenvectors (L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (hd : areaFactor L < 0) :
    ∃ (μ ν : ℝ) (u v : ℝ × ℝ), μ ≠ ν ∧ u ≠ 0 ∧ v ≠ 0 ∧ L u = μ • u ∧ L v = ν • v := by
  obtain ⟨a, c, h10⟩ : ∃ a c, L (1, 0) = (a, c) := ⟨_, _, rfl⟩
  obtain ⟨b, d, h01⟩ : ∃ b d, L (0, 1) = (b, d) := ⟨_, _, rfl⟩
  have hF : areaFactor L = a * d - c * b := by rw [areaFactor, h10, h01]; rfl
  have hL : ∀ x y : ℝ, L (x, y) = (a * x + b * y, c * x + d * y) := fun x y => by
    rw [show (x, y) = x • ((1, 0) : ℝ × ℝ) + y • (0, 1) by simp, map_add, map_smul, map_smul, h10,
      h01]
    simp [mul_comm]
  have key : ∀ μ : ℝ, μ * μ - (a + d) * μ + areaFactor L = 0 →
      ∃ u : ℝ × ℝ, u ≠ 0 ∧ L u = μ • u := by
    intro μ hμ
    rw [hF] at hμ
    by_cases hb : b = 0
    · by_cases hc : c = 0
      · subst hb hc
        rcases eq_or_ne μ a with rfl | ha
        · exact ⟨(1, 0), by simp, by rw [hL]; simp⟩
        · have : (μ - a) * (μ - d) = 0 := by linear_combination hμ
          rw [mul_eq_zero, sub_eq_zero, sub_eq_zero] at this
          exact ⟨(0, 1), by simp, by rw [hL]; simp [this.resolve_left ha]⟩
      · refine ⟨(μ - d, c), by simp [hc], ?_⟩
        rw [hL]
        exact Prod.ext (by simp; linear_combination -hμ) (by simp; ring)
    · refine ⟨(b, μ - a), by simp [hb], ?_⟩
      rw [hL]
      exact Prod.ext (by simp; ring) (by simp; linear_combination -hμ)
  have hΔ : 0 < (a + d) ^ 2 - 4 * areaFactor L := by nlinarith [sq_nonneg (a + d)]
  set r := √((a + d) ^ 2 - 4 * areaFactor L) with hr
  have hr2 : r * r = (a + d) ^ 2 - 4 * areaFactor L := Real.mul_self_sqrt hΔ.le
  have hr0 : 0 < r := Real.sqrt_pos.2 hΔ
  obtain ⟨u, hu, hu'⟩ := key ((a + d + r) / 2) (by linear_combination hr2 / 4)
  obtain ⟨v, hv, hv'⟩ := key ((a + d - r) / 2) (by linear_combination hr2 / 4)
  exact ⟨_, _, u, v, by linarith, hu, hv, hu', hv'⟩

/-- An orientation reversing projective transformation fixes exactly two points. -/
theorem exists_fixed_line_pair (L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (hd : areaFactor L < 0) :
    ∃ x y : Line, x ≠ y ∧ ∀ z : Line, L • z = z ↔ z = x ∨ z = y := by
  obtain ⟨μ, ν, u, v, hμν, hu, hv, hLu, hLv⟩ := exists_eigenvectors L hd
  have hfix : ∀ (w : ℝ × ℝ) (hw : w ≠ 0) (r : ℝ), L w = r • w →
      L • Projectivization.mk ℝ w hw = Projectivization.mk ℝ w hw := by
    intro w hw r h
    rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨r, h.symm⟩
  refine ⟨.mk ℝ u hu, .mk ℝ v hv, fun he => ?_, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨r, rfl⟩ := (Projectivization.mk_eq_mk_iff' ℝ u v hu hv).1 he
    rw [map_smul, hLv, smul_comm] at hLu
    exact hμν (smul_left_injective ℝ hu hLu).symm
  · obtain ⟨r, hr, er⟩ := exists_rep_smul L z
    rw [hz] at er
    have hLz : L z.rep = r⁻¹ • z.rep := (inv_smul_eq_iff₀ hr).2 er |>.symm
    have key : ∀ (w : ℝ × ℝ) (hw : w ≠ 0) (σ : ℝ), L w = σ • w →
        z = Projectivization.mk ℝ w hw ∨ areaFactor L = r⁻¹ * σ := by
      intro w hw σ h
      by_cases ha : area z.rep w = 0
      · exact Or.inl (z.mk_rep.symm.trans (mk_eq_of_area_eq_zero z.rep_nonzero hw ha))
      · refine Or.inr (mul_right_cancel₀ ha ?_)
        rw [← area_apply, hLz, h]
        simp only [area, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    rcases key u hu μ hLu with h | h1
    · exact Or.inl h
    rcases key v hv ν hLv with h | h2
    · exact Or.inr h
    exact absurd (mul_left_cancel₀ (inv_ne_zero hr) (h1.symm.trans h2)) hμν
  · rintro (rfl | rfl)
    exacts [hfix u hu μ hLu, hfix v hv ν hLv]

/-- **A reversing permutation fixes exactly two points.** -/
theorem IsReversing.exists_fixed_pair {m : Equiv.Perm (Line × ℝ)} (hm : IsReversing κ ξ m) :
    ∃ p q : Line × ℝ, p.1 ≠ q.1 ∧ ∀ z, m z = z ↔ z = p ∨ z = q := by
  obtain ⟨L, hL, hd⟩ := hm
  obtain ⟨x, y, hxy, hfix⟩ := exists_fixed_line_pair L hd
  have hs : sgn (areaFactor L) = -1 := by rw [sgn, sign_neg hd, SignType.coe_neg_one]
  set c := (m (ξ, 0)).2
  refine ⟨(x, (c - κ / 2 * orientation ξ (L • ξ) x) / 2),
    (y, (c - κ / 2 * orientation ξ (L • ξ) y) / 2), hxy, fun z => ?_⟩
  rw [hL.eq_lift, lift_apply, hs]
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    rw [h1] at h2
    rcases (hfix z.1).1 h1 with e | e
    · exact Or.inl (Prod.ext e (by rw [← e]; dsimp only; linarith))
    · exact Or.inr (Prod.ext e (by rw [← e]; dsimp only; linarith))
  · rintro (rfl | rfl)
    · have := (hfix x).2 (Or.inl rfl)
      exact Prod.ext this (by dsimp only; rw [this]; ring)
    · have := (hfix y).2 (Or.inr rfl)
      exact Prod.ext this (by dsimp only; rw [this]; ring)

end FibredBoundary

end
