/-
Cocycles on the regions of a naming.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Patches
import Canon.Lemmas.NormalSurfaces.Haken.ExactSurface
import Mathlib.Algebra.Group.Basic

/-!
# Cocycles on regions

Let a value be given on every step of a region across the change of the end, none on the steps
across the other two sides, and a value on every trace for crossing it.  When the values agree
round every crossing of a trace with a side and round every piece, they form a cocycle, and on an
exact surface it is the difference of a function of the regions.

## Main definitions

* `NormalSurfaces.Haken.crossings`: the product of the crossing values between two heights.

## Main results

* `NormalSurfaces.Haken.Naming.exists_regionPotential`: the function of the regions.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

section Crossings

variable {H : Type*} [Group H] (v w : ℕ → H)

/-- The product of the values on the levels from `a` to `b`, inverted when `b` is lower. -/
def crossings (a b : ℕ) : H :=
  ((List.range a).map v).prod⁻¹ * ((List.range b).map v).prod

/-- No level is crossed from a height to itself. -/
theorem crossings_self (a : ℕ) : crossings v a a = 1 :=
  inv_mul_cancel _

/-- Crossings compose. -/
theorem crossings_mul (a b c : ℕ) : crossings v a b * crossings v b c = crossings v a c := by
  simp [crossings, mul_assoc]

/-- Crossing back inverts. -/
theorem inv_crossings (a b : ℕ) : (crossings v a b)⁻¹ = crossings v b a := by
  simp [crossings]

/-- One level. -/
theorem crossings_succ (a : ℕ) : crossings v a (a + 1) = v a := by
  simp [crossings, List.range_succ]

variable {v w}

/-- Crossings depend only on the levels between. -/
theorem crossings_congr {a b : ℕ} (h : ∀ j, min a b ≤ j → j < max a b → w j = v j) :
    crossings w a b = crossings v a b := by
  rcases le_total a b with hab | hab
  · induction b, hab using Nat.le_induction with
    | base => rw [crossings_self, crossings_self]
    | succ b hab ih =>
      rw [← crossings_mul w a b, ← crossings_mul v a b, crossings_succ, crossings_succ,
        h b (by omega) (by omega), ih fun j hj hj' => h j (by omega) (by omega)]
  · induction a, hab using Nat.le_induction with
    | base => rw [crossings_self, crossings_self]
    | succ a hab ih =>
      rw [← crossings_mul w (a + 1) a, ← crossings_mul v (a + 1) a, ← inv_crossings w a,
        ← inv_crossings v a, crossings_succ, crossings_succ, h a (by omega) (by omega),
        ih fun j hj hj' => h j (by omega) (by omega)]

/-- Crossings of a reversed stack. -/
theorem crossings_reverse {a b T : ℕ} (ha : a ≤ T) (hb : b ≤ T)
    (h : ∀ j, min a b ≤ j → j < max a b → w (T - 1 - j) = (v j)⁻¹) :
    crossings w (T - a) (T - b) = crossings v a b := by
  rcases le_total a b with hab | hab
  · induction b, hab using Nat.le_induction with
    | base => rw [crossings_self, crossings_self]
    | succ b hab ih =>
      rw [← crossings_mul w _ (T - b), ← crossings_mul v a b, crossings_succ,
        ih (by omega) fun j hj hj' => h j (by omega) (by omega),
        show T - b = T - (b + 1) + 1 by omega, ← inv_crossings w (T - (b + 1)), crossings_succ,
        show T - (b + 1) = T - 1 - b by omega, h b (by omega) (by omega), inv_inv]
  · induction a, hab using Nat.le_induction with
    | base => rw [crossings_self, crossings_self]
    | succ a hab ih =>
      rw [← crossings_mul w _ (T - a), ← crossings_mul v (a + 1) a,
        ih (by omega) fun j hj hj' => h j (by omega) (by omega),
        show T - a = T - (a + 1) + 1 by omega, crossings_succ, ← inv_crossings v a, crossings_succ,
        show T - (a + 1) = T - 1 - a by omega, h a (by omega) (by omega)]

/-- The values on both sides of a row of squares. -/
theorem crossings_mul_eq {e : ℕ → H} {a b : ℕ}
    (h : ∀ j, min a b ≤ j → j < max a b → v j * e (j + 1) = e j * w j) :
    crossings v a b * e b = e a * crossings w a b := by
  rcases le_total a b with hab | hab
  · induction b, hab using Nat.le_induction with
    | base => simp [crossings_self]
    | succ b hab ih =>
      rw [← crossings_mul w a b, ← crossings_mul v a b, crossings_succ, crossings_succ,
        mul_assoc, h b (by omega) (by omega), ← mul_assoc,
        ih fun j hj hj' => h j (by omega) (by omega), mul_assoc]
  · induction a, hab using Nat.le_induction with
    | base => simp [crossings_self]
    | succ a hab ih =>
      rw [← crossings_mul v (a + 1) a, ← crossings_mul w (a + 1) a, mul_assoc,
        ih fun j hj hj' => h j (by omega) (by omega), ← mul_assoc, ← mul_assoc,
        ← inv_crossings v a, ← inv_crossings w a, crossings_succ, crossings_succ]
      refine congrArg (· * crossings w a b) ?_
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h a (by omega) (by omega), mul_inv_cancel_right]

end Crossings

namespace Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} (N : Naming g hx)

omit N in
/-- Heights that two heights surround, with all levels between them. -/
theorem surrounds_levels {φ : CellFlag x} {a b : CellFlag x → Bool} {h h' : ℕ}
    (hh : Surrounds φ a b h) (hh' : Surrounds φ a b h') {j : ℕ} (hj : min h h' ≤ j)
    (hj' : j < max h h') : Surrounds φ a b j ∧ Surrounds φ a b (j + 1) := by
  unfold Surrounds at *
  omega

omit N in
/-- The two heights are surrounded by themselves. -/
theorem surrounds_self (φ : CellFlag x) (a b : CellFlag x → Bool) :
    Surrounds φ a b (flagHeight a φ) ∧ Surrounds φ a b (flagHeight b φ) := by
  unfold Surrounds
  omega

variable {H : Type} [Group H]

/-- Crossings along a side across the change of the face. -/
theorem crossings_sideFlip {lam : CellFlag x → ℕ → H}
    (hside : ∀ φ j, Surrounds φ N.piece N.point j → Surrounds φ N.piece N.point (j + 1) →
      (φ.sideFlip.corner = φ.corner → lam φ.sideFlip j = lam φ j) ∧
      (φ.sideFlip.corner ≠ φ.corner → lam φ.sideFlip (2 * N.total φ - 1 - j) = (lam φ j)⁻¹))
    {φ : CellFlag x} {a b : ℕ} (ha : Surrounds φ N.piece N.point a)
    (hb : Surrounds φ N.piece N.point b) :
    crossings (lam φ.sideFlip) (sideHeight φ (N.total φ) a) (sideHeight φ (N.total φ) b) =
      crossings (lam φ) a b := by
  by_cases hc : φ.sideFlip.corner = φ.corner
  · rw [sideHeight, sideHeight, if_pos hc, if_pos hc]
    exact crossings_congr fun j hj hj' =>
      (hside φ j (surrounds_levels ha hb hj hj').1 (surrounds_levels ha hb hj hj').2).1 hc
  · rw [sideHeight, sideHeight, if_neg hc, if_neg hc]
    exact crossings_reverse
      ((isRegion_of_surrounds (N := N) (a := 0) (b := 2) ha).le_total N)
      ((isRegion_of_surrounds (N := N) (a := 0) (b := 2) hb).le_total N)
      fun j hj hj' =>
        (hside φ j (surrounds_levels ha hb hj hj').1 (surrounds_levels ha hb hj hj').2).2 hc

/-- **A function of the regions.**  The values `e` on the steps across the change of the end and
`lam` on the traces agree round the crossings of traces with sides and round the pieces, so on
an exact surface they are the differences of a function of the regions. -/
theorem exists_regionPotential
    (hx' : IsExactSurface (endPerm x) (sidePerm x) (g.sheetPerm hx))
    (lam e : CellFlag x → ℕ → H) (Φ : CellFlag x → H)
    (hside : ∀ φ j, Surrounds φ N.piece N.point j → Surrounds φ N.piece N.point (j + 1) →
      (φ.sideFlip.corner = φ.corner → lam φ.sideFlip j = lam φ j) ∧
      (φ.sideFlip.corner ≠ φ.corner → lam φ.sideFlip (2 * N.total φ - 1 - j) = (lam φ j)⁻¹))
    (hsheet : ∀ φ j, Surrounds φ N.arc N.point j → Surrounds φ N.arc N.point (j + 1) →
      lam (g.sheetFlip hx φ) j = lam φ j)
    (hsquare : ∀ φ j, Surrounds φ N.piece N.arc j → Surrounds φ N.piece N.arc (j + 1) →
      lam φ j * e φ (j + 1) = e φ j * lam φ.endFlip j)
    (he : ∀ φ, e (g.sheetFlip hx φ) (flagHeight N.arc φ) = e φ (flagHeight N.arc φ))
    (hΦ : ∀ φ, Φ φ.sideFlip = Φ φ)
    (hΦe : ∀ φ, e φ (flagHeight N.piece φ) = (Φ φ)⁻¹ * Φ φ.endFlip) :
    ∃ q : CellFlag x → ℕ → H,
      (∀ φ h, Surrounds φ N.piece N.arc h → q φ.endFlip h = q φ h * e φ h) ∧
      (∀ φ h, Surrounds φ N.piece N.point h →
        q φ.sideFlip (sideHeight φ (N.total φ) h) = q φ h) ∧
      (∀ φ h, Surrounds φ N.arc N.point h → q (g.sheetFlip hx φ) h = q φ h) ∧
      ∀ φ j, q φ (j + 1) = q φ j * lam φ j := by
  let Λ : CellFlag x → ℕ → ℕ → H := fun φ => crossings (lam φ)
  let F : CellFlag x → H := fun φ =>
    Φ φ * Λ φ (flagHeight N.piece φ) (flagHeight N.point φ)
  have hrow : ∀ φ {a b}, Surrounds φ N.piece N.arc a → Surrounds φ N.piece N.arc b →
      Λ φ a b * e φ b = e φ a * Λ φ.endFlip a b := fun φ a b ha hb =>
    crossings_mul_eq fun j hj hj' => hsquare φ j (surrounds_levels ha hb hj hj').1
      (surrounds_levels ha hb hj hj').2
  -- the difference along the side from a point, read at the height of the arc
  have hdiff : ∀ φ, (F φ)⁻¹ * F φ.endFlip =
      Λ φ (flagHeight N.point φ) (flagHeight N.arc φ) * e φ (flagHeight N.arc φ) *
        Λ φ.endFlip (flagHeight N.arc φ) (flagHeight N.point φ.endFlip) := fun φ => by
    have h := N.flagHeight_piece_endFlip φ
    have hr := hrow φ (surrounds_self φ N.piece N.arc).2 (surrounds_self φ N.piece N.arc).1
    have e' : e φ (flagHeight N.arc φ) = Λ φ (flagHeight N.arc φ) (flagHeight N.piece φ) *
        e φ (flagHeight N.piece φ) * Λ φ.endFlip (flagHeight N.piece φ) (flagHeight N.arc φ) := by
      rw [hr, mul_assoc, crossings_mul, crossings_self, mul_one]
    show (Φ φ * Λ φ _ _)⁻¹ * (Φ φ.endFlip * Λ φ.endFlip _ _) = _
    rw [h.1, mul_inv_rev, inv_crossings, e', hΦe]
    simp only [Λ]
    rw [← crossings_mul (lam φ) (flagHeight N.point φ) (flagHeight N.arc φ)
        (flagHeight N.piece φ),
      ← crossings_mul (lam φ.endFlip) (flagHeight N.piece φ) (flagHeight N.arc φ)
        (flagHeight N.point φ.endFlip)]
    simp only [mul_assoc]
  have hF₁ : ∀ φ, F (sidePerm x φ) = F φ := fun φ => by
    obtain ⟨h₁, h₂⟩ := N.flagHeight_piece_sideFlip φ
    show Φ φ.sideFlip * Λ φ.sideFlip (flagHeight N.piece φ.sideFlip)
      (flagHeight N.point φ.sideFlip) = Φ φ * _
    rw [hΦ, h₁, h₂]
    exact congrArg (_ * ·) (N.crossings_sideFlip hside (surrounds_self φ N.piece N.point).1
      (surrounds_self φ N.piece N.point).2)
  have hcross : ∀ φ, Λ (g.sheetFlip hx φ) (flagHeight N.point φ) (flagHeight N.arc φ) =
      Λ φ (flagHeight N.point φ) (flagHeight N.arc φ) := fun φ =>
    crossings_congr fun j hj hj' =>
      hsheet φ j (surrounds_levels (surrounds_self φ N.arc N.point).2
        (surrounds_self φ N.arc N.point).1 hj hj').1
        (surrounds_levels (surrounds_self φ N.arc N.point).2
          (surrounds_self φ N.arc N.point).1 hj hj').2
  have hF₂ : ∀ φ, (F (g.sheetPerm hx φ))⁻¹ * F (endPerm x (g.sheetPerm hx φ)) =
      (F φ)⁻¹ * F (endPerm x φ) := fun φ => by
    have hcomm : (g.sheetFlip hx φ).endFlip = g.sheetFlip hx φ.endFlip :=
      (g.isFlagSurface hx).comm φ
    simp only [endPerm_apply, sheetPerm_apply]
    rw [hdiff, hdiff, (N.flagHeight_arc_sheetFlip φ).1, (N.flagHeight_arc_sheetFlip φ).2,
      hcross, he, hcomm, (N.flagHeight_arc_sheetFlip φ.endFlip).2]
    have h := congrArg (·⁻¹) (hcross φ.endFlip)
    simp only [Λ, inv_crossings, (N.flagHeight_piece_endFlip φ).2] at h
    rw [show Λ (g.sheetFlip hx φ.endFlip) = crossings (lam (g.sheetFlip hx φ.endFlip)) from rfl, h]
  obtain ⟨P, hP₁, hP₂, hP⟩ := hx' H F hF₁ hF₂
  simp only [sidePerm_apply, sheetPerm_apply, endPerm_apply] at hP₁ hP₂ hP
  refine ⟨fun φ h => P φ * Λ φ (flagHeight N.point φ) h, fun φ h hh => ?_, fun φ h hh => ?_,
    fun φ h hh => ?_, fun φ j => ?_⟩
  · have hr := hrow φ (surrounds_self φ N.piece N.arc).2 hh
    have hP' : P φ.endFlip = P φ * ((F φ)⁻¹ * F φ.endFlip) := by
      rw [← hP φ, mul_inv_cancel_left]
    beta_reduce
    rw [hP', hdiff]
    simp only [Λ] at hr ⊢
    simp only [mul_assoc, crossings_mul]
    rw [← hr, ← mul_assoc (crossings (lam φ) _ _), crossings_mul]
  · beta_reduce
    rw [hP₁, (N.flagHeight_piece_sideFlip φ).2]
    exact congrArg (_ * ·) (N.crossings_sideFlip hside (surrounds_self φ N.piece N.point).2 hh)
  · beta_reduce
    rw [hP₂, (N.flagHeight_arc_sheetFlip φ).2]
    refine congrArg (_ * ·) (crossings_congr fun j hj hj' => ?_)
    have hl := surrounds_levels (surrounds_self φ N.arc N.point).2 hh hj hj'
    exact hsheet φ j hl.1 hl.2
  · show P φ * Λ φ _ (j + 1) = P φ * Λ φ _ j * lam φ j
    rw [mul_assoc, ← crossings_succ (lam φ) j, crossings_mul]

end Naming

end NormalSurfaces.Haken
