import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.FreeGroup

/-!
# Endomorphisms of the group of the torus that fix every character

On `ℤ × ℤ` the characters of the diagonal representations tell an element and its inverse from
all the others, so an endomorphism that fixes them is the identity or the inversion.

## Main results

* `Canon.CharacterVariety.CharacterRigidity.eq_self_or_eq_inv`
-/

open Canon.CharacterVariety.HandlebodyDensity
open scoped MatrixGroups

namespace Canon.CharacterVariety.CharacterRigidity

variable {G : Type*} [Group G]

/-- Powers of two with one trace of their torus elements have equal or opposite exponents. -/
lemma eq_or_eq_neg_of_sTr {x y : ℤ}
    (h : sTr (diag (twoUnit ^ x)) = sTr (diag (twoUnit ^ y))) : x = y ∨ x = -y := by
  rw [sTr_diag, sTr_diag] at h
  simp only [Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, Units.val_mk0] at h
  have hx : (2 : ℂ) ^ x ≠ 0 := zpow_ne_zero _ two_ne_zero
  have hy : (2 : ℂ) ^ y ≠ 0 := zpow_ne_zero _ two_ne_zero
  field_simp at h
  have e : ((2 : ℂ) ^ x - 2 ^ y) * ((2 : ℂ) ^ x * 2 ^ y - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 e with e | e
  · exact .inl (two_zpow_injective (sub_eq_zero.1 e))
  · rw [← zpow_add₀ two_ne_zero, sub_eq_zero] at e
    have := two_zpow_injective (e.trans (zpow_zero _).symm)
    exact .inr (by omega)

/-- On the group of the torus an endomorphism fixing every character is the identity or the
inversion. -/
theorem eq_self_or_eq_inv (e : G ≃* Multiplicative (ℤ × ℤ)) {θ : G →* G}
    (h : FixesCharacters θ) : (∀ a, θ a = a) ∨ ∀ a, θ a = a⁻¹ := by
  have hpt : ∀ a, θ a = a ∨ θ a = a⁻¹ := by
    intro a
    set A := Multiplicative.toAdd (e a)
    set B := Multiplicative.toAdd (e (θ a))
    let N : ℤ := |A.1| + |B.1| + 1
    let χ : G →* ℂˣ :=
      { toFun := fun b => twoUnit ^ ((Multiplicative.toAdd (e b)).1 +
          N * (Multiplicative.toAdd (e b)).2)
        map_one' := by simp
        map_mul' := fun b c => by
          rw [← zpow_add, map_mul]
          congr 1
          simp
          ring }
    have key : ∀ x : ℤ × ℤ, |x.1| ≤ |A.1| + |B.1| → x.1 + N * x.2 = 0 → x = 0 := by
      intro x hx h0
      have h1 : x.1 = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-x.2, by linear_combination h0⟩
        (by linarith : |x.1| < N)
      have hN : N ≠ 0 := by positivity
      exact Prod.ext h1 (mul_left_cancel₀ hN (by rw [Prod.snd_zero, mul_zero]; linarith))
    rcases eq_or_eq_neg_of_sTr (h (diag.comp χ) a) with h' | h'
    · left
      refine e.injective (Multiplicative.toAdd.injective (sub_eq_zero.1 (key (B - A)
        ((abs_sub _ _).trans (by rw [add_comm])) ?_)))
      rw [Prod.fst_sub, Prod.snd_sub]
      linear_combination h'
    · right
      refine e.injective (Multiplicative.toAdd.injective ?_)
      rw [map_inv, toAdd_inv, eq_neg_iff_add_eq_zero]
      refine key (B + A) ((abs_add_le _ _).trans (by rw [add_comm])) ?_
      rw [Prod.fst_add, Prod.snd_add]
      linear_combination h'
  have htf : ∀ a : G, a * a = 1 → a = 1 := fun a ha => by
    have h2 := congrArg (fun b => Multiplicative.toAdd (e b)) ha
    simp only [map_mul, map_one, toAdd_mul, toAdd_one, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      Prod.fst_zero, Prod.snd_zero] at h2
    refine e.injective (Multiplicative.toAdd.injective ?_)
    rw [map_one, toAdd_one]
    exact Prod.ext (by simp; omega) (by simp; omega)
  by_contra hne
  rw [not_or, not_forall, not_forall] at hne
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hne
  have ha' := (hpt a).resolve_left ha
  have hb' := (hpt b).resolve_right hb
  have hab : ∀ c d : G, c * d = d * c := fun c d => e.injective (by rw [map_mul, map_mul, mul_comm])
  rcases hpt (a * b) with h' | h' <;> rw [map_mul, ha', hb'] at h'
  · refine ha (ha'.trans ?_)
    rw [mul_left_inj] at h'
    exact h'
  · refine hb (hb'.trans ?_)
    rw [mul_inv_rev, hab b⁻¹, mul_right_inj] at h'
    exact h'

end Canon.CharacterVariety.CharacterRigidity
