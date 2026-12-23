/-
The Weyl modules of quantum `sl₂` with their divided powers are tilting modules.
-/
import Canon.Lemmas.QuantumSl2.TiltingGenuine

/-!
# The Weyl modules as tilting modules

For any unit `q` of a field, the Weyl module `V_n` of quantum `sl₂` with its divided powers is a
tilting module as soon as the quantum integers `[1], …, [n]` do not vanish at `q`: `V_0` is the
unit, `V_1` the fundamental module `V`, and `V_{n+2}` is a retract of `V_{n+1} ⊗ V` by the
Clebsch–Gordan maps, which commute with the divided powers because on both modules these are the
powers divided by the quantum factorials.  When `q ^ 2 = s ^ 4` is a primitive root of unity of
order `ℓ ≥ 2`, the modules `V_0, …, V_{ℓ-1}` are such.

* `QuantumSl2.IsTilting.of_retract`: a retract of a tilting module is tilting.
* `QuantumSl2.LusztigModule.IsGenuine.isSmall_of_qInt_ne_zero`: genuine divided powers on a
  module with weights of absolute value at most `N` are the powers divided by the quantum
  factorials when `[1], …, [N]` do not vanish.
* `QuantumSl2.LusztigModule.isSmall_weyl`: this holds for `V_n` when `[1], …, [n]` do not vanish.
* `QuantumSl2.isTilting_weyl_of_qInt_ne_zero`: `V_n` is tilting when `[1], …, [n]` do not vanish.
* `QuantumSl2.isTilting_weyl`: at a root of unity the Weyl modules `V_n`, `n < ℓ`, are tilting.
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory WeightModuleB

open scoped Kronecker

universe u

variable {k : Type u} [Field k]

/-- A retract of a tilting module, by morphisms commuting with the divided powers, is a tilting
module. -/
theorem IsTilting.of_retract {q : kˣ} {X Y : LusztigModule q} (hY : IsTilting q Y) (i : X ⟶ Y)
    (p : Y ⟶ X) (h : i ≫ p = 𝟙 X) : IsTilting q X := by
  obtain ⟨J, _, a, i', p', h'⟩ := hY
  refine ⟨J, inferInstance, a, fun j => i ≫ i' j, fun j => p' j ≫ p, ?_⟩
  have h1 : ∀ j, (i ≫ i' j) ≫ p' j ≫ p = i ≫ (i' j ≫ p' j) ≫ p := fun j => by
    simp only [Category.assoc]
  simp only [h1]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, h', Category.id_comp, h]

namespace LusztigModule

/-- The divided powers of the unit are the powers divided by the quantum factorials. -/
theorem isSmall_unit (q : kˣ) : IsSmall (𝟙_ (LusztigModule q)) := by
  intro r
  have hE : (𝟙_ (LusztigModule q)).obj.E = 0 := rfl
  have hF : (𝟙_ (LusztigModule q)).obj.F = 0 := rfl
  rw [hE, hF, QuantumGroup.dividedPowerB]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [QuantumGroup.qFactorial_zero, Ring.inverse_one, one_smul, pow_zero]
    exact ⟨rfl, rfl⟩
  · rw [zero_pow hr.ne', smul_zero]
    exact ⟨if_neg hr.ne', if_neg hr.ne'⟩

/-- The divided powers of the fundamental module are the powers divided by the quantum
factorials. -/
theorem isSmall_std (q : kˣ) : IsSmall (std q) := by
  intro r
  have hE : ∀ r, (std q).divE r =
      if r = 0 then 1 else if r = 1 then (std q).obj.E else 0 := fun _ => rfl
  have hF : ∀ r, (std q).divF r =
      if r = 0 then 1 else if r = 1 then (std q).obj.F else 0 := fun _ => rfl
  have hEE : (std q).obj.E * (std q).obj.E = 0 := stdModule_E_mul_E q
  have hFF : (std q).obj.F * (std q).obj.F = 0 := stdModule_F_mul_F q
  rw [hE, hF, QuantumGroup.dividedPowerB, QuantumGroup.dividedPowerB]
  obtain rfl | rfl | ⟨r, rfl⟩ : r = 0 ∨ r = 1 ∨ ∃ t, r = t + 2 := by
    rcases r with _ | _ | t
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨t, rfl⟩)
  · rw [QuantumGroup.qFactorial_zero, Ring.inverse_one, one_smul, one_smul, pow_zero, pow_zero]
    exact ⟨rfl, rfl⟩
  · rw [QuantumGroup.qFactorial_one, Ring.inverse_one, one_smul, one_smul, pow_one, pow_one]
    exact ⟨rfl, rfl⟩
  · rw [pow_add, pow_two, hEE, mul_zero, smul_zero, pow_add (std q).obj.F, pow_two, hFF, mul_zero,
      smul_zero]
    exact ⟨rfl, rfl⟩

end LusztigModule

/-- Genuine divided powers on a module whose weights have absolute value at most `N` are the
powers divided by the quantum factorials, when the quantum integers `[1], …, [N]` do not
vanish: for `r ≤ N` the factorial `[r]!` is invertible, and for `r > N` the divided powers
`E^(r)`, `F^(r)` and the powers `E ^ r`, `F ^ r` vanish, because they move the weights by
`2 r > 2 N`. -/
theorem LusztigModule.IsGenuine.isSmall_of_qInt_ne_zero {q : kˣ} {X : LusztigModule q}
    (hX : LusztigModule.IsGenuine X) {N : ℕ} (hwt : ∀ i, |X.obj.wt i| ≤ N)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ N → QuantumGroup.qInt q (i : ℤ) ≠ 0) :
    LusztigModule.IsSmall X := by
  intro r
  rw [QuantumGroup.dividedPowerB, QuantumGroup.dividedPowerB]
  rcases Nat.lt_or_ge N r with hr | hr
  · have hE : X.divE r = 0 := by
      ext i j
      by_contra h0
      have h1 := hX.2.2.1 r i j h0
      have hi := abs_le.1 (hwt i)
      have hj := abs_le.1 (hwt j)
      omega
    have hF : X.divF r = 0 := by
      ext i j
      by_contra h0
      have h1 := hX.2.2.2 r i j h0
      have hi := abs_le.1 (hwt i)
      have hj := abs_le.1 (hwt j)
      omega
    rw [← hX.1 r, ← hX.2.1 r, hE, hF, smul_zero, smul_zero]
    exact ⟨rfl, rfl⟩
  · have h0 := qFactorial_ne_zero_of_qInt_ne_zero q h hr
    rw [Ring.inverse_eq_inv', ← hX.1 r, ← hX.2.1 r, smul_smul, smul_smul, inv_mul_cancel₀ h0,
      one_smul, one_smul]
    exact ⟨rfl, rfl⟩

/-- The divided powers of the Weyl module `V_n` are the powers divided by the quantum factorials
when the quantum integers `[1], …, [n]` do not vanish. -/
theorem LusztigModule.isSmall_weyl {q : kˣ} {n : ℕ}
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ n → QuantumGroup.qInt q (i : ℤ) ≠ 0) :
    LusztigModule.IsSmall (LusztigModule.weyl q n) :=
  (LusztigModule.isGenuine_weyl q n).isSmall_of_qInt_ne_zero
    (fun i => by
      obtain ⟨i, hi⟩ : Fin (n + 1) := i
      change |(n : ℤ) - 2 * (i : ℤ)| ≤ n
      rw [abs_le]
      omega) h

/-- The Weyl module `V_n` with its divided powers is a tilting module when the quantum
integers `[1], …, [n]` do not vanish at `q`. -/
theorem isTilting_weyl_of_qInt_ne_zero {q : kˣ} {n : ℕ}
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ n → QuantumGroup.qInt q (i : ℤ) ≠ 0) :
    IsTilting q (LusztigModule.weyl q n) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    obtain ⟨e⟩ := nonempty_weylModule_zero_iso q
    exact isTilting_unit.of_retract
      (LusztigModule.homOfIsSmall (LusztigModule.isSmall_weyl h) (LusztigModule.isSmall_unit _)
        e.hom)
      (LusztigModule.homOfIsSmall (LusztigModule.isSmall_unit _) (LusztigModule.isSmall_weyl h)
        e.inv)
      (LusztigModule.hom_ext e.hom_inv_id)
  | one =>
    obtain ⟨e⟩ := nonempty_weylModule_one_iso q
    exact isTilting_std.of_retract
      (LusztigModule.homOfIsSmall (LusztigModule.isSmall_weyl h) (LusztigModule.isSmall_std _)
        e.hom)
      (LusztigModule.homOfIsSmall (LusztigModule.isSmall_std _) (LusztigModule.isSmall_weyl h)
        e.inv)
      (LusztigModule.hom_ext e.hom_inv_id)
  | more n _ ih =>
    have hT : IsTilting q (LusztigModule.weyl q (n + 1) ⊗ LusztigModule.std q) :=
      (ih fun i h1 hi => h i h1 (by omega)).tensor isTilting_std
    have hwt : ∀ i, |(LusztigModule.weyl q (n + 1) ⊗ LusztigModule.std q).obj.wt i| ≤
        ((n + 2 : ℕ) : ℤ) := by
      intro i
      obtain ⟨a, b⟩ : Fin (n + 2) × Fin 2 := i
      have ha : (a : ℕ) < n + 2 := a.isLt
      change |((n + 1 : ℕ) : ℤ) - 2 * ((a : ℕ) : ℤ) + (![1, -1] : Fin 2 → ℤ) b| ≤
        ((n + 2 : ℕ) : ℤ)
      rw [abs_le]
      fin_cases b <;> simp <;> constructor <;> omega
    have hsmall := hT.isGenuine.isSmall_of_qInt_ne_zero hwt h
    have hq : QuantumGroup.qInt q ((n : ℤ) + 2) ≠ 0 := by
      have h1 := h (n + 2) (by omega) le_rfl
      push_cast at h1
      exact h1
    exact hT.of_retract
      (LusztigModule.homOfIsSmall (LusztigModule.isSmall_weyl h) hsmall
        (cgInclTop q n))
      (LusztigModule.homOfIsSmall hsmall (LusztigModule.isSmall_weyl h)
        (cgProjTop q n))
      (LusztigModule.hom_ext (cgInclTop_comp_cgProjTop hq))

/-- When `q ^ 2 = s ^ 4` is a primitive root of unity of order `ℓ ≥ 2`, the quantum integers
`[1], …, [n]` at `q = s ^ 2` do not vanish for `n < ℓ`. -/
theorem qInt_sq_ne_zero_of_lt {s : kˣ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ) {n : ℕ} (hn : n < ℓ) (j : ℕ) (h1 : 1 ≤ j)
    (hj : j ≤ n) : QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0 := fun h0 => by
  have := Nat.le_of_dvd (by omega) ((FundamentalQuotient.qInt_sq_eq_zero_iff_dvd hℓ hs j).mp h0)
  omega

/-- When `q ^ 2 = s ^ 4` is a primitive root of unity of order `ℓ ≥ 2`, the Weyl modules
`V_0, …, V_{ℓ-1}` with their divided powers are tilting modules. -/
theorem isTilting_weyl {s : kˣ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ)
    {n : ℕ} (hn : n < ℓ) : IsTilting (s ^ 2) (LusztigModule.weyl (s ^ 2) n) :=
  isTilting_weyl_of_qInt_ne_zero (qInt_sq_ne_zero_of_lt hℓ hs hn)

end QuantumSl2
