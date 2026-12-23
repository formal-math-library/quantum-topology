/-
Bordered Seifert groups moving the rational line.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Fibre
import Canon.Lemmas.NormalSurfaces.SeifertClass.Reversal
import Mathlib.Algebra.Group.Action.End

/-!
# The fibre and the boundary circles in the isometries of the rational line

Send the fibre to the translation by `1`, a cone to the one by `-β / α`, the boundary circles to
translations with sum the opposite of those of the cones and the generators that reverse the base
to the reflection at `0`.  So the fibre has infinite order over every bordered base, and it is
independent of a boundary circle as soon as there are two, or the group is large.

## Main results

* `LowDimensionalTopology.SeifertBordered.exists_translationHom`: the homomorphisms.
* `LowDimensionalTopology.SeifertBordered.fibre_zpow_eq_one`: the fibre has infinite order.
* `LowDimensionalTopology.SeifertBordered.periph_fibre_zpow_eq_one`: independence.
-/

open NormalSurfaces.SeifertClass Finset

namespace LowDimensionalTopology.SeifertBordered

variable {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}

/-- Translations compose by adding. -/
theorem addRight_mul_addRight (x y : ℚ) :
    Equiv.addRight x * Equiv.addRight y = Equiv.addRight (x + y) :=
  Equiv.ext fun t => by simp [Equiv.Perm.mul_apply, add_assoc, add_comm x y]

/-- Powers of a translation. -/
theorem addRight_zpow (x : ℚ) (k : ℤ) :
    (Equiv.addRight x : Equiv.Perm ℚ) ^ k = Equiv.addRight ((k : ℚ) * x) := by
  induction k using Int.induction_on with
  | zero => exact Equiv.ext fun t => by simp
  | succ k ih => rw [zpow_add_one, ih, addRight_mul_addRight]; congr 1; push_cast; ring
  | pred k ih =>
    rw [zpow_sub_one, ih, Equiv.Perm.inv_def, Equiv.addRight_symm, addRight_mul_addRight]
    congr 1
    push_cast
    ring

/-- **The translations.** Any translations along the boundary that balance those of the cones
give a homomorphism. -/
theorem exists_translationHom (hα : ∀ i, α i ≠ 0) (z : Fin n → ℚ)
    (hz : (∑ i, -(β i : ℚ) / α i) + ∑ j, z j = 0) :
    ∃ F : BorderedGroup ε g n α β →* Equiv.Perm ℚ,
      F fibre = Equiv.addRight 1 ∧ ∀ j, F (periph j) = Equiv.addRight (z j) := by
  let T : Multiplicative ℚ →* Equiv.Perm ℚ :=
    { toFun := fun a => Equiv.addRight a.toAdd
      map_one' := Equiv.ext fun t => by simp
      map_mul' := fun a b => (addRight_mul_addRight _ _).symm }
  have hneg : ∀ x : ℚ, Equiv.neg ℚ * Equiv.addRight x * (Equiv.neg ℚ)⁻¹ = Equiv.addRight (-x) :=
    fun x => Equiv.ext fun t => by simp [Equiv.Perm.mul_apply]; ring
  let w : Fin (r + n) → ℚ := Fin.append (fun i => -(β i : ℚ) / α i) z
  let f : Option (Gen ε g (r + n)) → Equiv.Perm ℚ := fun a => a.elim (Equiv.addRight 1)
    (Sum.elim (fun l => Equiv.addRight (w l)) fun _ => cond ε 1 (Equiv.neg ℚ))
  have hh : FreeGroup.lift f fibreGen = Equiv.addRight 1 := by simp [fibreGen, f]
  refine ⟨PresentedGroup.toGroup (f := f) (rels := borderedRels ε g n α β) fun W hW => ?_,
    PresentedGroup.toGroup.of _, fun j => (PresentedGroup.toGroup.of _).trans ?_⟩
  · rcases hW with ⟨a, rfl⟩ | rfl | ⟨i, rfl⟩
    · rw [map_mul, map_mul, map_mul, map_inv, map_zpow, hh, FreeGroup.lift_apply_of, addRight_zpow]
      rcases a with l | p
      · simp only [f, Option.elim_some, Sum.elim_inl, baseSign, Units.val_one]
        rw [addRight_mul_addRight, add_comm, ← addRight_mul_addRight, mul_inv_cancel_right,
          addRight_mul_addRight]
        exact Equiv.ext fun t => by simp
      · cases ε
        · simp only [f, Option.elim_some, Sum.elim_inr, cond_false, baseSign]
          rw [hneg, addRight_mul_addRight]
          exact Equiv.ext fun t => by simp
        · simp only [f, Option.elim_some, Sum.elim_inr, cond_true, baseSign, one_mul, inv_one,
            mul_one]
          rw [addRight_mul_addRight]
          exact Equiv.ext fun t => by simp
    · have hsurf : FreeGroup.lift f (liftWord (surfaceWord ε g (r + n))) = 1 := by
        rw [surfaceWord_eq, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
        refine List.prod_eq_one fun x hx => ?_
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
        cases ε
        · simp only [Function.comp_apply, handleWord, liftWord, map_pow, FreeGroup.map.of,
            FreeGroup.lift_apply_of, f, Option.elim_some, Sum.elim_inr, cond_false]
          exact Equiv.ext fun t => by simp [pow_two, Equiv.Perm.mul_apply]
        · simp [handleWord, liftWord, f]
      rw [baseWord_eq, map_mul, map_mul, hsurf, mul_one, map_list_prod, map_list_prod,
        List.map_ofFn, List.map_ofFn,
        show (FreeGroup.lift f : _ → _) ∘ liftWord ∘ coneGen ε g =
          T ∘ fun l => Multiplicative.ofAdd (w l) from funext fun l => by
            simp [liftWord, coneGen, f, T],
        ← List.map_ofFn, ← map_list_prod, List.prod_ofFn, ← ofAdd_sum, Fin.sum_univ_add]
      simp only [w, Fin.append_left, Fin.append_right, hz, ofAdd_zero, map_one]
    · have h0 : ((α i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hα i
      rw [map_mul, map_pow, map_zpow, hh, FreeGroup.lift_apply_of]
      simp only [f, Option.elim_some, Sum.elim_inl, w, Fin.append_left]
      rw [← zpow_natCast, addRight_zpow, addRight_zpow, addRight_mul_addRight]
      refine Equiv.ext fun t => ?_
      simp
      field_simp
      ring
  · simp [f, w]

/-- The translations of the cones can be balanced on one circle. -/
theorem exists_balance (β : Fin r → ℤ) (α : Fin r → ℕ) (j : Fin n)
    (z : Fin n → ℚ) :
    ∃ z' : Fin n → ℚ, (∀ l, l ≠ j → z' l = z l) ∧
      (∑ i, -(β i : ℚ) / α i) + ∑ l, z' l = 0 := by
  refine ⟨Function.update z j (-(∑ i, -(β i : ℚ) / α i) - ∑ l ∈ univ.erase j, z l),
    fun l hl => Function.update_of_ne hl _ _, ?_⟩
  rw [← Finset.add_sum_erase univ _ (mem_univ j), Function.update_self,
    Finset.sum_congr rfl fun l hl => Function.update_of_ne (ne_of_mem_erase hl) _ _]
  ring

/-- **The fibre has infinite order over every bordered base.** -/
theorem fibre_zpow_eq_one (hα : ∀ i, α i ≠ 0) (hn : 0 < n) {q : ℤ}
    (h : (fibre : BorderedGroup ε g n α β) ^ q = 1) : q = 0 := by
  obtain ⟨z, -, hz⟩ := exists_balance β α ⟨0, hn⟩ 0
  obtain ⟨F, hF, -⟩ := exists_translationHom (ε := ε) (g := g) hα z hz
  have h1 : (Equiv.addRight (1 : ℚ) : Equiv.Perm ℚ) ^ q = 1 := by
    rw [← hF, ← map_zpow, h, map_one]
  rw [addRight_zpow] at h1
  have h2 := congrArg (fun e : Equiv.Perm ℚ => e 0) h1
  simpa using h2

/-- **A boundary circle and the fibre are independent** if there are two circles or the group is
large. -/
theorem periph_fibre_zpow_eq_one (hα : ∀ i, α i ≠ 0) (hn : 2 ≤ n ∨ IsLarge ε g n α) {j : Fin n}
    {p q : ℤ} (h : (periph j : BorderedGroup ε g n α β) ^ p * fibre ^ q = 1) :
    p = 0 ∧ q = 0 := by
  suffices hp : p = 0 by
    rw [hp, zpow_zero, one_mul] at h
    exact ⟨hp, fibre_zpow_eq_one hα j.pos h⟩
  rcases hn with hn | hL
  · obtain ⟨l, hl⟩ : ∃ l : Fin n, l ≠ j := by
      by_contra hc
      simp only [ne_eq, not_exists, not_not] at hc
      have h₀ := congrArg Fin.val (hc ⟨0, by omega⟩)
      have h₁ := congrArg Fin.val (hc ⟨1, by omega⟩)
      simp at h₀ h₁
      omega
    have key : ∀ c : ℚ, (p : ℚ) * c + q = 0 := fun c => by
      obtain ⟨z, hz₁, hz⟩ := exists_balance β α l fun _ => c
      obtain ⟨F, hF, hFp⟩ := exists_translationHom (ε := ε) (g := g) hα z hz
      have := congrArg (fun x => F x (0 : ℚ)) h
      simp only [map_mul, map_zpow, hF, hFp, hz₁ j (Ne.symm hl), addRight_zpow,
        addRight_mul_addRight,        map_one, Equiv.Perm.one_apply] at this
      simpa using this
    have h₀ := key 0
    have h₁ := key 1
    simp only [mul_zero, zero_add, mul_one] at h₀ h₁
    exact_mod_cast (by linarith : (p : ℚ) = 0)
  · refine hL.exponent_eq_zero (x := 1) (y := 1) (j := j) (q := q) (by rw [h]; group) ?_
    rw [Subgroup.zpowers_one_eq_bot]
    infer_instance

end LowDimensionalTopology.SeifertBordered
