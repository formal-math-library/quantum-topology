/-
The second `K`-group of an algebraically closed field.
-/
import Canon.RingTheory.KTheory.Bloch
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# `K₂` of an algebraically closed field

The group `K₂` of an algebraically closed field is uniquely divisible: the `n`-th part of a symbol
`{a, b}` is `{a, c}` for any `n`-th root `c` of `b`.

## Main results

* `MilnorK2.exists_divide`: multiplication by a positive integer has an inverse.
-/

open TensorProduct Additive Polynomial

namespace MilnorK2

variable {F : Type*} [Field F]

/-- The Steinberg relation. -/
theorem symbol_eq_zero_of_add_eq_one {a b : Fˣ} (h : (a : F) + b = 1) :
    symbol (ofMul a) (ofMul b) = 0 := by
  have hb : (1 : F) - b ≠ 0 := by rw [← h, add_sub_cancel_right]; exact a.ne_zero
  have ha : a = Units.mk0 (1 - (b : F)) hb := Units.ext (by simp [← h])
  rw [ha]
  exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨b, hb, rfl⟩)

/-- Homomorphisms from `K₂` with the same values on symbols are equal. -/
theorem hom_ext {A : Type*} [AddCommGroup A] {f g : MilnorK2 F →+ A}
    (h : ∀ a b, f (symbol a b) = g (symbol a b)) : f = g := by
  refine QuotientAddGroup.addMonoidHom_ext _ (AddMonoidHom.toIntLinearMap_injective ?_)
  exact TensorProduct.ext' h

variable [IsAlgClosed F]

/-- The units of an algebraically closed field have `n`-th roots. -/
theorem exists_pow_eq (a : Fˣ) {n : ℕ} (hn : 0 < n) : ∃ b : Fˣ, b ^ n = a := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (a : F) hn
  exact ⟨Units.mk0 b (by rintro rfl; rw [zero_pow hn.ne'] at hb; exact a.ne_zero hb.symm),
    Units.ext hb⟩

/-- A symbol with a root of unity vanishes. -/
theorem symbol_eq_zero_of_pow_eq_one (a : Fˣ) {z : Fˣ} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) :
    symbol (ofMul a) (ofMul z) = 0 := by
  obtain ⟨b, rfl⟩ := exists_pow_eq a hn
  rw [ofMul_pow, map_nsmul, AddMonoidHom.nsmul_apply, ← map_nsmul, ← ofMul_pow, hz, ofMul_one,
    map_zero]

/-- **`K₂` of an algebraically closed field is uniquely divisible.** -/
theorem exists_divide {n : ℕ} (hn : 0 < n) :
    ∃ d : MilnorK2 F →+ MilnorK2 F, (∀ w, n • d w = w) ∧ ∀ w, d (n • w) = w := by
  choose r hr using fun a : Fˣ => exists_pow_eq a hn
  have key : ∀ a b c : Fˣ, b ^ n = c ^ n →
      symbol (ofMul a) (ofMul b) = symbol (ofMul a) (ofMul c) := fun a b c h => by
    rw [← sub_eq_zero, ← map_sub, ← ofMul_div]
    exact symbol_eq_zero_of_pow_eq_one a hn (by rw [div_pow, h, div_self'])
  let f : Additive Fˣ →+ Additive Fˣ →+ MilnorK2 F :=
    AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => symbol a (ofMul (r (toMul b))))
      fun b c => by
        rw [← map_add, ← ofMul_mul]
        exact key _ _ _ (by rw [hr, mul_pow, hr, hr]; rfl))
      fun a b => by ext c; simp
  have hf : ∀ a b, n • f a b = symbol a b := fun a b => by
    show n • symbol a (ofMul (r (toMul b))) = _
    rw [← map_nsmul, ← ofMul_pow, hr]
    rfl
  let d : MilnorK2 F →+ MilnorK2 F := QuotientAddGroup.lift _ (TensorProduct.liftAddHom f
    fun m a b => by simp) <| (AddSubgroup.closure_le _).2 <| by
    rintro _ ⟨x, h, rfl⟩
    have hs : ∀ s : Multiset F, (∀ t ∈ s, t ^ n = x) → ∀ u : Fˣ,
        (u : F) = (s.map fun t => 1 - t).prod → symbol (ofMul u) (ofMul (r x)) = 0 := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro _ u hu
        rw [show u = 1 from Units.ext hu, ofMul_one, map_zero, AddMonoidHom.zero_apply]
      | cons t s ih =>
        intro ht u hu
        have htx : t ^ n = x := ht t (Multiset.mem_cons_self t s)
        have ht₀ : t ≠ 0 := by
          rintro rfl
          exact x.ne_zero (by rw [← htx, zero_pow hn.ne'])
        have ht₁ : 1 - t ≠ 0 := fun e => h (by rw [← htx, ← sub_eq_zero.1 e, one_pow, sub_self])
        have hu' : u = Units.mk0 (1 - t) ht₁ * ((Units.mk0 (1 - t) ht₁)⁻¹ * u) := by simp
        have ih' := ih (fun r hr => ht r (Multiset.mem_cons_of_mem hr))
          ((Units.mk0 (1 - t) ht₁)⁻¹ * u) (by simp [hu, ht₁])
        rw [hu', ofMul_mul, map_add, AddMonoidHom.add_apply, ih', add_zero,
          key _ _ (Units.mk0 t ht₀) (by rw [hr]; exact Units.ext htx.symm)]
        exact symbol_eq_zero_of_add_eq_one (sub_add_cancel 1 t)
    refine hs (nthRoots n (x : F)) (fun t ht => (mem_nthRoots hn).1 ht) _ ?_
    have := (IsAlgClosed.splits (X ^ n - C (x : F))).eval_eq_prod_roots_of_monic
      (monic_X_pow_sub_C _ hn.ne') 1
    simpa [nthRoots] using this
  have h₁ : (nsmulAddMonoidHom n).comp d = AddMonoidHom.id _ := hom_ext hf
  refine ⟨d, DFunLike.congr_fun h₁, fun w => ?_⟩
  rw [map_nsmul]
  exact DFunLike.congr_fun h₁ w

end MilnorK2
