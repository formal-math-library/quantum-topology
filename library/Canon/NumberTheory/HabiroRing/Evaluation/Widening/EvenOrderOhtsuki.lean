import Canon.NumberTheory.HabiroRing.Evaluation

noncomputable section

open Polynomial

namespace HabiroRing.EvenOrderOhtsuki

/-- The root of unity `-1` of `ℂ`, as an element of the torsion subgroup of `ℂˣ`; its order is
`2`, which is not odd.

See more: Habiro, A unified WRT invariant for integral homology spheres, §12.3.2, pdf p. 41.
Catalogue: qt-con-evaluation-ev-z-q-1-z-p-on-the-ohtsuki-series-ring. -/
def negOne : CommGroup.torsion ℂˣ :=
  ⟨-1, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by simp⟩⟩

/-- The complex number underlying `negOne` is `-1`.

See more: Habiro, A unified WRT invariant for integral homology spheres, §12.3.2, pdf p. 41.
Catalogue: qt-con-evaluation-ev-z-q-1-z-p-on-the-ohtsuki-series-ring. -/
theorem coe_negOne : (((negOne : CommGroup.torsion ℂˣ) : ℂˣ) : ℂ) = -1 := by
  simp [negOne]

/-- At level 2 of the `x`-adic completion, `evalAdic x` sends the variable `h` of `ℤ[[h]]` to the
residue of `x`, for every commutative ring `S` and every `x ∈ S`.

See more: Habiro, A unified WRT invariant for integral homology spheres, §12.3.2, pdf p. 41.
Catalogue: qt-con-evaluation-ev-z-q-1-z-p-on-the-ohtsuki-series-ring. -/
theorem evalAdic_X_level_two {S : Type*} [CommRing S] (x : S) :
    AdicCompletion.evalₐ (Ideal.span {x}) 2 (evalAdic x PowerSeries.X) =
      Ideal.Quotient.mk _ x := by
  have key (m : ℕ) (p : ℤ[X]) : aeval x (PowerSeries.trunc (m + 1) (p : PowerSeries ℤ)) -
      aeval x p ∈ Ideal.span {x} ^ m := by
    obtain ⟨r, hr⟩ : X ^ (m + 1) ∣ p - PowerSeries.trunc (m + 1) (p : PowerSeries ℤ) :=
      Polynomial.X_pow_dvd_iff.2 fun d hd => by
        simp only [coeff_sub, PowerSeries.coeff_trunc, if_pos hd, Polynomial.coeff_coe, sub_self]
    rw [← neg_sub, ← map_sub, hr, map_mul, map_pow, aeval_X, Ideal.span_singleton_pow]
    exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 (pow_dvd_pow x m.le_succ)))
  rw [evalAdic, AdicCompletion.evalₐ_liftRingHom]
  · show Ideal.Quotient.mk _ (aeval x (PowerSeries.trunc (2 + 1) PowerSeries.X)) = _
    rw [PowerSeries.trunc_X, aeval_X]
  · intro m n hle
    refine RingHom.ext fun φ => ?_
    simp only [RingHom.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Ideal.Quotient.factor_mk]
    rw [Ideal.Quotient.eq, ← PowerSeries.trunc_trunc_of_le φ (Nat.succ_le_succ hle), ← neg_sub]
    exact neg_mem (key m _)

/-- The declaration at the instance: `evalOhtsuki (-1)` sends `h = q - 1` to `ζ - 1 = -2`, read at
level 2 of the `(ζ - 1)`-adic completion of `ℤ[ζ]`.
See more: Habiro, A unified WRT invariant for integral homology spheres, §12.3.2, pdf p. 41.
Catalogue: qt-con-evaluation-ev-z-q-1-z-p-on-the-ohtsuki-series-ring. -/
theorem evalOhtsuki_negOne_X :
    AdicCompletion.evalₐ _ 2 (evalOhtsuki negOne PowerSeries.X) =
      Ideal.Quotient.mk _ ((⟨((negOne : ℂˣ) : ℂ), Algebra.self_mem_adjoin_singleton ℤ _⟩ :
        Algebra.adjoin ℤ {((negOne : ℂˣ) : ℂ)}) - 1) :=
  evalAdic_X_level_two _

/-- Not degenerate: the value of `evalOhtsuki (-1)` at `h` is not zero at level 2, since `-2` does
not lie in `(-2)^2 ℤ = 4 ℤ`; so the target is not the zero ring.
See more: Habiro, A unified WRT invariant for integral homology spheres, §12.3.2, pdf p. 41.
Catalogue: qt-con-evaluation-ev-z-q-1-z-p-on-the-ohtsuki-series-ring. -/
theorem evalOhtsuki_negOne_X_ne_zero :
    AdicCompletion.evalₐ _ 2 (evalOhtsuki negOne PowerSeries.X) ≠ 0 := by
  rw [evalOhtsuki_negOne_X]
  set a : Algebra.adjoin ℤ {((negOne : ℂˣ) : ℂ)} :=
    ⟨((negOne : ℂˣ) : ℂ), Algebra.self_mem_adjoin_singleton ℤ _⟩ with ha
  intro h
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  have hbot : Algebra.adjoin ℤ {((negOne : ℂˣ) : ℂ)} ≤ ⊥ :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 (by rw [coe_negOne]; exact neg_mem (one_mem _)))
  obtain ⟨k, hk⟩ := Algebra.mem_bot.1 (hbot c.2)
  have h1 := congrArg Subtype.val hc
  simp only [ha, AddSubgroupClass.coe_sub, OneMemClass.coe_one, MulMemClass.coe_mul,
    SubmonoidClass.coe_pow, coe_negOne, ← hk] at h1
  have h2 : ((-2 : ℤ) : ℂ) = ((4 * k : ℤ) : ℂ) := by
    push_cast
    rw [eq_intCast] at h1
    linear_combination h1
  have h3 : (-2 : ℤ) = 4 * k := Int.cast_injective h2
  omega

/-- The order of `ζ = -1` is `2`; that it is not odd is `not_odd_orderOf_negOne`.
See more: Habiro, A unified WRT invariant for integral homology spheres, §12.3.2, pdf p. 41.
Catalogue: qt-con-evaluation-ev-z-q-1-z-p-on-the-ohtsuki-series-ring. -/
theorem orderOf_negOne : orderOf ((negOne : CommGroup.torsion ℂˣ) : ℂˣ) = 2 := by
  refine orderOf_eq_prime (by simp [negOne]) fun h => ?_
  have h1 := congrArg Units.val h
  simp [negOne] at h1
  norm_num at h1

/-- The omitted hypothesis fails at this instance: `ζ = -1` is not of odd order, let alone of
odd prime power order, as the source asks of `ζ`.
See more: Habiro, A unified WRT invariant for integral homology spheres, §12.3.2, p. 41.
Catalogue: qt-con-evaluation-ev-z-q-1-z-p-on-the-ohtsuki-series-ring. -/
theorem not_odd_orderOf_negOne : ¬ Odd (orderOf ((negOne : CommGroup.torsion ℂˣ) : ℂˣ)) := by
  rw [orderOf_negOne]
  decide

/-- The declaration `evalAdic` at `S = ℤ`, `x = 3`: it sends the variable to `3`, read at level 2
of the `3`-adic completion of `ℤ`, and that value is not zero (`3 ∉ 9 ℤ`).
See more: Habiro, A unified WRT invariant for integral homology spheres, §12.3.2, pdf p. 41.
Catalogue: qt-con-evaluation-ev-z-q-1-z-p-on-the-ohtsuki-series-ring. -/
theorem evalAdic_three_X :
    AdicCompletion.evalₐ (Ideal.span {(3 : ℤ)}) 2 (evalAdic (3 : ℤ) PowerSeries.X) =
        Ideal.Quotient.mk _ 3 ∧
      AdicCompletion.evalₐ (Ideal.span {(3 : ℤ)}) 2 (evalAdic (3 : ℤ) PowerSeries.X) ≠ 0 := by
  refine ⟨evalAdic_X_level_two 3, ?_⟩
  rw [evalAdic_X_level_two, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  norm_num

/-- The omitted hypothesis fails at this instance: the source evaluates at `x = ζ - 1` for a root
of unity `ζ`, and no root of unity `ζ` of `ℂ` has `ζ - 1 = 3`
(`4` is of infinite order); the `3` here is that of `ℂ`, the image of `3 ∈ ℤ`.
See more: Habiro, A unified WRT invariant for integral homology spheres, §12.3.2, p. 41.
Catalogue: qt-con-evaluation-ev-z-q-1-z-p-on-the-ohtsuki-series-ring. -/
theorem ne_three_of_isOfFinOrder (ζ : ℂ) (hζ : IsOfFinOrder ζ) : ζ - 1 ≠ 3 := by
  intro h
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 hζ
  have h4 : ζ = ((4 : ℕ) : ℂ) := by push_cast; linear_combination h
  rw [h4, ← Nat.cast_pow, ← Nat.cast_one, Nat.cast_inj, Nat.pow_eq_one] at h1
  omega

end HabiroRing.EvenOrderOhtsuki
