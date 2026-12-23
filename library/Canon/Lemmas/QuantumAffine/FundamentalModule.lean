import Canon.Lemmas.QuantumAffine.Fundamental
import Canon.Lemmas.QuantumAffine.HighestVectorMonomial
import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.Cone
import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.LeftExponents
import Canon.Lemmas.QuantumAffine.QCharacter

/-!
# The q-characters of Kirillov–Reshetikhin and fundamental modules

In the q-character of a Kirillov–Reshetikhin module the string has coefficient one and every other
monomial lies below it by its last factor `A`. In that of a fundamental module no monomial other
than `Y_{i,a}` is dominant.
-/

open Module

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The string has coefficient one in the q-character of a Kirillov–Reshetikhin module, and every
other monomial is the string times `A_{i,a r^{2k-1}}⁻¹` times factors `A⁻¹`, with `r = q_i`. -/
theorem qCharacter_kirillovReshetikhin (hfin : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {i : I}
    {k : ℕ} {a : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
    [IsScalarTower ℂ (QuantumAffine C q) V] (hV : IsKirillovReshetikhin C q V i k a) :
    (qCharacter C q V).coeff (stringExponent (qPow C q i) i k a) = 1 ∧
      ∀ m : I × ℂˣ →₀ ℤ, (qCharacter C q V).coeff m ≠ 0 →
        m ≠ stringExponent (qPow C q i) i k a → k ≠ 0 ∧ ∃ y ∈ lowerCone C q,
          m = stringExponent (qPow C q i) i k a -
            aExponent C q i (a * qPow C q i ^ (2 * k) * (qPow C q i)⁻¹) + y := by
  obtain ⟨hf, h1, hsimple, v, hv⟩ := hV
  have : FiniteDimensional ℂ V := hf
  set hq' := qPow_sub_inv_ne_zero (C := C) hq
  set A := loopAction C q V h1.1 hq'
  set μ : I → Multiset ℂˣ := fun j =>
    if j = i then (Multiset.range k).map fun t => a * qPow C q i ^ (2 * t) else 0 with hμdef
  have hμ : (∑ j, variablesAt j (μ j)) = stringExponent (qPow C q i) i k a := by
    rw [Finset.sum_eq_single i]
    · simp [hμdef, variablesAt, stringExponent, Finset.sum_eq_multiset_sum, Multiset.map_map]
    · intro j _ hj
      simp [hμdef, variablesAt, hj]
    · simp
  have hP : ∀ j, (if j = i then krPolynomial C q i k a else 1) =
      ((μ j).map fun b : ℂˣ => 1 - Polynomial.C (b : ℂ) * Polynomial.X).prod := fun j => by
    simp only [hμdef]
    split_ifs <;>
      simp [krPolynomial, Finset.prod_eq_multiset_prod, Multiset.map_map]
  have hcartan : ∀ y, A.cartan y v =
      monomialEigen C.d q (stringExponent (qPow C q i) i k a) y • v := fun y => by
    rw [← hμ]
    exact cartan_eq_of_isHighestLWeightVector h1.1 hq' (μ := μ) hP (by convert hv) y
  obtain ⟨h2, h3⟩ := A.string_special C.cartan_diag C.cartan_nonpos C.d_pos hq hfin.shortStrings
    hv.1 hcartan hv.2.2.1 (isSimple_loopAction h1.1 hq') (isFull_loopAction h1.1 hq')
  refine ⟨?_, fun m hm hne => ?_⟩
  · rw [coeff_qCharacter h1 hq]
    exact (congrArg Nat.cast h2).trans Nat.cast_one
  rcases h3 _ ((coeff_qCharacter_ne_zero_iff h1 hq m).mp hm) with he | ⟨hk, l, s, hs, he⟩
  · exact absurd (monomialEigen_injective C.d_pos hq he) hne
  · exact ⟨hk, s, rootSums_subset_lowerCone C q l s hs, monomialEigen_injective C.d_pos hq he⟩

/-- The highest monomial of a fundamental module has coefficient one and every other monomial of
its q-character has a negative exponent. -/
theorem qCharacter_fundamental (hfin : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {i : I} {a : ℂˣ}
    {V : TypeOneModule C q} (hV : IsKirillovReshetikhin C q V i 1 a) :
    (qCharacter C q V).coeff (Finsupp.single (i, a) 1) = 1 ∧
      ∀ m : I × ℂˣ →₀ ℤ, (qCharacter C q V).coeff m ≠ 0 → m ≠ Finsupp.single (i, a) 1 →
        ¬ IsDominant m := by
  have hY : stringExponent (qPow C q i) i 1 a = Finsupp.single (i, a) 1 := by
    simp [stringExponent]
  obtain ⟨h1, h2⟩ := qCharacter_kirillovReshetikhin hfin hq hV
  rw [hY] at h1 h2
  refine ⟨h1, fun m hm hne hdom => ?_⟩
  obtain ⟨-, y, hy, rfl⟩ := h2 m hm hne
  have hd := rightNegative_sub_rootExponent (C := fun i j => C.cartan i j) (e := C.d i * 2)
    (j := i) hq C.d_pos hfin.shortStrings
    (single_mem_leftExponents 1 ⟨0, by rw [pow_zero, mul_one]⟩ :
      Finsupp.single (i, a) 1 ∈ leftExponents q a)
    (c := a * qPow C q i ^ (2 * 1) * (qPow C q i)⁻¹)
    (by have := C.d_pos i; omega)
    (by rw [pow_mul q (C.d i), ← show qPow C q i = q ^ C.d i from rfl, inv_mul_cancel_right,
      mul_one 2])
  obtain ⟨x, hx⟩ := (IsStrictlyRightNegative.add_cone hfin hq hd hy).exists_neg
  exact (hdom x).not_gt hx

end QuantumGroup.QuantumAffine
