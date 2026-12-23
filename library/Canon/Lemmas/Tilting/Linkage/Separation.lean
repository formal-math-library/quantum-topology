/-
The linkage principle, separation step: weights whose characters have the same sum over the
Weyl group are conjugate under the affine Weyl group.
-/
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.RootSystem.ComarkSum
import Mathlib.Algebra.Algebra.Rat
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Separation of the orbits of the Weyl group by characters of the weight lattice

Let `C` be a Cartan datum of finite type, `s` a unit of a field of characteristic zero,
`ζ = s ^ D` with `D` the determinant of the Cartan matrix, and `ℓ` the order of `ζ ^ 2`.
A weight `a` gives the character `μ ↦ s ^ (2 D (μ, a))` of the weight lattice.  By Dedekind's
lemma the sum over the Weyl group of the characters of `x + ρ` determines the character of
`x + ρ` up to the Weyl group; when `x - y` lies in the root lattice, equal sums for `x + ρ`
and `y + ρ` make `y + ρ - w (x + ρ)` a combination `∑ i, c i • α_i` of simple roots with
`ℓ ∣ c i * d i`, for some `w` in the Weyl group: the weights are linked at `ℓ`.  When `ℓ` is
prime to the symmetrizers, as it is for a simple datum when `ℓ` is prime to the lacing number,
linked weights are conjugate under the dot action of the affine Weyl group.

## Main definitions

* `QuantumGroup.CartanDatum.IsLinkedAt`: two weights are linked at `ℓ`.

## Main results

* `QuantumGroup.CartanDatum.IsFiniteType.exists_d_eq_mul`: of two symmetrizers of an
  indecomposable datum of finite type, one is the other multiplied by `1`, `2` or `3`.
* `QuantumGroup.CartanDatum.IsSimple.d_dvd_lacingNumber`,
  `QuantumGroup.CartanDatum.coprime_d_of_coprime_lacingNumber`: the symmetrizers of a simple
  datum divide its lacing number.
* `QuantumGroup.CartanDatum.IsSimple.lacingNumber_eq_one_or_two_or_three`,
  `QuantumGroup.CartanDatum.IsSimple.lacingNumber_eq_one_or_prime`: the lacing number of a
  simple datum is `1`, `2` or `3`.
* `QuantumGroup.CartanDatum.toAffineEquiv_mem_affineWeylGroup`,
  `QuantumGroup.CartanDatum.constVAdd_smul_toWeight_mem_affineWeylGroup`: the affine Weyl group
  at `ℓ` contains the Weyl group and the translations by `ℓ` times the root lattice.
* `QuantumGroup.CartanDatum.IsLinkedAt.exists_mem_affineWeylGroup`: linked weights are conjugate
  under the affine Weyl group when `ℓ` is prime to the symmetrizers.
* `Tilting.exists_weightCharacter_eq`: separation of the orbits by the sums of characters.
* `Tilting.isLinkedAt_of_finsum_weylGroup_eq`: weights with the same sum of characters are
  linked.
-/

universe u

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-! ### The symmetrizers of a simple datum -/

omit [DecidableEq I] in
/-- In an indecomposable Cartan datum, for any two indices `i`, `j` there is a root of the
square length of the simple root `α_i` that is not orthogonal to the simple root `α_j`. -/
theorem IsIndecomposable.exists_mem_roots_toWeight_ne_zero {C : CartanDatum I}
    (hC : C.IsIndecomposable) (i j : I) :
    ∃ β ∈ C.roots, C.rootNorm β = 2 * C.d i ∧ C.toWeight β j ≠ 0 := by
  classical
  have hS := hC.2 (Finset.univ.filter fun j =>
    ∃ β ∈ C.roots, C.rootNorm β = 2 * C.d i ∧ C.toWeight β j ≠ 0)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Pi.single i 1, C.single_mem_roots i,
      C.rootNorm_single i, by
        rw [toWeight_single]
        show C.cartan i i ≠ 0
        rw [C.cartan_diag i]
        norm_num⟩⟩ ?_
  · have hj := Finset.mem_univ j
    rw [← hS] at hj
    exact (Finset.mem_filter.mp hj).2
  · intro j hj l hl
    by_contra hjl
    apply hl
    obtain ⟨β, hβ, hnorm, hne⟩ := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ l, ?_⟩
    by_cases h0 : C.toWeight β l = 0
    · refine ⟨C.rootReflection j β, C.rootReflection_mem_roots j hβ, ?_, ?_⟩
      · rw [rootNorm_rootReflection, hnorm]
      · rw [toWeight_rootReflection, simpleReflection]
        have hlj : C.cartan l j ≠ 0 := fun h => hjl ((C.cartan_eq_zero_iff j l).mpr h)
        show C.toWeight β l - C.toWeight β j * C.cartan l j ≠ 0
        rw [h0, zero_sub, neg_ne_zero]
        exact mul_ne_zero hne hlj
    · exact ⟨β, hβ, hnorm, h0⟩

/-- Equality in the Cauchy–Schwarz inequality for a root `β` and a simple root `α_j` of a Cartan
datum of finite type: then `β = ± α_j`, so the two have the same square length. -/
theorem IsFiniteType.rootNorm_eq_of_form_sq_eq {C : CartanDatum I} (hC : C.IsFiniteType)
    {β : I → ℤ} (hβ : β ∈ C.roots) {j : I}
    (h : C.form β (C.toWeight (Pi.single j 1)) ^ 2 = C.rootNorm β * C.rootNorm (Pi.single j 1)) :
    C.rootNorm β = 2 * C.d j := by
  have hN : 0 < C.rootNorm β := C.rootNorm_pos_of_mem_roots hβ
  have hP : C.form β (C.toWeight (Pi.single j 1)) ≠ 0 := by
    intro h0
    rw [h0, rootNorm_single] at h
    have hd : (0 : ℤ) < C.d j := by exact_mod_cast C.d_pos j
    nlinarith
  -- the vector `(β, β) α_j - (β, α_j) β` has square length zero
  have hv : C.rootNorm β • (Pi.single j 1 : I → ℤ) -
      C.form β (C.toWeight (Pi.single j 1)) • β = 0 := by
    apply hC.eq_zero_of_rootNorm_eq_zero
    rw [rootNorm_sub, rootNorm_smul, rootNorm_smul, toWeight_smul, form_smul_left,
      form_smul_right, C.form_toWeight_comm (Pi.single j 1) β]
    have h' := h
    simp only [rootNorm] at h' ⊢
    linear_combination (-C.form β (C.toWeight β)) * h'
  have hβj : β = β j • (Pi.single j 1 : I → ℤ) := by
    funext k
    have hk := congrFun hv k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    by_cases hkj : k = j
    · subst hkj
      simp
    · rw [Pi.single_eq_of_ne hkj, mul_zero, zero_sub, neg_eq_zero] at hk
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hkj, mul_zero]
      exact (mul_eq_zero.mp hk).resolve_left hP
  have hc : β j = 1 ∨ β j = -1 :=
    hC.eq_one_or_neg_one_of_smul_single_mem_roots (hβj ▸ hβ)
  rw [hβj, rootNorm_smul, rootNorm_single]
  rcases hc with hc | hc <;> rw [hc] <;> ring

omit [DecidableEq I] in
/-- Of the symmetrizers of two indices of an indecomposable Cartan datum of finite type, one is
the other multiplied by `1`, `2` or `3`. -/
theorem IsFiniteType.exists_d_eq_mul {C : CartanDatum I} (hC : C.IsFiniteType)
    (hind : C.IsIndecomposable) (i j : I) :
    ∃ r : ℕ, (r = 1 ∨ r = 2 ∨ r = 3) ∧ (C.d j = r * C.d i ∨ C.d i = r * C.d j) := by
  classical
  obtain ⟨β, hβ, hnorm, ht⟩ := hind.exists_mem_roots_toWeight_ne_zero i j
  obtain ⟨i', hnorm', hdvd⟩ := C.exists_rootNorm_eq_and_dvd_form hβ
  have hii' : (C.d i' : ℤ) = C.d i := by linarith
  have hP : C.form β (C.toWeight (Pi.single j 1)) = C.d j * C.toWeight β j := by
    rw [form_toWeight_comm, form_single_left]
  obtain ⟨q, hq⟩ := hdvd (C.toWeight (Pi.single j 1))
  rw [hP, hii'] at hq
  have hdi : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have hdj : (0 : ℤ) < C.d j := by exact_mod_cast C.d_pos j
  by_cases heq : C.form β (C.toWeight (Pi.single j 1)) ^ 2 =
      C.rootNorm β * C.rootNorm (Pi.single j 1)
  · -- equality in the Cauchy–Schwarz inequality
    have h1 := hC.rootNorm_eq_of_form_sq_eq hβ heq
    refine ⟨1, Or.inl rfl, Or.inl ?_⟩
    rw [one_mul]
    have h2 : (C.d j : ℤ) = C.d i := by linarith
    exact_mod_cast h2
  · have hcs := lt_of_le_of_ne (hC.form_toWeight_sq_le β (Pi.single j 1)) heq
    rw [hP, hnorm, rootNorm_single] at hcs
    have hdd : (0 : ℤ) < C.d i * C.d j := mul_pos hdi hdj
    generalize C.toWeight β j = t at ht hq hcs
    have h2 : ((C.d j : ℤ) * t) ^ 2 = (C.d i * C.d j : ℤ) * (t * q) := by
      rw [sq]
      nth_rewrite 2 [hq]
      ring
    have hpos : 0 < t * q := by
      have h1 : 0 < ((C.d j : ℤ) * t) ^ 2 := by
        have hne : (C.d j : ℤ) * t ≠ 0 := mul_ne_zero hdj.ne' ht
        positivity
      rw [h2] at h1
      exact (mul_pos_iff_of_pos_left hdd).mp h1
    have hlt : t * q < 4 := by
      rw [h2] at hcs
      have h3 : (C.d i * C.d j : ℤ) * (t * q) < (C.d i * C.d j : ℤ) * 4 := by linarith
      exact lt_of_mul_lt_mul_left h3 hdd.le
    have hq0 : q ≠ 0 := by
      rintro rfl
      simp at hpos
    have habs : t.natAbs * q.natAbs ≤ 3 := by
      rw [← Int.natAbs_mul]
      omega
    have ht1 : 1 ≤ t.natAbs := Int.natAbs_pos.mpr ht
    have hq1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hq0
    have hnat : C.d j * t.natAbs = C.d i * q.natAbs := by
      have h4 := congrArg Int.natAbs hq
      rwa [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h4
    rcases Nat.lt_or_ge t.natAbs 2 with h | h
    · -- `|t| = 1`
      have ht' : t.natAbs = 1 := by omega
      rw [ht', mul_one] at hnat
      rw [ht', one_mul] at habs
      exact ⟨q.natAbs, by omega, Or.inl (by rw [hnat, mul_comm])⟩
    · -- `|q| = 1`
      have hq' : q.natAbs = 1 := by nlinarith
      rw [hq', mul_one] at hnat
      rw [hq', mul_one] at habs
      exact ⟨t.natAbs, by omega, Or.inr (by rw [← hnat, mul_comm])⟩

omit [DecidableEq I] in
/-- Of the symmetrizers of two indices of an indecomposable Cartan datum of finite type, one
divides the other. -/
theorem IsFiniteType.d_dvd_or_dvd {C : CartanDatum I} (hC : C.IsFiniteType)
    (hind : C.IsIndecomposable) (i j : I) : C.d i ∣ C.d j ∨ C.d j ∣ C.d i := by
  obtain ⟨r, -, h | h⟩ := hC.exists_d_eq_mul hind i j
  · exact Or.inl ⟨r, by rw [h, mul_comm]⟩
  · exact Or.inr ⟨r, by rw [h, mul_comm]⟩

omit [DecidableEq I] in
/-- The lacing number of the Cartan datum of a simple Lie algebra is its greatest symmetrizer,
the least one being `1`. -/
theorem IsSimple.exists_lacingNumber_eq_d {C : CartanDatum I} (hC : C.IsSimple) :
    ∃ i₀, (∀ i, C.d i ≤ C.d i₀) ∧ C.lacingNumber = C.d i₀ := by
  classical
  obtain ⟨-, hind, j₀, hj₀⟩ := hC
  have : Nonempty I := hind.1
  obtain ⟨i₀, hmax⟩ := Finite.exists_max C.d
  have hmin : ∀ i, C.d j₀ ≤ C.d i := fun i => hj₀ ▸ C.d_pos i
  exact ⟨i₀, hmax, by
    rw [lacingNumber, if_pos hind, C.sSup_div_sInf_rootNorm_roots hmax hmin, hj₀, Nat.div_one]⟩

omit [DecidableEq I] in
/-- The symmetrizers of the Cartan datum of a simple Lie algebra divide its lacing number: they
are `1` on the short simple roots and the lacing number on the long ones. -/
theorem IsSimple.d_dvd_lacingNumber {C : CartanDatum I} (hC : C.IsSimple) (i : I) :
    C.d i ∣ C.lacingNumber := by
  obtain ⟨i₀, hmax, hl⟩ := hC.exists_lacingNumber_eq_d
  rw [hl]
  rcases hC.1.d_dvd_or_dvd hC.2.1 i i₀ with h | h
  · exact h
  · exact dvd_of_eq (le_antisymm (hmax i) (Nat.le_of_dvd (C.d_pos i) h))

omit [DecidableEq I] in
/-- The lacing number of the Cartan datum of a simple Lie algebra is `1`, `2` or `3`. -/
theorem IsSimple.lacingNumber_eq_one_or_two_or_three {C : CartanDatum I} (hC : C.IsSimple) :
    C.lacingNumber = 1 ∨ C.lacingNumber = 2 ∨ C.lacingNumber = 3 := by
  obtain ⟨i₀, -, hl⟩ := hC.exists_lacingNumber_eq_d
  obtain ⟨j₀, hj₀⟩ := hC.2.2
  rw [hl]
  obtain ⟨r, hr, h | h⟩ := hC.1.exists_d_eq_mul hC.2.1 j₀ i₀
  · rw [hj₀, mul_one] at h
    rw [h]
    exact hr
  · rw [hj₀] at h
    exact Or.inl (Nat.eq_one_of_mul_eq_one_left h.symm)

omit [DecidableEq I] in
/-- The lacing number of the Cartan datum of a simple Lie algebra is `1` or a prime number. -/
theorem IsSimple.lacingNumber_eq_one_or_prime {C : CartanDatum I} (hC : C.IsSimple) :
    C.lacingNumber = 1 ∨ C.lacingNumber.Prime := by
  rcases hC.lacingNumber_eq_one_or_two_or_three with h | h | h
  · exact Or.inl h
  · exact Or.inr (h ▸ Nat.prime_two)
  · exact Or.inr (h ▸ Nat.prime_three)

omit [DecidableEq I] in
/-- In the Cartan datum of a simple Lie algebra a number prime to the lacing number is prime to
the symmetrizers. -/
theorem coprime_d_of_coprime_lacingNumber (hC : C.IsSimple) {ℓ : ℕ}
    (h : ℓ.Coprime C.lacingNumber) (i : I) : ℓ.Coprime (C.d i) :=
  Nat.Coprime.coprime_dvd_right (hC.d_dvd_lacingNumber i) h

/-! ### The form and the Weyl group -/

/-- The Weyl group acts on the weights by isometries of the integer numerator of the form. -/
theorem scaledWeightForm_apply_apply_of_mem_weylGroup {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : w ∈ C.weylGroup) (x y : I → ℤ) :
    C.scaledWeightForm (w x) (w y) = C.scaledWeightForm x y := by
  refine C.weylGroup_induction (p := fun w => ∀ x y : I → ℤ,
    C.scaledWeightForm (w x) (w y) = C.scaledWeightForm x y) (fun _ _ => rfl) ?_ hw x y
  intro i w _ ih x y
  rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, simpleReflectionEquiv_apply,
    simpleReflectionEquiv_apply, scaledWeightForm_simpleReflection, ih]

/-! ### Elements of the affine Weyl group -/

/-- The Weyl group lies in the affine Weyl group at every `ℓ`: its elements are products of
reflections in the hyperplanes `⟨x, α_i^∨⟩ = 0`. -/
theorem toAffineEquiv_mem_affineWeylGroup (ℓ : ℕ) {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : w ∈ C.weylGroup) : w.toAffineEquiv ∈ C.affineWeylGroup ℓ := by
  refine C.weylGroup_induction (p := fun w => w.toAffineEquiv ∈ C.affineWeylGroup ℓ)
    (one_mem _) ?_ hw
  intro i w _ ih
  have hmul : (C.simpleReflectionEquiv i * w).toAffineEquiv =
      (C.simpleReflectionEquiv i).toAffineEquiv * w.toAffineEquiv := by
    ext x
    rfl
  rw [hmul]
  refine mul_mem (Subgroup.subset_closure
    ⟨Pi.single i 1, C.single_mem_roots i, 0, fun x => ?_⟩) ih
  rw [corootPairing_single_left, toWeight_single, zero_mul, sub_zero]
  exact C.simpleReflectionEquiv_apply i x

/-- The translation by `ℓ` times a simple root lies in the affine Weyl group at `ℓ`: it is the
product of the reflections in the hyperplanes `⟨x, α_i^∨⟩ = ℓ` and `⟨x, α_i^∨⟩ = 0`. -/
theorem constVAdd_smul_simpleRoot_mem_affineWeylGroup (ℓ : ℕ) (i : I) :
    AffineEquiv.constVAdd ℤ (I → ℤ) ((ℓ : ℤ) • C.simpleRoot i) ∈ C.affineWeylGroup ℓ := by
  have hσ := C.toAffineEquiv_mem_affineWeylGroup ℓ (C.simpleReflectionEquiv_mem i)
  have ht : AffineEquiv.constVAdd ℤ (I → ℤ) ((ℓ : ℤ) • C.simpleRoot i) *
      (C.simpleReflectionEquiv i).toAffineEquiv ∈ C.affineWeylGroup ℓ := by
    refine Subgroup.subset_closure ⟨Pi.single i 1, C.single_mem_roots i, 1, fun x => ?_⟩
    rw [corootPairing_single_left, toWeight_single, one_mul]
    show (ℓ : ℤ) • C.simpleRoot i + C.simpleReflectionEquiv i x = _
    rw [simpleReflectionEquiv_apply, simpleReflection]
    module
  have h := mul_mem ht (inv_mem hσ)
  rwa [mul_inv_cancel_right] at h

/-- The translations by `ℓ` times the elements of the root lattice lie in the affine Weyl group
at `ℓ`. -/
theorem constVAdd_smul_toWeight_mem_affineWeylGroup (ℓ : ℕ) (c : I → ℤ) :
    AffineEquiv.constVAdd ℤ (I → ℤ) ((ℓ : ℤ) • C.toWeight c) ∈ C.affineWeylGroup ℓ := by
  have h : ∀ t : Finset I, AffineEquiv.constVAdd ℤ (I → ℤ)
      (∑ i ∈ t, c i • ((ℓ : ℤ) • C.simpleRoot i)) ∈ C.affineWeylGroup ℓ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, AffineEquiv.constVAdd_zero]
      exact one_mem _
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, AffineEquiv.constVAdd_add, AffineEquiv.constVAdd_zsmul]
      exact mul_mem (zpow_mem (C.constVAdd_smul_simpleRoot_mem_affineWeylGroup ℓ a) _) ih
  have h' := h Finset.univ
  have hsum : ∑ i, c i • ((ℓ : ℤ) • C.simpleRoot i) = (ℓ : ℤ) • C.toWeight c := by
    rw [toWeight, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rwa [hsum] at h'

/-! ### Linked weights -/

omit [DecidableEq I] in
/-- Two weights `x`, `y` are linked at `ℓ`: `y + ρ = w (x + ρ) + ∑ i, c i • α_i` for an element
`w` of the Weyl group and integers `c i` with `ℓ ∣ c i * d i`.  When `ℓ` is prime to all
`d i` the translations are those by `ℓ` times the root lattice, and `y = w' · x` for an element
`w'` of the affine Weyl group `W_ℓ`; when the lacing number divides `ℓ` they are the
translations by the multiples `(ℓ / d_β) β` of the roots. -/
def IsLinkedAt (ℓ : ℕ) (x y : I → ℤ) : Prop :=
  ∃ w ∈ C.weylGroup, ∃ c : I → ℤ, (∀ i, (ℓ : ℤ) ∣ c i * (C.d i : ℤ)) ∧
    y + C.rho = w (x + C.rho) + C.toWeight c

omit [DecidableEq I] in
/-- Linked weights are conjugate under the dot action of the affine Weyl group `W_ℓ` when `ℓ`
is prime to the symmetrizers (for a simple datum: to the lacing number). -/
theorem IsLinkedAt.exists_mem_affineWeylGroup {ℓ : ℕ} (hd : ∀ i, ℓ.Coprime (C.d i))
    {x y : I → ℤ} (h : C.IsLinkedAt ℓ x y) :
    ∃ w ∈ C.affineWeylGroup ℓ, y = C.dotAction w x := by
  classical
  obtain ⟨w, hw, c, hdiv, hc⟩ := h
  have hdiv' : ∀ i, (ℓ : ℤ) ∣ c i := fun i =>
    (Nat.isCoprime_iff_coprime.mpr (hd i)).dvd_of_dvd_mul_right (hdiv i)
  choose c' hc' using hdiv'
  have hcc : C.toWeight c = (ℓ : ℤ) • C.toWeight c' := by
    rw [← toWeight_smul]
    congr 1
    funext i
    rw [hc' i]
    rfl
  refine ⟨AffineEquiv.constVAdd ℤ (I → ℤ) ((ℓ : ℤ) • C.toWeight c') * w.toAffineEquiv,
    mul_mem (C.constVAdd_smul_toWeight_mem_affineWeylGroup ℓ c')
      (C.toAffineEquiv_mem_affineWeylGroup ℓ hw), ?_⟩
  show y = ((ℓ : ℤ) • C.toWeight c' + w (x + C.rho)) - C.rho
  rw [← hcc, eq_sub_iff_add_eq, hc]
  abel

end CartanDatum

end QuantumGroup

namespace Tilting

open QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ)

omit [Algebra ℚ k] in
/-- The character `μ ↦ s ^ (2 D (μ, a))` of the weight lattice given by a weight `a`, where
`D (μ, a)` is the integer numerator `CartanDatum.scaledWeightForm` of the invariant form. -/
def weightCharacter (a : I → ℤ) : Multiplicative (I → ℤ) →* k where
  toFun μ := ((s ^ (2 * C.scaledWeightForm μ.toAdd a) : kˣ) : k)
  map_one' := by
    have h : C.scaledWeightForm (0 : I → ℤ) a = 0 := by
      simpa using C.scaledWeightForm_smul_left 0 0 a
    rw [toAdd_one, h, mul_zero, zpow_zero, Units.val_one]
  map_mul' μ ν := by
    rw [toAdd_mul, C.scaledWeightForm_add_left, mul_add, zpow_add, Units.val_mul]

/-- **Separation of the orbits.**  If the characters of the weight lattice given by the
conjugates of `a` under the Weyl group and those given by the conjugates of `b` have the same
sum, then the character of `b` is the character of a conjugate of `a`: distinct characters are
linearly independent. -/
theorem exists_weightCharacter_eq (hC : C.IsFiniteType) {a b : I → ℤ}
    (h : ∀ μ : I → ℤ,
      (∑ᶠ w : C.weylGroup, weightCharacter C s (w.1 a) (Multiplicative.ofAdd μ)) =
        ∑ᶠ w : C.weylGroup, weightCharacter C s (w.1 b) (Multiplicative.ofAdd μ)) :
    ∃ w ∈ C.weylGroup, weightCharacter C s (w a) = weightCharacter C s b := by
  classical
  have := hC.finite_weylGroup
  let _ : Fintype C.weylGroup := Fintype.ofFinite _
  have : CharZero k := algebraRat.charZero k
  by_contra hne
  simp only [not_exists, not_and] at hne
  let Φ : (I → ℤ) → (Multiplicative (I → ℤ) →* k) →₀ k := fun a =>
    ∑ w : C.weylGroup, Finsupp.single (weightCharacter C s (w.1 a)) 1
  have hΦ : ∀ a, Finsupp.linearCombination k
      (fun f : Multiplicative (I → ℤ) →* k => (f : Multiplicative (I → ℤ) → k)) (Φ a) =
        fun μ => ∑ w : C.weylGroup, weightCharacter C s (w.1 a) μ := by
    intro a
    ext μ
    simp only [Φ, map_sum, Finsupp.linearCombination_single, one_smul, Finset.sum_apply]
  have h0 : Φ a - Φ b = 0 := by
    apply linearIndependent_iff.1 (linearIndependent_monoidHom (Multiplicative (I → ℤ)) k)
    rw [map_sub, hΦ, hΦ, sub_eq_zero]
    ext μ
    have hμ := h μ.toAdd
    rwa [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at hμ
  have h1 := DFunLike.congr_fun h0 (weightCharacter C s b)
  have ha : Φ a (weightCharacter C s b) = 0 := by
    simp only [Φ, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun w _ => Finsupp.single_eq_of_ne (Ne.symm (hne w.1 w.2))
  have hb : Φ b (weightCharacter C s b) = ((Finset.univ.filter fun w : C.weylGroup =>
      weightCharacter C s (w.1 b) = weightCharacter C s b).card : k) := by
    simp only [Φ, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]
  rw [Finsupp.sub_apply, ha, hb, zero_sub, Finsupp.zero_apply, neg_eq_zero, Nat.cast_eq_zero,
    Finset.card_eq_zero] at h1
  have hmem : (1 : C.weylGroup) ∈ Finset.univ.filter fun w : C.weylGroup =>
      weightCharacter C s (w.1 b) = weightCharacter C s b :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  rw [h1] at hmem
  exact absurd hmem (Finset.notMem_empty _)

/-- **Weights with the same sum of characters are linked.**  Two weights `x`, `y` that differ
by an element of the root lattice and for which the characters `μ ↦ s ^ (2 D (μ, x + ρ))` and
`μ ↦ s ^ (2 D (μ, y + ρ))` of the weight lattice have the same sum over the Weyl group are
linked at `ℓ`, the order of `ζ ^ 2` for `ζ = s ^ D`. -/
theorem isLinkedAt_of_finsum_weylGroup_eq (hC : C.IsFiniteType) {x y : I → ℤ}
    (hxy : ∃ β : I → ℤ, x - y = C.toWeight β)
    (h : ∀ μ : I → ℤ,
      (∑ᶠ w : C.weylGroup, ((s ^ (2 * C.scaledWeightForm (w.1 μ) (x + C.rho)) : kˣ) : k)) =
        ∑ᶠ w : C.weylGroup, ((s ^ (2 * C.scaledWeightForm (w.1 μ) (y + C.rho)) : kˣ) : k)) :
    C.IsLinkedAt (orderOf ((s ^ C.index) ^ 2)) x y := by
  obtain ⟨β, hβ⟩ := hxy
  -- the sums of the statement are sums of characters
  have key : ∀ a μ : I → ℤ,
      (∑ᶠ w : C.weylGroup, ((s ^ (2 * C.scaledWeightForm (w.1 μ) a) : kˣ) : k)) =
        ∑ᶠ w : C.weylGroup, weightCharacter C s (w.1 a) (Multiplicative.ofAdd μ) := by
    intro a μ
    refine Eq.trans (finsum_congr fun w => ?_) (finsum_comp_equiv (Equiv.inv C.weylGroup)
      (f := fun w : C.weylGroup => weightCharacter C s (w.1 a) (Multiplicative.ofAdd μ)))
    show _ = ((s ^ (2 * C.scaledWeightForm μ ((w⁻¹).1 a)) : kˣ) : k)
    rw [← C.scaledWeightForm_apply_apply_of_mem_weylGroup w.2 μ ((w⁻¹).1 a)]
    have hwa : w.1 ((w⁻¹).1 a) = a := by
      rw [Subgroup.coe_inv, ← LinearEquiv.mul_apply, mul_inv_cancel]
      rfl
    rw [hwa]
  obtain ⟨w, hw, hχ⟩ := exists_weightCharacter_eq C s hC (a := x + C.rho) (b := y + C.rho)
    fun μ => by rw [← key, ← key]; exact h μ
  -- `y + ρ - w (x + ρ)` lies in the root lattice
  obtain ⟨ν, hν, -⟩ := C.exists_apply_sub_toWeight hw (x + C.rho) 0
  rw [CartanDatum.toWeight_zero, sub_zero] at hν
  have hc : y + C.rho = w (x + C.rho) + C.toWeight (ν - β) := by
    rw [hν, CartanDatum.toWeight_sub, ← hβ]
    abel
  refine ⟨w, hw, ν - β, fun i => ?_, hc⟩
  -- the character of the `i`-th fundamental weight
  have h1 := DFunLike.congr_fun hχ (Multiplicative.ofAdd (Pi.single i 1))
  have h2 : s ^ (2 * C.scaledWeightForm (Pi.single i 1) (w (x + C.rho))) =
      s ^ (2 * C.scaledWeightForm (Pi.single i 1) (y + C.rho)) := Units.ext h1
  rw [hc, CartanDatum.scaledWeightForm_add_right, mul_add, zpow_add, left_eq_mul] at h2
  have h3 : C.scaledWeightForm (Pi.single i 1) (C.toWeight (ν - β)) =
      C.index * ((ν - β) i * C.d i) := by
    rw [CartanDatum.scaledWeightForm_comm, CartanDatum.scaledWeightForm_toWeight_left,
      CartanDatum.form, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, mul_one]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, mul_zero, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [h3] at h2
  have h4 : ((s ^ C.index) ^ 2) ^ ((ν - β) i * C.d i) = 1 := by
    rw [← h2, ← zpow_natCast (s ^ C.index) 2, ← zpow_mul, ← zpow_mul]
    congr 1
    push_cast
    ring
  exact orderOf_dvd_iff_zpow_eq_one.mpr h4

end Tilting
