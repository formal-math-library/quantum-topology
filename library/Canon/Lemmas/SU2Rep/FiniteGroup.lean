/-
Representations of finite groups in `SU(2)`: finitely many classes; the quaternion group.
-/
import Canon.Lemmas.SU2Rep.Character
import Canon.Lemmas.SU2Rep.Coordinates
import Canon.Lemmas.SU2Rep.HomTopology

/-!
# Representations of finite groups in `SU(2)`

* `SU2Rep.upperEigenvalue_pow_eq_one`: the eigenvalues of an element of finite order of `SU(2)`
  are roots of unity.
* `SU2Rep.finite_repSpace`: a finite group has finitely many representations in `SU(2)` up to
  conjugation: a class is determined by its character, and the character takes its values in a
  finite set.
* `SU2Rep.quaternionSubgroup`: the quaternion group of order eight, as the subgroup of `SU(2)` of
  the matrices whose entries are zero or fourth roots of unity; it is finite and contains the two
  non-commuting elements `diagI` and `rotJ`.
* For a subgroup `H` of `SU(2)` that is not commutative, the two projections of `H × H` are
  irreducible representations that are not conjugate
  (`isIrreducible_subtype_comp_fst`, `isIrreducible_subtype_comp_snd`,
  `mk_subtype_comp_fst_ne_mk_subtype_comp_snd`).
-/

open Matrix Complex

namespace SU2Rep

variable {Γ : Type*} [Group Γ]

/-- The first row of a power of a diagonal element of `SU(2)`. -/
theorem su2Diag_pow_apply (z : ℂ) (hz : normSq z = 1) (n : ℕ) :
    (su2Diag z hz ^ n).1 0 0 = z ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_su2Diag_apply_zero_zero, ih, pow_succ]

/-- The eigenvalues of an element of finite order of `SU(2)` are roots of unity. -/
theorem upperEigenvalue_pow_eq_one {A : specialUnitaryGroup (Fin 2) ℂ} {N : ℕ}
    (h : A ^ N = 1) : upperEigenvalue A ^ N = 1 := by
  obtain ⟨g, hg⟩ := exists_conj_eq_su2Diag A
  have h1 : su2Diag (upperEigenvalue A) (normSq_upperEigenvalue A) ^ N = 1 := by
    rw [← hg, conj_pow, h, mul_one, mul_inv_cancel]
  have h2 := su2Diag_pow_apply (upperEigenvalue A) (normSq_upperEigenvalue A) N
  rw [h1] at h2
  simpa using h2.symm

/-- A finite group has finitely many representations in `SU(2)` up to conjugation. -/
theorem finite_repSpace [Finite Γ] : Finite (RepSpace Γ) := by
  have hN : 0 < Nat.card Γ := Nat.card_pos
  have hS : Finite ((fun μ : ℂ => μ.re) '' {μ : ℂ | μ ^ Nat.card Γ = 1}) := by
    have h1 : {μ : ℂ | μ ^ Nat.card Γ = 1}.Finite := by
      rw [← Polynomial.nthRootsFinset_toSet hN]
      exact Finset.finite_toSet _
    exact (h1.image _).to_subtype
  have hmem : ∀ (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Γ),
      ((ρ γ).1 0 0).re ∈ (fun μ : ℂ => μ.re) '' {μ : ℂ | μ ^ Nat.card Γ = 1} := fun ρ γ =>
    ⟨upperEigenvalue (ρ γ), upperEigenvalue_pow_eq_one
      (by rw [← map_pow, pow_card_eq_one', map_one]), rfl⟩
  let F : Quotient (conjSetoid Γ) →
      Γ → (fun μ : ℂ => μ.re) '' {μ : ℂ | μ ^ Nat.card Γ = 1} :=
    fun x γ => ⟨((Quotient.out x γ).1 0 0).re, hmem _ γ⟩
  have hF : Function.Injective F := by
    intro x y hxy
    have h : ∀ γ : Γ, ((Quotient.out x γ).1 0 0).re = ((Quotient.out y γ).1 0 0).re :=
      fun γ => congrArg Subtype.val (congrFun hxy γ)
    obtain ⟨g, hg⟩ := exists_conj_eq_of_forall_re_eq _ _ h
    rw [← Quotient.out_eq x, ← Quotient.out_eq y]
    refine Quotient.sound ⟨g, ?_⟩
    ext1 γ
    exact hg γ
  exact Finite.of_injective F hF

/-- A complex number `z` with `z ^ 5 = z` (zero or a fourth root of unity) that is not zero has
modulus one. -/
theorem normSq_eq_one_of_pow_five_eq {z : ℂ} (h : z ^ 5 = z) (h0 : z ≠ 0) : normSq z = 1 := by
  have h4 : z ^ 4 = 1 := by
    have : z * (z ^ 4 - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' h0
    · exact sub_eq_zero.1 h'
  have h5 : normSq z ^ 4 = 1 := by rw [← map_pow, h4, map_one]
  exact (pow_eq_one_iff_of_nonneg (normSq_nonneg z) (by norm_num)).1 h5

/-- In an element of `SU(2)` whose first row consists of numbers `z` with `z ^ 5 = z`, one of the
two entries of the first row is zero. -/
theorem apply_zero_zero_eq_zero_or_of_pow_five_eq {A : specialUnitaryGroup (Fin 2) ℂ}
    (h0 : A.1 0 0 ^ 5 = A.1 0 0) (h1 : A.1 0 1 ^ 5 = A.1 0 1) : A.1 0 0 = 0 ∨ A.1 0 1 = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨-, -, hn⟩ := (mem_specialUnitaryGroup_fin_two_iff A.1).1 A.2
  rw [normSq_eq_one_of_pow_five_eq h0 hcon.1, normSq_eq_one_of_pow_five_eq h1 hcon.2] at hn
  norm_num at hn

/-- The quaternion group of order eight as a subgroup of `SU(2)`: the matrices of `SU(2)` whose
entries are zero or fourth roots of unity, that is, whose first row consists of numbers `z` with
`z ^ 5 = z`.  Its elements are `±1`, `±diagI`, `±rotJ` and `±diagI * rotJ`. -/
def quaternionSubgroup : Subgroup (specialUnitaryGroup (Fin 2) ℂ) where
  carrier := {A | A.1 0 0 ^ 5 = A.1 0 0 ∧ A.1 0 1 ^ 5 = A.1 0 1}
  mul_mem' := by
    rintro A B ⟨hA0, hA1⟩ ⟨hB0, hB1⟩
    obtain ⟨b11, b10, -⟩ := (mem_specialUnitaryGroup_fin_two_iff B.1).1 B.2
    have e00 : (A * B).1 0 0 = A.1 0 0 * B.1 0 0 - A.1 0 1 * starRingEnd ℂ (B.1 0 1) := by
      show (A.1 * B.1) 0 0 = _
      rw [Matrix.mul_apply, Fin.sum_univ_two, b10]
      ring
    have e01 : (A * B).1 0 1 = A.1 0 0 * B.1 0 1 + A.1 0 1 * starRingEnd ℂ (B.1 0 0) := by
      show (A.1 * B.1) 0 1 = _
      rw [Matrix.mul_apply, Fin.sum_univ_two, b11]
    have c0 : starRingEnd ℂ (B.1 0 0) ^ 5 = starRingEnd ℂ (B.1 0 0) := by
      rw [← map_pow, hB0]
    have c1 : starRingEnd ℂ (B.1 0 1) ^ 5 = starRingEnd ℂ (B.1 0 1) := by
      rw [← map_pow, hB1]
    show (A * B).1 0 0 ^ 5 = (A * B).1 0 0 ∧ (A * B).1 0 1 ^ 5 = (A * B).1 0 1
    rw [e00, e01]
    rcases apply_zero_zero_eq_zero_or_of_pow_five_eq hA0 hA1 with h | h
    · rw [h, zero_mul, zero_mul, zero_sub, zero_add, neg_pow, mul_pow, mul_pow, hA1, c0, c1]
      norm_num
    · rw [h, zero_mul, zero_mul, sub_zero, add_zero, mul_pow, mul_pow, hA0, hB0, hB1]
      exact ⟨rfl, rfl⟩
  one_mem' := by
    show (1 : specialUnitaryGroup (Fin 2) ℂ).1 0 0 ^ 5 = _ ∧ _
    simp
  inv_mem' := by
    rintro A ⟨hA0, hA1⟩
    obtain ⟨-, a10, -⟩ := (mem_specialUnitaryGroup_fin_two_iff A.1).1 A.2
    have e00 : (A⁻¹).1 0 0 = starRingEnd ℂ (A.1 0 0) := rfl
    have e01 : (A⁻¹).1 0 1 = -A.1 0 1 := by
      show starRingEnd ℂ (A.1 1 0) = _
      rw [a10, map_neg, Complex.conj_conj]
    show (A⁻¹).1 0 0 ^ 5 = (A⁻¹).1 0 0 ∧ (A⁻¹).1 0 1 ^ 5 = (A⁻¹).1 0 1
    rw [e00, e01, ← map_pow, hA0, neg_pow, hA1]
    norm_num

/-- Membership in the quaternion group. -/
theorem mem_quaternionSubgroup {A : specialUnitaryGroup (Fin 2) ℂ} :
    A ∈ quaternionSubgroup ↔ A.1 0 0 ^ 5 = A.1 0 0 ∧ A.1 0 1 ^ 5 = A.1 0 1 := Iff.rfl

/-- The quaternion group is finite. -/
instance finite_quaternionSubgroup : Finite quaternionSubgroup := by
  have hS : {z : ℂ | z ^ 5 = z}.Finite := by
    have hp : (Polynomial.X ^ 5 - Polynomial.X : Polynomial ℂ) ≠ 0 := by
      intro h
      have := congrArg (Polynomial.eval 2) h
      norm_num at this
    refine ((Polynomial.X ^ 5 - Polynomial.X : Polynomial ℂ).roots.toFinset.finite_toSet).subset ?_
    intro z hz
    have hz' : z ^ 5 = z := hz
    simp [Polynomial.mem_roots hp, hz']
  have : Finite {z : ℂ | z ^ 5 = z} := hS.to_subtype
  let F : quaternionSubgroup → {z : ℂ | z ^ 5 = z} × {z : ℂ | z ^ 5 = z} :=
    fun A => (⟨A.1.1 0 0, A.2.1⟩, ⟨A.1.1 0 1, A.2.2⟩)
  refine Finite.of_injective F ?_
  intro A B hAB
  have h0 : A.1.1 0 0 = B.1.1 0 0 := congrArg (fun p => (p.1 : ℂ)) hAB
  have h1 : A.1.1 0 1 = B.1.1 0 1 := congrArg (fun p => (p.2 : ℂ)) hAB
  exact Subtype.ext (su2_ext h0 h1)

/-- The element `diagI` lies in the quaternion group. -/
theorem diagI_mem_quaternionSubgroup : diagI ∈ quaternionSubgroup := by
  rw [mem_quaternionSubgroup, coe_diagI]
  constructor
  · show I ^ 5 = I
    rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ, I_pow_four, one_mul]
  · show (0 : ℂ) ^ 5 = 0
    norm_num

/-- The element `rotJ` lies in the quaternion group. -/
theorem rotJ_mem_quaternionSubgroup : rotJ ∈ quaternionSubgroup := by
  rw [mem_quaternionSubgroup, coe_rotJ]
  constructor
  · show (0 : ℂ) ^ 5 = 0
    norm_num
  · show (1 : ℂ) ^ 5 = 1
    norm_num

/-- The elements `diagI` and `rotJ` of the quaternion group do not commute. -/
theorem diagI_mul_rotJ_ne_rotJ_mul_diagI : diagI * rotJ ≠ rotJ * diagI := fun h =>
  diagI_mul_rotJ_ne (congrArg Subtype.val h)

/-- For a subgroup `H` of `SU(2)` with two non-commuting elements, the first projection of
`H × H`, followed by the inclusion of `H` in `SU(2)`, is an irreducible representation. -/
theorem isIrreducible_subtype_comp_fst {H : Subgroup (specialUnitaryGroup (Fin 2) ℂ)}
    (h : ∃ a b : H, a * b ≠ b * a) : IsIrreducible (H.subtype.comp (MonoidHom.fst H H)) := by
  obtain ⟨a, b, hab⟩ := h
  exact (forall_invariant_iff_exists_not_commute _).2
    ⟨(a, 1), (b, 1), fun hc => hab (Subtype.ext hc)⟩

/-- For a subgroup `H` of `SU(2)` with two non-commuting elements, the second projection of
`H × H`, followed by the inclusion of `H` in `SU(2)`, is an irreducible representation. -/
theorem isIrreducible_subtype_comp_snd {H : Subgroup (specialUnitaryGroup (Fin 2) ℂ)}
    (h : ∃ a b : H, a * b ≠ b * a) : IsIrreducible (H.subtype.comp (MonoidHom.snd H H)) := by
  obtain ⟨a, b, hab⟩ := h
  exact (forall_invariant_iff_exists_not_commute _).2
    ⟨(1, a), (1, b), fun hc => hab (Subtype.ext hc)⟩

/-- For a subgroup `H` of `SU(2)` with two non-commuting elements, the two projections of
`H × H` are not conjugate: the second one is trivial on the elements `(a, 1)`, and the first one
is not. -/
theorem mk_subtype_comp_fst_ne_mk_subtype_comp_snd
    {H : Subgroup (specialUnitaryGroup (Fin 2) ℂ)} (h : ∃ a b : H, a * b ≠ b * a) :
    RepSpace.mk (H.subtype.comp (MonoidHom.fst H H)) ≠
      RepSpace.mk (H.subtype.comp (MonoidHom.snd H H)) := by
  obtain ⟨a, b, hab⟩ := h
  intro hmk
  obtain ⟨g, hg⟩ := Quotient.exact hmk
  have ha : g * (a : specialUnitaryGroup (Fin 2) ℂ) * g⁻¹ = 1 :=
    congrArg (fun ρ : H × H →* specialUnitaryGroup (Fin 2) ℂ => ρ (a, 1)) hg
  have ha' : a = 1 := by
    apply Subtype.ext
    have h1 := congrArg (fun x => g⁻¹ * x * g) ha
    simpa [mul_assoc] using h1
  exact hab (by rw [ha', one_mul, mul_one])

/-- The quaternion group contains two elements that do not commute. -/
theorem exists_not_commute_quaternionSubgroup : ∃ a b : quaternionSubgroup, a * b ≠ b * a :=
  ⟨⟨diagI, diagI_mem_quaternionSubgroup⟩, ⟨rotJ, rotJ_mem_quaternionSubgroup⟩, fun h =>
    diagI_mul_rotJ_ne_rotJ_mul_diagI (congrArg Subtype.val h)⟩

end SU2Rep
