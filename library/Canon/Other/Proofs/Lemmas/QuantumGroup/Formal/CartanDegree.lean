import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreUniqueness

/-!
# Degrees of polynomials in the Cartan elements

A family of monomials that multiply by adding exponents filters its span by the total exponent.
For the two families of Cartan monomials of `U_ℏ`, in the `H_{α_j}` and in the elements of the
fundamental weights, the filtrations agree, as each generator of one is linear in those of the
other.

## Main definitions

* `Canon.FormalQuantumGroup.degreeSpan`: the span of the monomials of degree at most `p`.

## Main results

* `Canon.FormalQuantumGroup.mul_mem_degreeSpan`: degrees add.
* `Canon.FormalQuantumGroup.cartanMonomial_mem_degreeSpan`: the monomials in the `H_{α_j}` are
  combinations of those in the fundamental weights of no larger degree.
* `Canon.FormalQuantumGroup.fundamentalMonomial_mem_degreeSpan`: the converse.
-/

open Finset

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

variable (k) in
/-- The span of the monomials of total exponent at most `p`. -/
def degreeSpan (g : (I → ℕ) → A) (p : ℕ) : Submodule k A :=
  Submodule.span k (g '' {κ | ∑ i, κ i ≤ p})

theorem mem_degreeSpan_self (g : (I → ℕ) → A) {κ : I → ℕ} {p : ℕ} (h : ∑ i, κ i ≤ p) :
    g κ ∈ degreeSpan k g p :=
  Submodule.subset_span ⟨κ, h, rfl⟩

theorem degreeSpan_mono (g : (I → ℕ) → A) {p q : ℕ} (h : p ≤ q) :
    degreeSpan k g p ≤ degreeSpan k g q :=
  Submodule.span_mono (Set.image_mono fun _ hκ ↦ le_trans hκ h)

/-- Degrees add along products. -/
theorem mul_mem_degreeSpan {g : (I → ℕ) → A} (hg : ∀ m l, g (m + l) = g m * g l) {p q : ℕ}
    {x y : A} (hx : x ∈ degreeSpan k g p) (hy : y ∈ degreeSpan k g q) :
    x * y ∈ degreeSpan k g (p + q) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [degreeSpan, degreeSpan, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨m, hm, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩
  refine ⟨m + l, ?_, hg m l⟩
  simp only [Set.mem_ofPred_eq, Pi.add_apply, sum_add_distrib] at *
  omega

theorem one_mem_degreeSpan {g : (I → ℕ) → A} (h0 : g 0 = 1) (p : ℕ) :
    (1 : A) ∈ degreeSpan k g p :=
  h0 ▸ mem_degreeSpan_self g (by simp)

/-- Degrees add along powers. -/
theorem pow_mem_degreeSpan {g : (I → ℕ) → A} (hg : ∀ m l, g (m + l) = g m * g l) (h0 : g 0 = 1)
    {p : ℕ} {x : A} (hx : x ∈ degreeSpan k g p) : ∀ j : ℕ, x ^ j ∈ degreeSpan k g (j * p)
  | 0 => by simpa using one_mem_degreeSpan h0 0
  | j + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact mul_mem_degreeSpan hg (pow_mem_degreeSpan hg h0 hx j) hx

/-- A second family whose generators have degree one has monomials of degree the total
exponent. -/
theorem monomial_mem_degreeSpan [DecidableEq I] {g g' : (I → ℕ) → A}
    (hg : ∀ m l, g (m + l) = g m * g l) (h0 : g 0 = 1)
    (hg' : ∀ m l, g' (m + l) = g' m * g' l) (h0' : g' 0 = 1)
    (h1 : ∀ i, g' (Pi.single i 1) ∈ degreeSpan k g 1) (κ : I → ℕ) :
    g' κ ∈ degreeSpan k g (∑ i, κ i) := by
  induction hn : ∑ i, κ i generalizing κ with
  | zero =>
    obtain rfl : κ = 0 := funext fun i ↦ (sum_eq_zero_iff.1 hn) i (mem_univ i)
    rw [h0']
    exact one_mem_degreeSpan h0 0
  | succ n ih =>
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (f := κ) (s := univ) (by omega)
    have hκ : κ = (κ - Pi.single i 1) + Pi.single i 1 := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp; omega
      · simp [hj]
    rw [hκ, hg']
    refine mul_mem_degreeSpan hg (ih _ ?_) (h1 i)
    have h := congrArg (fun f : I → ℕ ↦ ∑ j, f j) hκ
    simp only [Pi.add_apply, sum_add_distrib, Pi.single_apply, sum_ite_eq', mem_univ,
      if_true] at h
    omega

variable [DecidableEq I] [Algebra ℚ k] {D : CartanDatum I} {d : I → kˣ}

/-- Monomials in the elements of the fundamental weights multiply by adding exponents. -/
theorem fundamentalMonomial_add (m l : I → ℕ) :
    fundamentalMonomial D d (m + l) = fundamentalMonomial D d m * fundamentalMonomial D d l := by
  simp only [fundamentalMonomial]
  refine (Finset.noncommProd_congr rfl (g := (fun j ↦ fundamentalH D d j ^ m j) *
      fun j ↦ fundamentalH D d j ^ l j) (fun i _ ↦ ?_) _).trans
    (Finset.noncommProd_mul_distrib (fun j ↦ fundamentalH D d j ^ m j)
      (fun j ↦ fundamentalH D d j ^ l j) _ _ fun i _ j _ _ ↦ (commute_sum_H D d _ _).pow_pow _ _)
  simp only [Pi.add_apply, Pi.mul_apply, pow_add]

theorem fundamentalMonomial_zero : fundamentalMonomial D d 0 = 1 := by
  simp [fundamentalMonomial,
    Finset.noncommProd_eq_pow_card _ _ _ (1 : FormalQuantumGroup D.a d)]

theorem fundamentalMonomial_single (i : I) :
    fundamentalMonomial D d (Pi.single i 1) = fundamentalH D d i := by
  rw [fundamentalMonomial]
  refine (Finset.mul_noncommProd_erase univ (mem_univ i) _ _).symm.trans ?_
  refine (congrArg _ (Finset.noncommProd_eq_pow_card _ _ _ 1 fun j hj ↦ ?_)).trans ?_
  · simp [Pi.single_eq_of_ne (mem_erase.1 hj).1]
  · simp

omit [DecidableEq I] in
theorem cartanMonomial_single [DecidableEq I] (i : I) :
    cartanMonomial D.a d (Pi.single i 1) = (d i : k) • H D.a d i := by
  rw [cartanMonomial]
  refine (Finset.mul_noncommProd_erase univ (mem_univ i) _ _).symm.trans ?_
  refine (congrArg _ (Finset.noncommProd_eq_pow_card _ _ _ 1 fun j hj ↦ ?_)).trans ?_
  · simp [Pi.single_eq_of_ne (mem_erase.1 hj).1]
  · simp

/-- Each `H_j` is linear in the elements of the fundamental weights. -/
theorem H_mem_degreeSpan (h : IsUnit (gramMatrix D.a d).det) (j : I) :
    H D.a d j ∈ degreeSpan k (fundamentalMonomial D d) 1 := by
  have hj : H D.a d j = ∑ i, gramMatrix D.a d j i • fundamentalH D d i := by
    simp only [fundamentalH, smul_sum, smul_smul]
    rw [sum_comm]
    simp_rw [← sum_smul, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ h, Matrix.one_apply,
      ite_smul, one_smul, zero_smul]
    simp
  rw [hj]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  rw [← fundamentalMonomial_single]
  exact mem_degreeSpan_self _ (by simp [Pi.single_apply])

/-- The monomials in the `H_{α_j}` are combinations of the monomials in the elements of the
fundamental weights of no larger degree. -/
theorem cartanMonomial_mem_degreeSpan (h : IsUnit (gramMatrix D.a d).det) (κ : I → ℕ) :
    cartanMonomial D.a d κ ∈ degreeSpan k (fundamentalMonomial D d) (∑ i, κ i) :=
  monomial_mem_degreeSpan fundamentalMonomial_add fundamentalMonomial_zero cartanMonomial_add
    (cartanMonomial_zero D.a) (fun i ↦ cartanMonomial_single (D := D) (d := d) i ▸
      Submodule.smul_mem _ _ (H_mem_degreeSpan h i)) κ

/-- The monomials in the elements of the fundamental weights are combinations of the monomials in
the `H_{α_j}` of no larger degree. -/
theorem fundamentalMonomial_mem_degreeSpan (κ : I → ℕ) :
    fundamentalMonomial D d κ ∈ degreeSpan k (cartanMonomial D.a d) (∑ i, κ i) := by
  refine monomial_mem_degreeSpan cartanMonomial_add (cartanMonomial_zero D.a)
    fundamentalMonomial_add fundamentalMonomial_zero (fun i ↦ ?_) κ
  rw [fundamentalMonomial_single, fundamentalH]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [show H D.a d j = ((d j)⁻¹ : kˣ) • ((d j : k) • H D.a d j) by
    rw [Units.smul_def, smul_smul, Units.inv_mul, one_smul], Units.smul_def, smul_smul,
    ← cartanMonomial_single]
  exact Submodule.smul_mem _ _ (mem_degreeSpan_self _ (by simp [Pi.single_apply]))

end Canon.FormalQuantumGroup

end
