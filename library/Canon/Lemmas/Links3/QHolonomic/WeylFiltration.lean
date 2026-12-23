import Canon.Published3.QHolonomic.WeylFiltration
import Canon.Lemmas.QHolonomic.Glue

/-!
# Monomials of the `q`-Weyl algebra

Products and the action of the monomials `Q ^ a * E ^ b` of the `q`-Weyl algebra, and two
consequences: the monomials form a basis, and the monomials of total degree at most `m` span the
step `F_m` of the filtration by total degree.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace Published3.QWeyl

open QHolonomic QHolonomic.QWeylAlgebra

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

section CommutingPowers

variable {A : Type*} [Monoid A] (x : ι → A) (hx : ∀ i j, Commute (x i) (x j))

/-- Products of powers of commuting elements multiply by adding the exponents. -/
theorem noncommProd_pow_add (a b : ι → ℕ) :
    Finset.univ.noncommProd (fun i => x i ^ (a + b) i) (pairwise_commute_pow hx (a + b)) =
      Finset.univ.noncommProd (fun i => x i ^ a i) (pairwise_commute_pow hx a) *
        Finset.univ.noncommProd (fun i => x i ^ b i) (pairwise_commute_pow hx b) := by
  rw [← Finset.noncommProd_mul_distrib _ _ _ _ fun i _ j _ _ => (hx i j).pow_pow _ _]
  exact Finset.noncommProd_congr rfl (fun i _ => pow_add _ _ _) _

/-- A product of powers of commuting elements with a single nonzero exponent is one power. -/
theorem noncommProd_pow_single [DecidableEq ι] (i : ι) (k : ℕ) :
    Finset.univ.noncommProd (fun j => x j ^ (Pi.single i k : ι → ℕ) j)
        (pairwise_commute_pow hx (Pi.single i k)) = x i ^ k := by
  have hcomm := (pairwise_commute_pow hx (Pi.single i k)).mono
    (Finset.coe_subset.2 (Finset.erase_subset i Finset.univ))
  have h1 : (Finset.univ.erase i).noncommProd
      (fun j => x j ^ (Pi.single i k : ι → ℕ) j) hcomm = 1 := by
    rw [Finset.noncommProd_eq_pow_card _ _ _ 1, one_pow]
    intro j hj
    rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), pow_zero]
  rw [← Finset.mul_noncommProd_erase _ (Finset.mem_univ i) _ _ hcomm, h1, Pi.single_eq_same,
    mul_one]

end CommutingPowers

variable (q : R)

/-- The product `Q ^ a` with exponent zero is `1`. -/
@[simp] theorem powQ_zero : powQ q (0 : ι → ℕ) = 1 := by
  rw [powQ, Finset.noncommProd_eq_pow_card _ _ _ 1, one_pow]
  exact fun i _ => pow_zero _

/-- The product `E ^ b` with exponent zero is `1`. -/
@[simp] theorem powE_zero : powE q (0 : ι → ℕ) = 1 := by
  rw [powE, Finset.noncommProd_eq_pow_card _ _ _ 1, one_pow]
  exact fun i _ => pow_zero _

theorem powQ_add (a b : ι → ℕ) : powQ q (a + b) = powQ q a * powQ q b :=
  noncommProd_pow_add (Q q) Q_mul_Q a b

theorem powE_add (a b : ι → ℕ) : powE q (a + b) = powE q a * powE q b :=
  noncommProd_pow_add (E q) E_mul_E a b

section

variable [DecidableEq ι]

theorem powQ_single (i : ι) (k : ℕ) : powQ q (Pi.single i k) = Q q i ^ k :=
  noncommProd_pow_single (Q q) Q_mul_Q i k

theorem powE_single (i : ι) (k : ℕ) : powE q (Pi.single i k) = E q i ^ k :=
  noncommProd_pow_single (E q) E_mul_E i k

/-- Left multiplication by `Q i` raises the exponent of `Q i` in a monomial. -/
theorem Q_mul_monomial (i : ι) (a b : ι → ℕ) :
    Q q i * monomial q a b = monomial q (a + Pi.single i 1) b := by
  rw [monomial, monomial, ← mul_assoc, add_comm a, powQ_add, powQ_single, pow_one]

/-- The generator `E i` moves past `Q ^ a` at the cost of the factor `q ^ a i`. -/
theorem E_mul_powQ (i : ι) (a : ι → ℕ) : E q i * powQ q a = q ^ a i • (powQ q a * E q i) := by
  have h1 : powQ q a = Q q i ^ a i * powQ q (a - Pi.single i (a i)) := by
    rw [← powQ_single, ← powQ_add]
    congr 1
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  have h2 : Commute (E q i) (powQ q (a - Pi.single i (a i))) := by
    refine Finset.noncommProd_commute _ _ _ _ fun j _ => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp
    · exact Commute.pow_right (Q_mul_E hj).symm _
  rw [h1, ← mul_assoc, E_mul_Q_pow, smul_mul_assoc, mul_assoc, h2.eq, mul_assoc]

/-- Left multiplication by `E i` raises the exponent of `E i` in a monomial and multiplies by
`q ^ a i`. -/
theorem E_mul_monomial (i : ι) (a b : ι → ℕ) :
    E q i * monomial q a b = q ^ a i • monomial q a (b + Pi.single i 1) := by
  rw [monomial, monomial, ← mul_assoc, E_mul_powQ, smul_mul_assoc, add_comm b, powE_add,
    powE_single, pow_one, mul_assoc]

/-- A product of `m` generators is a multiple of a monomial of total degree `m`. -/
theorem exists_listProd_eq_smul_monomial (l : List (ι ⊕ ι)) :
    ∃ (c : R) (a b : ι → ℕ), ∑ i, a i + ∑ i, b i = l.length ∧
      (l.map (Sum.elim (Q q) (E q))).prod = c • monomial q a b := by
  induction l with
  | nil => exact ⟨1, 0, 0, by simp, by simp [monomial]⟩
  | cons x l ih =>
    obtain ⟨c, a, b, hab, h⟩ := ih
    rcases x with i | i
    · refine ⟨c, a + Pi.single i 1, b, ?_, ?_⟩
      · simp [Finset.sum_add_distrib, ← hab]
        ring
      · rw [List.map_cons, List.prod_cons, h, Sum.elim_inl, mul_smul_comm, Q_mul_monomial]
    · refine ⟨c * q ^ a i, a, b + Pi.single i 1, ?_, ?_⟩
      · simp [Finset.sum_add_distrib, ← hab]
        ring
      · rw [List.map_cons, List.prod_cons, h, Sum.elim_inr, mul_smul_comm, E_mul_monomial,
          smul_smul]

end

theorem powQ_mem_degreeLE (a : ι → ℕ) : powQ q a ∈ degreeLE q ι (∑ i, a i) := by
  classical
  have h1 : a = ∑ i, Pi.single i (a i) := (Finset.univ_sum_single a).symm
  have key : ∀ s : Finset ι, powQ q (∑ i ∈ s, Pi.single i (a i)) ∈ degreeLE q ι (∑ i ∈ s, a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact Submodule.subset_span ⟨[], by simp, by simp⟩
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, powQ_add, powQ_single]
      refine mul_mem_degreeLE ?_ ih
      have h := Q_pow_mul_E_pow_mem_degreeLE (q := q) i (a i) 0
      rwa [pow_zero, mul_one, add_zero] at h
  have h2 := key Finset.univ
  rwa [← h1] at h2

theorem powE_mem_degreeLE (b : ι → ℕ) : powE q b ∈ degreeLE q ι (∑ i, b i) := by
  classical
  have h1 : b = ∑ i, Pi.single i (b i) := (Finset.univ_sum_single b).symm
  have key : ∀ s : Finset ι, powE q (∑ i ∈ s, Pi.single i (b i)) ∈ degreeLE q ι (∑ i ∈ s, b i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact Submodule.subset_span ⟨[], by simp, by simp⟩
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, powE_add, powE_single]
      refine mul_mem_degreeLE ?_ ih
      have h := Q_pow_mul_E_pow_mem_degreeLE (q := q) i 0 (b i)
      rwa [pow_zero, one_mul, zero_add] at h
  have h2 := key Finset.univ
  rwa [← h1] at h2

/-- The step `F_m` of the filtration is spanned by the monomials of total degree at most `m`. -/
theorem filtration_eq_span_monomial (m : ℕ) : filtration q ι m =
    Submodule.span R {x | ∃ a b : ι → ℕ, ∑ i, a i + ∑ i, b i ≤ m ∧ x = monomial q a b} := by
  classical
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨l, hl, rfl⟩
    obtain ⟨c, a, b, hab, h⟩ := exists_listProd_eq_smul_monomial q l
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, b, hab.le.trans hl, rfl⟩)
  · rintro _ ⟨a, b, hab, rfl⟩
    exact degreeLE_mono hab (mul_mem_degreeLE (powQ_mem_degreeLE q a) (powE_mem_degreeLE q b))

/-- The monomials span the `q`-Weyl algebra. -/
theorem span_range_monomial :
    Submodule.span R (Set.range fun p : (ι → ℕ) × (ι → ℕ) => monomial q p.1 p.2) = ⊤ := by
  classical
  set S := Submodule.span R (Set.range fun p : (ι → ℕ) × (ι → ℕ) => monomial q p.1 p.2) with hS
  have key : ∀ P : QHolonomic.QWeylAlgebra R q ι, ∀ x ∈ S, P * x ∈ S := by
    intro P
    induction P using QWeylAlgebra.induction with
    | h_alg r =>
      intro x hx
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact S.smul_mem r hx
    | hQ i =>
      intro x hx
      have hle : S ≤ S.comap (LinearMap.mulLeft R (Q q i)) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨p, rfl⟩
        simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, Q_mul_monomial]
        exact Submodule.subset_span ⟨(p.1 + Pi.single i 1, p.2), rfl⟩
      exact hle hx
    | hE i =>
      intro x hx
      have hle : S ≤ S.comap (LinearMap.mulLeft R (E q i)) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨p, rfl⟩
        simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, E_mul_monomial]
        exact S.smul_mem _ (Submodule.subset_span ⟨(p.1, p.2 + Pi.single i 1), rfl⟩)
      exact hle hx
    | h_add x y hx hy =>
      intro z hz
      rw [add_mul]
      exact S.add_mem (hx z hz) (hy z hz)
    | h_mul x y hx hy =>
      intro z hz
      rw [mul_assoc]
      exact hx _ (hy z hz)
  refine eq_top_iff.2 fun P _ => ?_
  have h1 := key P 1 (Submodule.subset_span ⟨(0, 0), by simp [monomial]⟩)
  rwa [mul_one] at h1

section Representation

variable [DecidableEq ι]

/-- The operator on the free module on the pairs of exponent vectors that raises the exponent of
`Q i` by one: the left multiplication by `Q i` on the monomials. -/
def monomialQ (R : Type*) [CommRing R] (i : ι) : Module.End R ((ι → ℕ) × (ι → ℕ) →₀ R) :=
  Finsupp.lmapDomain R R fun p => (p.1 + Pi.single i 1, p.2)

/-- The operator on the free module on the pairs of exponent vectors that raises the exponent of
`E i` by one and multiplies by `q ^ a i`: the left multiplication by `E i` on the monomials. -/
def monomialE (i : ι) : Module.End R ((ι → ℕ) × (ι → ℕ) →₀ R) :=
  Finsupp.linearCombination R fun p => Finsupp.single (p.1, p.2 + Pi.single i 1) (q ^ p.1 i)

omit [Fintype ι] in
theorem monomialQ_single (i : ι) (p : (ι → ℕ) × (ι → ℕ)) (c : R) :
    monomialQ R i (Finsupp.single p c) = Finsupp.single (p.1 + Pi.single i 1, p.2) c := by
  simp [monomialQ]

omit [Fintype ι] in
theorem monomialE_single (i : ι) (p : (ι → ℕ) × (ι → ℕ)) (c : R) :
    monomialE q i (Finsupp.single p c) =
      Finsupp.single (p.1, p.2 + Pi.single i 1) (c * q ^ p.1 i) := by
  simp [monomialE, Finsupp.linearCombination_single]

/-- The representation of the `q`-Weyl algebra on the free module on the pairs of exponent vectors
in which the generators act as by left multiplication on the monomials. -/
def monomialRep : QHolonomic.QWeylAlgebra R q ι →ₐ[R] Module.End R ((ι → ℕ) × (ι → ℕ) →₀ R) :=
  lift (Sum.elim (monomialQ R) (monomialE q)) (lift_eq_of_rel _ _
    (fun i => Finsupp.lhom_ext fun p c => by
      simp only [Module.End.mul_apply, LinearMap.smul_apply, monomialQ_single, monomialE_single,
        Finsupp.smul_single, smul_eq_mul, Pi.add_apply, Pi.single_eq_same]
      congr 1
      ring)
    (fun i j hij => Finsupp.lhom_ext fun p c => by
      simp only [Module.End.mul_apply, monomialQ_single, monomialE_single, Pi.add_apply,
        Pi.single_eq_of_ne hij.symm, add_zero])
    (fun i j => Finsupp.lhom_ext fun p c => by
      simp only [Module.End.mul_apply, monomialQ_single, add_right_comm])
    (fun i j => Finsupp.lhom_ext fun p c => by
      simp only [Module.End.mul_apply, monomialE_single, add_right_comm, mul_right_comm]))

omit [Fintype ι] in
theorem monomialRep_Q (i : ι) : monomialRep q (Q q i) = monomialQ R i := by
  rw [monomialRep, lift_Q]
  rfl

omit [Fintype ι] in
theorem monomialRep_E (i : ι) : monomialRep q (E q i) = monomialE q i := by
  rw [monomialRep, lift_E]
  rfl

omit [Fintype ι] in
theorem monomialQ_pow_single (i : ι) (k : ℕ) (p : (ι → ℕ) × (ι → ℕ)) (c : R) :
    (monomialQ R i ^ k) (Finsupp.single p c) = Finsupp.single (p.1 + Pi.single i k, p.2) c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, monomialQ_single, add_assoc, ← Pi.single_add]

omit [Fintype ι] in
theorem monomialE_pow_single (i : ι) (k : ℕ) (b : ι → ℕ) (c : R) :
    (monomialE q i ^ k) (Finsupp.single (0, b) c) = Finsupp.single (0, b + Pi.single i k) c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, monomialE_single, add_assoc, ← Pi.single_add]
    simp

/-- The monomial `Q ^ a * E ^ b` sends the basis vector of index `(0, 0)` to the one of index
`(a, b)`. -/
theorem monomialRep_monomial (a b : ι → ℕ) :
    monomialRep q (monomial q a b) (Finsupp.single (0, 0) 1) = Finsupp.single (a, b) 1 := by
  have hQ : ∀ (s : Finset ι) (p : (ι → ℕ) × (ι → ℕ)),
      monomialRep q (powQ q (∑ i ∈ s, Pi.single i (a i))) (Finsupp.single p 1) =
        Finsupp.single (p.1 + ∑ i ∈ s, Pi.single i (a i), p.2) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      intro p
      rw [Finset.sum_insert hi, powQ_add, powQ_single, map_mul, Module.End.mul_apply, ih, map_pow,
        monomialRep_Q, monomialQ_pow_single, add_assoc, add_comm (∑ i ∈ s, _)]
  have hE : ∀ s : Finset ι,
      monomialRep q (powE q (∑ i ∈ s, Pi.single i (b i))) (Finsupp.single (0, 0) 1) =
        Finsupp.single (0, ∑ i ∈ s, Pi.single i (b i)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, powE_add, powE_single, map_mul, Module.End.mul_apply, ih, map_pow,
        monomialRep_E, monomialE_pow_single, add_comm (∑ i ∈ s, _)]
  have h1 := hE Finset.univ
  have h2 := hQ Finset.univ (0, b)
  rw [Finset.univ_sum_single] at h1 h2
  rw [monomial, map_mul, Module.End.mul_apply, h1, h2, zero_add]

end Representation

/-- The monomials are linearly independent, over every commutative ring and for every `q`. -/
theorem linearIndependent_monomial :
    LinearIndependent R fun p : (ι → ℕ) × (ι → ℕ) => monomial q p.1 p.2 := by
  classical
  have h : LinearIndependent R fun p : (ι → ℕ) × (ι → ℕ) =>
      (Finsupp.single p 1 : (ι → ℕ) × (ι → ℕ) →₀ R) := by
    have h0 := (Finsupp.basisSingleOne (R := R) (ι := (ι → ℕ) × (ι → ℕ))).linearIndependent
    rwa [Finsupp.coe_basisSingleOne] at h0
  refine LinearIndependent.of_comp
    ((LinearMap.applyₗ (Finsupp.single ((0, 0) : (ι → ℕ) × (ι → ℕ)) (1 : R))).comp
      (monomialRep q).toLinearMap) ?_
  convert h using 1
  funext p
  exact monomialRep_monomial q p.1 p.2

section Action

variable [DecidableEq ι] {M : Type*} [AddCommMonoid M] [Module R M]

/-- The monomial `Q ^ a * E ^ b` sends a discrete function `f` to `n ↦ q ^ (a ⬝ n) • f (n + b)`. -/
theorem toEnd_monomial_apply (a b : ι → ℕ) (f : (ι → ℕ) → M) (n : ι → ℕ) :
    toEnd M q (monomial q a b) f n = q ^ (∑ i, a i * n i) • f (n + b) := by
  have hQ : ∀ (s : Finset ι) (g : (ι → ℕ) → M),
      toEnd M q (powQ q (∑ i ∈ s, Pi.single i (a i))) g n = q ^ (∑ i ∈ s, a i * n i) • g n := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      intro g
      rw [Finset.sum_insert hi, powQ_add, powQ_single, map_mul, Module.End.mul_apply,
        toEnd_Q_pow_apply, ih, Finset.sum_insert hi, pow_add, smul_smul]
  have hE : ∀ (s : Finset ι) (m : ι → ℕ),
      toEnd M q (powE q (∑ i ∈ s, Pi.single i (b i))) f m =
        f (m + ∑ i ∈ s, Pi.single i (b i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      intro m
      rw [Finset.sum_insert hi, powE_add, powE_single, map_mul, Module.End.mul_apply,
        toEnd_E_pow_apply, ih, add_assoc]
  have h1 := hE Finset.univ n
  have h2 := hQ Finset.univ (toEnd M q (powE q b) f)
  rw [Finset.univ_sum_single] at h1 h2
  rw [monomial, map_mul, Module.End.mul_apply, h2, h1]

/-- The operator `p(Q) * E ^ b` sends a discrete function `f` to the function
`n ↦ p(q ^ n₁, …, q ^ n_r) • f (n + b)`. -/
theorem toEnd_term_apply (p : MvPolynomial ι R) (b : ι → ℕ) (f : (ι → ℕ) → M) (n : ι → ℕ) :
    toEnd M q (term q p b) f n = MvPolynomial.eval (fun i => q ^ n i) p • f (n + b) := by
  rw [term, map_sum, LinearMap.sum_apply, Finset.sum_apply, MvPolynomial.eval_eq', Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, LinearMap.smul_apply, Pi.smul_apply, toEnd_monomial_apply, smul_smul]
  simp_rw [← pow_mul, mul_comm (n _), Finset.prod_pow_eq_pow_sum]

end Action

end Published3.QWeyl

end
