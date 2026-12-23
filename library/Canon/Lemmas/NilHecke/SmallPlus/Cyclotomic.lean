import Canon.Algebra.SmallQuantumGroup
import Canon.Lemmas.NilHecke.SmallPlus.Assembly
import Canon.Lemmas.NilHecke.SmallPlus.BalancedCount

/-!
# The ring `O_p` and the positive half of small quantum `sl₂`

The lemmas on rings where `Φ_p (q²) = 0` apply to `SmallQuantumRing p`: the unit `q` is a root
(`SmallQuantumRing.sum_q_sq`), the balanced factorials are those of the lemmas
(`qFactorial_eq_symFact`), the divided powers are a basis with the structure constants of
the quantum binomials and the comultiplication takes the displayed values on them
(`SmallQuantumPlus.comul_dividedPower`), respecting products up to the twist
(`SmallQuantumPlus.comul_dividedPower_mul_dividedPower`).
-/

noncomputable section

open Finset Polynomial
open scoped TensorProduct

namespace SmallQuantumRing

variable (p : ℕ)

/-- The unit `q` is the root. -/
theorem coe_q [NeZero p] : ((q p : (SmallQuantumRing p)ˣ) : SmallQuantumRing p) = root p :=
  rfl

/-- The unit `q` satisfies `∑ i < p, q^(2 i) = 0`. -/
theorem sum_q_sq [NeZero p] : ∑ i ∈ range p, ((q p : SmallQuantumRing p) ^ 2) ^ i = 0 := by
  rw [coe_q]
  let mk : ℤ[X] →+* SmallQuantumRing p := AdjoinRoot.mk _
  have h : mk (∑ i ∈ range p, (X : ℤ[X]) ^ (2 * i)) = 0 := AdjoinRoot.mk_self
  rw [map_sum] at h
  refine Eq.trans (sum_congr rfl fun i _ => ?_) h
  rw [map_pow, ← pow_mul]
  rfl

/-- For a prime `p` the ring is nontrivial: the polynomial has the value `p` at `1`. -/
theorem nontrivial [Fact p.Prime] : Nontrivial (SmallQuantumRing p) := by
  refine Ideal.Quotient.nontrivial_iff.2 fun h => ?_
  rw [Ideal.span_singleton_eq_top, Polynomial.isUnit_iff] at h
  obtain ⟨c, hc, hcX⟩ := h
  have h1 := congrArg (Polynomial.eval 1) hcX
  simp only [eval_C, eval_finsetSum, eval_pow, eval_X, one_pow, sum_const, card_range,
    nsmul_eq_mul, mul_one] at h1
  rw [h1, Int.isUnit_iff] at hc
  have := (Fact.out : p.Prime).two_le
  omega

end SmallQuantumRing

/-- The balanced factorials in the two forms. -/
theorem qFactorial_eq_symFact {R : Type*} [CommRing R] (v : Rˣ) (n : ℕ) :
    QuantumGroup.qFactorial v n = NilHecke.SmallPlus.symFact v n := by
  refine prod_congr rfl fun j _ => ?_
  rw [QuantumGroup.qInt, NilHecke.SmallPlus.symInt, show ((j : ℤ) + 1).natAbs = j + 1 by omega,
    Int.sign_eq_one_of_pos (by omega), Int.cast_one, one_mul]

namespace SmallQuantumPlus

open NilHecke.SmallPlus

variable (p : ℕ) [NeZero p]

/-- The divided powers are those of the lemmas. -/
theorem dividedPower_eq (n : ℕ) :
    dividedPower p n = NilHecke.SmallPlus.dividedPower (SmallQuantumRing.q p)
      (gen p) n := by
  rw [dividedPower, NilHecke.SmallPlus.dividedPower, qFactorial_eq_symFact]

omit [NeZero p] in
/-- The generator is nilpotent of order `p`. -/
theorem root_pow_eq_zero :
    gen p ^ p = 0 := by
  let mk : (SmallQuantumRing p)[X] →+* SmallQuantumPlus p := AdjoinRoot.mk _
  exact (map_pow mk X p).symm.trans AdjoinRoot.mk_self

variable [Fact p.Prime]

/-- The factorials `[n]!` with `n < p` are units. -/
theorem isUnit_symFact_q {n : ℕ} (hn : n < p) : IsUnit (symFact (SmallQuantumRing.q p) n) :=
  isUnit_symFact Fact.out (SmallQuantumRing.sum_q_sq p) hn

/-- Divided powers multiply by any `c` with `c [a]! [b]! = [a + b]!`. -/
theorem dividedPower_mul_dividedPower {a b : ℕ} {c : SmallQuantumRing p}
    (hc : c * symFact (SmallQuantumRing.q p) a * symFact (SmallQuantumRing.q p) b =
      symFact (SmallQuantumRing.q p) (a + b)) :
    dividedPower p a * dividedPower p b = c • dividedPower p (a + b) := by
  simp only [dividedPower_eq]
  exact dividedPower_mul Fact.out (SmallQuantumRing.sum_q_sq p) (root_pow_eq_zero p) hc

omit [Fact p.Prime] in
/-- The product of two divided powers of total degree at least `p` is zero. -/
theorem dividedPower_mul_dividedPower_eq_zero {a b : ℕ} (hab : p ≤ a + b) :
    dividedPower p a * dividedPower p b = 0 := by
  simp only [dividedPower_eq]
  exact dividedPower_mul_eq_zero (root_pow_eq_zero p) hab

/-- The comultiplication on a divided power. -/
theorem comul_dividedPower {r : ℕ} (hr : r < p) :
    comul p (dividedPower p r) = ∑ ab ∈ antidiagonal r,
      ((SmallQuantumRing.q p ^ (-((ab.1 * ab.2 : ℕ) : ℤ)) : (SmallQuantumRing p)ˣ) :
          SmallQuantumRing p) •
        (dividedPower p ab.1 ⊗ₜ[SmallQuantumRing p] dividedPower p ab.2) := by
  have := SmallQuantumRing.nontrivial p
  have hdim : (AdjoinRoot.powerBasis' (monic_X_pow (R := SmallQuantumRing p) p)).dim = p :=
    natDegree_X_pow p
  have hE : gen p ^ r = basis p ⟨r, hr.trans_eq hdim.symm⟩ :=
    ((AdjoinRoot.powerBasis' (monic_X_pow (R := SmallQuantumRing p) p)).basis_eq_pow
      ⟨r, hr.trans_eq hdim.symm⟩).symm
  rw [dividedPower, map_smul, hE, comul, Module.Basis.constr_basis, smul_smul,
    qFactorial_eq_symFact,
    Ring.inverse_mul_cancel _ (isUnit_symFact_q p hr), one_smul]

/-- The comultiplication respects products, for the product on tensors twisted by
`q ^ (-2 |x₂| |y₁|)`. -/
theorem comul_dividedPower_mul_dividedPower {r s : ℕ} (hr : r < p) (hs : s < p) :
    comul p (dividedPower p r * dividedPower p s) =
      ∑ i ∈ antidiagonal r, ∑ j ∈ antidiagonal s,
        ((SmallQuantumRing.q p ^ (-((i.1 * i.2 + j.1 * j.2 + 2 * i.2 * j.1 : ℕ) : ℤ)) :
            (SmallQuantumRing p)ˣ) : SmallQuantumRing p) •
          ((dividedPower p i.1 * dividedPower p j.1) ⊗ₜ[SmallQuantumRing p]
            (dividedPower p i.2 * dividedPower p j.2)) := by
  obtain ⟨u, hu⟩ := (isUnit_symFact_q p hr).mul (isUnit_symFact_q p hs)
  set c := symFact (SmallQuantumRing.q p) (r + s) * ((u⁻¹ : (SmallQuantumRing p)ˣ) :
    SmallQuantumRing p) with hc'
  have hc : c * symFact (SmallQuantumRing.q p) r * symFact (SmallQuantumRing.q p) s =
      symFact (SmallQuantumRing.q p) (r + s) := by
    rw [hc', mul_assoc, ← hu, Units.inv_mul_cancel_right]
  have h := sum_twisted_mul Fact.out (SmallQuantumRing.sum_q_sq p) (root_pow_eq_zero p) hr hs hc
  simp only [← dividedPower_eq] at h
  rw [dividedPower_mul_dividedPower p hc, map_smul]
  refine Eq.trans ?_ (h.symm.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_))
  · rcases Nat.lt_or_ge (r + s) p with hrs | hrs
    · rw [comul_dividedPower p hrs]
      push_cast
      rfl
    · rw [eq_zero_of_mul_symFact Fact.out (SmallQuantumRing.sum_q_sq p) hr hs hrs hc, zero_smul,
        zero_smul]
  · congr 1
    simp only [← Units.val_mul, ← zpow_add]
    congr 2
    push_cast
    ring

omit [NeZero p] [Fact p.Prime] in
/-- The basis vectors are the powers of the generator. -/
theorem basis_eq_pow (i : Fin (AdjoinRoot.powerBasis'
    (monic_X_pow (R := SmallQuantumRing p) p)).dim) : basis p i = gen p ^ (i : ℕ) :=
  (AdjoinRoot.powerBasis' (monic_X_pow (R := SmallQuantumRing p) p)).basis_eq_pow i

/-- Modules free on `P n` for `n < p` and zero afterwards add up to `u⁺`, with `P n` going to the
divided powers. -/
theorem exists_linearEquiv_family {K : ℕ → Type*} [∀ n, AddCommGroup (K n)]
    [∀ n, Module (SmallQuantumRing p) (K n)] (P : ∀ n, K n)
    (hfree : ∀ n < p, Function.Bijective fun c : SmallQuantumRing p => c • P n)
    (hzero : ∀ n, p ≤ n → Subsingleton (K n)) :
    ∃ e : (DirectSum ℕ K) ≃ₗ[SmallQuantumRing p] SmallQuantumPlus p,
      ∀ n < p, e (DirectSum.lof (SmallQuantumRing p) ℕ K n (P n)) = dividedPower p n := by
  have := SmallQuantumRing.nontrivial p
  obtain ⟨e, he⟩ := NilHecke.SmallPlus.exists_linearEquiv_family Fact.out
    (SmallQuantumRing.sum_q_sq p) P hfree hzero
  exact ⟨e, fun n hn => (he n hn).trans (dividedPower_eq p n).symm⟩

end SmallQuantumPlus
