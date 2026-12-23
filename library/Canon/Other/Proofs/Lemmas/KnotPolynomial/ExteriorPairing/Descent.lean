import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.Operators
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Recurrence.Division
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Recurrences from the rank of the module of an exterior

If the target of the collar of a knot exterior has rank at most `d` over the polynomials in the
meridian and the pairing with the coloured knot factors through it, then some nonzero operator of
degree at most `d` in `L` annihilates the coloured sequence: the combinations of the parallels
`(k, 0)` and `(k, 1)` that isolate `L ^ k` are dependent over the polynomials in `M` for
`k = 0, …, d`.

## Main results

* `Canon.KnotPolynomial.exists_relation`
* `Canon.KnotPolynomial.act_sum_isolatedCoeff`
* `Canon.KnotPolynomial.exists_annihilator`
* `Canon.KnotPolynomial.natDegree_le_of_rank`
-/

noncomputable section

open Polynomial LaurentPolynomial Canon.Skein Canon.Skein.Torus Canon.QuantumTorus

namespace Canon.KnotPolynomial

/-- In a module that is, up to torsion, spanned by `d` elements, any `d + 1` pairs satisfy a
relation with coefficients `a + b M`, where `M ^ 2 = -x M - 1`. -/
theorem exists_relation {K S : Type*} [CommRing K] [IsDomain K] [AddCommGroup S] [Module K S]
    {d : ℕ} (g : (Fin d → K) →ₗ[K] S) (hg : ∀ s, ∃ c : K, c ≠ 0 ∧ c • s ∈ LinearMap.range g)
    (x : K) (p q : Fin (d + 1) → S) :
    ∃ a b : Fin (d + 1) → K, (a ≠ 0 ∨ b ≠ 0) ∧
      ∑ k, (a k • p k - b k • q k) = 0 ∧
      ∑ k, (a k • q k + b k • (p k - x • q k)) = 0 := by
  have hg₂ : ∀ s : S × S, ∃ (c : K) (w : (Fin d → K) × (Fin d → K)),
      c ≠ 0 ∧ g.prodMap g w = c • s := by
    intro s
    obtain ⟨c₁, hc₁, w₁, h₁⟩ := hg s.1
    obtain ⟨c₂, hc₂, w₂, h₂⟩ := hg s.2
    refine ⟨c₁ * c₂, (c₂ • w₁, c₁ • w₂), mul_ne_zero hc₁ hc₂, ?_⟩
    simp [h₁, h₂, Prod.ext_iff, smul_smul, mul_comm]
  choose c w hc hw using hg₂
  let v : Fin (d + 1) ⊕ Fin (d + 1) → S × S :=
    Sum.elim (fun k => (p k, q k)) fun k => (-q k, p k - x • q k)
  have hdep : ¬ LinearIndependent K fun i => w (v i) := fun h => by
    have := h.fintype_card_le_finrank
    simp [Module.finrank_prod] at this
    omega
  obtain ⟨r, hr, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hdep
  refine ⟨fun k => r (.inl k) * c (v (.inl k)), fun k => r (.inr k) * c (v (.inr k)), ?_, ?_⟩
  · rcases i with k | k
    · exact .inl fun h => mul_ne_zero hi (hc _) (congrFun h k)
    · exact .inr fun h => mul_ne_zero hi (hc _) (congrFun h k)
  · have h : g.prodMap g (∑ i, r i • w (v i)) = 0 := by rw [hr, map_zero]
    rw [map_sum] at h
    simp only [map_smul, hw] at h
    simp only [Fintype.sum_sum_type, smul_smul, v, Sum.elim_inl, Sum.elim_inr] at h
    rw [← Finset.sum_add_distrib] at h
    refine ⟨?_, ?_⟩
    · simpa [v, Prod.fst_sum, sub_eq_add_neg] using congrArg Prod.fst h
    · simpa [v, Prod.snd_sum] using congrArg Prod.snd h

variable {R : Type*} [CommRing R]

/-- The eigenvalue of the meridian as a Laurent polynomial in `M`. -/
def meridianValue (R : Type*) [CommRing R] : R[T;T⁻¹] := -(T 1 + T (-1))

/-- The eigenvalue of the meridian is transcendental. -/
lemma aeval_meridianValue_injective [IsDomain R] :
    Function.Injective (Polynomial.aeval (meridianValue R) : R[X] → R[T;T⁻¹]) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  by_contra hne
  let P : R[X] := ∑ i ∈ Finset.range (c.natDegree + 1),
    Polynomial.C (c.coeff i) * (-(Polynomial.X ^ 2 + 1)) ^ i * Polynomial.X ^ (c.natDegree - i)
  have hP : toLaurent P = T (c.natDegree : ℤ) * Polynomial.aeval (meridianValue R) c := by
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
    simp only [P, map_sum, map_mul, map_pow, map_neg, map_add, map_one, toLaurent_C, toLaurent_X,
      Algebra.smul_def, LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    have e : (-(T 1 ^ 2 + 1) : R[T;T⁻¹]) = T 1 * meridianValue R := by
      rw [meridianValue, mul_neg, mul_add, ← T_add, ← T_add, add_neg_cancel, T_zero, T_pow]
      norm_num
    have e' : (T (c.natDegree : ℤ) : R[T;T⁻¹]) = T 1 ^ i * T 1 ^ (c.natDegree - i) := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), T_pow,
        mul_one]
    rw [e, e', mul_pow]
    ring
  rw [hc, mul_zero, Polynomial.toLaurent_eq_zero] at hP
  apply hne
  have h₀ := congrArg (Polynomial.eval 0) hP
  simp only [P, Polynomial.eval_finsetSum, eval_mul, eval_pow, eval_neg, eval_add, eval_X,
    eval_one, eval_C, eval_zero] at h₀
  rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => ?_] at h₀
  · simpa using h₀
  · rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)), mul_zero]

/-- A combination `a + M b` of two functions of the meridian vanishes only trivially. -/
lemma eq_zero_of_aeval_meridianValue [IsDomain R] {a b : R[X]}
    (h : Polynomial.aeval (meridianValue R) a + T 1 * Polynomial.aeval (meridianValue R) b = 0) :
    a = 0 ∧ b = 0 := by
  have hinv : ∀ c : R[X], invert (Polynomial.aeval (meridianValue R) c) =
      Polynomial.aeval (meridianValue R) c := fun c => by
    rw [← Polynomial.aeval_algHom_apply (invert (R := R))]
    simp [meridianValue, add_comm]
  have h' := congrArg invert h
  rw [map_add, map_mul, hinv, hinv, invert_T, map_zero] at h'
  have hT : (T 1 - T (-1) : R[T;T⁻¹]) ≠ 0 := sub_ne_zero.2 fun e => by
    have := congrArg (fun f : R[T;T⁻¹] => f.coeff 1) e
    simp only [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at this
    norm_num at this
  have hb : Polynomial.aeval (meridianValue R) b = 0 :=
    (mul_eq_zero.1 (by linear_combination h - h' :
      (T 1 - T (-1)) * Polynomial.aeval (meridianValue R) b = 0)).resolve_left hT
  rw [hb, mul_zero, add_zero] at h
  exact ⟨aeval_meridianValue_injective (by rw [h, map_zero]),
    aeval_meridianValue_injective (by rw [hb, map_zero])⟩

variable [IsDomain R] {A : Rˣ}
  {S : Type*} [AddCommGroup S] [Module R S] [Module R[X] S] [IsScalarTower R R[X] S]
  {Φ : SkeinAlgebra Torus.orientation R A →ₗ[R] ℤ → R}
  {θ : SkeinAlgebra Torus.orientation R A →ₗ[R] S} {Ψ : S →ₗ[R] ℤ → R}

omit [IsDomain R] in
/-- A polynomial in the meridian multiplies a paired sequence by its value at the eigenvalue. -/
lemma pairing_smul
    (hΨX : ∀ s n, Ψ ((Polynomial.X : R[X]) • s) n =
      -(((A ^ (2 * n) : Rˣ) : R) + ((A ^ (-(2 * n)) : Rˣ) : R)) * Ψ s n)
    (c : R[X]) (s : S) (n : ℤ) :
    Ψ (c • s) n =
      c.eval (-(((A ^ (2 * n) : Rˣ) : R) + ((A ^ (-(2 * n)) : Rˣ) : R))) * Ψ s n := by
  induction c using Polynomial.induction_on generalizing s with
  | C r => rw [← Polynomial.algebraMap_eq, algebraMap_smul, map_smul, Pi.smul_apply, smul_eq_mul,
      Polynomial.algebraMap_eq, Polynomial.eval_C]
  | add p q hp hq => rw [add_smul, map_add, Pi.add_apply, hp, hq, Polynomial.eval_add, add_mul]
  | monomial m r h =>
    rw [pow_succ, ← mul_assoc, mul_smul, h, hΨX, eval_mul_X]
    ring

/-- The coefficient of `L ^ k` isolated by `a` times the parallel `(k, 0)` and `b` times the
parallel `(k, 1)`. -/
def isolatedCoeff (a b : R[X]) (k : ℤ) : R[T;T⁻¹] :=
  LaurentPolynomial.C (((-1 : Rˣ) ^ k : Rˣ) : R) * (1 - T 2) *
    (Polynomial.aeval (meridianValue R) a + T 1 * Polynomial.aeval (meridianValue R) b)

/-- The isolated coefficient vanishes only if both factors do. -/
lemma eq_zero_of_isolatedCoeff_eq_zero {a b : R[X]} {k : ℤ} (h : isolatedCoeff a b k = 0) :
    a = 0 ∧ b = 0 := by
  have h1 : ((1 : R[T;T⁻¹]) - T 2) ≠ 0 := sub_ne_zero.2 fun e => by
    have := congrArg (fun f : R[T;T⁻¹] => f.coeff 0) (T_zero.trans e)
    simp only [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at this
    norm_num at this
  rw [isolatedCoeff, mul_assoc, IsUnit.mul_right_eq_zero ((Units.isUnit _).map _)] at h
  exact eq_zero_of_aeval_meridianValue ((mul_eq_zero.1 h).resolve_left h1)

/-- A relation between the parallels `(k, 0)` and `(k, 1)` gives an operator that annihilates the
paired sequence, with the isolated coefficients. -/
theorem act_sum_isolatedCoeff (hΦ : IsPeripheralPairing Φ)
    (hA : (A : R) ^ 2 - (↑A⁻¹ : R) ^ 2 ≠ 0) (hθΨ : ∀ y, Ψ (θ y) = Φ y)
    (hΨX : ∀ s n, Ψ ((Polynomial.X : R[X]) • s) n =
      -(((A ^ (2 * n) : Rˣ) : R) + ((A ^ (-(2 * n)) : Rˣ) : R)) * Ψ s n)
    {ι : Type*} (t : Finset ι) (k : ι → ℤ) (a b : ι → R[X])
    (h₁ : ∑ i ∈ t, (a i • θ (threaded A (k i) 0) -
      b i • ((A ^ (-k i) : Rˣ) : R) • θ (threaded A (k i) 1)) = 0)
    (h₂ : ∑ i ∈ t, (a i • ((A ^ (-k i) : Rˣ) : R) • θ (threaded A (k i) 1) +
      b i • (θ (threaded A (k i) 0) -
        (Polynomial.X : R[X]) • ((A ^ (-k i) : Rˣ) : R) • θ (threaded A (k i) 1))) = 0) :
    act (A ^ 2) (∑ i ∈ t, term (A ^ 2) (isolatedCoeff (a i) (b i) (k i)) (k i)) (Φ 1) = 0 := by
  funext n
  have e₁ := congrArg (fun s => Ψ s n) h₁
  have e₂ := congrArg (fun s => Ψ s n) h₂
  simp only [map_sum, Finset.sum_apply, map_add, map_sub, Pi.add_apply, Pi.sub_apply,
    pairing_smul hΨX, map_zero, Pi.zero_apply, eval_X] at e₁ e₂
  have hA' : IsSMulRegular R ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) := fun y z h =>
    mul_left_cancel₀ hA h
  have heval : ∀ c : R[X],
      eval₂ (RingHom.id R) ((A ^ 2) ^ n) (Polynomial.aeval (meridianValue R) c) =
        c.eval (-(((A ^ (2 * n) : Rˣ) : R) + ((A ^ (-(2 * n)) : Rˣ) : R))) := fun c => by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
    simp only [meridianValue, map_neg, map_add, eval₂_T, ← zpow_mul]
    congr 1
    · exact RingHom.ext fun r => by simp
    · rw [← zpow_natCast A 2, ← zpow_mul, ← zpow_mul]
      push_cast
      ring_nf
  simp only [map_sum, LinearMap.sum_apply, Finset.sum_apply, act_term, smul_eq_mul,
    Pi.zero_apply]
  have e₃ := congrArg₂ (fun u v => u + ((A ^ (2 * n) : Rˣ) : R) * v) e₁ e₂
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, mul_zero, add_zero] at e₃
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) e₃
  rw [map_smul, Pi.smul_apply, smul_eq_mul, hθΨ, hθΨ, ← mul_one (threaded A (k i) 0),
    ← mul_one (threaded A (k i) 1), hΦ.apply_threaded_mul hA' (k i, 0),
    hΦ.apply_threaded_mul hA' (k i, 1), Vacuum.symm_apply, Vacuum.symm_apply]
  simp only [isolatedCoeff, map_mul, map_add, map_sub, map_one, heval, eval₂_T,
    LaurentPolynomial.eval₂_C, RingHom.id_apply, turned, Vacuum.factor, Prod.fst_neg, Prod.snd_neg]
  have hneg : ∀ m : ℤ, (-1 : Rˣ) ^ (-m) = (-1) ^ m := fun m => by
    rw [← inv_zpow', inv_neg, inv_one]
  have e₀ : ∀ m : ℤ, ((A ^ m : Rˣ) : R) * ((A ^ (-m) : Rˣ) : R) = 1 := fun m => by
    rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  rw [show (A ^ 2 : Rˣ) ^ n = A ^ (2 * n) by rw [← zpow_natCast, ← zpow_mul]; norm_num]
  simp only [zero_mul, mul_zero, neg_zero, zero_add, one_mul, neg_mul,
    mul_neg, mul_one, neg_neg, sub_eq_add_neg, zpow_ofNat, pow_one, pow_zero, zpow_add,
    hneg, Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val]
  have hw : ((A ^ (-k i) : Rˣ) : R) * ((A ^ k i : Rˣ) : R) = 1 := by
    rw [mul_comm, e₀]
  have huv := e₀ (2 * n)
  generalize hu : ((A ^ (2 * n) : Rˣ) : R) = u at huv ⊢
  generalize hv : ((A ^ (-(2 * n)) : Rˣ) : R) = v at huv ⊢
  generalize (a i).eval (-(u + v)) = α, (b i).eval (-(u + v)) = β,
    (((-1 : Rˣ) ^ k i : Rˣ) : R) = ε, Φ 1 (n + -k i) = y, Φ 1 (n + k i) = z
  linear_combination
    (-ε * (v * y + u * z) * (β - u * α - u * β * (u + v))) * hw +
      ε * (α * y + β * (u + v) * y + β * u * z) * huv

/-- If the module of the exterior is spanned, up to torsion over the polynomials in the meridian,
by `d` elements, some nonzero operator in the `L`-degrees `0, …, d` annihilates the sequence. -/
theorem exists_annihilator (hΦ : IsPeripheralPairing Φ)
    (hA : (A : R) ^ 2 - (↑A⁻¹ : R) ^ 2 ≠ 0) (hθΨ : ∀ y, Ψ (θ y) = Φ y)
    (hΨX : ∀ s n, Ψ ((Polynomial.X : R[X]) • s) n =
      -(((A ^ (2 * n) : Rˣ) : R) + ((A ^ (-(2 * n)) : Rˣ) : R)) * Ψ s n)
    {d : ℕ} (g : (Fin d → R[X]) →ₗ[R[X]] S)
    (hg : ∀ s, ∃ c : R[X], c ≠ 0 ∧ c • s ∈ LinearMap.range g) :
    ∃ P : Canon.QuantumTorus R (A ^ 2),
      P ≠ 0 ∧ InWindow (A ^ 2) (d + 1) P ∧ act (A ^ 2) P (Φ 1) = 0 := by
  classical
  obtain ⟨a, b, hab, h₁, h₂⟩ := exists_relation g hg Polynomial.X
    (fun k : Fin (d + 1) => θ (threaded A (k : ℕ) 0))
    (fun k : Fin (d + 1) => ((A ^ (-(k : ℕ) : ℤ) : Rˣ) : R) • θ (threaded A (k : ℕ) 1))
  let coef : Fin (d + 1) → R[T;T⁻¹] := fun k => isolatedCoeff (a k) (b k) (k : ℕ)
  let P : Canon.QuantumTorus R (A ^ 2) := ∑ k : Fin (d + 1), term (A ^ 2) (coef k) (k : ℕ)
  have hcoeff : ∀ g : QShift (A ^ 2) ℤ,
      P.coeff g = ∑ k : Fin (d + 1), if QShift.of (A ^ 2) ((k : ℕ) : ℤ) = g then coef k else 0 :=
          fun g => by
    simp only [P, term, ← SkewMonoidAlgebra.coeffAddEquiv_apply, map_sum,
      Finsupp.finsetSum_apply]
    simp [SkewMonoidAlgebra.coeffAddEquiv_apply, Finsupp.single_apply]
  have hact : act (A ^ 2) P (Φ 1) = 0 :=
    act_sum_isolatedCoeff hΦ hA hθΨ hΨX Finset.univ (fun k : Fin (d + 1) => ((k : ℕ) : ℤ)) a b
      h₁ h₂
  refine ⟨P, fun hP => ?_, fun g hgP => ?_, hact⟩
  · have hz : ∀ k, a k = 0 ∧ b k = 0 := fun k => by
      have h := hcoeff (QShift.of (A ^ 2) ((k : ℕ) : ℤ))
      rw [hP, Finset.sum_eq_single k (fun j _ hj => if_neg fun e => hj (Fin.ext (by
        simpa using congrArg QShift.exp e))) (by simp), if_pos rfl] at h
      exact eq_zero_of_isolatedCoeff_eq_zero (k := (k : ℕ)) (by simpa using h.symm)
    rcases hab with h | h
    · exact h (funext fun k => (hz k).1)
    · exact h (funext fun k => (hz k).2)
  · rw [hcoeff] at hgP
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hgP
    rw [ite_ne_right_iff] at hk
    rw [← hk.1, QShift.exp_of]
    have := k.2
    omega

/-- The degree in `L` of a recurrence polynomial is less than that of every window holding a
nonzero annihilator. -/
theorem natDegree_lt_of_annihilator {T : Type*} [CommRing T] {ι : T →+* R} {q : Rˣ} {f : ℤ → R}
    {α : T[X][X]} (h : IsRecurrencePolynomial ι q f α) {P : Canon.QuantumTorus R q} (hP : P ≠ 0)
    {e : ℕ} (hwin : InWindow q e P) (hann : act q P f = 0) :
    (α.map (Polynomial.mapRingHom ι)).natDegree < e := by
  by_contra hle
  refine hP (h.eq_zero_of_inWindow (fun x hx => ?_) hann)
  have := hwin x hx
  omega

/-- If the module of the exterior has rank at most `d` over the polynomials in the meridian, a
recurrence polynomial of the paired sequence has degree at most `d` in `L`. -/
theorem natDegree_le_of_rank (hΦ : IsPeripheralPairing Φ)
    (hA : (A : R) ^ 2 - (↑A⁻¹ : R) ^ 2 ≠ 0) (hθΨ : ∀ y, Ψ (θ y) = Φ y)
    (hΨX : ∀ s n, Ψ ((Polynomial.X : R[X]) • s) n =
      -(((A ^ (2 * n) : Rˣ) : R) + ((A ^ (-(2 * n)) : Rˣ) : R)) * Ψ s n)
    {d : ℕ} (g : (Fin d → R[X]) →ₗ[R[X]] S)
    (hg : ∀ s, ∃ c : R[X], c ≠ 0 ∧ c • s ∈ LinearMap.range g)
    {T : Type*} [CommRing T] {ι : T →+* R} (hι : Function.Injective ι) {α : T[X][X]}
    (hα : IsRecurrencePolynomial ι (A ^ 2) (Φ 1) α) : α.natDegree ≤ d := by
  obtain ⟨P, hP, hwin, hann⟩ := exists_annihilator hΦ hA hθΨ hΨX g hg
  have := natDegree_lt_of_annihilator hα hP hwin hann
  rw [Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ hι)] at this
  omega

end Canon.KnotPolynomial

end
