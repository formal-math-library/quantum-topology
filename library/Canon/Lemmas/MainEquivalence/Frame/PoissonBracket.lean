import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GenericConnection
import Canon.Lemmas.MainEquivalence.Frame.Coisotropic
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.GradedAlgebra.Radical

/-!
# Poisson brackets of symbols

The symbol of a commutator of two operators is the Poisson bracket of their symbols. So by Gabber's
theorem the components of the characteristic variety of a module are closed under Poisson brackets.

## Main definitions

* `MvPolynomial.coeffDerivation`: a derivation that acts on the coefficients of polynomials.
* `MvPolynomial.poissonBracket`: the Poisson bracket of polynomials in the covectors.

## Main results

* `DifferentialFrame.commutator_nf_sub_mem`: commutators have the Poisson bracket as symbol.
* `DifferentialFrame.Filtration.IsGood.poissonBracket_mem`: Gabber's theorem.
-/

noncomputable section

universe u v w

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] (d : Derivation ℤ R R)

/-- The first order of the flow of a derivation on the coefficients. -/
private def coeffFlow : MvPolynomial σ R →+* DualNumber (MvPolynomial σ R) :=
  eval₂Hom
    { toFun r := TrivSqZeroExt.inl (C r) + TrivSqZeroExt.inr (C (d r))
      map_one' := by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' a b := by ext <;> simp
      map_mul' a b := by
        ext1
        · simp
        · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
            TrivSqZeroExt.snd_mul, zero_add, add_zero, d.leibniz, smul_eq_mul, map_add, map_mul,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
          ring }
    fun i => TrivSqZeroExt.inl (X i)

private theorem fst_coeffFlow (s : MvPolynomial σ R) : (coeffFlow d s).fst = s := by
  have h : (TrivSqZeroExt.fstHom (MvPolynomial σ R) (MvPolynomial σ R)
      (MvPolynomial σ R)).toRingHom.comp (coeffFlow d) = RingHom.id _ := by
    ext1
    · ext1 r
      simp [coeffFlow]
    · simp [coeffFlow]
  exact RingHom.congr_fun h s

/-- **A derivation that acts on the coefficients** of polynomials. -/
def coeffDerivation : Derivation ℤ (MvPolynomial σ R) (MvPolynomial σ R) :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun s := (coeffFlow d s).snd
      map_zero' := by simp
      map_add' := by simp }) fun a b => by
    simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul,
      TrivSqZeroExt.snd_mul, fst_coeffFlow, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    rw [mul_comm b]

@[simp]
theorem coeffDerivation_C (r : R) : coeffDerivation d (C r : MvPolynomial σ R) = C (d r) := by
  change (coeffFlow d (C r)).snd = _
  simp [coeffFlow]

@[simp]
theorem coeffDerivation_X (i : σ) : coeffDerivation d (X i : MvPolynomial σ R) = 0 := by
  change (coeffFlow d (X i)).snd = _
  simp [coeffFlow]

/-- The derivation on the coefficient of a monomial. -/
theorem coeffDerivation_monomial (α : σ →₀ ℕ) (r : R) :
    coeffDerivation d (monomial α r) = monomial α (d r) := by
  have h1 : coeffDerivation d (monomial α (1 : R)) = 0 := by
    induction α using Finsupp.induction_linear with
    | zero => exact (coeffDerivation d).map_one_eq_zero
    | add α β hα hβ =>
      rw [← one_mul (1 : R), ← monomial_mul, Derivation.leibniz, hα, hβ, smul_zero, smul_zero,
        add_zero]
    | single i m =>
      rw [← X_pow_eq_monomial, Derivation.leibniz_pow, coeffDerivation_X, smul_zero, smul_zero]
  rw [← mul_one r, ← C_mul_monomial, Derivation.leibniz, h1, smul_zero, zero_add,
    coeffDerivation_C, smul_eq_mul, mul_comm, C_mul_monomial, mul_one, mul_one]

theorem isHomogeneous_coeffDerivation {a : ℕ} {s : MvPolynomial σ R} (hs : s.IsHomogeneous a) :
    (coeffDerivation d s).IsHomogeneous a := by
  rw [s.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun α hα => ?_
  rw [coeffDerivation_monomial]
  refine isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_weight_one]
  exact hs (mem_support_iff.1 hα)

/-- Maps that are compatible with two derivations are so on polynomials. -/
theorem coeffDerivation_map {R' : Type*} [CommRing R'] {d' : Derivation ℤ R' R'} {φ : R →+* R'}
    (h : ∀ r, d' (φ r) = φ (d r)) (s : MvPolynomial σ R) :
    coeffDerivation d' (map φ s) = map φ (coeffDerivation d s) := by
  induction s using MvPolynomial.induction_on with
  | C r => rw [map_C, coeffDerivation_C, coeffDerivation_C, map_C, h]
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]
  | mul_X s i hs =>
    rw [map_mul, map_X, Derivation.leibniz, Derivation.leibniz, hs, coeffDerivation_X,
      coeffDerivation_X, smul_zero, smul_zero, zero_add, zero_add, smul_eq_mul, smul_eq_mul,
      map_mul, map_X]

variable [Fintype σ] (d : σ → Derivation ℤ R R)

/-- **The Poisson bracket** of polynomials in the covectors dual to some derivations. -/
def poissonBracket (s t : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ i, (pderiv i s * coeffDerivation (d i) t - pderiv i t * coeffDerivation (d i) s)

theorem poissonBracket_add_left (s s' t : MvPolynomial σ R) :
    poissonBracket d (s + s') t = poissonBracket d s t + poissonBracket d s' t := by
  simp only [poissonBracket, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_add]
  ring

theorem poissonBracket_add_right (s t t' : MvPolynomial σ R) :
    poissonBracket d s (t + t') = poissonBracket d s t + poissonBracket d s t' := by
  simp only [poissonBracket, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_add]
  ring

/-- **The rule of Leibniz** for the Poisson bracket. -/
theorem poissonBracket_mul_right (s t t' : MvPolynomial σ R) :
    poissonBracket d s (t * t') = poissonBracket d s t * t' + t * poissonBracket d s t' := by
  simp only [poissonBracket, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

theorem poissonBracket_C_right (s : MvPolynomial σ R) (c : R) :
    poissonBracket d s (C c) = ∑ i, C (d i c) * pderiv i s := by
  rw [poissonBracket]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeffDerivation_C, pderiv_C, zero_mul, sub_zero, mul_comm]

theorem poissonBracket_X_right (s : MvPolynomial σ R) (i : σ) :
    poissonBracket d s (X i) = - coeffDerivation (d i) s := by
  rw [poissonBracket, Finset.sum_eq_single i]
  · rw [coeffDerivation_X, pderiv_X_self, mul_zero, one_mul, zero_sub]
  · intro j _ hj
    rw [coeffDerivation_X, pderiv_X_of_ne hj.symm, mul_zero, zero_mul, sub_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- Maps that are compatible with the derivations keep the Poisson bracket. -/
theorem poissonBracket_map {R' : Type*} [CommRing R'] {d' : σ → Derivation ℤ R' R'} {φ : R →+* R'}
    (h : ∀ i r, d' i (φ r) = φ (d i r)) (s t : MvPolynomial σ R) :
    poissonBracket d' (map φ s) (map φ t) = map φ (poissonBracket d s t) := by
  simp only [poissonBracket, map_sum, map_sub, map_mul, pderiv_map, coeffDerivation_map _ (h _)]

end MvPolynomial

open MvPolynomial

namespace DifferentialFrame

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)

/-- The commutator with one of the fields of the frame acts on the coefficients. -/
theorem op_mul_nf_sub (i : Fin n) (s : MvPolynomial (Fin n) R) :
    Φ.op i * Φ.nf s - Φ.nf s * Φ.op i = Φ.nf (coeffDerivation (Φ.der i) s) := by
  induction s using MvPolynomial.induction_on' with
  | monomial α c =>
    have h : Φ.op i * Φ.opMonomial α = Φ.opMonomial α * Φ.op i := by
      rw [← Φ.opMonomial_single, ← opMonomial_add, ← opMonomial_add, add_comm _ α]
    rw [nf_monomial, ← mul_assoc, Φ.op_coeff, add_mul, mul_assoc, h, mul_assoc,
      add_sub_cancel_left, coeffDerivation_monomial, nf_monomial]
  | add s t hs ht => rw [map_add, map_add, map_add, mul_add, add_mul, add_sub_add_comm, hs, ht]

theorem coeffDerivation_mem_polyLT (d : Derivation ℤ R R) {a : ℕ} {s : MvPolynomial (Fin n) R}
    (hs : s ∈ polyLT R n a) : coeffDerivation d s ∈ polyLT R n a := by
  refine polyLT_induction (P := fun s => coeffDerivation d s ∈ polyLT R n a) ?_ ?_ ?_ hs
  · rw [map_zero]
    exact zero_mem _
  · intro p q hp hq
    rw [map_add]
    exact add_mem hp hq
  · intro α c hα
    rw [coeffDerivation_monomial]
    exact monomial_mem_polyLT _ hα

/-- **Commutators have the Poisson bracket as symbol**, up to operators of lower order. -/
theorem commutator_nf_sub_mem {a b : ℕ} {s t : MvPolynomial (Fin n) R}
    (hs : s ∈ polyLT R n (a + 1)) (ht : t ∈ polyLT R n (b + 1)) :
    Φ.nf s * Φ.nf t - Φ.nf t * Φ.nf s - Φ.nf (poissonBracket Φ.der s t) ∈
      Φ.orderLT (a + b - 1) := by
  have key : ∀ m (β : Fin n →₀ ℕ) (c : R), β.degree = m →
      Φ.nf s * Φ.nf (monomial β c) - Φ.nf (monomial β c) * Φ.nf s -
        Φ.nf (poissonBracket Φ.der s (monomial β c)) ∈ Φ.orderLT (a + m - 1) := by
    intro m
    induction m with
    | zero =>
      intro β c hβ
      rw [Finsupp.degree_eq_zero_iff] at hβ
      rw [hβ, monomial_zero', nf_C, poissonBracket_C_right, ← hamiltonian_apply]
      exact Φ.commutator_coeff_sub_mem a c hs
    | succ m ih =>
      intro β c hβ
      obtain ⟨γ, i, rfl⟩ := exists_eq_add_single (α := β) fun h => by
        rw [h, map_zero] at hβ
        exact Nat.succ_ne_zero m hβ.symm
      have hγ : γ.degree = m := by
        rw [map_add, Finsupp.degree_single] at hβ
        exact Nat.succ_injective hβ
      have h1 := ih γ c hγ
      have h2 : monomial (γ + Finsupp.single i 1) c = monomial γ c * X i := by
        rw [X, monomial_mul, mul_one]
      have h3 : Φ.nf s * Φ.nf (monomial γ c * X i) - Φ.nf (monomial γ c * X i) * Φ.nf s -
          Φ.nf (poissonBracket Φ.der s (monomial γ c * X i)) =
          (Φ.nf s * Φ.nf (monomial γ c) - Φ.nf (monomial γ c) * Φ.nf s -
            Φ.nf (poissonBracket Φ.der s (monomial γ c))) * Φ.op i -
          (Φ.nf (monomial γ c) * Φ.nf (coeffDerivation (Φ.der i) s) -
            Φ.nf (monomial γ c * coeffDerivation (Φ.der i) s)) := by
        rw [poissonBracket_mul_right, poissonBracket_X_right, mul_neg, map_add, map_neg, nf_mul_X,
          nf_mul_X, ← Φ.op_mul_nf_sub]
        noncomm_ring
      rw [h2, h3]
      refine sub_mem ?_ ?_
      · rcases Nat.eq_zero_or_pos (a + m) with h0 | h0
        · rw [h0, Nat.zero_sub, orderLT_zero, AddSubgroup.mem_bot] at h1
          rw [h1, zero_mul]
          exact zero_mem _
        · exact Φ.orderLT_mono (by omega) (Φ.mul_op_mem_orderLT h1 i)
      · exact Φ.orderLT_mono (by omega) (Φ.nf_mul_sub_mem (a := m) (b := a)
          (monomial_mem_polyLT c (by omega)) (coeffDerivation_mem_polyLT _ hs))
  refine polyLT_induction (P := fun t => Φ.nf s * Φ.nf t - Φ.nf t * Φ.nf s -
    Φ.nf (poissonBracket Φ.der s t) ∈ Φ.orderLT (a + b - 1)) ?_ ?_ ?_ ht
  · have h : poissonBracket Φ.der s 0 = 0 := by
      have h := poissonBracket_add_right Φ.der s 0 0
      rwa [add_zero, left_eq_add] at h
    rw [h, map_zero, mul_zero, zero_mul, sub_zero, sub_zero]
    exact zero_mem _
  · intro p q hp hq
    convert add_mem hp hq using 1
    rw [poissonBracket_add_right, map_add, map_add]
    noncomm_ring
  · intro β c hβ
    exact Φ.orderLT_mono (by omega) (key _ β c rfl)

theorem isHomogeneous_poissonBracket (d : Fin n → Derivation ℤ R R) {a b : ℕ}
    {s t : MvPolynomial (Fin n) R} (hs : s.IsHomogeneous a) (ht : t.IsHomogeneous b) :
    (poissonBracket d s t).IsHomogeneous (a + b - 1) := by
  have key : ∀ {a b : ℕ} {s t : MvPolynomial (Fin n) R}, s.IsHomogeneous a → t.IsHomogeneous b →
      ∀ i, (pderiv i s * coeffDerivation (d i) t).IsHomogeneous (a + b - 1) := by
    intro a b s t hs ht i
    rcases a with _ | a
    · rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hs.totalDegree_le), pderiv_C, zero_mul]
      exact isHomogeneous_zero _ _ _
    · have h := (isHomogeneous_pderiv hs i).mul (isHomogeneous_coeffDerivation (d i) ht)
      rwa [show a + 1 + b - 1 = a + b by omega]
  refine IsHomogeneous.sum _ _ _ fun i _ => (key hs ht i).sub ?_
  rw [add_comm a]
  exact key ht hs i

variable {Φ} {M : Type w} [AddCommGroup M] [Module D M]

/-- **Components of the characteristic variety** are conic. -/
theorem Filtration.homogeneousComponent_mem {G : Φ.Filtration M}
    {p : Ideal (MvPolynomial (Fin n) R)}
    (hp : p ∈ (Module.annihilator (MvPolynomial (Fin n) R) G.Gr).minimalPrimes)
    {s : MvPolynomial (Fin n) R} (hs : s ∈ p) (b : ℕ) : homogeneousComponent b s ∈ p := by
  let := gradedAlgebra (σ := Fin n) (R := R)
  have h1 := hp.2 ⟨hp.1.1.homogeneousCore (𝒜 := homogeneousSubmodule (Fin n) R),
    G.isHomogeneous_annihilator.toIdeal_homogeneousCore_eq_self.symm.trans_le
      (Ideal.homogeneousCore_mono _ hp.1.2)⟩ (Ideal.toIdeal_homogeneousCore_le _ _)
  have h2 := Ideal.toIdeal_homogeneousCore_le _ _ ((p.homogeneousCore
    (homogeneousSubmodule (Fin n) R)).isHomogeneous b (h1 hs))
  rwa [← decomposition.decompose'_apply]

/-- **Gabber's theorem**: the components of the characteristic variety are closed under the Poisson
bracket. -/
theorem Filtration.IsGood.poissonBracket_mem [IsNoetherianRing R] [Algebra ℚ R]
    {G : Φ.Filtration M} (hG : G.IsGood) {p : Ideal (MvPolynomial (Fin n) R)}
    (hp : p ∈ (Module.annihilator (MvPolynomial (Fin n) R) G.Gr).minimalPrimes)
    {s t : MvPolynomial (Fin n) R} (hs : s ∈ p) (ht : t ∈ p) : poissonBracket Φ.der s t ∈ p := by
  have key : ∀ a b, poissonBracket Φ.der (homogeneousComponent a s) (homogeneousComponent b t) ∈
      p := by
    intro a b
    have h1 := homogeneousComponent_isHomogeneous a s
    have h2 := homogeneousComponent_isHomogeneous b t
    have h3 := hG.symbol_commutator_mem hp (Φ.nf_mem_orderLT (isHomogeneous_mem_polyLT h1))
      (Φ.nf_mem_orderLT (isHomogeneous_mem_polyLT h2))
      (by rw [Φ.symbol_nf h1]; exact G.homogeneousComponent_mem hp hs a)
      (by rw [Φ.symbol_nf h2]; exact G.homogeneousComponent_mem hp ht b)
    have h4 := Φ.symbol_eq_zero (Φ.commutator_nf_sub_mem (isHomogeneous_mem_polyLT h1)
      (isHomogeneous_mem_polyLT h2))
    rw [map_sub, Φ.symbol_nf (isHomogeneous_poissonBracket _ h1 h2), sub_eq_zero] at h4
    rwa [h4] at h3
  have h1 : ∀ b, poissonBracket Φ.der s (homogeneousComponent b t) ∈ p := fun b => by
    have h := map_sum (AddMonoidHom.mk' (poissonBracket Φ.der · (homogeneousComponent b t))
      fun x y => poissonBracket_add_left _ x y _) (fun a => homogeneousComponent a s)
      (Finset.range (s.totalDegree + 1))
    rw [sum_homogeneousComponent] at h
    exact Set.mem_of_eq_of_mem h (sum_mem fun a _ => key a b)
  have h := map_sum (AddMonoidHom.mk' (poissonBracket Φ.der s) (poissonBracket_add_right _ s))
    (fun b => homogeneousComponent b t) (Finset.range (t.totalDegree + 1))
  rw [sum_homogeneousComponent] at h
  exact Set.mem_of_eq_of_mem h (sum_mem fun b _ => h1 b)

end DifferentialFrame
