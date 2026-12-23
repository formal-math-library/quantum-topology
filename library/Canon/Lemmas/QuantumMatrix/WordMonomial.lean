import Canon.Lemmas.QuantumMatrix.Inverse
import Canon.Lemmas.Hecke.TensorRep

/-!
# Monomials of a quantum matrix along words, and the exchange operators

For a matrix `X` with entries in an algebra and two words `I`, `J : Fin m → Fin n`,
`QuantumGroup.wordMonomial X I J` is the product `X (I 0) (J 0) * ⋯ * X (I (m-1)) (J (m-1))`.
If `X` is a quantum matrix for the unit `q`, the matrix of these monomials commutes with the
exchange operators `HeckeAlgebraB.TensorRep.op (q ^ 2) q (fun _ => q ^ 2)` of the Hecke algebra
with parameter `q ^ 2` at neighbouring positions:

* `QuantumGroup.FRT.wordMonomial_commAt`, with the coefficients `QuantumGroup.FRT.al`,
  `QuantumGroup.FRT.be` of the exchange operator written out;
-/

open HeckeAlgebraB.TensorRep (bas op posL posR)

namespace QuantumGroup

variable {R : Type*} [CommRing R] {n : ℕ} {B : Type*} [Ring B] [Algebra R B]

/-- The monomial `X (I 0) (J 0) * ⋯ * X (I (m-1)) (J (m-1))` of a matrix `X` along two words `I`,
`J` of length `m`. -/
def wordMonomial (X : Fin n → Fin n → B) {m : ℕ} (I J : Fin m → Fin n) : B :=
  (List.ofFn fun a => X (I a) (J a)).prod

@[simp]
theorem wordMonomial_zero (X : Fin n → Fin n → B) (I J : Fin 0 → Fin n) :
    wordMonomial X I J = 1 := by
  simp [wordMonomial]

theorem wordMonomial_cons (X : Fin n → Fin n → B) {m : ℕ} (i j : Fin n) (I J : Fin m → Fin n) :
    wordMonomial X (Fin.cons i I) (Fin.cons j J) = X i j * wordMonomial X I J := by
  simp [wordMonomial, List.ofFn_succ]

theorem wordMonomial_append (X : Fin n → Fin n → B) {a b : ℕ} (I J : Fin a → Fin n)
    (I' J' : Fin b → Fin n) :
    wordMonomial X (Fin.append I I') (Fin.append J J') =
      wordMonomial X I J * wordMonomial X I' J' := by
  have h : (fun k : Fin (a + b) => X (Fin.append I I' k) (Fin.append J J' k)) =
      Fin.append (fun k => X (I k) (J k)) fun k => X (I' k) (J' k) := by
    funext k
    induction k using Fin.addCases <;> simp
  rw [wordMonomial, h, List.ofFn_fin_append, List.prod_append]
  rfl

namespace FRT

/-- The diagonal coefficient of the exchange operator with Hecke parameter `q ^ 2` on a pair of
letters: `q ^ 2` on equal letters, `0` on an increasing pair and `q ^ 2 - 1` on a decreasing
pair. -/
abbrev al (q : Rˣ) (a b : Fin n) : R :=
  HeckeAlgebraB.TensorRep.alpha ((q : R) ^ 2) (fun _ : Fin n => (q : R) ^ 2) a b

/-- The off-diagonal coefficient of the exchange operator on a pair of letters: `0` on equal
letters and `q` otherwise. -/
abbrev be (q : Rˣ) (a b : Fin n) : R :=
  HeckeAlgebraB.TensorRep.beta (q : R) a b

/-! ### Words -/

theorem cons_comp_swap_succ {m : ℕ} (i : Fin n) (I : Fin m → Fin n) (u v : Fin m) :
    (Fin.cons i I : Fin (m + 1) → Fin n) ∘ Equiv.swap u.succ v.succ =
      Fin.cons i (I ∘ Equiv.swap u v) := by
  funext x
  refine Fin.cases ?_ (fun y => ?_) x
  · rw [Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero u).symm (Fin.succ_ne_zero v).symm]
    simp
  · rw [Function.comp_apply, (Fin.succ_injective m).swap_apply]
    simp

theorem cons_cons_comp_swap {m : ℕ} (a b : Fin n) (I : Fin m → Fin n) :
    (Fin.cons a (Fin.cons b I) : Fin (m + 2) → Fin n) ∘ Equiv.swap 0 1 =
      Fin.cons b (Fin.cons a I) := by
  funext x
  refine Fin.cases ?_ (fun y => ?_) x
  · rw [Function.comp_apply, Equiv.swap_apply_left, ← Fin.succ_zero_eq_one]
    simp
  · refine Fin.cases ?_ (fun z => ?_) y
    · rw [Function.comp_apply, Fin.succ_zero_eq_one, Equiv.swap_apply_right]
      simp
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)]
      · simp
      · rw [← Fin.succ_zero_eq_one]
        exact fun h => Fin.succ_ne_zero z (Fin.succ_injective _ h)

/-! ### The monomials commute with the exchange operators -/

/-- The relations of a quantum matrix in their uniform shape give the commutation with the
exchange operator on two letters, in any module. -/
theorem comm_of_uniform {M : Type*} [AddCommGroup M] [Module R M] (q : Rˣ) (i j k l : Fin n)
    (A B C : M) (hB : i = j → B = A) (hC : k = l → C = A)
    (h : (if i = j then (q : R) else 1) • B + (if j < i then (q : R) - ↑q⁻¹ else 0) • A =
      (if k = l then (q : R) else 1) • C + (if l < k then (q : R) - ↑q⁻¹ else 0) • A) :
    al q i j • A + be q i j • B = al q k l • A + be q k l • C := by
  have hq : (q : R) * (↑q⁻¹ : R) = 1 := by simp
  have hd : (q : R) * ((q : R) - ↑q⁻¹) = (q : R) ^ 2 - 1 := by
    rw [mul_sub, hq]
    ring
  generalize (q : R) - ↑q⁻¹ = d at hd h
  have h' := congrArg (fun z => (q : R) • z) h
  simp only [smul_add, smul_smul] at h'
  rcases lt_trichotomy i j with hij | rfl | hij
  · rcases lt_trichotomy k l with hkl | rfl | hkl
    · simp only [al, be, HeckeAlgebraB.TensorRep.alpha, HeckeAlgebraB.TensorRep.beta, hij.ne,
        hij.not_gt, hkl.ne, hkl.not_gt, hij, hkl, if_true, if_false, mul_one, mul_zero] at h' ⊢
      linear_combination (norm := module) h'
    · rw [hC rfl] at h' ⊢
      simp only [al, be, HeckeAlgebraB.TensorRep.alpha, HeckeAlgebraB.TensorRep.beta, hij.ne,
        hij.not_gt, hij, if_true, if_false, lt_irrefl, mul_one, mul_zero] at h' ⊢
      linear_combination (norm := module) h'
    · simp only [al, be, HeckeAlgebraB.TensorRep.alpha, HeckeAlgebraB.TensorRep.beta, hij.ne,
        hij.not_gt, hkl.ne', hkl.not_gt, hij, hkl, if_true, if_false, mul_one, mul_zero,
        hd] at h' ⊢
      linear_combination (norm := module) h'
  · rw [hB rfl] at h' ⊢
    rcases lt_trichotomy k l with hkl | rfl | hkl
    · simp only [al, be, HeckeAlgebraB.TensorRep.alpha, HeckeAlgebraB.TensorRep.beta,
        hkl.ne, hkl.not_gt, hkl, if_true, if_false, lt_irrefl, mul_one, mul_zero] at h' ⊢
      linear_combination (norm := module) h'
    · rw [hC rfl]
      simp only [al, be, HeckeAlgebraB.TensorRep.alpha, HeckeAlgebraB.TensorRep.beta, if_true]
    · simp only [al, be, HeckeAlgebraB.TensorRep.alpha, HeckeAlgebraB.TensorRep.beta,
        hkl.ne', hkl.not_gt, hkl, if_true, if_false, lt_irrefl, mul_one, mul_zero, hd] at h' ⊢
      linear_combination (norm := module) h'
  · rcases lt_trichotomy k l with hkl | rfl | hkl
    · simp only [al, be, HeckeAlgebraB.TensorRep.alpha, HeckeAlgebraB.TensorRep.beta, hij.ne',
        hij.not_gt, hkl.ne, hkl.not_gt, hij, hkl, if_true, if_false, mul_one, mul_zero,
        hd] at h' ⊢
      linear_combination (norm := module) h'
    · rw [hC rfl] at h' ⊢
      simp only [al, be, HeckeAlgebraB.TensorRep.alpha, HeckeAlgebraB.TensorRep.beta, hij.ne',
        hij.not_gt, hij, if_true, if_false, lt_irrefl, mul_one, mul_zero, hd] at h' ⊢
      linear_combination (norm := module) h'
    · simp only [al, be, HeckeAlgebraB.TensorRep.alpha, HeckeAlgebraB.TensorRep.beta, hij.ne',
        hij.not_gt, hkl.ne', hkl.not_gt, hij, hkl, if_true, if_false, mul_one, hd] at h' ⊢
      linear_combination (norm := module) h'

/-- The matrix of the monomials of a quantum matrix along the words of length `m` commutes with
the exchange operator at two neighbouring positions `u`, `v = u + 1`. -/
theorem wordMonomial_commAt {q : Rˣ} {X : Fin n → Fin n → B} (hX : IsQMatrix q X) :
    ∀ {m : ℕ} (u v : Fin m), v.val = u.val + 1 → ∀ I J : Fin m → Fin n,
      al q (I u) (I v) • wordMonomial X I J +
          be q (I u) (I v) • wordMonomial X (I ∘ Equiv.swap u v) J =
        al q (J u) (J v) • wordMonomial X I J +
          be q (J u) (J v) • wordMonomial X I (J ∘ Equiv.swap u v)
  | 0, u, _, _, _, _ => u.elim0
  | 1, u, v, huv, _, _ => by
    have h1 := u.isLt
    have h2 := v.isLt
    omega
  | m + 2, u, v, huv, I, J => by
    obtain ⟨i, I, rfl⟩ : ∃ i I', I = Fin.cons i I' := ⟨I 0, Fin.tail I, (Fin.cons_self_tail I).symm⟩
    obtain ⟨k, J, rfl⟩ : ∃ k J', J = Fin.cons k J' := ⟨J 0, Fin.tail J, (Fin.cons_self_tail J).symm⟩
    induction u using Fin.cases with
    | zero =>
      have hv : v = 1 := Fin.ext (by simpa using huv)
      subst hv
      obtain ⟨j, I, rfl⟩ : ∃ j I', I = Fin.cons j I' :=
        ⟨I 0, Fin.tail I, (Fin.cons_self_tail I).symm⟩
      obtain ⟨l, J, rfl⟩ : ∃ l J', J = Fin.cons l J' :=
        ⟨J 0, Fin.tail J, (Fin.cons_self_tail J).symm⟩
      have e1 : (Fin.cons i (Fin.cons j I) : Fin (m + 2) → Fin n) 1 = j := by
        rw [← Fin.succ_zero_eq_one]
        simp
      have e2 : (Fin.cons k (Fin.cons l J) : Fin (m + 2) → Fin n) 1 = l := by
        rw [← Fin.succ_zero_eq_one]
        simp
      rw [cons_cons_comp_swap, cons_cons_comp_swap, e1, e2]
      have key := comm_of_uniform q i j k l (X i k * X j l) (X j k * X i l) (X i l * X j k)
        (by rintro rfl; rfl) (by rintro rfl; rfl) (isQMatrix_iff_forall.1 hX i j k l)
      have key' := congrArg (fun z => z * wordMonomial X I J) key
      simp only [add_mul, smul_mul_assoc, mul_assoc] at key'
      simpa only [Fin.cons_zero, wordMonomial_cons] using key'
    | succ u =>
      induction v using Fin.cases with
      | zero => simp at huv
      | succ v =>
        have huv' : v.val = u.val + 1 := by simpa using huv
        have h := wordMonomial_commAt hX u v huv' I J
        have h' := congrArg (fun z => X i k * z) h
        simp only [mul_add, mul_smul_comm] at h'
        simpa only [Fin.cons_succ, cons_comp_swap_succ, wordMonomial_cons] using h'

end FRT

end QuantumGroup
