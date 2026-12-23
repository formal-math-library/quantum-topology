import Canon.Lemmas.NilHecke.SmallPlus.Data

/-!
# Twisted derivations of polynomials

`twistOp α` is the operator `P ↦ ∑ x_i² ∂P/∂x_i + (∑ α_i x_i) P`. In characteristic `p` its `p`-th
power is zero exactly when every `α_i` is in the prime field
(`twistOp_pow_eq_zero`, `exists_natCast_eq_of_twistOp_pow`), and if `α` rises by `a` from one
strand to the next, then its commutator with `NH_n` is the derivation of parameter `a`
(`twistOp_commutator_strandRepHom`).
-/

noncomputable section

open MvPolynomial

namespace NilHecke

universe u

section Ring

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The operator `P ↦ ∑ x_i² ∂P/∂x_i + (∑ α_i x_i) P`. -/
def twistOp (α : Fin n → k) : Module.End k (MvPolynomial (Fin n) k) :=
  (mkDerivation k fun i : Fin n => (X i ^ 2 : MvPolynomial (Fin n) k)).toLinearMap +
    LinearMap.mulLeft k (∑ i, C (α i) * X i)

/-- Unfolds `twistOp`. -/
theorem twistOp_apply (α : Fin n → k) (P : MvPolynomial (Fin n) k) :
    twistOp α P = mkDerivation k (fun i : Fin n => (X i ^ 2 : MvPolynomial (Fin n) k)) P +
      (∑ i, C (α i) * X i) * P :=
  rfl

/-- The commutator with a variable squares it. -/
theorem twistOp_commutator_X (α : Fin n → k) (i : Fin n) :
    twistOp α * LinearMap.mulLeft k (X i) - LinearMap.mulLeft k (X i) * twistOp α =
      LinearMap.mulLeft k (X i : MvPolynomial (Fin n) k) ^ 2 := by
  refine LinearMap.ext fun P => ?_
  rw [LinearMap.pow_mulLeft]
  show mkDerivation k _ (X i * P) + (∑ l, C (α l) * X l) * (X i * P) -
    X i * (mkDerivation k _ P + (∑ l, C (α l) * X l) * P) = X i ^ 2 * P
  exact twisted_commutator_X (fun l => mkDerivation_X k _ l) (∑ l, C (α l) * X l) P i

variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The `p`-th power is multiplication by its value at `1`. -/
theorem twistOp_pow_apply (α : Fin n → k) (P : MvPolynomial (Fin n) k) :
    (twistOp α ^ p) P = (twistOp α ^ p) 1 * P := by
  have : CharP (Module.End k (MvPolynomial (Fin n) k)) p :=
    charP_of_injective_algebraMap (R := k) (fun r s h => by
      simpa [Algebra.smul_def] using
        LinearMap.congr_fun h (1 : MvPolynomial (Fin n) k)) p
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [show (C c : MvPolynomial (Fin n) k) = c • 1 by rw [smul_eq_C_mul, mul_one], map_smul,
      mul_smul_comm, mul_one]
  | add P Q hP hQ => rw [map_add, hP, hQ, mul_add]
  | mul_X P i hP =>
    have h := LinearMap.congr_fun (commute_pow_char_of_sq p (twistOp_commutator_X α i)).eq P
    simp only [Module.End.mul_apply, LinearMap.mulLeft_apply] at h
    rw [mul_comm P, h, hP]
    ring

omit [Fact p.Prime] [CharP k p] in
/-- A monomial conjugates the twisted derivation to the derivation. -/
theorem twistOp_mul_monomial (c : Fin n → ℕ) (P : MvPolynomial (Fin n) k) :
    twistOp (fun i => (c i : k)) P * ∏ i, X i ^ c i =
      twistOp (0 : Fin n → k) (P * ∏ i, X i ^ c i) := by
  let D := mkDerivation k fun i : Fin n => (X i ^ 2 : MvPolynomial (Fin n) k)
  have h : ∀ s : Finset (Fin n), D (∏ i ∈ s, X i ^ c i) =
      (∑ i ∈ s, C (c i : k) * X i) * ∏ i ∈ s, X i ^ c i := by
    intro s
    induction s using Finset.induction with
    | empty => simp [D]
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Derivation.leibniz, ih,
        Derivation.leibniz_pow, mkDerivation_X, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
        smul_eq_mul, map_natCast]
      rcases Nat.eq_zero_or_pos (c i) with h0 | h0
      · simp [h0, mul_comm]
      · have hc : (X i : MvPolynomial (Fin n) k) ^ c i = X i ^ (c i - 1) * X i := by
          rw [← pow_succ, Nat.sub_add_cancel h0]
        rw [hc]
        ring
  simp only [twistOp_apply, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Derivation.leibniz, h Finset.univ, smul_eq_mul, smul_eq_mul]
  ring

/-- With coefficients in the prime field the `p`-th power is zero. -/
theorem twistOp_pow_eq_zero [IsDomain k] (α : Fin n → k) (h : ∀ i, ∃ c : ℕ, α i = c) :
    twistOp α ^ p = 0 := by
  choose c hc using h
  obtain rfl : α = fun i => (c i : k) := funext hc
  have h0 : (twistOp (0 : Fin n → k) ^ p) = 0 := by
    refine LinearMap.ext fun P => ?_
    rw [twistOp_pow_apply p, ← Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos, pow_succ,
      Module.End.mul_apply]
    simp [twistOp_apply]
  refine LinearMap.ext fun P => ?_
  have hj : ∀ j : ℕ, (twistOp (fun i => (c i : k)) ^ j) P * ∏ i, X i ^ c i =
      (twistOp (0 : Fin n → k) ^ j) (P * ∏ i, X i ^ c i) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, twistOp_mul_monomial, ih, pow_succ',
        Module.End.mul_apply]
  have hne : (∏ i, X i ^ c i : MvPolynomial (Fin n) k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (X_ne_zero i)
  rw [LinearMap.zero_apply]
  refine (mul_eq_zero.1 ?_).resolve_right hne
  rw [hj, h0, LinearMap.zero_apply]

/-- Putting every variable but the `i`-th to zero. -/
def singleVar (i : Fin n) : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin 1) k :=
  aeval fun l => if l = i then X 0 else 0

omit [Fact p.Prime] [CharP k p] in
/-- Putting the other variables to zero commutes with the twisted derivations. -/
theorem singleVar_twistOp (α : Fin n → k) (i : Fin n) (P : MvPolynomial (Fin n) k) :
    singleVar i (twistOp α P) = twistOp (fun _ : Fin 1 => α i) (singleVar i P) := by
  let D := mkDerivation k fun i : Fin n => (X i ^ 2 : MvPolynomial (Fin n) k)
  let D' := mkDerivation k fun i : Fin 1 => (X i ^ 2 : MvPolynomial (Fin 1) k)
  have hX : ∀ l, singleVar i (X l : MvPolynomial (Fin n) k) = if l = i then X 0 else 0 :=
    fun l => aeval_X _ l
  have hg : singleVar i (∑ l, C (α l) * X l) = C (α i) * X 0 := by
    rw [map_sum, Finset.sum_eq_single i (fun l _ hl => by rw [map_mul, hX, if_neg hl, mul_zero])
      (fun h => absurd (Finset.mem_univ i) h), map_mul, hX, if_pos rfl]
    simp [singleVar]
  have hD : singleVar i (D P) = D' (singleVar i P) := by
    induction P using MvPolynomial.induction_on with
    | C c => simp [D, D', singleVar]
    | add P Q hP hQ => simp [map_add, hP, hQ]
    | mul_X P l hP =>
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hP, map_mul,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, mkDerivation_X, map_pow, hX]
      split_ifs with h
      · rw [mkDerivation_X]
      · simp
  rw [twistOp_apply, twistOp_apply, map_add, map_mul, hg, hD, Fin.sum_univ_one]

omit [Fact p.Prime] [CharP k p] in
/-- The powers at `1` in one variable. -/
theorem twistOp_pow_one_fin_one (c : k) (j : ℕ) :
    (twistOp (fun _ : Fin 1 => c) ^ j) 1 =
      C (∏ r ∈ Finset.range j, (c + r)) * X 0 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih, twistOp_apply, Fin.sum_univ_one, Derivation.leibniz,
      Derivation.leibniz_pow, mkDerivation_X, derivation_C, smul_zero, add_zero, smul_eq_mul,
      smul_eq_mul, nsmul_eq_mul, Finset.prod_range_succ, map_mul, map_add, map_natCast]
    rcases Nat.eq_zero_or_pos j with rfl | h
    · simp [mul_comm]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
      simp only [Nat.succ_eq_add_one, zero_add, Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_one]
      ring

omit [Fact p.Prime] [CharP k p] in
/-- The value at `1` of a power, with the other variables put to zero. -/
theorem singleVar_twistOp_pow (α : Fin n → k) (i : Fin n) (j : ℕ) :
    singleVar i ((twistOp α ^ j) 1) = C (∏ r ∈ Finset.range j, (α i + r)) * X 0 ^ j := by
  rw [← twistOp_pow_one_fin_one]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, singleVar_twistOp, ih, pow_succ', Module.End.mul_apply]

omit [Fact p.Prime] in
/-- A zero of `∏ r < p, (t + r)` is in the prime field. -/
theorem exists_natCast_eq_of_prod_eq_zero [IsDomain k] {t : k}
    (h : ∏ r ∈ Finset.range p, (t + r) = 0) : ∃ c : ℕ, t = c := by
  obtain ⟨r, hr, h0⟩ := Finset.prod_eq_zero_iff.1 h
  refine ⟨p - r, eq_neg_of_add_eq_zero_left h0 |>.trans ?_⟩
  rw [Nat.cast_sub (Finset.mem_range.1 hr).le, CharP.cast_eq_zero k p, zero_sub]

omit [Fact p.Prime] in
/-- If the `p`-th power is zero, the coefficients are in the prime field. -/
theorem exists_natCast_eq_of_twistOp_pow [IsDomain k] {α : Fin n → k} (h : twistOp α ^ p = 0)
    (i : Fin n) : ∃ c : ℕ, α i = c := by
  refine exists_natCast_eq_of_prod_eq_zero p ?_
  have h1 := singleVar_twistOp_pow α i p
  rw [h, LinearMap.zero_apply, map_zero, eq_comm, mul_eq_zero] at h1
  exact C_eq_zero.1 (h1.resolve_right (pow_ne_zero _ (X_ne_zero _)))

end Ring

section Commutator

variable {k : Type u} [CommRing k] [IsDomain k] {n : ℕ}

/-- If `α` rises by `a` from each strand to the next, the commutator with a crossing is the value
of parameter `a`. -/
theorem twistOp_commutator_crossing {α : Fin n → k} {a : k} (j : Fin (n - 1))
    (h : α (rightStrand j) = α (leftStrand j) + a) (P : MvPolynomial (Fin n) k) :
    twistOp α (strandRepHom k n (crossing k j) P) -
        strandRepHom k n (crossing k j) (twistOp α P) =
      C a * P - C (a + 1) * (X (leftStrand j) * strandRepHom k n (crossing k j) P) +
        C (a - 1) * (X (rightStrand j) * strandRepHom k n (crossing k j) P) := by
  classical
  have hne : leftStrand j ≠ rightStrand j := Fin.ne_of_val_ne (by simp [leftStrand, rightStrand])
  refine mul_left_cancel₀ (sub_ne_zero.mpr ((X_injective (R := k)).ne hne)) ?_
  let f := strandRepHom k n (crossing k j)
  let D := mkDerivation k fun i : Fin n => (X i ^ 2 : MvPolynomial (Fin n) k)
  have hD : ∀ l, D (X l) = X l ^ 2 := fun l => mkDerivation_X k _ l
  have hg : (∑ l, C (α l) * X l) -
      rename (Equiv.swap (leftStrand j) (rightStrand j)) (∑ l, C (α l) * X l) =
        -(C a) * (X (leftStrand j) - X (rightStrand j)) := by
    rw [map_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_add (leftStrand j) (rightStrand j) hne]
    · simp only [map_mul, rename_C, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right, h,
        map_add]
      ring
    · intro c _ hc
      simp [Equiv.swap_apply_of_ne_of_ne hc.1 hc.2]
    · simp
    · simp
  have hf : ∀ Q, (X (leftStrand j) - X (rightStrand j)) * f Q =
      Q - rename (Equiv.swap (leftStrand j) (rightStrand j)) Q := strandRepHom_crossing j
  have hd := congrArg D (hf P)
  rw [Derivation.leibniz, map_sub, map_sub, hD, hD, derivation_rename_of_sq hD hD, smul_eq_mul,
    smul_eq_mul] at hd
  have h1 : (X (leftStrand j) - X (rightStrand j)) * f (D P + (∑ l, C (α l) * X l) * P) =
      D P + (∑ l, C (α l) * X l) * P -
        (rename (Equiv.swap (leftStrand j) (rightStrand j)) (D P) +
          rename (Equiv.swap (leftStrand j) (rightStrand j)) (∑ l, C (α l) * X l) *
            rename (Equiv.swap (leftStrand j) (rightStrand j)) P) := by
    rw [hf, map_add, map_mul]
  show _ * (D (f P) + (∑ l, C (α l) * X l) * f P - f (D P + (∑ l, C (α l) * X l) * P)) = _
  change _ = _ * (C a * P - C (a + 1) * (X (leftStrand j) * f P) +
    C (a - 1) * (X (rightStrand j) * f P))
  rw [map_add C, map_sub C, map_one C]
  linear_combination hd - h1 +
    ((∑ l, C (α l) * X l) + (C a + 1) * X (leftStrand j) - (C a - 1) * X (rightStrand j) -
      (X (leftStrand j) + X (rightStrand j))) * hf P -
    rename (Equiv.swap (leftStrand j) (rightStrand j)) P * hg

/-- If `α` rises by `a` from each strand to the next, the commutator with the twisted derivation
is the derivation of parameter `a` of `NH_n`. -/
theorem twistOp_commutator_strandRepHom {α : Fin n → k} {a : k}
    (h : ∀ j : Fin (n - 1), α (rightStrand j) = α (leftStrand j) + a)
    {D : StrandAlgebra k n →ₗ[k] StrandAlgebra k n}
    (hD : ∀ u v, D (u * v) = D u * v + u * D v) (hx : ∀ i, D (dot k i) = dot k i ^ 2)
    (hu : ∀ j, D (crossing k j) = algebraMap k _ a -
      (a + 1) • (dot k (leftStrand j) * crossing k j) +
      (a - 1) • (dot k (rightStrand j) * crossing k j)) (x : StrandAlgebra k n) :
    twistOp α * strandRepHom k n x - strandRepHom k n x * twistOp α =
      strandRepHom k n (D x) := by
  refine Algebra.map_derivation_eq_of_adjoin_eq_top (adjoin_range_dot_union_range_crossing k n)
    hD (DB := LinearMap.mulLeft k (twistOp α) - LinearMap.mulRight k (twistOp α))
    (fun u v => commutator_mul_leibniz _ u v) (strandRepHom k n) ?_ x
  rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
  · rw [hx, map_pow, strandRepHom_dot]
    exact twistOp_commutator_X α i
  · rw [hu]
    refine LinearMap.ext fun P => (twistOp_commutator_crossing j (h j) P).trans ?_
    simp [strandRepHom_dot, smul_eq_C_mul, Algebra.algebraMap_eq_smul_one]

end Commutator

end NilHecke
