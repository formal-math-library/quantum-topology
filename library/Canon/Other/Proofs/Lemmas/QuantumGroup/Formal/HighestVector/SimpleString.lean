import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Classical
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Exchange
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.HighestVector.Basic

/-!
# The string of a simple root through a highest weight vector

On a highest weight module `E i F i ^ (p + 1)` takes the highest weight vector to a multiple of its
image under `F i ^ p`; the multiple is `∑_{s ≤ p} (K - K⁻¹) / (q_i - q_i⁻¹)` at `l i - 2 s`, and
vanishes at `l i = p`.

## Main definitions

* `Canon.FormalQuantumGroup.stringSeries`: the multiple.
* `Canon.FormalQuantumGroup.stringProduct`: the multiple of `E i ^ j F i ^ p`.

## Main statements

* `Canon.FormalQuantumGroup.LatticeRep.IsHighest.entry_E_pow_mul_F_pow`
* `Canon.FormalQuantumGroup.LatticeRep.IsHighest.exists_entry_F_pow_ne_zero`
* `Canon.FormalQuantumGroup.LatticeRep.IsHighest.entry_simpleMonomial`: the monomials
  `F^(j) K H^κ E^(j)` on `F i ^ p` at the vector.
-/

noncomputable section

open Finsupp PowerSeries

namespace Canon.FormalQuantumGroup

section Series

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] (d : I → kˣ) {A : Type*} [CommRing A]
  [Algebra k A]

/-- The series `∑_{s < p} (K - K⁻¹) / (q_i - q_i⁻¹)` at `x - 2 s`. -/
def stringSeries (i : I) (p : ℕ) (x : A) : PowerSeries A :=
  ∑ s ∈ Finset.range p, kRatio (k := k) d i (x - 2 * (s : A))

/-- The product of the series of the lengths `p, p - 1, …, p - j + 1`. -/
def stringProduct (i : I) (p j : ℕ) (x : A) : PowerSeries A :=
  ∏ e ∈ Finset.range j, stringSeries d i (p - e) x

/-- The series are natural in the argument. -/
theorem mapAlgHom_stringProduct {B : Type*} [CommRing B] [Algebra k B] (g : A →ₐ[k] B) (i : I)
    (p j : ℕ) (x : A) :
    mapAlgHom g (stringProduct d i p j x) = stringProduct d i p j (g x) := by
  simp only [stringProduct, stringSeries, map_prod, map_sum, mapAlgHom_kRatio, map_sub, map_mul,
    map_natCast, map_ofNat]

/-- At `x + 1 = p` the string closes. -/
theorem stringSeries_eq_zero {i : I} {p : ℕ} {x : A} (hx : x + 1 = (p : A)) :
    stringSeries d i p x = 0 := by
  rcases p with _ | p
  · simp [stringSeries]
  rw [show x = (p : A) by simpa using hx]
  set S := stringSeries d i (p + 1) (p : A) with hS
  have hneg : S = -S := by
    conv_lhs => rw [hS, stringSeries, ← Finset.sum_range_reflect]
    rw [hS, stringSeries, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [← kRatio_neg_arg]
    congr 1
    rw [show p + 1 - 1 - s = p - s by omega,
      Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs))]
    ring
  refine PowerSeries.ext fun N ↦ ?_
  have h2 : coeff N S + coeff N S = 0 := by
    conv_lhs => arg 1; rw [hneg]
    simp
  have h3 := congrArg (fun z : A ↦ algebraMap k A (algebraMap ℚ k (1 / 2)) * z) h2
  simp only [mul_zero, ← two_mul, ← mul_assoc] at h3
  rw [map_zero, ← one_mul (coeff N S), ← h3]
  congr 1
  rw [show (2 : A) = algebraMap k A (algebraMap ℚ k 2) by simp [map_ofNat], ← map_mul, ← map_mul]
  norm_num

/-- The product vanishes at `x + 1 = p` unless it is empty. -/
theorem stringProduct_eq_zero {i : I} {p j : ℕ} {x : A} (hx : x + 1 = (p : A)) (hj : 0 < j) :
    stringProduct d i p j x = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.2 hj) (stringSeries_eq_zero d (by simpa using hx))

end Series

variable {I : Type*} {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] {D : CartanDatum I}

omit [CharZero k] in
/-- The relation between `E i` and `F i`. -/
theorem E_mul_F_eq {d : I → kˣ} (i : I) :
    E D.a d i * F D.a d i = F D.a d i * E D.a d i +
      FormalQuantumGroup.mk D.a d (kRatio d i (freeH i)) := by
  classical
  have h : FormalQuantumGroup.mk D.a d
      (C (freeE i * freeF i - freeF i * freeE i) - kRatio d i (freeH i)) =
      FormalQuantumGroup.mk D.a d 0 :=
    mk_eq_mk_iff.2 (by
      rw [sub_zero]
      exact HAdic.subset_closedSpan _ (by simpa using Rel.E_F (d := d) (a := D.a) i i))
  simp only [map_sub, map_mul, map_zero] at h
  rw [eq_comm, ← sub_eq_zero, ← neg_eq_zero]
  exact (by simp only [E, F]; abel : _ = _).trans h

omit [CharZero k] in
/-- Powers of a generator have the multiples of its weight. -/
theorem H_mul_pow {d : I → kˣ} (i j : I) (m : ℕ) :
    H D.a d j * F D.a d i ^ m - F D.a d i ^ m * H D.a d j =
      (D.rootLattice.coroot j (-((m : ℤ) • single i 1)) : k) • F D.a d i ^ m := by
  have hF : H D.a d j * F D.a d i - F D.a d i * H D.a d j =
      (-(D.a j i : k)) • F D.a d i := by
    have h : FormalQuantumGroup.mk D.a d
        (C (freeH j * freeF i - freeF i * freeH j + (D.a j i : k) • freeF i)) =
        FormalQuantumGroup.mk D.a d 0 :=
      mk_eq_mk_iff.2 (by rw [sub_zero]; exact HAdic.subset_closedSpan _ (Rel.H_F j i))
    simp only [map_sub, map_add, map_mul, map_zero] at h
    rw [← smul_constant, map_smul] at h
    rw [H, F, neg_smul]
    exact eq_neg_of_add_eq_zero_left h
  have hp := H_mul_scalar_mul_pow hF 1 m
  rw [map_one, one_mul] at hp
  rw [hp]
  congr 1
  simp [CartanDatum.rootLattice_coroot_single]

variable {c : k} {d : I → kˣ} {n : ℕ} {Λ : LatticeRep D c d n} {top : Fin n} {l : I → ℤ}

namespace LatticeRep

omit [CharZero k] in
/-- An element acting diagonally at a weight rescales a column of that weight. -/
theorem entry_mul_of_support {u v : FormalQuantumGroup D.a d} {g : Fin n → PowerSeries k}
    (hu : ∀ a b, matrixEntry a b (Λ.toMatrixRep.toHom u) = if a = b then g a else 0)
      {r : PowerSeries k}
    {b : Fin n} (hv : ∀ a, matrixEntry a b (Λ.toMatrixRep.toHom v) ≠ 0 → g a = r) (a : Fin n) :
    matrixEntry a b (Λ.toMatrixRep.toHom (u * v)) =
      r * matrixEntry a b (Λ.toMatrixRep.toHom v) := by
  rw [map_mul, matrixEntry_mul, Finset.sum_eq_single a
    (fun x _ hx ↦ by rw [hu, if_neg (Ne.symm hx), zero_mul]) (by simp), hu, if_pos rfl]
  by_cases h : matrixEntry a b (Λ.toMatrixRep.toHom v) = 0
  · rw [h, mul_zero, mul_zero]
  · rw [hv a h]

omit [CharZero k] in
/-- A left factor takes proportional columns to proportional columns. -/
theorem entry_mul_of_eq {u v v' : FormalQuantumGroup D.a d} {r : PowerSeries k} {b : Fin n}
    (hv : ∀ a, matrixEntry a b (Λ.toMatrixRep.toHom v) =
      r * matrixEntry a b (Λ.toMatrixRep.toHom v')) (a : Fin n) :
    matrixEntry a b (Λ.toMatrixRep.toHom (u * v)) =
      r * matrixEntry a b (Λ.toMatrixRep.toHom (u * v')) := by
  simp only [map_mul, matrixEntry_mul, hv, Finset.mul_sum, mul_left_comm r]

omit [CharZero k] in
/-- A scalar multiplies the entries. -/
theorem entry_algebraMap_mul (r : PowerSeries k) (v : FormalQuantumGroup D.a d) (a b : Fin n) :
    matrixEntry a b (Λ.toMatrixRep.toHom (algebraMap (PowerSeries k) _ r * v)) =
      r * matrixEntry a b (Λ.toMatrixRep.toHom v) := by
  refine entry_mul_of_support (g := fun _ ↦ r) (fun x y ↦ ?_) (fun _ _ ↦ rfl) a
  change matrixEntry x y (Λ.toMatrixRep.toHom (FormalQuantumGroup.mk D.a d (scalarSeries r))) = _
  rw [MatrixRep.toHom_mk, HAdic.extend_scalarSeries, matrixEntry_scalarSeries]

/-- The weights of the nonzero entries of the column of `F i ^ m` at `top`. -/
theorem IsHighest.weight_of_entry_F_pow (hΛ : Λ.IsHighest top l) (i : I) (m : ℕ) {a : Fin n}
    (ha : matrixEntry a top (Λ.toMatrixRep.toHom (F D.a d i ^ m)) ≠ 0) (j : I) :
    Λ.weight a j = l j - (m : ℤ) * D.a j i := by
  have h := congrFun (Λ.weight_eq_add_of_entry_ne_zero (fun j ↦ H_mul_pow i j m) ha) j
  rw [h, Pi.add_apply, D.weightLattice_rootHom_apply, hΛ.weight_top]
  simp [CartanDatum.rootLattice_coroot_single, sub_eq_add_neg]

omit [CharZero k] in
/-- The commutator series acts diagonally. -/
theorem entry_kRatio (i : I) (a b : Fin n) :
    matrixEntry a b (Λ.toMatrixRep.toHom (FormalQuantumGroup.mk D.a d (kRatio d i (freeH i)))) =
      if a = b then kRatio d i (Λ.weight a i : k) else 0 := by
  rw [MatrixRep.toHom_mk, extend_kRatio d _ i (Λ.action_H i)]
  have hdg := mapAlgHom_kRatio d (Matrix.diagonalAlgHom k : (Fin n → k) →ₐ[k] _) i
    fun x ↦ (Λ.weight x i : k)
  simp only [Matrix.diagonalAlgHom_apply] at hdg
  have hev : ∀ x, mapAlgHom (Pi.evalAlgHom k (fun _ : Fin n ↦ k) x)
      (kRatio d i fun x ↦ (Λ.weight x i : k)) = kRatio d i (Λ.weight x i : k) := fun x ↦ by
    rw [mapAlgHom_kRatio]; rfl
  rw [← hdg]
  refine PowerSeries.ext fun N ↦ ?_
  rw [coeff_matrixEntry, mapAlgHom_apply, PowerSeries.coeff_map, RingHom.coe_coe,
    Matrix.diagonalAlgHom_apply, Matrix.diagonal_apply]
  split_ifs with h
  · rw [← hev a, mapAlgHom_apply, PowerSeries.coeff_map]; rfl
  · simp

/-- `E i F i ^ (m + 1)` at `top` is a multiple of `F i ^ m` at `top`. -/
theorem IsHighest.entry_E_mul_F_pow (hΛ : Λ.IsHighest top l) (hD : D.IsFiniteType) (i : I) :
    ∀ (m : ℕ) (a : Fin n), matrixEntry a top (Λ.toMatrixRep.toHom (E D.a d i * F D.a d i ^ m)) =
      stringSeries d i m (l i : k) * matrixEntry a top (Λ.toMatrixRep.toHom
        (F D.a d i ^ (m - 1))) := by
  intro m
  induction m with
  | zero =>
    intro a
    have hw : ∀ j, H D.a d j * E D.a d i - E D.a d i * H D.a d j =
        (D.rootLattice.coroot j (single i 1) : k) • E D.a d i := fun j ↦ by
      have h : FormalQuantumGroup.mk D.a d
          (C (freeH j * freeE i - freeE i * freeH j - (D.a j i : k) • freeE i)) =
          FormalQuantumGroup.mk D.a d 0 :=
        mk_eq_mk_iff.2 (by rw [sub_zero]; exact HAdic.subset_closedSpan _ (Rel.H_E j i))
      simp only [map_sub, map_mul, map_zero] at h
      rw [← smul_constant, map_smul, sub_eq_zero] at h
      simpa [H, E, CartanDatum.rootLattice_coroot_single] using h
    rw [pow_zero, mul_one, hΛ.entry_eq_zero_of_pos hD (Finsupp.single_nonneg.2 zero_le_one)
      (single_ne_zero.2 one_ne_zero) hw]
    simp [stringSeries]
  | succ m ih =>
    intro a
    have hFF : ∀ a, matrixEntry a top (Λ.toMatrixRep.toHom
        (F D.a d i * (E D.a d i * F D.a d i ^ m))) =
        stringSeries d i m (l i : k) *
          matrixEntry a top (Λ.toMatrixRep.toHom (F D.a d i ^ m)) := fun a ↦ by
      rw [entry_mul_of_eq (v' := F D.a d i ^ (m - 1)) ih]
      rcases m with _ | m
      · simp [stringSeries]
      · rw [← pow_succ', Nat.add_sub_cancel]
    have hK := entry_mul_of_support (v := F D.a d i ^ m) (r := kRatio d i ((l i : k) - 2 * (m : k)))
      (entry_kRatio (Λ := Λ) i) (fun x hx ↦ by
        rw [hΛ.weight_of_entry_F_pow i m hx i, D.a_self]
        push_cast
        ring_nf) a
    rw [pow_succ', ← mul_assoc, E_mul_F_eq, add_mul, mul_assoc, map_add,
      show ∀ u v, matrixEntry a top (u + v) = matrixEntry a top u + matrixEntry a top v from
        fun u v ↦ PowerSeries.ext fun N ↦ by simp, hFF, hK, Nat.add_sub_cancel, stringSeries,
      stringSeries, Finset.sum_range_succ, add_mul]

/-- The column of `F i ^ p` at `top` is not zero for `p ≤ l i`. -/
theorem IsHighest.exists_entry_F_pow_ne_zero (hΛ : Λ.IsHighest top l) (hD : D.IsFiniteType)
    (i : I) : ∀ p : ℕ, (p : ℤ) ≤ l i →
      ∃ a, matrixEntry a top (Λ.toMatrixRep.toHom (F D.a d i ^ p)) ≠ 0 := by
  intro p
  induction p with
  | zero =>
    refine fun _ ↦ ⟨top, ?_⟩
    rw [pow_zero, map_one, ← map_one (C : Matrix (Fin n) (Fin n) k →+* _), matrixEntry_C,
      Matrix.one_apply_eq, map_one]
    exact one_ne_zero
  | succ p ih =>
    intro hp
    by_contra hall
    simp only [not_exists, not_not] at hall
    obtain ⟨a, ha⟩ := ih (by push_cast at hp ⊢; omega)
    have h := hΛ.entry_E_mul_F_pow hD i (p + 1) a
    rw [Nat.add_sub_cancel, map_mul, matrixEntry_mul, Finset.sum_eq_zero (fun b _ ↦ by
      rw [hall b, mul_zero]), zero_eq_mul] at h
    refine h.resolve_right ha |> fun hS ↦ ?_
    have h0 := congrArg constantCoeff hS
    simp only [stringSeries, map_sum, map_zero, Classical.constantCoeff_kRatio,
      Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at h0
    have hsum : (2 : k) * ∑ x ∈ Finset.range (p + 1), (x : k) = (p + 1) * (p : k) := by
      have e : (∑ x ∈ Finset.range (p + 1), x) * 2 = (p + 1) * p := by
        rw [Finset.sum_range_id_mul_two, Nat.add_sub_cancel]
      rw [mul_comm]
      have e' := congrArg (Nat.cast : ℕ → k) e
      push_cast at e'
      exact e'
    rw [hsum, Nat.cast_succ, ← mul_sub, mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact Nat.cast_add_one_ne_zero p h0
    · have : (l i : ℤ) = (p : ℤ) := Int.cast_injective (α := k) (by
        push_cast; exact sub_eq_zero.1 h0)
      push_cast at hp
      omega

/-- `E i ^ j F i ^ p` at `top` is a multiple of `F i ^ (p - j)` at `top`. -/
theorem IsHighest.entry_E_pow_mul_F_pow (hΛ : Λ.IsHighest top l) (hD : D.IsFiniteType) (i : I)
    (p : ℕ) : ∀ (j : ℕ) (a : Fin n),
      matrixEntry a top (Λ.toMatrixRep.toHom (E D.a d i ^ j * F D.a d i ^ p)) =
        stringProduct d i p j (l i : k) *
          matrixEntry a top (Λ.toMatrixRep.toHom (F D.a d i ^ (p - j))) := by
  intro j
  induction j with
  | zero => simp [stringProduct]
  | succ j ih =>
    intro a
    rw [pow_succ', mul_assoc, entry_mul_of_eq (v' := F D.a d i ^ (p - j)) ih,
      hΛ.entry_E_mul_F_pow hD i (p - j), Nat.sub_sub, stringProduct, stringProduct,
      Finset.prod_range_succ, mul_assoc]

/-- The exponent `j` at the first position of a word. -/
def headExponent (i : I) (w : List I) (j : ℕ) : Fin (i :: w).length → ℕ :=
  Pi.single ⟨0, Nat.succ_pos _⟩ j

omit [CharZero k] in
/-- A combination of the roots of a longest word in the direction of its first letter uses only
the first position. -/
theorem eq_headExponent_of_sum_eq {i : I} {w : List I} (hw : D.IsReducedWord (i :: w))
    (hD : D.IsFiniteType) (m : Fin (i :: w).length → ℕ)
    (h : ∀ j ≠ i, (∑ r, m r • D.wordRoot (i :: w) r) j = 0) :
    m = headExponent i w (m ⟨0, Nat.succ_pos _⟩) := by
  classical
  have h0 : ∀ r, 0 ≤ D.wordRoot (i :: w) r := hw.wordRoot_nonneg hD
  funext r
  rcases eq_or_ne r ⟨0, Nat.succ_pos _⟩ with rfl | hr
  · simp [headExponent]
  rw [headExponent, Pi.single_eq_of_ne hr]
  by_contra hm
  have hsupp : ∀ j ≠ i, D.wordRoot (i :: w) r j = 0 := fun j hj ↦ by
    have hj0 := h j hj
    rw [Finsupp.finsetSum_apply] at hj0
    have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ by
      rw [Finsupp.smul_apply]; exact nsmul_nonneg (h0 x j) _).1 hj0 r (Finset.mem_univ r)
    rw [Finsupp.smul_apply, smul_eq_zero] at this
    exact this.resolve_left hm
  have hx : D.wordRoot (i :: w) r = D.wordRoot (i :: w) r i • single i 1 := by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hsupp j hj, hj]
  set x := D.wordRoot (i :: w) r i
  have hg : single ((i :: w).get r) (1 : ℤ) =
      x • (D.wordProd ((i :: w).take r)).symm (single i 1) := by
    rw [← map_smul, ← hx]
    exact ((D.wordProd ((i :: w).take r)).symm_apply_apply _).symm
  have h1 := congrArg (fun z : I →₀ ℤ ↦ z ((i :: w).get r)) hg
  simp only [Finsupp.single_eq_same, Finsupp.smul_apply, smul_eq_mul] at h1
  have hx1 : x = 1 := Int.eq_one_of_mul_eq_one_right (h0 r i) h1.symm
  rw [hx1, one_smul] at hx
  exact hr (hw.wordRoot_injective hD (hx.trans (CartanDatum.wordRoot_cons_zero i w).symm))

omit [CharZero k] in
/-- The combination at the first position. -/
theorem sum_headExponent (i : I) (w : List I) (j : ℕ) :
    ∑ r, headExponent i w j r • D.wordRoot (i :: w) r = j • single i (1 : ℤ) := by
  classical
  rw [Finset.sum_eq_single ⟨0, Nat.succ_pos _⟩
    (fun r _ hr ↦ by rw [headExponent, Pi.single_eq_of_ne hr, zero_smul]) (by simp)]
  rw [headExponent, Pi.single_eq_same, CartanDatum.wordRoot_cons_zero]

omit [CharZero k] in
/-- The monomial with exponents at the first position alone. -/
theorem pbwMonomial_headExponent [Fintype I] [DecidableEq I] (i : I) (w : List I) (j : ℕ)
    (κ : I → ℕ) :
    pbwMonomial D d (i :: w) (headExponent i w j) κ (headExponent i w j) =
      algebraMap (PowerSeries k) _ (invFactorial d i j) * F D.a d i ^ j * K D.a d
        (j • single i (1 : ℤ)) *
        cartanMonomial D.a d κ *
        (algebraMap (PowerSeries k) _ (invFactorial d i j) * E D.a d i ^ j) := by
  have hlist : ∀ f : Fin (i :: w).length → FormalQuantumGroup D.a d,
      (∀ r, r ≠ ⟨0, Nat.succ_pos _⟩ → f r = 1) →
      (List.ofFn f).reverse.prod = f ⟨0, Nat.succ_pos _⟩ := by
    intro f hf
    simp only [List.length_cons] at f hf ⊢
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_eq_one, one_mul]
    · simp
    · intro x hx
      obtain ⟨r, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hx)
      exact hf _ (Fin.succ_ne_zero r)
  have hone : ∀ r : Fin (i :: w).length, r ≠ ⟨0, Nat.succ_pos _⟩ → ∀ y : FormalQuantumGroup D.a d,
      algebraMap (PowerSeries k) _ (invFactorial d ((i :: w).get r) (headExponent i w j r)) *
        y ^ headExponent i w j r = 1 := fun r hr y ↦ by
    rw [headExponent, Pi.single_eq_of_ne hr, invFactorial_zero, map_one, pow_zero, mul_one]
  have hF : rootVectorF D.a d (i :: w) ⟨0, Nat.succ_pos _⟩ = F D.a d i := by
    simp [rootVectorF, F, braidWord, constSeries]
  have hE : rootVectorE D.a d (i :: w) ⟨0, Nat.succ_pos _⟩ = E D.a d i := by
    simp [rootVectorE, E, braidWord, constSeries]
  rw [pbwMonomial, sum_headExponent, hlist _ fun r hr ↦ hone r hr _,
    hlist _ fun r hr ↦ hone r hr _, hF, hE, headExponent, Pi.single_eq_same]
  rfl

omit [CharZero k] in
/-- `K γ` acts diagonally. -/
theorem entry_K [Fintype I] (γ : I →₀ ℤ) (a b : Fin n) :
    matrixEntry a b (Λ.toMatrixRep.toHom (K D.a d γ)) = if a = b then
      ((QuantumGroup.formalExp (∑ j, (γ j : k) * half d j * (Λ.weight a j : k)) : (PowerSeries k)ˣ)
        :
        PowerSeries k) else 0 := by
  have hx : Λ.action (∑ j, (algebraMap ℤ k (γ j) * half d j) • freeH j) =
      C (Matrix.diagonal fun x ↦ ∑ j, (γ j : k) * half d j * (Λ.weight x j : k)) := by
    simp only [map_sum, map_smul, Λ.action_H, smul_constant]
    rw [← map_sum]
    congr 1
    refine Matrix.ext fun x y ↦ ?_
    simp [Matrix.sum_apply, Matrix.diagonal_apply]
  rw [K, MatrixRep.toHom_mk, extend_expSeries_of_apply _ hx]
  refine HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_
  rw [← laurentMatrix_apply, laurentMatrix_expSeries_diagonal, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- The monomial of exponents `j` at the first letter, on `F i ^ p` at `top`. -/
theorem IsHighest.entry_simpleMonomial [Fintype I] [DecidableEq I] (hΛ : Λ.IsHighest top l)
    (hD : D.IsFiniteType) (i : I) (w : List I) {p j : ℕ} (hj : j ≤ p) (κ : I → ℕ) (a : Fin n) :
    matrixEntry a top (Λ.toMatrixRep.toHom
        (pbwMonomial D d (i :: w) (headExponent i w j) κ (headExponent i w j) * F D.a d i ^ p)) =
      invFactorial d i j * invFactorial d i j * stringProduct d i p j (l i : k) *
        ((QuantumGroup.formalExp ((j : k) * half d i * ((l i : k) - ((p - j : ℕ) : k) * 2)) :
          (PowerSeries k)ˣ) : PowerSeries k) *
        C (∏ x, ((d x : k) * ((l x : k) - ((p - j : ℕ) : k) * (D.a x i : k))) ^ κ x) *
        matrixEntry a top (Λ.toMatrixRep.toHom (F D.a d i ^ p)) := by
  set s := invFactorial d i j
  have hwt := fun {x : Fin n} ↦ hΛ.weight_of_entry_F_pow i (p - j) (a := x)
  rw [pbwMonomial_headExponent]
  simp only [mul_assoc]
  rw [entry_algebraMap_mul]
  -- the right part first
  have h1 : ∀ b, matrixEntry b top (Λ.toMatrixRep.toHom
      (algebraMap (PowerSeries k) _ s * (E D.a d i ^ j * F D.a d i ^ p))) =
      s * stringProduct d i p j (l i : k) *
        matrixEntry b top (Λ.toMatrixRep.toHom (F D.a d i ^ (p - j))) := fun b ↦ by
    rw [entry_algebraMap_mul, hΛ.entry_E_pow_mul_F_pow hD i p j b, mul_assoc]
  have h2 : ∀ b, matrixEntry b top (Λ.toMatrixRep.toHom
      (cartanMonomial D.a d κ * F D.a d i ^ (p - j))) =
      C (∏ x, ((d x : k) * ((l x : k) - ((p - j : ℕ) : k) * (D.a x i : k))) ^ κ x) *
        matrixEntry b top (Λ.toMatrixRep.toHom (F D.a d i ^ (p - j))) := fun b ↦
    entry_mul_of_support (fun x y ↦ by
      rw [toHom_cartanMonomial, matrixEntry_C, Matrix.diagonal_apply, apply_ite C, map_zero])
      (fun x hx ↦ by simp [hwt hx]) b
  have h3 : ∀ b, matrixEntry b top (Λ.toMatrixRep.toHom
      (K D.a d (j • single i (1 : ℤ)) * F D.a d i ^ (p - j))) =
      ((QuantumGroup.formalExp ((j : k) * half d i * ((l i : k) - ((p - j : ℕ) : k) * 2)) :
          (PowerSeries k)ˣ) : PowerSeries k) *
        matrixEntry b top (Λ.toMatrixRep.toHom (F D.a d i ^ (p - j))) := fun b ↦
    entry_mul_of_support (entry_K _) (fun x hx ↦ by
      congr 2
      rw [Finset.sum_eq_single i (fun y _ hy ↦ by simp [Finsupp.single_eq_of_ne hy]) (by simp),
        hwt hx, D.a_self]
      simp) b
  generalize hP : C (∏ x, ((d x : k) * ((l x : k) - ((p - j : ℕ) : k) * (D.a x i : k))) ^ κ x) = P
    at h2 ⊢
  rw [entry_mul_of_eq (v' := K D.a d (j • single i (1 : ℤ)) *
      (cartanMonomial D.a d κ * F D.a d i ^ (p - j))) (fun b ↦ entry_mul_of_eq
        (v' := cartanMonomial D.a d κ * F D.a d i ^ (p - j)) (fun b ↦ entry_mul_of_eq h1 b) b),
    entry_mul_of_eq (v' := K D.a d (j • single i (1 : ℤ)) * F D.a d i ^ (p - j))
      (fun b ↦ entry_mul_of_eq h2 b),
    entry_mul_of_eq h3, ← pow_add, Nat.add_sub_cancel' hj]
  simp only [s]
  ring_nf

/-- The monomials without such exponents vanish on `F i ^ p` at `top` between weights differing
by `p α_i`. -/
theorem IsHighest.entry_monomial_mul_F_pow_eq_zero [Fintype I] [DecidableEq I]
    (hΛ : Λ.IsHighest top l) {i : I} {w : List I} (h : IsStandardData D d (i :: w)) {p : ℕ}
    (J : (Fin (i :: w).length → ℕ) × (I → ℕ) × (Fin (i :: w).length → ℕ))
    (hJ : ∀ j ≤ p, ¬(J.1 = headExponent i w j ∧ J.2.2 = headExponent i w j)) {a : Fin n}
    (ha : matrixEntry a top (Λ.toMatrixRep.toHom (F D.a d i ^ p)) ≠ 0) :
    matrixEntry a top
      (Λ.toMatrixRep.toHom (pbwMonomial D d (i :: w) J.1 J.2.1 J.2.2 * F D.a d i ^ p)) = 0 := by
  obtain ⟨m, κ, q⟩ := J
  dsimp only at hJ ⊢
  have hD := h.isFiniteType
  have hred := h.isLongestWord.1
  have hT : ∀ i, ∃ f : FormalQuantumGroup D.a d →ₐ[k] FormalQuantumGroup D.a d, ∀ u,
      f (FormalQuantumGroup.mk D.a d u) =
        FormalQuantumGroup.mk D.a d (HAdic.extend (braidSymmetry D.a d i) u) := fun i ↦ by
    obtain ⟨T, hT⟩ := exists_braidSymmetry_hom_of_scaling hD (one_ne_zero (α := k))
      (fun j ↦ by rw [one_mul]; exact h.coe_scaling j) i
    exact ⟨T.restrictScalars k, hT⟩
  have hwt : ∀ (m q : Fin (i :: w).length → ℕ) (κ : I → ℕ) (x : I), H D.a d x *
      (pbwMonomial D d (i :: w) m κ q * F D.a d i ^ p) -
      pbwMonomial D d (i :: w) m κ q * F D.a d i ^ p * H D.a d x =
      (D.rootLattice.coroot x (∑ r, q r • D.wordRoot (i :: w) r -
        ∑ r, m r • D.wordRoot (i :: w) r - (p : ℤ) • single i 1) : k) •
        (pbwMonomial D d (i :: w) m κ q * F D.a d i ^ p) := fun m q κ x ↦ by
    rw [H_mul_mul_sub_mul_mul_H (H_mul_pbwMonomial_of_descent hT _ m q κ x) (H_mul_pow i x p)]
    congr 1
    simp [sub_eq_add_neg]
  have hsum0 := fun m : Fin (i :: w).length → ℕ ↦ (sum_wordRoot_nonneg hred hD m).1
  by_contra hne
  rw [pbwMonomial_eq_mul, mul_assoc, map_mul, matrixEntry_mul] at hne
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hb' := right_ne_zero_of_mul hb
  have e := Λ.weight_eq_add_of_entry_ne_zero (hwt 0 q 0) hb'
  obtain ⟨η, hη, hη'⟩ := hΛ.weight_le b
  rw [hη', hΛ.weight_top] at e
  have hq : η + ∑ r, q r • D.wordRoot (i :: w) r - (p : ℤ) • single i 1 = 0 :=
    hD.eq_zero_of_rootHom_eq_zero (by
      simp only [map_add, map_sub, Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero] at e ⊢
      linear_combination (norm := abel) (-1 : ℤ) • e)
  obtain ⟨j, rfl⟩ : ∃ j, q = headExponent i w j := ⟨_, eq_headExponent_of_sum_eq hred hD q
    fun x hx ↦ by
      have := DFunLike.congr_fun hq x
      simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.coe_zero,
        Pi.zero_apply, Finsupp.single_eq_of_ne hx, smul_zero, sub_zero] at this
      have h1 : (0 : ℤ) ≤ η x := hη x
      have h2 : (0 : ℤ) ≤ (∑ r, q r • D.wordRoot (i :: w) r) x := hsum0 q x
      omega⟩
  have hjp : j ≤ p := by
    rw [sum_headExponent] at hq
    have := DFunLike.congr_fun hq i
    simp at this
    have h1 : (0 : ℤ) ≤ η i := hη i
    omega
  have e2 := Λ.weight_eq_add_of_entry_ne_zero (u := pbwMonomial D d (i :: w) m κ
      (headExponent i w j) * F D.a d i ^ p) (hwt m (headExponent i w j) κ) (a := a) (b := top) (by
    rw [pbwMonomial_eq_mul, mul_assoc, map_mul, matrixEntry_mul]; exact hne)
  rw [Λ.weight_eq_add_of_entry_ne_zero (fun x ↦ H_mul_pow i x p) ha, add_left_cancel_iff] at e2
  have hm := hD.eq_zero_of_rootHom_eq_zero (x := -((p : ℤ) • single i 1) -
      (∑ r, headExponent i w j r • D.wordRoot (i :: w) r -
        ∑ r, m r • D.wordRoot (i :: w) r - (p : ℤ) • single i 1)) (by
    rw [map_sub, e2, sub_self])
  have hm' : ∑ r, m r • D.wordRoot (i :: w) r = j • single i 1 := by
    rw [sum_headExponent] at hm
    linear_combination (norm := abel) hm
  have hmj := eq_headExponent_of_sum_eq hred hD m fun x hx ↦ by
    rw [hm', Finsupp.smul_apply, Finsupp.single_eq_of_ne hx, smul_zero]
  refine hJ j hjp ⟨?_, rfl⟩
  rw [hmj, sum_headExponent] at hm'
  have := DFunLike.congr_fun hm' i
  simp at this
  exact hmj.trans (congrArg (headExponent i w) this)

end LatticeRep

end Canon.FormalQuantumGroup

end
