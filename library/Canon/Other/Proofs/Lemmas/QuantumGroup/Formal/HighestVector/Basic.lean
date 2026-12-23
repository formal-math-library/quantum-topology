import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.BraidDescent
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.LatticeWeights
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootVectorWeight
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.PBWSimple
import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord.Roots
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.StandardData

/-!
# PBW monomials at a highest weight vector

In a lattice representation with a basis vector `top` of highest weight `l`, generating under the
`F i`, the monomial `F^(m) K_m H^κ E^(n)` has diagonal entry at `top` zero unless `m` and `n`
vanish, and then `∏ (d_j l_j) ^ κ_j`. An endomorphism commuting with all `F i` which takes `top` to
a multiple of itself is that scalar.

## Main definitions

* `Canon.FormalQuantumGroup.LatticeRep.IsHighest`: a generating highest weight vector.

## Main statements

* `Canon.FormalQuantumGroup.exists_isHighest`: such representations for the dominant weights.
* `Canon.FormalQuantumGroup.LatticeRep.IsHighest.entry_pbwMonomial`: the diagonal entries.
* `Canon.FormalQuantumGroup.LatticeRep.IsHighest.eq_scalarSeries`: the scalar.
-/

noncomputable section

open Finsupp PowerSeries

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] {D : CartanDatum I} {c : k}
  {d : I → kˣ} {n : ℕ}

namespace LatticeRep

variable (Λ : LatticeRep D c d n)

/-- The basis vector `top` is the only one of weight `l`, all weights lie below `l`, and the words
in the `F i` at `top` span. -/
structure IsHighest (top : Fin n) (l : I → ℤ) : Prop where
  /-- The weight of `top`. -/
  weight_top : Λ.weight top = l
  /-- No other basis vector has the weight `l`. -/
  eq_top : ∀ a, Λ.weight a = l → a = top
  /-- The weights lie below `l`. -/
  weight_le : ∀ a, ∃ η, 0 ≤ η ∧ Λ.weight a = l - D.weightLattice.rootHom η
  /-- The words in the `F i` at `top` span. -/
  span_eq_top : Submodule.span (PowerSeries k)
    (Set.range fun w : List I ↦ fun a ↦ matrixEntry a top (Λ.action (w.map freeF).prod)) = ⊤

/-- The value of a generator `H j`. -/
theorem toHom_H (j : I) :
    Λ.toMatrixRep.toHom (H D.a d j) =
      C (Matrix.diagonal fun a ↦ (Λ.weight a j : k)) := by
  rw [H, MatrixRep.toHom_mk, HAdic.extend_apply_C, Λ.action_H]

omit [Algebra ℚ k] in
/-- The entries of a constant series. -/
theorem matrixEntry_C {m : Type*} [Fintype m] [DecidableEq m] (a b : m) (M : Matrix m m k) :
    matrixEntry a b (C M) = C (M a b) := by
  refine PowerSeries.ext fun p ↦ ?_
  rw [coeff_matrixEntry, coeff_C, coeff_C]
  split_ifs <;> simp

/-- An element of weight `γ` has entries only between weights differing by `γ`. -/
theorem weight_eq_add_of_entry_ne_zero [CharZero k] {u : FormalQuantumGroup D.a d} {γ : I →₀ ℤ}
    (hu : ∀ j, H D.a d j * u - u * H D.a d j = (D.rootLattice.coroot j γ : k) • u) {a b : Fin n}
    (h : matrixEntry a b (Λ.toMatrixRep.toHom u) ≠ 0) :
    Λ.weight a = Λ.weight b + D.weightLattice.rootHom γ := by
  funext j
  have hd := congrArg (fun z ↦ matrixEntry a b (Λ.toMatrixRep.toHom z))
    (eq_add_of_sub_eq (hu j))
  simp only [map_add, map_mul, map_smul, toHom_H] at hd
  have hl : matrixEntry a b (C (Matrix.diagonal fun x ↦ (Λ.weight x j : k)) *
      Λ.toMatrixRep.toHom u) = C (Λ.weight a j : k) * matrixEntry a b (Λ.toMatrixRep.toHom u) := by
    rw [matrixEntry_mul, Finset.sum_eq_single a]
    · rw [matrixEntry_C, Matrix.diagonal_apply_eq]
    · exact fun x _ hx ↦ by rw [matrixEntry_C, Matrix.diagonal_apply_ne' _ hx, map_zero, zero_mul]
    · simp
  have hr : matrixEntry a b ((D.rootLattice.coroot j γ : k) • Λ.toMatrixRep.toHom u +
      Λ.toMatrixRep.toHom u * C (Matrix.diagonal fun x ↦ (Λ.weight x j : k))) =
      C ((D.rootLattice.coroot j γ : k) + (Λ.weight b j : k)) *
        matrixEntry a b (Λ.toMatrixRep.toHom u) := by
    refine PowerSeries.ext fun p ↦ ?_
    rw [coeff_matrixEntry, coeff_C_mul, coeff_matrixEntry, map_add, coeff_smul, coeff_mul_C,
      Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
    ring
  rw [hl, hr] at hd
  have := C_injective (mul_right_cancel₀ h hd)
  rw [Pi.add_apply, D.weightLattice_rootHom_apply]
  refine Int.cast_injective (α := k) ?_
  push_cast
  rw [this, add_comm]

/-- The entries of an element of weight `γ` in the column of `top` vanish for `γ` positive. -/
theorem IsHighest.entry_eq_zero_of_pos [CharZero k] {top : Fin n} {l : I → ℤ}
    {Λ : LatticeRep D c d n} (hΛ : Λ.IsHighest top l) (hD : D.IsFiniteType)
    {u : FormalQuantumGroup D.a d} {γ : I →₀ ℤ} (hγ : 0 ≤ γ) (hγ0 : γ ≠ 0)
    (hu : ∀ j, H D.a d j * u - u * H D.a d j = (D.rootLattice.coroot j γ : k) • u) (a : Fin n) :
    matrixEntry a top (Λ.toMatrixRep.toHom u) = 0 := by
  by_contra h
  have e := Λ.weight_eq_add_of_entry_ne_zero hu h
  obtain ⟨η, hη, hη'⟩ := hΛ.weight_le a
  rw [hη', hΛ.weight_top] at e
  have h0 : η + γ = 0 := hD.eq_zero_of_rootHom_eq_zero (by
    rw [map_add]
    linear_combination (norm := abel) (-1 : ℤ) • e)
  exact hγ0 (le_antisymm ((le_add_of_nonneg_left hη).trans h0.le) hγ)

omit [Algebra ℚ k] in
/-- An entry of a substituted series. -/
theorem matrixEntry_squareParameter {m : Type*} [Fintype m] [DecidableEq m] (a b : m)
    (u : PowerSeries (Matrix m m k)) :
    matrixEntry a b (HAdic.squareParameter (k := k) u) =
      HAdic.squareParameter (k := k) (matrixEntry a b u) := by
  refine PowerSeries.ext fun p ↦ ?_
  rw [coeff_matrixEntry, HAdic.coeff_squareParameter, HAdic.coeff_squareParameter]
  split_ifs <;> simp

omit [Algebra ℚ k] in
/-- The entries of a scalar series. -/
theorem matrixEntry_scalarSeries {m : Type*} [Fintype m] [DecidableEq m] (a b : m)
    (r : PowerSeries k) :
    matrixEntry a b (scalarSeries r : PowerSeries (Matrix m m k)) = if a = b then r else 0 := by
  refine PowerSeries.ext fun p ↦ ?_
  rw [coeff_matrixEntry, scalarSeries, PowerSeries.coeff_map, Matrix.algebraMap_eq_diagonal,
    Matrix.diagonal_apply]
  split_ifs <;> simp

/-- An endomorphism over series in `t = √ℏ` commuting with the `F i` which takes `top` to a
multiple of itself is that scalar. -/
theorem IsHighest.eq_scalarSeries {top : Fin n} {l : I → ℤ} {Λ : LatticeRep D c d n}
    (hΛ : Λ.IsHighest top l) {M : PowerSeries (Matrix (Fin n) (Fin n) k)} {r : PowerSeries k}
    (htop : ∀ a, matrixEntry a top M = if a = top then r else 0)
    (hcomm : ∀ i, Commute M (HAdic.squareParameter (k := k) (Λ.action (freeF i)))) :
    M = scalarSeries r := by
  classical
  set σ : PowerSeries k →ₐ[k] PowerSeries k := HAdic.squareParameter (k := k)
  have hlist : ∀ w : List I,
      Commute M (HAdic.squareParameter (k := k) (Λ.action (w.map freeF).prod)) := fun w ↦ by
    induction w with
    | nil => simp
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, map_mul, map_mul]
      exact (hcomm i).mul_right ih
  have key : ∀ v : Fin n → PowerSeries k, ∀ a,
      ∑ b, matrixEntry a b M * σ (v b) = r * σ (v a) := by
    intro v
    have hv : v ∈ Submodule.span (PowerSeries k) (Set.range fun w : List I ↦
        fun a ↦ matrixEntry a top (Λ.action (w.map freeF).prod)) := hΛ.span_eq_top ▸ trivial
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, rfl⟩ := hx
      intro a
      have h := congrArg (matrixEntry a top) (hlist w).eq
      simp only [matrixEntry_mul, matrixEntry_squareParameter, htop] at h
      rw [h, Finset.sum_eq_single top (fun b _ hb ↦ by rw [if_neg hb, mul_zero]) (by simp),
        if_pos rfl, mul_comm]
    | zero => simp
    | add x y _ _ hx hy => intro a; simp [mul_add, Finset.sum_add_distrib, hx a, hy a]
    | smul s x _ hx =>
      intro a
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      rw [mul_left_comm r, ← hx a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ mul_left_comm _ _ _
  refine PowerSeries.ext fun p ↦ Matrix.ext fun a b ↦ ?_
  have h := key (Pi.single b 1) a
  rw [Finset.sum_eq_single b (fun x _ hx ↦ by rw [Pi.single_eq_of_ne hx, map_zero, mul_zero])
    (by simp), Pi.single_eq_same, map_one, mul_one] at h
  rw [← coeff_matrixEntry, ← coeff_matrixEntry, h, matrixEntry_scalarSeries]
  rcases eq_or_ne a b with rfl | hab
  · rw [if_pos rfl, Pi.single_eq_same, map_one, mul_one]
  · rw [if_neg hab, Pi.single_eq_of_ne hab, map_zero, mul_zero]

end LatticeRep

omit [Algebra ℚ k] in
/-- The combination with natural coefficients of the roots of a reduced word is nonnegative, and
zero only if the coefficients are. -/
theorem sum_wordRoot_nonneg {w : List I} (hw : D.IsReducedWord w) (hD : D.IsFiniteType)
    (m : Fin w.length → ℕ) :
    0 ≤ ∑ r, m r • D.wordRoot w r ∧ (∑ r, m r • D.wordRoot w r = 0 → m = 0) := by
  have h0 : ∀ r, 0 ≤ m r • D.wordRoot w r := fun r ↦ nsmul_nonneg (hw.wordRoot_nonneg hD r) _
  refine ⟨Finset.sum_nonneg fun r _ ↦ h0 r, fun h ↦ funext fun r ↦ ?_⟩
  have hr := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ h0 r).1 h r (Finset.mem_univ r)
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, D.wordRoot w r i ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact CartanDatum.wordRoot_ne_zero w r (Finsupp.ext hall)
  have := congrArg (fun x : I →₀ ℤ ↦ x i) hr
  simp only [Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, smul_eq_zero] at this
  exact this.elim hne hi

variable [Fintype I] [DecidableEq I] [CharZero k] {w : List I}

omit [CharZero k] in
/-- A monomial is that without its `E`-part times that of its `E`-part alone. -/
theorem pbwMonomial_eq_mul (m q : Fin w.length → ℕ) (κ : I → ℕ) :
    pbwMonomial D d w m κ q = pbwMonomial D d w m κ 0 * pbwMonomial D d w 0 0 q := by
  simp [pbwMonomial, mul_assoc]

namespace LatticeRep

variable (Λ : LatticeRep D c d n)

omit [CharZero k] [DecidableEq I] in
/-- A Cartan monomial acts diagonally. -/
theorem toHom_cartanMonomial (κ : I → ℕ) :
    Λ.toMatrixRep.toHom (cartanMonomial D.a d κ) =
      C (Matrix.diagonal fun a ↦ ∏ j, ((d j : k) * (Λ.weight a j : k)) ^ κ j) := by
  let f : (Fin n → k) →* PowerSeries (Matrix (Fin n) (Fin n) k) :=
    (PowerSeries.C : Matrix (Fin n) (Fin n) k →+* _).toMonoidHom.comp
      (Matrix.diagonalRingHom (Fin n) k).toMonoidHom
  have hd : ∀ j, Λ.toMatrixRep.toHom ((d j : k) • H D.a d j) =
      f fun a ↦ (d j : k) * (Λ.weight a j : k) := fun j ↦ by
    rw [map_smul, toHom_H, smul_constant, ← Matrix.diagonal_smul]
    rfl
  rw [cartanMonomial]
  refine (Finset.map_noncommProd _ _ _ Λ.toMatrixRep.toHom).trans ?_
  refine (Finset.noncommProd_congr rfl (g := f ∘ fun j a ↦ ((d j : k) * (Λ.weight a j : k)) ^ κ j)
    (fun j _ ↦ ?_) _).trans ?_
  · rw [map_pow, hd, Function.comp_apply, ← map_pow]
    rfl
  · exact (Finset.map_noncommProd _ (fun j a ↦ ((d j : k) * (Λ.weight a j : k)) ^ κ j)
      (fun _ _ _ _ _ ↦ Commute.all _ _) f).symm.trans (by
        rw [Finset.noncommProd_eq_prod]
        exact congrArg (PowerSeries.C ∘ Matrix.diagonal) (Finset.prod_fn _ _))

/-- The diagonal entry of a monomial at a highest weight vector. -/
theorem IsHighest.entry_pbwMonomial {top : Fin n} {l : I → ℤ} {Λ : LatticeRep D c d n}
    (hΛ : Λ.IsHighest top l) (h : IsStandardData D d w) (J : (Fin w.length → ℕ) × (I → ℕ) ×
      (Fin w.length → ℕ)) :
    matrixEntry top top (Λ.toMatrixRep.toHom (pbwMonomial D d w J.1 J.2.1 J.2.2)) =
      if J.1 = 0 ∧ J.2.2 = 0 then C (∏ j, ((d j : k) * (l j : k)) ^ J.2.1 j) else 0 := by
  obtain ⟨m, κ, q⟩ := J
  dsimp only
  have hD := h.isFiniteType
  have hT : ∀ i, ∃ f : FormalQuantumGroup D.a d →ₐ[k] FormalQuantumGroup D.a d, ∀ u,
      f (FormalQuantumGroup.mk D.a d u) =
        FormalQuantumGroup.mk D.a d (HAdic.extend (braidSymmetry D.a d i) u) := fun i ↦ by
    obtain ⟨T, hT⟩ := exists_braidSymmetry_hom_of_scaling hD (one_ne_zero (α := k))
      (fun j ↦ by rw [one_mul]; exact h.coe_scaling j) i
    exact ⟨T.restrictScalars k, hT⟩
  by_cases hq : q = 0
  · subst hq
    by_cases hm : m = 0
    · subst hm
      rw [if_pos ⟨rfl, rfl⟩, pbwMonomial_cartan, toHom_cartanMonomial, matrixEntry_C,
        Matrix.diagonal_apply_eq, hΛ.weight_top]
    · rw [if_neg fun e ↦ hm e.1]
      by_contra hne
      have e := Λ.weight_eq_add_of_entry_ne_zero
        (H_mul_pbwMonomial_of_descent hT w m 0 κ) hne
      rw [left_eq_add] at e
      refine hm ((sum_wordRoot_nonneg h.isLongestWord.1 hD m).2 ?_)
      simpa using hD.eq_zero_of_rootHom_eq_zero e
  · rw [if_neg fun e ↦ hq e.2, pbwMonomial_eq_mul, map_mul, matrixEntry_mul,
      Finset.sum_eq_zero fun a _ ↦ ?_]
    obtain ⟨h0, h1⟩ := sum_wordRoot_nonneg h.isLongestWord.1 hD q
    rw [hΛ.entry_eq_zero_of_pos hD h0 (fun e ↦ hq (h1 e))
      (fun j ↦ by simpa using H_mul_pbwMonomial_of_descent hT w 0 q 0 j), mul_zero]

omit [Fintype I] [DecidableEq I] in
/-- An element commuting with all `H j` has no entries between different weights, so that at a
highest weight vector its column is diagonal. -/
theorem IsHighest.entry_eq_zero_of_commute {top : Fin n} {l : I → ℤ} {Λ : LatticeRep D c d n}
    (hΛ : Λ.IsHighest top l) {M : PowerSeries (Matrix (Fin n) (Fin n) k)}
    (hM : ∀ j, Commute M (C (Matrix.diagonal fun a ↦ (Λ.weight a j : k)))) {a : Fin n}
    (ha : a ≠ top) : matrixEntry a top M = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 fun e ↦ ha (hΛ.eq_top a (e.trans hΛ.weight_top))
  refine PowerSeries.ext fun p ↦ ?_
  have e : coeff p (M * C (Matrix.diagonal fun b ↦ (Λ.weight b j : k))) a top =
      coeff p (C (Matrix.diagonal fun b ↦ (Λ.weight b j : k)) * M) a top := by rw [(hM j).eq]
  rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul, Matrix.mul_diagonal,
    Matrix.diagonal_mul] at e
  rw [coeff_matrixEntry, map_zero]
  by_contra hne
  exact hj (Int.cast_injective (α := k) (mul_left_cancel₀ hne (e.trans (mul_comm _ _)))).symm

end LatticeRep

omit [Fintype I] [DecidableEq I] [CharZero k] in
/-- The dominant weights have representations with a generating highest weight vector. -/
theorem exists_isHighest (hD : D.IsFiniteType) (hc : c ≠ 0) (hd : ∀ i, (d i : k) = c * D.d i)
    {l : I → ℤ} (hl : D.weightLattice.IsDominant l) :
    ∃ (n : ℕ) (Λ : LatticeRep D c d n) (top : Fin n), Λ.IsHighest top l := by
  obtain ⟨n, Λ, e, top, htop, he, -, hspan⟩ := exists_latticeRep hD hc hd hl
  obtain ⟨w, hw⟩ := hD.exists_isLongestWord
  refine ⟨n, Λ, top, htop, fun a ha ↦ ?_, Λ.exists_weight_eq_sub e he hD hc hl, hspan⟩
  have hcard := Λ.card_weight_eq_sub e he hD hc hl hw (η := 0) fun i ↦ by
    simpa [CartanDatum.weightLattice] using hl i
  have h1 : Nat.card {m : Fin w.length → ℕ // ∑ r, m r • D.wordRoot w r = 0} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b ↦ Subtype.ext (((sum_wordRoot_nonneg hw.1 hD a.1).2 a.2).trans
      ((sum_wordRoot_nonneg hw.1 hD b.1).2 b.2).symm)⟩, ⟨0, by simp⟩⟩
  rw [h1, map_zero, sub_zero, Nat.card_eq_one_iff_unique] at hcard
  exact congrArg Subtype.val
    (@Subsingleton.elim _ hcard.1 (⟨a, ha⟩ : {t // Λ.weight t = l}) ⟨top, htop⟩)

end Canon.FormalQuantumGroup

end
