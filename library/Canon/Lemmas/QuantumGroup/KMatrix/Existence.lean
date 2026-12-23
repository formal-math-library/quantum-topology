/-
The existence of a universal K-matrix.
-/
import Canon.Lemmas.FurtherTheorems.QuasiKMatrix.Universal
import Canon.Lemmas.QuantumGroup.QuantumWeyl.WeightModule
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SplittingField.Construction

/-!
# Universal K-matrices exist

* `QuantumGroup.OIntRep.exists_isUniversalKMatrix_of_roots`: when `s` is a square and the
  negatives of the parameters `c_i` have roots of order the index, there is a universal K-matrix.
* `QuantumGroup.OIntRep.exists_isUniversalKMatrix`: the same over an algebraically closed field.
* `QuantumGroup.OIntRep.exists_finiteExtension_roots`: a finite extension has these roots.
* `QuantumGroup.exists_ringHom_map_X_zpow`: `q = s ^ D` is the value at `q` of a ring
  homomorphism out of `ℚ(q)` for transcendental `s` and `D ≠ 0`.
-/

universe u

namespace QuantumGroup

/-- A nonzero power of a transcendental unit is the value at `q` of a ring homomorphism out of
`ℚ(q)`. -/
theorem exists_ringHom_map_X_zpow {k : Type*} [Field k] [Algebra ℚ k] {s : kˣ}
    (hs : Transcendental ℚ (s : k)) {n : ℤ} (hn : n ≠ 0) :
    ∃ σ : RatFunc ℚ →+* k, σ RatFunc.X = ((s ^ n : kˣ) : k) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]
    exact exists_ringHom_map_X (hs.pow (by omega))
  · rw [zpow_neg, zpow_natCast]
    refine exists_ringHom_map_X_inv ?_
    rw [Units.val_pow_eq_pow_val]
    exact hs.pow (by omega)

namespace OIntRep

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [CharZero k] [hfin : Fact C.IsFiniteType] {s : kˣ}
  [hq : Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]

/-- **A universal K-matrix exists** for `B_{c,s}` when `s` is a square and every `-c_i` has a root
of order the index. -/
theorem exists_isUniversalKMatrix_of_roots (hC : C.IsFiniteType)
    {σ : RatFunc ℚ →+* k} (hσ : σ RatFunc.X = ((s ^ C.index : kˣ) : k)) {X : Set I}
    {τ : Equiv.Perm I} (hadm : C.IsFormAdmissiblePair X τ) {w : List I}
    (hw : C.IsLongestWordIn X w) {c t : {i // i ∉ X} → k}
    (hct : C.IsWordAdmissibleParameters X τ w c t) {τ₀ : Equiv.Perm I}
    (hτ₀ : C.IsOppositionInvolution τ₀) (hφ : C.IsFormAutomorphism (τ₀.trans τ))
    (hs : IsSquare (s : k)) (hc : ∀ i, ∃ r : k, r ^ C.index.natAbs = -c i) :
    ∃ K, IsUniversalKMatrix (hφ.equiv k _)
      (Uq.wordSubalgebra k (s ^ C.index) C X τ w c t) K := by
  obtain ⟨w₀, hw₀⟩ := hC.exists_isLongestWord
  exact (FurtherTheorems.QuasiKMatrix.exists_isUniversalKMatrix_highest hσ hadm hw hct hτ₀ hφ hw₀ hs
    hc).imp fun _ h => h.1

/-- **A universal K-matrix exists** for `B_{c,s}` over an algebraically closed field. -/
theorem exists_isUniversalKMatrix [IsAlgClosed k] (hC : C.IsFiniteType)
    {σ : RatFunc ℚ →+* k} (hσ : σ RatFunc.X = ((s ^ C.index : kˣ) : k)) {X : Set I}
    {τ : Equiv.Perm I} (hadm : C.IsFormAdmissiblePair X τ) {w : List I}
    (hw : C.IsLongestWordIn X w) {c t : {i // i ∉ X} → k}
    (hct : C.IsWordAdmissibleParameters X τ w c t) {τ₀ : Equiv.Perm I}
    (hτ₀ : C.IsOppositionInvolution τ₀) (hφ : C.IsFormAutomorphism (τ₀.trans τ)) :
    ∃ K, IsUniversalKMatrix (hφ.equiv k _)
      (Uq.wordSubalgebra k (s ^ C.index) C X τ w c t) K :=
  exists_isUniversalKMatrix_of_roots hC hσ hadm hw hct hτ₀ hφ
    (let ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self (s : k); ⟨r, hr⟩)
    fun _ => IsAlgClosed.exists_pow_nat_eq _ (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2
        (C.index_ne_zero hC)))

omit [CharZero k] hfin hq in
/-- A field has a finite extension in which a given element is a square and given elements have
roots of a given nonzero order. -/
theorem exists_finiteExtension_roots {ι : Type*} [Finite ι] (a : k) (b : ι → k) {n : ℕ}
    (hn : n ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : FiniteDimensional k L),
      IsSquare (algebraMap k L a) ∧ ∀ i, ∃ r : L, r ^ n = algebraMap k L (b i) := by
  classical
  have := Fintype.ofFinite ι
  open Polynomial in
  set P : k[X] := (X ^ 2 - C a) * ∏ i, (X ^ n - C (b i)) with hP
  have h0 : ∀ {m : ℕ}, m ≠ 0 → ∀ z : k, (Polynomial.X ^ m - Polynomial.C z : Polynomial k) ≠ 0 :=
    fun hm z => Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hm) z
  have hPn : P.map (algebraMap k P.SplittingField) ≠ 0 :=
    Polynomial.map_ne_zero (mul_ne_zero (h0 two_ne_zero a)
      (Finset.prod_ne_zero_iff.2 fun i _ => h0 hn (b i)))
  have root : ∀ {m : ℕ}, m ≠ 0 → ∀ z : k, (Polynomial.X ^ m - Polynomial.C z : Polynomial k) ∣ P →
      ∃ r : P.SplittingField, r ^ m = algebraMap k _ z := fun {m} hm z hdvd => by
    have hsp := (Polynomial.SplittingField.splits P).of_dvd hPn (Polynomial.map_dvd _ hdvd)
    obtain ⟨r, hr⟩ := hsp.exists_eval_eq_zero (by
      rw [Polynomial.degree_map, Polynomial.degree_X_pow_sub_C (Nat.pos_of_ne_zero hm)]
      exact_mod_cast hm)
    exact ⟨r, by simpa [sub_eq_zero] using hr⟩
  refine ⟨P.SplittingField, inferInstance, inferInstance, inferInstance, ?_, fun i =>
    root hn (b i) (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _)⟩
  obtain ⟨r, hr⟩ := root two_ne_zero a (dvd_mul_right _ _)
  exact ⟨r, by rw [← hr, sq]⟩

omit [CharZero k] hfin hq [Fintype I] [DecidableEq I] in
/-- Admissible parameters stay admissible under an extension of the field. -/
theorem isAdmissibleParameters_map {L : Type*} [Field L] (f : k →+* L) {X : Set I}
    {τ : Equiv.Perm I} {w : List I} {c t : {i // i ∉ X} → k}
    (h : C.IsWordAdmissibleParameters X τ w c t) :
    C.IsWordAdmissibleParameters X τ w (fun i => f (c i)) fun i => f (t i) :=
  ⟨fun i => (map_ne_zero f).2 (h.1 i), fun i j hij hne hp => congrArg f (h.2.1 i j hij hne hp),
    fun j hj => h.2.2 j fun h0 => hj (by simp only [h0, map_zero])⟩

end OIntRep

end QuantumGroup
