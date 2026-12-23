/-
Existence and uniqueness of the braiding and of the ribbon twist of `Rep_q^fd(G)` with the values
of the data of a bilinear form, over an integral domain and over the ring of Laurent polynomials.
-/
import Canon.QuantumGroup.LusztigRepBraiding
import Canon.Lemmas.QuantumGroup.LusztigRep.RibbonExists
import Canon.Lemmas.QuantumGroup.LusztigRep.BraidedUnique
import Canon.Lemmas.QuantumGroup.LusztigRep.BraidedSl2
import Canon.Lemmas.QuantumGroup.ReductiveTwoRho
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The braiding and the ribbon twist of the data `D`: existence and uniqueness

Let `G` be a connected reductive group and `D : QuantumGroup.RibbonDatum G k q` the data of the
braiding and of the ribbon structure of `Rep_q(G)` over a commutative ring `k`.  A braiding of
`Rep_q^fd(G)` has the values of the braiding of `q^B` on highest weight vectors when
`FreeLusztigRep.IsRMatrixBraiding D` holds, and a natural automorphism `θ` of the identity functor
is then a ribbon structure with the values of the ribbon structure of `φ` when
`FreeLusztigRep.IsRibbonTwist D θ` holds.

## Main results

Over an integral domain `k` in which `2 ≠ 0` and `q` is not a root of unity:

* `RibbonDatum.exists_isRMatrixBraiding_of_isDomain`, `RibbonDatum.isRMatrixBraiding_unique`:
  there is exactly one braiding with these values;
* `RibbonDatum.exists_isRibbonTwist_of_isDomain`, `RibbonDatum.isRibbonTwist_unique`: for this
  braiding there is exactly one ribbon structure with these values.

Over the ring `ℤ[T, T⁻¹]` of Laurent polynomials, for data whose root of `q` is the variable:

* `RibbonDatum.val_eq_T_denom`, `RibbonDatum.pow_ne_one_of_qRoot_eq_T`: `q = T ^ d` is not a
  root of unity;
* `RibbonDatum.existsUnique_isRMatrixBraiding_isRibbonTwist_laurent`: there is exactly one pair
  of such a braiding and such a ribbon structure (existence
  `RibbonDatum.exists_isRMatrixBraiding_isRibbonTwist_laurent`, uniqueness
  `RibbonDatum.isRMatrixBraiding_isRibbonTwist_unique_laurent`).

For `SL₂`, with `σ = q^B (1, 1)`:

* `RibbonDatum.sl2_bicharacter_sq`: `σ` is a square root of `q`;
* `RibbonDatum.sl2_hom_app_sl2Vect_of_isRibbonTwist`: a ribbon structure with the values of `φ`
  multiplies the vector representation by `(-1) ^ φ(1) * σ ^ 3`;
* `RibbonDatum.exists_sl2_of_qRoot_eq_T`: data over the ring of Laurent polynomials with
  `d = 2` and `q = T ^ 2`.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

namespace QuantumGroup

namespace RibbonDatum

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

section Domain

variable {k : Type u} [CommRing k] [IsDomain k] {q : kˣ} (D : RibbonDatum G k q)

/-- Over an integral domain in which `2 ≠ 0` and `q` is not a root of unity there are a braiding
of `Rep_q^fd(G)` with the values of the braiding of `q^B` on highest weight vectors and, for it,
a ribbon structure with the values of the ribbon structure of `φ`. -/
theorem exists_isRMatrixBraiding_isRibbonTwist_of_isDomain (h2 : (2 : k) ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    ∃ (C : BraidedCategory (FreeLusztigRep G k q))
      (θ : 𝟭 (FreeLusztigRep G k q) ≅ 𝟭 (FreeLusztigRep G k q)),
      letI := C
      FreeLusztigRep.IsRMatrixBraiding D ∧ FreeLusztigRep.IsRibbonTwist D θ := by
  obtain ⟨C, θ, hC, hθ, ht⟩ := FreeLusztigRep.exists_braidedCategory_isRibbon_zpow h2 hq
    D.qRoot_zpow D.form_symm D.form_root D.parity D.parity_root
  exact ⟨C, θ, fun X Y => hC X Y, hθ, fun X => ht X⟩

/-- Over an integral domain in which `2 ≠ 0` and `q` is not a root of unity there is a braiding
of `Rep_q^fd(G)` with the values of the braiding of `q^B` on highest weight vectors. -/
theorem exists_isRMatrixBraiding_of_isDomain (h2 : (2 : k) ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    ∃ C : BraidedCategory (FreeLusztigRep G k q),
      letI := C; FreeLusztigRep.IsRMatrixBraiding D := by
  obtain ⟨C, -, hC, -⟩ := D.exists_isRMatrixBraiding_isRibbonTwist_of_isDomain h2 hq
  exact ⟨C, hC⟩

/-- Over an integral domain in which `2 ≠ 0` and `q` is not a root of unity two braidings of
`Rep_q^fd(G)` with the values of the braiding of `q^B` on highest weight vectors are equal. -/
theorem isRMatrixBraiding_unique (h2 : (2 : k) ≠ 0) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (C C' : BraidedCategory (FreeLusztigRep G k q))
    (hC : letI := C; FreeLusztigRep.IsRMatrixBraiding D)
    (hC' : letI := C'; FreeLusztigRep.IsRMatrixBraiding D) : C = C' :=
  FreeLusztigRep.braidedCategory_eq_of_isDomain h2 hq C C' D.bicharacter hC hC'

/-- Over an integral domain in which `2 ≠ 0` and `q` is not a root of unity two natural
automorphisms of the identity functor of `Rep_q^fd(G)` with the values of the ribbon structure
of `φ` on highest weight vectors are equal. -/
theorem isRibbonTwist_unique (h2 : (2 : k) ≠ 0) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    [BraidedCategory (FreeLusztigRep G k q)]
    (θ θ' : 𝟭 (FreeLusztigRep G k q) ≅ 𝟭 (FreeLusztigRep G k q))
    (hθ : FreeLusztigRep.IsRibbonTwist D θ) (hθ' : FreeLusztigRep.IsRibbonTwist D θ') : θ = θ' :=
  FreeLusztigRep.natIso_eq_of_isDomain h2 hq θ θ'
    (fun x => (((-1) ^ (D.parity x).val * D.bicharacter x (x + G.twoRho) : kˣ) : k)) hθ.2 hθ'.2

/-- Over an integral domain in which `2 ≠ 0` and `q` is not a root of unity every braiding of
`Rep_q^fd(G)` with the values of the braiding of `q^B` on highest weight vectors has a ribbon
structure with the values of the ribbon structure of `φ`. -/
theorem exists_isRibbonTwist_of_isDomain (h2 : (2 : k) ≠ 0) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    [C : BraidedCategory (FreeLusztigRep G k q)] (hC : FreeLusztigRep.IsRMatrixBraiding D) :
    ∃ θ : 𝟭 (FreeLusztigRep G k q) ≅ 𝟭 (FreeLusztigRep G k q),
      FreeLusztigRep.IsRibbonTwist D θ := by
  obtain ⟨C', θ, hC', hθ⟩ := D.exists_isRMatrixBraiding_isRibbonTwist_of_isDomain h2 hq
  obtain rfl := D.isRMatrixBraiding_unique h2 hq C C' hC hC'
  exact ⟨θ, hθ⟩

end Domain

section Laurent

open LaurentPolynomial

/-- In the ring `ℤ[T, T⁻¹]` of Laurent polynomials a power of the variable with nonzero exponent
is not `1`. -/
theorem laurentPolynomial_T_ne_one {n : ℤ} (hn : n ≠ 0) : (T n : ℤ[T;T⁻¹]) ≠ 1 := fun h => by
  have h0 := congrArg LaurentPolynomial.degree (h.trans LaurentPolynomial.T_zero.symm)
  rw [degree_T, degree_T] at h0
  exact hn (by exact_mod_cast h0)

/-- In the ring `ℤ[T, T⁻¹]` of Laurent polynomials `2 ≠ 0`. -/
theorem laurentPolynomial_two_ne_zero : (2 : ℤ[T;T⁻¹]) ≠ 0 := fun h => by
  have h' : (C (2 : ℤ) : ℤ[T;T⁻¹]) = 0 := by
    rw [map_ofNat]
    exact h
  have h0 := congrArg LaurentPolynomial.degree h'
  rw [degree_C (by decide), degree_zero] at h0
  exact absurd h0 (by decide)

/-- The powers of a unit of the ring of Laurent polynomials that is the variable `T`. -/
theorem laurentPolynomial_units_zpow (s : ℤ[T;T⁻¹]ˣ) (hs : (s : ℤ[T;T⁻¹]) = T 1) (m : ℤ) :
    ((s ^ m : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T m := by
  have hinv : ((s⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hs, ← T_add, add_neg_cancel, T_zero])
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, hs, T_pow, mul_one]
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, hinv, T_pow, Int.negSucc_eq]
    congr 1
    push_cast
    ring

variable {q : ℤ[T;T⁻¹]ˣ} (D : RibbonDatum G ℤ[T;T⁻¹] q)

/-- For data over the ring of Laurent polynomials whose root of `q` is the variable `T`, the
parameter is `q = T ^ d`. -/
theorem val_eq_T_denom (hD : (D.qRoot : ℤ[T;T⁻¹]) = T 1) : (q : ℤ[T;T⁻¹]) = T D.denom :=
  (congrArg Units.val D.qRoot_zpow).symm.trans (laurentPolynomial_units_zpow D.qRoot hD D.denom)

/-- For data over the ring of Laurent polynomials whose root of `q` is the variable `T`, the
parameter `q = T ^ d` is not a root of unity. -/
theorem pow_ne_one_of_qRoot_eq_T (hD : (D.qRoot : ℤ[T;T⁻¹]) = T 1) (n : ℕ) (hn : n ≠ 0) :
    q ^ n ≠ 1 := fun h => by
  have h1 : ((q ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (n * D.denom) := by
    rw [Units.val_pow_eq_pow_val, D.val_eq_T_denom hD, T_pow]
  rw [h, Units.val_one] at h1
  exact laurentPolynomial_T_ne_one (mul_ne_zero (Int.natCast_ne_zero.mpr hn) D.denom_ne_zero)
    h1.symm

/-- Over the ring of Laurent polynomials, for data whose root of `q` is the variable `T`, there
is a pair of a braiding of `Rep_q^fd(G)` with the values of the braiding of `q^B` on highest
weight vectors and of a ribbon structure for it with the values of the ribbon structure of
`φ`. -/
theorem exists_isRMatrixBraiding_isRibbonTwist_laurent (hD : (D.qRoot : ℤ[T;T⁻¹]) = T 1) :
    ∃ R : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] q) ×
        (𝟭 (FreeLusztigRep G ℤ[T;T⁻¹] q) ≅ 𝟭 (FreeLusztigRep G ℤ[T;T⁻¹] q)),
      letI := R.1
      FreeLusztigRep.IsRMatrixBraiding D ∧ FreeLusztigRep.IsRibbonTwist D R.2 := by
  obtain ⟨C, θ, h⟩ := D.exists_isRMatrixBraiding_isRibbonTwist_of_isDomain
    laurentPolynomial_two_ne_zero (D.pow_ne_one_of_qRoot_eq_T hD)
  exact ⟨(C, θ), h⟩

/-- Over the ring of Laurent polynomials, for data whose root of `q` is the variable `T`, two
pairs of a braiding of `Rep_q^fd(G)` with the values of the braiding of `q^B` on highest weight
vectors and of a ribbon structure for it with the values of the ribbon structure of `φ` are
equal. -/
theorem isRMatrixBraiding_isRibbonTwist_unique_laurent (hD : (D.qRoot : ℤ[T;T⁻¹]) = T 1)
    (R R' : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] q) ×
      (𝟭 (FreeLusztigRep G ℤ[T;T⁻¹] q) ≅ 𝟭 (FreeLusztigRep G ℤ[T;T⁻¹] q)))
    (hR : letI := R.1; FreeLusztigRep.IsRMatrixBraiding D ∧ FreeLusztigRep.IsRibbonTwist D R.2)
    (hR' : letI := R'.1; FreeLusztigRep.IsRMatrixBraiding D ∧ FreeLusztigRep.IsRibbonTwist D R'.2) :
    R = R' := by
  obtain ⟨C, θ⟩ := R
  obtain ⟨C', θ'⟩ := R'
  obtain rfl : C = C' := D.isRMatrixBraiding_unique laurentPolynomial_two_ne_zero
    (D.pow_ne_one_of_qRoot_eq_T hD) C C' hR.1 hR'.1
  obtain rfl : θ = θ' := D.isRibbonTwist_unique laurentPolynomial_two_ne_zero
    (D.pow_ne_one_of_qRoot_eq_T hD) θ θ' hR.2 hR'.2
  rfl

/-- Over the ring of Laurent polynomials, for data whose root of `q` is the variable `T`, there
is exactly one pair of a braiding of `Rep_q^fd(G)` with the values of the braiding of `q^B` on
highest weight vectors and of a ribbon structure for it with the values of the ribbon structure
of `φ`. -/
theorem existsUnique_isRMatrixBraiding_isRibbonTwist_laurent
    (hD : (D.qRoot : ℤ[T;T⁻¹]) = T 1) :
    ∃! R : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] q) ×
        (𝟭 (FreeLusztigRep G ℤ[T;T⁻¹] q) ≅ 𝟭 (FreeLusztigRep G ℤ[T;T⁻¹] q)),
      letI := R.1
      FreeLusztigRep.IsRMatrixBraiding D ∧ FreeLusztigRep.IsRibbonTwist D R.2 := by
  obtain ⟨R, hR⟩ := D.exists_isRMatrixBraiding_isRibbonTwist_laurent hD
  exact ⟨R, hR, fun R' hR' => D.isRMatrixBraiding_isRibbonTwist_unique_laurent hD R' R hR' hR⟩

end Laurent

section Sl2

open ReductiveDatum LaurentPolynomial

variable {k : Type u} [CommRing k] {q : kˣ} (D : RibbonDatum sl2 k q)

/-- For `SL₂`, with weight lattice `ℤ` and simple root `2`, the value `σ = q^B (1, 1)` is a
square root of `q`. -/
theorem sl2_bicharacter_sq : D.bicharacter 1 1 ^ 2 = q := by
  have h : D.form 1 (1 + 1) = D.denom := by
    have h0 := D.form_root 1 0
    change D.form 1 (1 + 1) = D.denom * (((1 : ℕ) : ℤ) • (1 : ℤ)) at h0
    rw [h0, Nat.cast_one, one_smul, mul_one]
  rw [map_add] at h
  rw [bicharacter, sq, ← zpow_add, h, D.qRoot_zpow]

/-- For `SL₂` the sum of the positive roots is the weight `2`, and
`q^B (1, 1 + 2ρ) = σ ^ 3` with `σ = q^B (1, 1)`. -/
theorem sl2_bicharacter_one_add_twoRho :
    D.bicharacter 1 (1 + sl2.twoRho) = D.bicharacter 1 1 ^ 3 := by
  have h2 : sl2.twoRho = 1 + 1 := sl2_sum_twoRho_smul_root
  rw [h2, bicharacter, bicharacter, map_add, map_add, zpow_add, zpow_add, pow_succ, sq,
    mul_assoc]

/-- For `SL₂` a natural automorphism of the identity functor of `Rep_q^fd(SL₂)` with the values
of the ribbon structure of `φ` on highest weight vectors multiplies the vector representation
by `(-1) ^ φ(1) * σ ^ 3`, where `σ = q^B (1, 1)`. -/
theorem sl2_hom_app_sl2Vect_of_isRibbonTwist [BraidedCategory (FreeLusztigRep sl2 k q)]
    {θ : 𝟭 (FreeLusztigRep sl2 k q) ≅ 𝟭 (FreeLusztigRep sl2 k q)}
    (hθ : FreeLusztigRep.IsRibbonTwist D θ) :
    (θ.hom.app (FreeLusztigRep.sl2Vect k q)).hom.1 =
      (((-1) ^ (D.parity 1).val * D.bicharacter 1 1 ^ 3 : kˣ) : k) •
        (LinearMap.id : (Fin 2 → k) →ₗ[k] (Fin 2 → k)) := by
  rw [← D.sl2_bicharacter_one_add_twoRho]
  exact FreeLusztigRep.natIso_hom_app_sl2Vect θ
    (c := fun x => (((-1) ^ (D.parity x).val * D.bicharacter x (x + sl2.twoRho) : kˣ) : k))
    fun X x v hv hE => hθ.2 X x v hv hE

/-- Data of `SL₂` over the ring of Laurent polynomials with `d = 2`, `q = T ^ 2`, root of `q`
the variable `T`, `B(x, y) = x y / 2` and a given homomorphism `φ`. -/
theorem exists_sl2_of_qRoot_eq_T (φ : ℤ →+ ZMod 2) :
    ∃ D : RibbonDatum sl2 ℤ[T;T⁻¹] ((isUnit_T (R := ℤ) 1).unit ^ 2),
      (D.qRoot : ℤ[T;T⁻¹]) = T 1 ∧ D.parity = φ :=
  ⟨{  denom := 2
      denom_ne_zero := two_ne_zero
      form := AddMonoidHom.mul
      form_symm := fun x y => mul_comm x y
      form_root := fun x i => by
        change x * 2 = 2 * (((1 : ℕ) : ℤ) • x)
        rw [Nat.cast_one, one_smul, mul_comm]
      qRoot := (isUnit_T (R := ℤ) 1).unit
      qRoot_zpow := zpow_ofNat _ 2
      parity := φ
      parity_root := fun i => by
        change φ (1 + 1) = 0
        rw [map_add]
        exact CharTwo.add_self_eq_zero _ }, rfl, rfl⟩

end Sl2

end RibbonDatum

end QuantumGroup
