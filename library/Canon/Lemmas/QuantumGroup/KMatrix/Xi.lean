/-
The scalars on the weight spaces that enter a universal K-matrix.
-/
import Canon.Lemmas.QuantumGroup.SymmetricPair.CoidealComm
import Canon.Lemmas.QuantumGroup.SymmetricPair.LongestWord
import Canon.Lemmas.QuantumGroup.SymmetricPair.CorootSum
import Canon.Lemmas.Crystal.ExtremalBraid
import Canon.Lemmas.RootSystem.LongestWordWeights
import Canon.Lemmas.RootSystem.ScaledFormPos
import Canon.QuantumGroup.DiagramTwist

/-!
# The function `ξ` on the weight lattice

For an admissible pair the map `Θ` of the root lattice extends to an involution of the weight
lattice, symmetric for the invariant form.  When the field has a square root of the parameter and
the index-th roots of the prescribed values, there is a function `ξ` on the weight lattice with
`ξ (x + y) = ξ x ξ y q ^ (-(x + Θ x, y))` and with these values on the simple roots: such a
function gives the diagonal factor of a universal K-matrix.

## Main definitions

* `CartanDatum.satakeThetaWeight`: the map `Θ` of the weight lattice.

## Main results

* `CartanDatum.weight_satakeThetaWeight`, `CartanDatum.scaledWeightForm_satakeThetaWeight`:
  `Θ` is self-adjoint.
* `exists_weightCharacter`: a function with `f (x + y) = f x f y (t ^ 2) ^ (-S (x, y))` for a
  symmetric biadditive `S` and prescribed values on the root lattice.
* `exists_kMatrixScalar`: the function `ξ`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

omit [DecidableEq I] in
/-- The weight with coordinates `x` at an element of the root lattice is their form. -/
theorem weight_eq_form_apply (x : I → ℤ) (μ : I →₀ ℤ) : C.weight x μ = C.form μ x := by
  classical
  rw [weight_apply, form, Finsupp.sum_fintype]
  simp

/-- The form of an element of the root lattice with a weight. -/
theorem scaledWeightForm_toWeight (μ : I →₀ ℤ) (x : I → ℤ) :
    C.scaledWeightForm (C.toWeight μ) x = C.index * C.weight x μ := by
  rw [scaledWeightForm_toWeight_left, weight_eq_form_apply]

omit [DecidableEq I] in
/-- A diagram automorphism carries the weight of an element of the root lattice to the weight of
its image. -/
theorem IsFormAutomorphism.toWeight_mapDomain {C : CartanDatum I} {σ : Equiv.Perm I}
    (hσ : C.IsFormAutomorphism σ) (μ : I →₀ ℤ) :
    C.toWeight (μ.mapDomain σ : I →₀ ℤ) = C.toWeight μ ∘ σ.symm := by
  classical
  induction μ using Finsupp.induction_linear with
  | zero => simp [toWeight_zero, Pi.zero_comp]
  | add a b ha hb =>
    rw [Finsupp.mapDomain_add, Finsupp.coe_add, toWeight_add, ha, hb, Finsupp.coe_add,
      toWeight_add, Pi.add_comp]
  | single j n =>
    funext i
    simp only [Finsupp.mapDomain_single, Function.comp_apply, toWeight_apply,
      Finsupp.single_eq_pi_single, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [← hσ.cartan_apply (σ.symm i) j, Equiv.apply_symm_apply]

omit [Fintype I] [DecidableEq I] in
/-- A diagram automorphism carries the weight `x ∘ σ` to the weight `x`. -/
theorem IsFormAutomorphism.weight_comp {C : CartanDatum I} {σ : Equiv.Perm I}
    (hσ : C.IsFormAutomorphism σ) (x : I → ℤ) (μ : I →₀ ℤ) :
    C.weight (x ∘ σ) μ = C.weight x (μ.mapDomain σ) := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single j n => simp [CartanDatum.weight, Finsupp.mapDomain_single, hσ.d_apply]

/-- The map `Θ = -w_X τ` of the weight lattice. -/
def satakeThetaWeight (τ : Equiv.Perm I) (w : List I) (x : I → ℤ) : I → ℤ :=
  -C.weightWord w (x ∘ τ.symm)

omit [Fintype I] [DecidableEq I] in
/-- `Θ` is additive. -/
theorem satakeThetaWeight_add (τ : Equiv.Perm I) (w : List I) (x y : I → ℤ) :
    C.satakeThetaWeight τ w (x + y) =
      C.satakeThetaWeight τ w x + C.satakeThetaWeight τ w y := by
  rw [satakeThetaWeight, Pi.add_comp, weightWord_add, neg_add]
  rfl

omit [DecidableEq I] in
/-- `Θ` on the weights extends `Θ` on the root lattice. -/
theorem toWeight_thetaWord {τ : Equiv.Perm I} (hτ : C.IsFormAutomorphism τ) (w : List I)
    (μ : I →₀ ℤ) :
    C.toWeight (C.thetaWord τ w μ : I →₀ ℤ) = C.satakeThetaWeight τ w (C.toWeight μ) := by
  rw [thetaWord_apply, Finsupp.coe_neg, toWeight_neg, toWeight_wordProd,
    hτ.toWeight_mapDomain, satakeThetaWeight]

omit [DecidableEq I] in
/-- `Θ` on the weights is adjoint to `Θ` on the root lattice. -/
theorem weight_satakeThetaWeight {X : Set I} {τ : Equiv.Perm I} {w : List I}
    (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w) (x : I → ℤ) (μ : I →₀ ℤ) :
    C.weight (C.satakeThetaWeight τ w x) μ = C.weight x (C.thetaWord τ w μ) := by
  classical
  rw [satakeThetaWeight, weight_neg, AddMonoidHom.neg_apply, weightWord,
    weight_foldr_simpleReflection, ← hw.wordProd_eq hw.reverse,
    hadm.isFormAutomorphism.symm.weight_comp, thetaWord_apply, map_neg,
    hadm.wordProd_mapDomain hw,
    show τ.symm = τ from Equiv.ext fun i => (Equiv.symm_apply_eq τ).2 (hadm.involutive i).symm]

/-- `Θ` on the weights is symmetric for the invariant form. -/
theorem scaledWeightForm_satakeThetaWeight {X : Set I} {τ : Equiv.Perm I} {w : List I}
    (hD : C.index ≠ 0) (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w)
    (x y : I → ℤ) :
    C.scaledWeightForm (C.satakeThetaWeight τ w x) y =
      C.scaledWeightForm x (C.satakeThetaWeight τ w y) := by
  set ν : I →₀ ℤ := Finsupp.equivFunOnFinite.symm (C.cartan.adjugate.mulVec x) with hν
  have hx : C.toWeight ν = C.index • x := by
    rw [hν, Finsupp.coe_equivFunOnFinite_symm, toWeight_adjugate_mulVec]
  have hsmul : ∀ (m : ℤ) z, C.satakeThetaWeight τ w (m • z) = m • C.satakeThetaWeight τ w z :=
    fun m z => map_zsmul (AddMonoidHom.mk' _ (C.satakeThetaWeight_add τ w)) m z
  refine mul_left_cancel₀ hD ?_
  rw [← scaledWeightForm_smul_left, ← hsmul, ← hx,
    ← C.toWeight_thetaWord hadm.isFormAutomorphism, scaledWeightForm_toWeight,
    ← C.weight_satakeThetaWeight hadm hw, ← scaledWeightForm_toWeight, hx,
    scaledWeightForm_smul_left]

end CartanDatum

open CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]

/-- A symmetric biadditive form on the weight lattice and scalars `G_i` with roots of order the
index have a function `f` with `f (x + y) = f x f y (t ^ 2) ^ (-S (x, y))` whose values on the root
lattice are `t ^ (-S (ν, ν)) ∏ G_i ^ ν_i`. -/
theorem exists_weightCharacter
    (S : (I → ℤ) → (I → ℤ) → ℤ) (hadd : ∀ x x' y, S (x + x') y = S x y + S x' y)
    (hsymm : ∀ x y, S x y = S y x) (t : kˣ) (G : I → kˣ)
    (hr : ∀ i, ∃ r : kˣ, r ^ C.index = G i) :
    ∃ f : (I → ℤ) → kˣ, (∀ x y, f (x + y) = f x * f y * (t ^ 2) ^ (-S x y)) ∧
      ∀ ν : I → ℤ, f (C.toWeight ν) =
        t ^ (-S (C.toWeight ν) (C.toWeight ν)) * ∏ i, G i ^ ν i := by
  choose r hr using hr
  refine ⟨fun x => t ^ (-S x x) * ∏ i, r i ^ C.cartan.adjugate.mulVec x i, fun x y => ?_,
    fun ν => ?_⟩
  · have hS : S (x + y) (x + y) = S x x + S y y + 2 * S x y := by
      rw [hadd, hsymm x (x + y), hsymm y (x + y), hadd, hadd, hsymm y x]
      ring
    simp only [hS, Matrix.mulVec_add, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, neg_add]
    rw [show (t ^ 2) ^ (-S x y) = t ^ (-(2 * S x y)) by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; ring]
    ac_rfl
  · refine congrArg (t ^ (-S (C.toWeight ν) (C.toWeight ν)) * ·)
      (Finset.prod_congr rfl fun i _ => ?_)
    rw [CartanDatum.toWeight_eq_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, zpow_mul]
    exact congrArg (· ^ ν i) (hr i)

/-- **The diagonal factor of a universal K-matrix.** When `s` is a square and the nonzero scalars
`γ_i` have roots of order the index, there is a nowhere zero function `ξ` on the weights with
`ξ (x + y) = ξ x ξ y q ^ (-(x + Θ x, y))` and `ξ (α_i) = γ_i q ^ (-(α_i, Θ α_i))`. -/
theorem exists_kMatrixScalar {s : kˣ} (hs : IsSquare s) (hD : C.index ≠ 0) {X : Set I}
    {τ : Equiv.Perm I} {w : List I} (hadm : C.IsFormAdmissiblePair X τ)
    (hw : C.IsLongestWordIn X w) (γ : I → kˣ) (hγr : ∀ i, ∃ r : kˣ, r ^ C.index = γ i) :
    ∃ ξ : (I → ℤ) → kˣ,
      (∀ x y, ξ (x + y) = ξ x * ξ y *
        s ^ (-C.scaledWeightForm (x + C.satakeThetaWeight τ w x) y)) ∧
      ∀ i, ξ (C.toWeight (Finsupp.single i 1 : I →₀ ℤ)) = γ i * (s ^ C.index) ^
        (-(RootDatum.rootLattice C).pairing i (C.thetaWord τ w (Finsupp.single i 1))) := by
  obtain ⟨t, ht⟩ := hs
  have hts : t ^ 2 = s := (sq t).trans ht.symm
  set Θ := C.thetaWord τ w with hΘ
  set P := fun i => (RootDatum.rootLattice C).pairing i (Finsupp.single i 1)
  set Q := fun i => (RootDatum.rootLattice C).pairing i (Θ (Finsupp.single i 1))
  set S : (I → ℤ) → (I → ℤ) → ℤ :=
    fun x y => C.scaledWeightForm (x + C.satakeThetaWeight τ w x) y with hS
  have hadd : ∀ x x' y, S (x + x') y = S x y + S x' y := fun x x' y => by
    simp only [hS, satakeThetaWeight_add, scaledWeightForm_add_left]
    ring
  have hsymm : ∀ x y, S x y = S y x := fun x y => by
    simp only [hS]
    rw [scaledWeightForm_add_left, scaledWeightForm_add_left,
      C.scaledWeightForm_satakeThetaWeight hD hadm hw x y, C.scaledWeightForm_comm x y,
      C.scaledWeightForm_comm x (C.satakeThetaWeight τ w y)]
  have hSi : ∀ i, S (C.toWeight (Finsupp.single i 1 : I →₀ ℤ))
      (C.toWeight (Finsupp.single i 1 : I →₀ ℤ)) = C.index * (P i + Q i) := fun i => by
    simp only [hS]
    rw [scaledWeightForm_comm, scaledWeightForm_toWeight, weight_add, AddMonoidHom.add_apply,
      C.weight_satakeThetaWeight hadm hw, Finsupp.single_eq_pi_single, toWeight_single,
      ← LatticeDatum.rootLattice_pairing]
  obtain ⟨ξ, hξ, hξv⟩ := exists_weightCharacter (C := C) S hadd hsymm t
    (fun i => γ i * (s ^ C.index) ^ (-Q i) * t ^ (C.index * (P i + Q i))) fun i => by
      obtain ⟨r, hr⟩ := hγr i
      refine ⟨r * s ^ (-Q i) * t ^ (P i + Q i), ?_⟩
      simp only [mul_zpow, hr, ← zpow_mul, mul_comm _ C.index]
  refine ⟨ξ, fun x y => by rw [hξ, hts], fun i => ?_⟩
  rw [hξv, Finset.prod_eq_single i
    (fun b _ hb => by rw [Finsupp.single_eq_of_ne hb, zpow_zero])
    (fun h => absurd (Finset.mem_univ i) h), Finsupp.single_eq_same, hSi, zpow_one, mul_comm,
    mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]

end QuantumGroup
