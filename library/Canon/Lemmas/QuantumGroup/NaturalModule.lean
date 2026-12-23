/-
The natural module of the restricted quantum group of rank one: weights, weight projections and
the R-matrix.
-/
import Canon.Lemmas.Tilting.WeylModule
import Canon.Lemmas.QuantumGroup.WeightData
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.QuantumGroup.WeightBraiding
import Canon.Lemmas.QuantumInvariant.WeightForm
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The natural module of the restricted quantum group of rank one

Lemmas for tests of the braiding and the twist of modules of the restricted quantum group, at
any unit `ζ` of any commutative ring `B`, roots of unity included.

* Gaussian binomial coefficients separate weights: an element `a` of a commutative ring with
  `[y choose t] a = [n choose t] a` for all `t` vanishes when `y ≠ n`, for `n` a natural number
  or `n = -1` (`eq_zero_of_qBinomialInt_mul_eq_natCast`, `eq_zero_of_qBinomialInt_mul_eq_neg_one`).
* Explicit projections of a graded module are the projections along the other summands
  (`isCompl_iSup_of_projections`, `projection_eq_of_projections`).
* The R-matrix along a word of one letter (`rMatrix_singleton`).
* The natural module `W` of rank one, the Weyl module of highest weight `1` with basis `v`,
  `F v`: its weight spaces are the lines of `v` (weight `1`) and of `F v` (weight `-1`), they are
  complementary, the weight projections are the coordinate projections
  (`Tilting.WeylModule.isCompl_weightSpace_natural`,
  `Tilting.WeylModule.projection_weightSpace_natural`), and the R-matrix and the twist of `W`
  are computed for any diagonal factor and any pivot.
* The index, the scaled form and the sum of the positive roots of the Cartan datum `A₁`.
-/

namespace QuantumGroup

open TensorProduct WeightData

/-! ### Gaussian binomial coefficients separate weights -/

section Separation

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The Gaussian binomial coefficient with a natural upper argument. -/
theorem qBinomialInt_natCast (n t : ℕ) : qBinomialInt v (n : ℤ) t = qBinomial v n t := by
  rw [qBinomialInt, if_pos (Int.natCast_nonneg n), Int.toNat_natCast]

/-- The Gaussian binomial coefficient with a negative upper argument:
`[-(m + 1) choose t] = (-1)^t [m + t choose t]`. -/
theorem qBinomialInt_neg_succ (m t : ℕ) :
    qBinomialInt v (-((m : ℤ) + 1)) t = (-1) ^ t * qBinomial v (m + t) t := by
  have h : ¬ (0 : ℤ) ≤ -((m : ℤ) + 1) := by omega
  have e : (-(-((m : ℤ) + 1))).toNat + t - 1 = m + t := by omega
  rw [qBinomialInt, if_neg h, e]

/-- `[-1 choose t] = (-1)^t`. -/
theorem qBinomialInt_neg_one (t : ℕ) : qBinomialInt v (-1) t = (-1) ^ t := by
  have h := qBinomialInt_neg_succ v 0 t
  rw [Nat.cast_zero, zero_add, zero_add, qBinomial_self, mul_one] at h
  exact h

/-- Pascal's rule, solved for the coefficient with the smaller upper argument:
`[p + t + 1 choose t + 1] = v^(t+1) ([p + t + 2 choose t + 1] - v^(p+1) [p + t + 1 choose t])`. -/
theorem qBinomial_add_succ (p t : ℕ) :
    qBinomial v (p + (t + 1)) (t + 1) =
      (v : R) ^ (t + 1) * (qBinomial v (p + 1 + (t + 1)) (t + 1) -
        (v : R) ^ (p + 1) * qBinomial v (p + 1 + t) t) := by
  have h := qBinomial_succ_succ v (p + 1 + t) t
  have e1 : ((v ^ (-((t : ℤ) + 1)) : Rˣ) : R) * (v : R) ^ (t + 1) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
    simp
  have e2 : ((v ^ (((p + 1 + t : ℕ) : ℤ) - (t : ℤ)) : Rˣ) : R) = (v : R) ^ (p + 1) := by
    rw [show ((p + 1 + t : ℕ) : ℤ) - (t : ℤ) = ((p + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, Units.val_pow_eq_pow_val]
  rw [e2] at h
  have e3 : p + 1 + (t + 1) = p + 1 + t + 1 := by omega
  have e4 : p + (t + 1) = p + 1 + t := by omega
  rw [e3, e4, h]
  linear_combination (-(qBinomial v (p + 1 + t) (t + 1))) * e1

/-- If `a` is killed by the coefficients `[p + t choose t]` for all large `t`, then `a = 0`. -/
theorem eq_zero_of_qBinomial_add_mul_eq_zero (p T : ℕ) (a : R)
    (h : ∀ t, T ≤ t → qBinomial v (p + t) t * a = 0) : a = 0 := by
  induction p generalizing T with
  | zero =>
    have h1 := h T le_rfl
    rw [Nat.zero_add, qBinomial_self, one_mul] at h1
    exact h1
  | succ p ih =>
    refine ih (T + 1) fun t ht => ?_
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [qBinomial_add_succ, mul_assoc, sub_mul, mul_assoc, h (t + 1) (by omega),
      h t (by omega)]
    simp

/-- If `[p + 1 + t choose t] a = a` for all `t`, then `a = 0`. -/
theorem eq_zero_of_qBinomial_add_mul_eq_self (p : ℕ) (a : R)
    (h : ∀ t, qBinomial v (p + 1 + t) t * a = a) : a = 0 := by
  set u : R := (1 - (v : R) ^ (p + 1)) * a with hu
  have step : ∀ k j : ℕ, (∃ r : R, ∀ t, qBinomial v (k + 1 + (t + j)) (t + j) * a =
      (v : R) ^ (j * t) * r * u) →
      ∃ r : R, ∀ t, qBinomial v (k + (t + (j + 1))) (t + (j + 1)) * a =
        (v : R) ^ ((j + 1) * t) * r * u := by
    rintro k j ⟨r, hr⟩
    refine ⟨(v : R) ^ (j + 1) * ((v : R) ^ j - (v : R) ^ (k + 1)) * r, fun t => ?_⟩
    have h1 := hr (t + 1)
    have h2 := hr t
    have e : t + 1 + j = t + j + 1 := by omega
    rw [e] at h1
    rw [show t + (j + 1) = t + j + 1 by omega, qBinomial_add_succ, mul_assoc, sub_mul,
      mul_assoc, h1, h2]
    ring
  have all : ∀ k j : ℕ, (∃ r : R, ∀ t, qBinomial v (k + (t + j)) (t + j) * a =
      (v : R) ^ (j * t) * r * u) →
      ∃ r : R, ∀ t, qBinomial v (t + (j + k)) (t + (j + k)) * a =
        (v : R) ^ ((j + k) * t) * r * u := by
    intro k
    induction k with
    | zero =>
      rintro j ⟨r, hr⟩
      refine ⟨r, fun t => ?_⟩
      have := hr t
      rwa [Nat.zero_add] at this
    | succ k ih =>
      rintro j hj
      obtain ⟨r, hr⟩ := ih (j + 1) (step k j hj)
      refine ⟨r, fun t => ?_⟩
      have := hr t
      rwa [show j + 1 + k = j + (k + 1) by omega] at this
  have base : ∃ r : R, ∀ t, qBinomial v (p + (t + 1)) (t + 1) * a = (v : R) ^ (1 * t) * r * u := by
    refine ⟨(v : R), fun t => ?_⟩
    rw [qBinomial_add_succ, mul_assoc, sub_mul, mul_assoc, h (t + 1), h t, hu]
    ring
  obtain ⟨r, hr⟩ := all p 1 base
  have h0 := hr 0
  have h1 := hr 1
  rw [qBinomial_self, one_mul] at h0 h1
  have hu0 : u = 0 := by
    rw [hu]
    linear_combination h1 - (v : R) ^ (1 + p) * h0
  rw [hu0] at h0
  simpa using h0

/-- A natural weight `n` is separated from every other integer weight `y` by the Gaussian binomial
coefficients: an element `a` with `[y choose t] a = [n choose t] a` for all `t` is `0`. -/
theorem eq_zero_of_qBinomialInt_mul_eq_natCast (n : ℕ) (y : ℤ) (hy : y ≠ n) (a : R)
    (h : ∀ t, qBinomialInt v y t * a = qBinomialInt v n t * a) : a = 0 := by
  rcases y with m | m
  · rw [Int.ofNat_eq_natCast] at hy h
    have hmn : m ≠ n := fun e => hy (by rw [e])
    rcases Nat.lt_or_gt_of_ne hmn with hlt | hgt
    · have := h n
      rw [qBinomialInt_natCast, qBinomialInt_natCast, qBinomial_eq_zero_of_lt v hlt,
        qBinomial_self] at this
      simpa using this.symm
    · have := h m
      rw [qBinomialInt_natCast, qBinomialInt_natCast, qBinomial_eq_zero_of_lt v hgt,
        qBinomial_self] at this
      simpa using this
  · rw [Int.negSucc_eq] at h
    refine eq_zero_of_qBinomial_add_mul_eq_zero v m (n + 1) a fun t ht => ?_
    have := h t
    rw [qBinomialInt_neg_succ, qBinomialInt_natCast,
      qBinomial_eq_zero_of_lt v (by omega : n < t), zero_mul, mul_assoc] at this
    rcases neg_one_pow_eq_or R t with e | e
    · rwa [e, one_mul] at this
    · rw [e] at this
      simpa using this

/-- The weight `-1` is separated from every other integer weight `y` by the Gaussian binomial
coefficients: an element `a` with `[y choose t] a = [-1 choose t] a` for all `t` is `0`. -/
theorem eq_zero_of_qBinomialInt_mul_eq_neg_one (y : ℤ) (hy : y ≠ -1) (a : R)
    (h : ∀ t, qBinomialInt v y t * a = qBinomialInt v (-1) t * a) : a = 0 := by
  rcases y with m | m
  · rw [Int.ofNat_eq_natCast] at h
    have := h (m + 1)
    rw [qBinomialInt_natCast, qBinomial_eq_zero_of_lt v (Nat.lt_succ_self m), zero_mul,
      qBinomialInt_neg_one] at this
    rcases neg_one_pow_eq_or R (m + 1) with e | e
    · rw [e, one_mul] at this
      exact this.symm
    · rw [e] at this
      simpa using this.symm
  · rw [Int.negSucc_eq] at hy h
    rcases m with _ | m
    · exact absurd (by simp) hy
    · refine eq_zero_of_qBinomial_add_mul_eq_self v m a fun t => ?_
      have := h t
      rw [qBinomialInt_neg_succ, qBinomialInt_neg_one, mul_assoc] at this
      rcases neg_one_pow_eq_or R t with e | e
      · rwa [e, one_mul, one_mul] at this
      · rw [e] at this
        simpa using this

end Separation

/-! ### Projections of a graded module -/

section Projection

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Explicit projections of a graded module.  Let `W y` be submodules and `p y` endomorphisms of
a module such that `p y` maps into `W y`, is the identity on `W y`, `p y ∘ p z = 0` for
`z ≠ y`, and the `p z` over a finite set `S` add up to the identity.  Then every `W y` is
complementary to the span of the other `W z`. -/
theorem isCompl_iSup_of_projections (W : ι → Submodule R M) (p : ι → Module.End R M)
    (S : Finset ι) (hmem : ∀ y w, p y w ∈ W y) (hid : ∀ y, ∀ w ∈ W y, p y w = w)
    (horth : ∀ y z, z ≠ y → ∀ w, p y (p z w) = 0) (hS : ∀ w, ∑ z ∈ S, p z w = w) (y : ι) :
    IsCompl (W y) (⨆ z : {z : ι // z ≠ y}, W z) := by
  have hker : (⨆ z : {z : ι // z ≠ y}, W z) ≤ LinearMap.ker (p y) := by
    refine iSup_le fun z u hu => ?_
    rw [LinearMap.mem_ker, ← hid z.1 u hu]
    exact horth y z.1 z.2 u
  constructor
  · rw [Submodule.disjoint_def]
    intro w hw hw'
    rw [← hid y w hw]
    exact hker hw'
  · rw [codisjoint_iff, eq_top_iff]
    intro w _
    rw [← hS w]
    refine Submodule.sum_mem _ fun z _ => ?_
    by_cases hz : z = y
    · subst hz
      exact Submodule.mem_sup_left (hmem z w)
    · exact Submodule.mem_sup_right
        (Submodule.mem_iSup_of_mem (⟨z, hz⟩ : {z : ι // z ≠ y}) (hmem z w))

/-- In the situation of `isCompl_iSup_of_projections`, the projection onto `W y` along the span
of the other `W z` is `p y`. -/
theorem projection_eq_of_projections (W : ι → Submodule R M) (p : ι → Module.End R M)
    (S : Finset ι) (hmem : ∀ y w, p y w ∈ W y) (hid : ∀ y, ∀ w ∈ W y, p y w = w)
    (horth : ∀ y z, z ≠ y → ∀ w, p y (p z w) = 0) (hS : ∀ w, ∑ z ∈ S, p z w = w) (y : ι)
    (h : IsCompl (W y) (⨆ z : {z : ι // z ≠ y}, W z)) :
    (W y).projection (⨆ z : {z : ι // z ≠ y}, W z) h = p y := by
  ext w
  have hrest : w - p y w ∈ ⨆ z : {z : ι // z ≠ y}, W z := by
    have e : w - p y w = ∑ z ∈ S, (p z w - p y (p z w)) := by
      rw [Finset.sum_sub_distrib, ← map_sum, hS]
    rw [e]
    refine Submodule.sum_mem _ fun z _ => ?_
    by_cases hz : z = y
    · subst hz
      rw [hid z _ (hmem z w), sub_self]
      exact Submodule.zero_mem _
    · rw [horth y z hz, sub_zero]
      exact Submodule.mem_iSup_of_mem (⟨z, hz⟩ : {z : ι // z ≠ y}) (hmem z w)
  have e : w = p y w + (w - p y w) := (add_sub_cancel _ _).symm
  conv_lhs => rw [e]
  rw [map_add, Submodule.projection_apply_of_mem_left h (hmem y w),
    (Submodule.projection_apply_eq_zero_iff h).mpr hrest, add_zero]

end Projection

/-! ### The R-matrix of a one-letter word -/

section OneLetter

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
variable {I : Type*}

/-- The R-matrix along a word of one letter `i`, for data with `e i 0 = 1`, `f' i 0 = 1` and
`e i t ⊗ f' i t = 0` for `t ≥ 2`: the diagonal factor times `1 + (v_i - v_i⁻¹) E_i ⊗ F_i`. -/
theorem rMatrix_singleton (χ : (I → ℤ) → (I → ℤ) → k) (v : I → kˣ) (e f : I → ℕ → A)
    (P : (I → ℤ) → A) (e' f' : I → ℕ → B) (P' : (I → ℤ) → B) (i : I)
    (he : e i 0 = 1) (hf : f' i 0 = 1) (h2 : ∀ t, 2 ≤ t → e i t = 0 ∨ f' i t = 0) :
    rMatrixFormula χ v e f P e' f' P' [i] =
      (∑ᶠ x : (I → ℤ) × (I → ℤ), χ x.1 x.2 • (P x.1 ⊗ₜ[k] P' x.2)) *
        (1 + ((v i : k) - ((v i)⁻¹ : kˣ)) • (e i 1 ⊗ₜ[k] f' i 1)) := by
  rw [rMatrixFormula]
  simp only [List.length_singleton, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one]
  congr 1
  rw [finsum_nat_eq_sum_range _ 2]
  · simp [Finset.sum_range_succ, braidConj, he, hf, qFactorial, qInt,
      Algebra.TensorProduct.one_def]
    congr 1
    have h := (v i).mul_inv
    linear_combination (-(((v i)⁻¹ : kˣ) : k)) * h
  · intro t ht
    rcases h2 t ht with h | h
    · simp [braidConj, h]
    · simp [braidConj, h]

/-- The R-matrix along the empty word is the diagonal factor alone. -/
theorem rMatrix_nil (χ : (I → ℤ) → (I → ℤ) → k) (v : I → kˣ) (e f : I → ℕ → A)
    (P : (I → ℤ) → A) (e' f' : I → ℕ → B) (P' : (I → ℤ) → B) :
    rMatrixFormula χ v e f P e' f' P' [] =
      ∑ᶠ x : (I → ℤ) × (I → ℤ), χ x.1 x.2 • (P x.1 ⊗ₜ[k] P' x.2) := by
  simp [rMatrixFormula]

end OneLetter

/-! ### The Weyl module of highest weight `1` in rank one -/

section Matrices

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- On the Weyl module of highest weight `1` the divided powers of `E` are those of the natural
module. -/
theorem Sl2Weyl.EDiv_one_eq (r : ℕ) : Sl2Weyl.EDiv v 1 r = nat2E R r := by
  ext i j
  rcases r with _ | _ | r
  · rw [Sl2Weyl.EDiv_zero]; rfl
  · fin_cases i <;> fin_cases j <;> simp [Sl2Weyl.EDiv_apply, nat2E]
  · rw [Sl2Weyl.EDiv_eq_zero_of_lt v 1 (by omega)]; rfl

/-- On the Weyl module of highest weight `1` the divided powers of `F` are those of the natural
module. -/
theorem Sl2Weyl.FDiv_one_eq (r : ℕ) : Sl2Weyl.FDiv v 1 r = nat2F R r := by
  ext i j
  rcases r with _ | _ | r
  · rw [Sl2Weyl.FDiv_zero]; rfl
  · fin_cases i <;> fin_cases j <;> simp [Sl2Weyl.FDiv_apply, nat2F]
  · rw [Sl2Weyl.FDiv_eq_zero_of_lt v 1 (by omega)]; rfl

end Matrices

/-! ### The Cartan datum `A₁` -/

namespace CartanDatum

/-- The index of `A₁` is `2`. -/
theorem index_typeA_one : (typeA 1).index = 2 := by
  have hc : (typeA 1).cartan = !![2] := by decide
  simp [index, hc]

/-- The scaled form of `A₁` is the product of the coordinates. -/
theorem scaledWeightForm_typeA_one (x y : Fin 1 → ℤ) :
    (typeA 1).scaledWeightForm x y = x 0 * y 0 := by
  have hc : (typeA 1).cartan = !![2] := by decide
  have hd : ∀ i, (typeA 1).d i = 1 := fun _ => rfl
  simp [scaledWeightForm, hc, hd, Matrix.adjugate_fin_one, dotProduct, Matrix.mulVec]

/-- The sum of the positive roots of `A₁` is the simple root. -/
theorem twoRho_typeA_one :
    (typeA 1).twoRho = (RootDatum.rootLattice (typeA 1)).root 0 := by
  refine Finsupp.ext fun i => ?_
  fin_cases i
  rw [twoRho_apply_of_positiveRoots_eq _ positiveRoots_typeA1]
  simp [RootDatum.rootLattice]

/-- The weight `1` of type `A₁`, as a vector of coordinates, has the value `1` at the index. -/
theorem vecOne_default : (![1] : Fin 1 → ℤ) default = 1 :=
  rfl

/-- The Cartan datum of type `A₁` with the symmetrizer `2`: the Cartan matrix is `(2)` and the
simple root has square length `4`. -/
def doubledA1 : CartanDatum (Fin 1) where
  cartan := !![2]
  d := ![2]
  cartan_diag := by decide
  cartan_nonpos := fun i j h => absurd (Subsingleton.elim i j) h
  d_pos := by decide
  symm := by decide

/-- The index of the doubled datum `A₁` is `2`. -/
theorem index_doubledA1 : doubledA1.index = 2 := by
  simp [index, doubledA1]

/-- The symmetrizer of the doubled datum `A₁` is `2`. -/
theorem d_doubledA1 (i : Fin 1) : doubledA1.d i = 2 := by
  fin_cases i
  rfl

/-- The scaled form of the doubled datum `A₁` is twice the product of the coordinates. -/
theorem scaledWeightForm_doubledA1 (x y : Fin 1 → ℤ) :
    doubledA1.scaledWeightForm x y = 2 * (x 0 * y 0) := by
  simp [scaledWeightForm, doubledA1, Matrix.adjugate_fin_one, dotProduct, Matrix.mulVec]
  ring

/-- The roots of the doubled datum `A₁` are the simple root and its opposite. -/
theorem mem_roots_doubledA1 (β : Fin 1 → ℤ) : β ∈ doubledA1.roots ↔ β ∈ [![1], ![-1]] := by
  rw [mem_roots_iff_of_words doubledA1 [([], 0), ([0], 0)] (by decide) (by decide)]
  have : List.map doubledA1.rootOfWord [([], 0), ([0], 0)] = [![1], ![-1]] := by decide
  rw [this]

/-- The positive root of the doubled datum `A₁`. -/
theorem positiveRoots_doubledA1 :
    doubledA1.positiveRoots = ↑({![1]} : Finset (Fin 1 → ℤ)) := by
  rw [positiveRoots_eq_of_forall_mem mem_roots_doubledA1]
  exact congrArg _ (by decide)

/-- The sum of the positive roots of the doubled datum `A₁` is the simple root. -/
theorem twoRho_doubledA1 :
    doubledA1.twoRho = (RootDatum.rootLattice doubledA1).root 0 := by
  refine Finsupp.ext fun i => ?_
  fin_cases i
  rw [twoRho_apply_of_positiveRoots_eq _ positiveRoots_doubledA1]
  simp [RootDatum.rootLattice]

end CartanDatum

end QuantumGroup

namespace Tilting

namespace WeylModule

open QuantumGroup TensorProduct WeightData

section Natural

variable {I : Type*} [Unique I] (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)
  (x : I → ℤ)

/-- The vector `F v` of a Weyl module of rank one with generator `v`. -/
noncomputable def lowVector : WeylModule C B ζ x :=
  RestrictedUq.F (RootDatum.rootLattice C) B ζ default 1 • WeylModule.highestWeightVector C B ζ x

variable (hx : x default = 1)

/-- Coordinates on the Weyl module of highest weight `1` in rank one, the natural module. -/
noncomputable def naturalCoord : WeylModule C B ζ x ≃ₗ[B] (Fin 2 → B) :=
  rankOneCoord C B ζ x 1 (hx.trans Nat.cast_one.symm)

/-- The highest weight vector of the natural module has coordinates `(1, 0)`. -/
theorem naturalCoord_highestWeightVector :
    naturalCoord C B ζ x hx (WeylModule.highestWeightVector C B ζ x) = Pi.single 0 1 :=
  rankOneCoord_highestWeightVector C B ζ x 1 _

/-- In coordinates the divided powers of `E` act on the natural module by the matrices
`nat2E`. -/
theorem naturalCoord_E_smul (i : I) (r : ℕ) (w : WeylModule C B ζ x) :
    naturalCoord C B ζ x hx (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r • w) =
      (nat2E B r).mulVec (naturalCoord C B ζ x hx w) := by
  rw [naturalCoord, rankOneCoord_E_smul, Sl2Weyl.EDiv_one_eq]

/-- In coordinates the divided powers of `F` act on the natural module by the matrices
`nat2F`. -/
theorem naturalCoord_F_smul (i : I) (r : ℕ) (w : WeylModule C B ζ x) :
    naturalCoord C B ζ x hx (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r • w) =
      (nat2F B r).mulVec (naturalCoord C B ζ x hx w) := by
  rw [naturalCoord, rankOneCoord_F_smul, Sl2Weyl.FDiv_one_eq]

/-- The vector `F v` of the natural module has coordinates `(0, 1)`. -/
theorem naturalCoord_lowVector :
    naturalCoord C B ζ x hx (lowVector C B ζ x) = Pi.single 1 1 := by
  rw [lowVector, naturalCoord_F_smul, naturalCoord_highestWeightVector]
  ext j
  fin_cases j <;> simp [nat2F, Matrix.mulVec, dotProduct, Matrix.single]

/-- Every vector of the natural module is the combination of `v` and `F v` given by its
coordinates. -/
theorem eq_smul_add_smul (w : WeylModule C B ζ x) :
    w = naturalCoord C B ζ x hx w 0 • WeylModule.highestWeightVector C B ζ x +
      naturalCoord C B ζ x hx w 1 • lowVector C B ζ x := by
  apply (naturalCoord C B ζ x hx).injective
  rw [map_add, map_smul, map_smul, naturalCoord_highestWeightVector, naturalCoord_lowVector]
  ext j
  fin_cases j <;> simp

/-- In coordinates `K_i` multiplies the `j`-th coordinate of the natural module by
`ζ_i ^ (1 - 2 j)`. -/
theorem naturalCoord_K_root_smul (i : I) (w : WeylModule C B ζ x) (j : Fin 2) :
    naturalCoord C B ζ x hx (RestrictedUq.K (RootDatum.rootLattice C) B ζ
        ((RootDatum.rootLattice C).root i) • w) j =
      (((ζ ^ C.d default) ^ ((1 : ℤ) - 2 * ((j : ℕ) : ℤ)) : Bˣ) : B) *
        naturalCoord C B ζ x hx w j := by
  have h := rankOneCoord_K_root_smul C B ζ x 1 (hx.trans Nat.cast_one.symm) i w j
  simp only [Nat.cast_one] at h
  exact h

/-- In coordinates the binomial element `[K_i; c choose t]` multiplies the `j`-th coordinate of
the natural module by `[1 - 2 j + c choose t]`. -/
theorem naturalCoord_kBinomial_smul (i : I) (c : ℤ) (t : ℕ) (w : WeylModule C B ζ x)
    (j : Fin 2) :
    naturalCoord C B ζ x hx (RestrictedUq.kBinomial (RootDatum.rootLattice C) B ζ i c t • w) j =
      qBinomialInt (ζ ^ C.d default) ((1 : ℤ) - 2 * ((j : ℕ) : ℤ) + c) t *
        naturalCoord C B ζ x hx w j := by
  have h := rankOneCoord_kBinomial_smul C B ζ x 1 (hx.trans Nat.cast_one.symm) i c t w j
  simp only [Nat.cast_one] at h
  exact h

/-- A vector of the natural module has weight `y` if and only if each of its coordinates is
multiplied in the same way by the scalars of the weight `y` and by those of its own weight
`1 - 2 j`. -/
theorem mem_weightSpace_iff (y : I → ℤ) (w : WeylModule C B ζ x) :
    w ∈ RestrictedUq.weightSpace (WeylModule.action C B ζ x) y ↔
      ∀ j : Fin 2,
        (((ζ ^ C.d default) ^ ((1 : ℤ) - 2 * ((j : ℕ) : ℤ)) : Bˣ) : B) *
            naturalCoord C B ζ x hx w j =
          (((ζ ^ C.d default) ^ y default : Bˣ) : B) * naturalCoord C B ζ x hx w j ∧
        ∀ t : ℕ, qBinomialInt (ζ ^ C.d default) ((1 : ℤ) - 2 * ((j : ℕ) : ℤ)) t *
            naturalCoord C B ζ x hx w j =
          qBinomialInt (ζ ^ C.d default) (y default) t * naturalCoord C B ζ x hx w j := by
  constructor
  · intro h j
    obtain ⟨hK, hb⟩ := h default
    refine ⟨?_, fun t => ?_⟩
    · have h1 := congrArg (fun u => naturalCoord C B ζ x hx u j) hK
      simp only [← smul_eq_action, naturalCoord_K_root_smul, map_smul, Pi.smul_apply,
        smul_eq_mul] at h1
      exact h1
    · have h1 := congrArg (fun u => naturalCoord C B ζ x hx u j) (hb t)
      simp only [← smul_eq_action, naturalCoord_kBinomial_smul, map_smul, Pi.smul_apply,
        smul_eq_mul, add_zero] at h1
      exact h1
  · intro h i
    obtain rfl := Unique.eq_default i
    refine ⟨?_, fun t => ?_⟩
    · apply (naturalCoord C B ζ x hx).injective
      ext j
      rw [← smul_eq_action, naturalCoord_K_root_smul, map_smul, Pi.smul_apply, smul_eq_mul]
      exact (h j).1
    · apply (naturalCoord C B ζ x hx).injective
      ext j
      rw [← smul_eq_action, naturalCoord_kBinomial_smul, map_smul, Pi.smul_apply, smul_eq_mul,
        add_zero]
      exact (h j).2 t

/-- A vector of the natural module of weight other than `1` has first coordinate `0`. -/
theorem naturalCoord_zero_of_mem_weightSpace {y : I → ℤ} (hy : y default ≠ 1)
    {w : WeylModule C B ζ x}
    (hw : w ∈ RestrictedUq.weightSpace (WeylModule.action C B ζ x) y) :
    naturalCoord C B ζ x hx w 0 = 0 := by
  have h := ((mem_weightSpace_iff C B ζ x hx y w).mp hw 0).2
  refine eq_zero_of_qBinomialInt_mul_eq_natCast (ζ ^ C.d default) 1 (y default)
    (by simpa using hy) _ fun t => ?_
  have ht := h t
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero] at ht
  rw [Nat.cast_one]
  exact ht.symm

/-- A vector of the natural module of weight other than `-1` has second coordinate `0`. -/
theorem naturalCoord_one_of_mem_weightSpace {y : I → ℤ} (hy : y default ≠ -1)
    {w : WeylModule C B ζ x}
    (hw : w ∈ RestrictedUq.weightSpace (WeylModule.action C B ζ x) y) :
    naturalCoord C B ζ x hx w 1 = 0 := by
  have h := ((mem_weightSpace_iff C B ζ x hx y w).mp hw 1).2
  refine eq_zero_of_qBinomialInt_mul_eq_neg_one (ζ ^ C.d default) (y default) hy _ fun t => ?_
  have ht := h t
  simp only [Fin.val_one, Nat.cast_one, mul_one] at ht
  rw [show (1 : ℤ) - 2 = -1 by norm_num] at ht
  exact ht.symm

include hx in
/-- The vector `F v` of the natural module has weight `-1`. -/
theorem lowVector_mem_weightSpace {y : I → ℤ} (hy : y default = -1) :
    lowVector C B ζ x ∈ RestrictedUq.weightSpace (WeylModule.action C B ζ x) y := by
  rw [mem_weightSpace_iff C B ζ x hx, naturalCoord_lowVector]
  intro j
  fin_cases j
  · simp
  · simp [hy, show (1 : ℤ) - 2 = -1 by norm_num]

/-- The projection of the natural module onto its vectors of weight `y`: the coordinate
projection onto the line of `v` for `y = 1`, onto the line of `F v` for `y = -1`, and `0` for
every other weight. -/
noncomputable def naturalProj (y : I → ℤ) : Module.End B (WeylModule C B ζ x) :=
  if y default = 1 then
    ((LinearMap.proj 0).comp (naturalCoord C B ζ x hx).toLinearMap).smulRight
      (WeylModule.highestWeightVector C B ζ x)
  else if y default = -1 then
    ((LinearMap.proj 1).comp (naturalCoord C B ζ x hx).toLinearMap).smulRight (lowVector C B ζ x)
  else 0

/-- The values of the weight projections of the natural module. -/
theorem naturalProj_apply (y : I → ℤ) (w : WeylModule C B ζ x) :
    naturalProj C B ζ x hx y w =
      if y default = 1 then
        naturalCoord C B ζ x hx w 0 • WeylModule.highestWeightVector C B ζ x
      else if y default = -1 then naturalCoord C B ζ x hx w 1 • lowVector C B ζ x
      else 0 := by
  unfold naturalProj
  split_ifs <;> rfl

/-- The weight projections of the natural module on its highest weight vector. -/
theorem naturalProj_highestWeightVector (y : I → ℤ) :
    naturalProj C B ζ x hx y (WeylModule.highestWeightVector C B ζ x) =
      if y default = 1 then WeylModule.highestWeightVector C B ζ x else 0 := by
  rw [naturalProj_apply, naturalCoord_highestWeightVector]
  split_ifs <;> simp

/-- The weight projections of the natural module on the vector `F v`. -/
theorem naturalProj_lowVector (y : I → ℤ) :
    naturalProj C B ζ x hx y (lowVector C B ζ x) =
      if y default = -1 then lowVector C B ζ x else 0 := by
  rw [naturalProj_apply, naturalCoord_lowVector]
  split_ifs with h1 h2
  · rw [h1] at h2
    norm_num at h2
  · simp
  · simp
  · rfl

/-- The projection of the natural module to the weight `1` fixes the highest weight vector. -/
theorem naturalProj_one_highestWeightVector :
    naturalProj C B ζ x hx (fun _ => 1) (WeylModule.highestWeightVector C B ζ x) =
      WeylModule.highestWeightVector C B ζ x := by
  rw [naturalProj_highestWeightVector, if_pos rfl]

/-- The projection of the natural module to the weight `-1` kills the highest weight vector. -/
theorem naturalProj_neg_one_highestWeightVector :
    naturalProj C B ζ x hx (fun _ => -1) (WeylModule.highestWeightVector C B ζ x) = 0 := by
  rw [naturalProj_highestWeightVector, if_neg (by norm_num)]

/-- The projection of the natural module to the weight `1` kills the vector `F v`. -/
theorem naturalProj_one_lowVector :
    naturalProj C B ζ x hx (fun _ => 1) (lowVector C B ζ x) = 0 := by
  rw [naturalProj_lowVector, if_neg (by norm_num)]

/-- The projection of the natural module to the weight `-1` fixes the vector `F v`. -/
theorem naturalProj_neg_one_lowVector :
    naturalProj C B ζ x hx (fun _ => -1) (lowVector C B ζ x) = lowVector C B ζ x := by
  rw [naturalProj_lowVector, if_pos rfl]

/-- The weight projection of weight `y` of the natural module maps into the weight space of
weight `y`. -/
theorem naturalProj_mem_weightSpace (y : I → ℤ) (w : WeylModule C B ζ x) :
    naturalProj C B ζ x hx y w ∈ RestrictedUq.weightSpace (WeylModule.action C B ζ x) y := by
  rw [naturalProj_apply]
  split_ifs with h1 h2
  · have e : y = x := funext fun i => by rw [Unique.eq_default i, h1, hx]
    rw [e]
    exact Submodule.smul_mem _ _ (highestWeightVector_mem_weightSpace C B ζ x)
  · exact Submodule.smul_mem _ _ (lowVector_mem_weightSpace C B ζ x hx h2)
  · exact Submodule.zero_mem _

/-- The weight projection of weight `y` of the natural module is the identity on the weight space
of weight `y`. -/
theorem naturalProj_of_mem_weightSpace (y : I → ℤ) (w : WeylModule C B ζ x)
    (hw : w ∈ RestrictedUq.weightSpace (WeylModule.action C B ζ x) y) :
    naturalProj C B ζ x hx y w = w := by
  rw [naturalProj_apply]
  conv_rhs => rw [eq_smul_add_smul C B ζ x hx w]
  split_ifs with h1 h2
  · rw [naturalCoord_one_of_mem_weightSpace C B ζ x hx (by rw [h1]; norm_num) hw, zero_smul,
      add_zero]
  · rw [naturalCoord_zero_of_mem_weightSpace C B ζ x hx (by rw [h2]; norm_num) hw, zero_smul,
      zero_add]
  · rw [naturalCoord_zero_of_mem_weightSpace C B ζ x hx h1 hw,
      naturalCoord_one_of_mem_weightSpace C B ζ x hx h2 hw, zero_smul, zero_smul, add_zero]

/-- The weight projections of the natural module for different weights are orthogonal. -/
theorem naturalProj_naturalProj_of_ne (y z : I → ℤ) (h : z ≠ y) (w : WeylModule C B ζ x) :
    naturalProj C B ζ x hx y (naturalProj C B ζ x hx z w) = 0 := by
  have hne : z default ≠ y default := fun e =>
    h (funext fun i => by rw [Unique.eq_default i, e])
  rw [naturalProj_apply C B ζ x hx z w]
  split_ifs with h1 h2
  · rw [map_smul, naturalProj_highestWeightVector, if_neg (fun e => hne (h1.trans e.symm)),
      smul_zero]
  · rw [map_smul, naturalProj_lowVector, if_neg (fun e => hne (h2.trans e.symm)), smul_zero]
  · rw [map_zero]

/-- The weight projections of the natural module for the weights `1` and `-1` add up to the
identity. -/
theorem naturalProj_add_naturalProj (w : WeylModule C B ζ x) :
    naturalProj C B ζ x hx (fun _ => 1) w + naturalProj C B ζ x hx (fun _ => -1) w = w := by
  rw [naturalProj_apply, naturalProj_apply, if_pos rfl, if_neg (by norm_num), if_pos rfl]
  exact (eq_smul_add_smul C B ζ x hx w).symm

include hx in
/-- Every weight space of the natural module is complementary to the span of the weight spaces
of the other weights. -/
theorem isCompl_weightSpace_natural (y : I → ℤ) :
    IsCompl (RestrictedUq.weightSpace (WeylModule.action C B ζ x) y)
      (⨆ z : {z : I → ℤ // z ≠ y}, RestrictedUq.weightSpace (WeylModule.action C B ζ x) z) := by
  classical
  refine isCompl_iSup_of_projections
    (fun y => RestrictedUq.weightSpace (WeylModule.action C B ζ x) y)
    (naturalProj C B ζ x hx) {fun _ => 1, fun _ => -1} (naturalProj_mem_weightSpace C B ζ x hx)
    (naturalProj_of_mem_weightSpace C B ζ x hx) (naturalProj_naturalProj_of_ne C B ζ x hx)
    (fun w => ?_) y
  rw [Finset.sum_pair (fun e => by have := congrFun e default; norm_num at this)]
  exact naturalProj_add_naturalProj C B ζ x hx w

/-- The projection of the natural module onto its weight space of weight `y` along the span of
the other weight spaces is the coordinate projection `naturalProj`. -/
theorem projection_weightSpace_natural (y : I → ℤ)
    (h : IsCompl (RestrictedUq.weightSpace (WeylModule.action C B ζ x) y)
      (⨆ z : {z : I → ℤ // z ≠ y},
        RestrictedUq.weightSpace (WeylModule.action C B ζ x) z)) :
    (RestrictedUq.weightSpace (WeylModule.action C B ζ x) y).projection
        (⨆ z : {z : I → ℤ // z ≠ y}, RestrictedUq.weightSpace (WeylModule.action C B ζ x) z) h =
      naturalProj C B ζ x hx y := by
  classical
  refine projection_eq_of_projections
    (fun y => RestrictedUq.weightSpace (WeylModule.action C B ζ x) y)
    (naturalProj C B ζ x hx) {fun _ => 1, fun _ => -1} (naturalProj_mem_weightSpace C B ζ x hx)
    (naturalProj_of_mem_weightSpace C B ζ x hx) (naturalProj_naturalProj_of_ne C B ζ x hx)
    (fun w => ?_) y h
  rw [Finset.sum_pair (fun e => by have := congrFun e default; norm_num at this)]
  exact naturalProj_add_naturalProj C B ζ x hx w

/-! ### The action on the basis -/

include hx in
/-- `E^(0)` acts on the natural module as the identity. -/
theorem action_E_zero (i : I) :
    WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i 0) = 1 := by
  ext w
  apply (naturalCoord C B ζ x hx).injective
  rw [← smul_eq_action, naturalCoord_E_smul]
  simp [nat2E]

include hx in
/-- `F^(0)` acts on the natural module as the identity. -/
theorem action_F_zero (i : I) :
    WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i 0) = 1 := by
  ext w
  apply (naturalCoord C B ζ x hx).injective
  rw [← smul_eq_action, naturalCoord_F_smul]
  simp [nat2F]

include hx in
/-- The divided powers `E^(r)`, `r ≥ 2`, act on the natural module as `0`. -/
theorem action_E_of_two_le (i : I) {r : ℕ} (hr : 2 ≤ r) :
    WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r) = 0 := by
  ext w
  apply (naturalCoord C B ζ x hx).injective
  rw [← smul_eq_action, naturalCoord_E_smul, nat2E_of_two_le B hr]
  simp

include hx in
/-- The divided powers `F^(r)`, `r ≥ 2`, act on the natural module as `0`. -/
theorem action_F_of_two_le (i : I) {r : ℕ} (hr : 2 ≤ r) :
    WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r) = 0 := by
  ext w
  apply (naturalCoord C B ζ x hx).injective
  rw [← smul_eq_action, naturalCoord_F_smul, nat2F_of_two_le B hr]
  simp

omit [Unique I] in
/-- `E v = 0` in the natural module. -/
theorem action_E_one_highestWeightVector (i : I) :
    WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i 1)
      (WeylModule.highestWeightVector C B ζ x) = 0 :=
  E_smul_highestWeightVector C B ζ x i one_ne_zero

include hx in
/-- `E (F v) = v` in the natural module. -/
theorem action_E_one_lowVector (i : I) :
    WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i 1)
      (lowVector C B ζ x) = WeylModule.highestWeightVector C B ζ x := by
  apply (naturalCoord C B ζ x hx).injective
  rw [← smul_eq_action, naturalCoord_E_smul, naturalCoord_lowVector,
    naturalCoord_highestWeightVector]
  ext j
  fin_cases j <;> simp [nat2E, Matrix.mulVec, dotProduct, Matrix.single]

/-- `F v` is the second basis vector of the natural module. -/
theorem action_F_one_highestWeightVector (i : I) :
    WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i 1)
      (WeylModule.highestWeightVector C B ζ x) = lowVector C B ζ x := by
  rw [Unique.eq_default i]
  rfl

include hx in
/-- `F (F v) = 0` in the natural module. -/
theorem action_F_one_lowVector (i : I) :
    WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i 1)
      (lowVector C B ζ x) = 0 := by
  apply (naturalCoord C B ζ x hx).injective
  rw [← smul_eq_action, naturalCoord_F_smul, naturalCoord_lowVector]
  ext j
  fin_cases j <;> simp [nat2F, Matrix.mulVec, dotProduct, Matrix.single]

include hx in
/-- `K_i v = ζ_i v` in the natural module. -/
theorem action_K_root_highestWeightVector (i : I) :
    WeylModule.action C B ζ x (RestrictedUq.K (RootDatum.rootLattice C) B ζ
        ((RootDatum.rootLattice C).root i)) (WeylModule.highestWeightVector C B ζ x) =
      ((ζ ^ C.d default : Bˣ) : B) • WeylModule.highestWeightVector C B ζ x := by
  apply (naturalCoord C B ζ x hx).injective
  ext j
  rw [← smul_eq_action, naturalCoord_K_root_smul, map_smul, naturalCoord_highestWeightVector]
  fin_cases j <;> simp

include hx in
/-- `K_i (F v) = ζ_i⁻¹ F v` in the natural module. -/
theorem action_K_root_lowVector (i : I) :
    WeylModule.action C B ζ x (RestrictedUq.K (RootDatum.rootLattice C) B ζ
        ((RootDatum.rootLattice C).root i)) (lowVector C B ζ x) =
      (((ζ ^ C.d default)⁻¹ : Bˣ) : B) • lowVector C B ζ x := by
  apply (naturalCoord C B ζ x hx).injective
  ext j
  rw [← smul_eq_action, naturalCoord_K_root_smul, map_smul, naturalCoord_lowVector]
  fin_cases j <;> simp [show (1 : ℤ) - 2 = -1 by norm_num]

/-- The weight projections of the natural module vanish for the weights other than `1` and
`-1`. -/
theorem naturalProj_of_ne {y : I → ℤ} (h1 : y default ≠ 1) (h2 : y default ≠ -1) :
    naturalProj C B ζ x hx y = 0 := by
  rw [naturalProj, if_neg h1, if_neg h2]

include hx in
/-- Two linear maps on the tensor square of the natural module are equal when they agree on the
four tensors of the basis vectors `v`, `F v`. -/
theorem tmul_ext_natural {M : Type*} [AddCommMonoid M] [Module B M]
    {f g : WeylModule C B ζ x ⊗[B] WeylModule C B ζ x →ₗ[B] M}
    (h00 : f (WeylModule.highestWeightVector C B ζ x ⊗ₜ[B]
        WeylModule.highestWeightVector C B ζ x) =
      g (WeylModule.highestWeightVector C B ζ x ⊗ₜ[B] WeylModule.highestWeightVector C B ζ x))
    (h01 : f (WeylModule.highestWeightVector C B ζ x ⊗ₜ[B] lowVector C B ζ x) =
      g (WeylModule.highestWeightVector C B ζ x ⊗ₜ[B] lowVector C B ζ x))
    (h10 : f (lowVector C B ζ x ⊗ₜ[B] WeylModule.highestWeightVector C B ζ x) =
      g (lowVector C B ζ x ⊗ₜ[B] WeylModule.highestWeightVector C B ζ x))
    (h11 : f (lowVector C B ζ x ⊗ₜ[B] lowVector C B ζ x) =
      g (lowVector C B ζ x ⊗ₜ[B] lowVector C B ζ x)) : f = g := by
  refine TensorProduct.ext' fun u w => ?_
  rw [eq_smul_add_smul C B ζ x hx u, eq_smul_add_smul C B ζ x hx w]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, map_add, map_smul, h00, h01, h10, h11]

/-- The coordinate of a tensor in the tensor square of the natural module on the tensor of the
`a`-th and the `b`-th basis vector. -/
noncomputable def naturalTensorCoord (a b : Fin 2) :
    WeylModule C B ζ x ⊗[B] WeylModule C B ζ x →ₗ[B] B :=
  LinearMap.mul' B B ∘ₗ TensorProduct.map
    ((LinearMap.proj a).comp (naturalCoord C B ζ x hx).toLinearMap)
    ((LinearMap.proj b).comp (naturalCoord C B ζ x hx).toLinearMap)

/-- The coordinates of a tensor of two vectors of the natural module are the products of the
coordinates of the vectors. -/
theorem naturalTensorCoord_tmul (a b : Fin 2) (u w : WeylModule C B ζ x) :
    naturalTensorCoord C B ζ x hx a b (u ⊗ₜ[B] w) =
      naturalCoord C B ζ x hx u a * naturalCoord C B ζ x hx w b :=
  rfl

/-- The diagonal factor of the R-matrix of the natural module: a sum of four terms. -/
theorem finsum_naturalProj (χ : (I → ℤ) → (I → ℤ) → B) :
    ∑ᶠ y : (I → ℤ) × (I → ℤ), χ y.1 y.2 •
        (naturalProj C B ζ x hx y.1 ⊗ₜ[B] naturalProj C B ζ x hx y.2) =
      χ (fun _ => 1) (fun _ => 1) •
          (naturalProj C B ζ x hx (fun _ => 1) ⊗ₜ[B] naturalProj C B ζ x hx (fun _ => 1)) +
        χ (fun _ => 1) (fun _ => -1) •
          (naturalProj C B ζ x hx (fun _ => 1) ⊗ₜ[B] naturalProj C B ζ x hx (fun _ => -1)) +
        (χ (fun _ => -1) (fun _ => 1) •
          (naturalProj C B ζ x hx (fun _ => -1) ⊗ₜ[B] naturalProj C B ζ x hx (fun _ => 1)) +
        χ (fun _ => -1) (fun _ => -1) •
          (naturalProj C B ζ x hx (fun _ => -1) ⊗ₜ[B]
            naturalProj C B ζ x hx (fun _ => -1))) := by
  classical
  have hne : (fun _ : I => (1 : ℤ)) ≠ fun _ => -1 := fun e => by
    have := congrFun e default
    norm_num at this
  have hS : ∀ y : I → ℤ, y ∉ ({fun _ => 1, fun _ => -1} : Finset (I → ℤ)) →
      naturalProj C B ζ x hx y = 0 := by
    intro y hy
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    refine naturalProj_of_ne C B ζ x hx (fun e => hy.1 ?_) (fun e => hy.2 ?_)
    · exact funext fun i => by rw [Unique.eq_default i, e]
    · exact funext fun i => by rw [Unique.eq_default i, e]
  rw [finsum_prod_eq_sum _ {fun _ => 1, fun _ => -1} {fun _ => 1, fun _ => -1}]
  · rw [Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
  · rintro y z (h | h)
    · simp [hS y h]
    · simp [hS z h]

/-- The R-matrix of the natural module with itself along the one-letter word, for any diagonal
factor `χ` and any parameter `v`: the diagonal factor times `1 + (v - v⁻¹) E ⊗ F`. -/
theorem rMatrix_natural (χ : (I → ℤ) → (I → ℤ) → B) (v : I → Bˣ) (i : I) :
    rMatrixFormula χ v
        (fun i n => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n))
        (fun i n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
        (naturalProj C B ζ x hx)
        (fun i n => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n))
        (fun i n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
        (naturalProj C B ζ x hx) [i] =
      (χ (fun _ => 1) (fun _ => 1) •
          (naturalProj C B ζ x hx (fun _ => 1) ⊗ₜ[B] naturalProj C B ζ x hx (fun _ => 1)) +
        χ (fun _ => 1) (fun _ => -1) •
          (naturalProj C B ζ x hx (fun _ => 1) ⊗ₜ[B] naturalProj C B ζ x hx (fun _ => -1)) +
        (χ (fun _ => -1) (fun _ => 1) •
          (naturalProj C B ζ x hx (fun _ => -1) ⊗ₜ[B] naturalProj C B ζ x hx (fun _ => 1)) +
        χ (fun _ => -1) (fun _ => -1) •
          (naturalProj C B ζ x hx (fun _ => -1) ⊗ₜ[B]
            naturalProj C B ζ x hx (fun _ => -1)))) *
        (1 + ((v i : B) - ((v i)⁻¹ : Bˣ)) •
          (WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i 1) ⊗ₜ[B]
            WeylModule.action C B ζ x
              (RestrictedUq.F (RootDatum.rootLattice C) B ζ i 1))) := by
  rw [rMatrix_singleton χ v _ _ _ _ _ _ i (action_E_zero C B ζ x hx i)
    (action_F_zero C B ζ x hx i)
    (fun t ht => Or.inl (action_E_of_two_le C B ζ x hx i ht)),
    finsum_naturalProj]

variable (χ : (I → ℤ) → (I → ℤ) → B) (v : I → Bˣ) (i : I)

/-- The R-matrix of the natural module on `v ⊗ v`. -/
theorem endTensorEnd_rMatrix_natural_hw_hw :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (M := WeylModule C B ζ x)
        (N := WeylModule C B ζ x) (rMatrixFormula χ v (fun i n => WeylModule.action C B ζ x
            (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n)) (fun i n => WeylModule.action C B ζ
            x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n)) (naturalProj C B ζ x hx) (fun i n
            => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n)) (fun i
            n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
            (naturalProj C B ζ x hx) [i]) ((WeylModule.highestWeightVector C B ζ x) ⊗ₜ[B]
                (WeylModule.highestWeightVector C B ζ x)) =
      χ (fun _ => 1) (fun _ => 1) • ((WeylModule.highestWeightVector C B ζ x) ⊗ₜ[B]
          (WeylModule.highestWeightVector C B ζ x)) := by
  rw [rMatrix_natural]
  simp only [map_mul, map_add, map_smul, map_one, Module.endTensorEndAlgHom_apply,
    Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, Module.End.one_apply,
    action_E_one_highestWeightVector, action_F_one_highestWeightVector,
    naturalProj_one_highestWeightVector, naturalProj_neg_one_highestWeightVector,
    TensorProduct.tmul_zero,
    TensorProduct.zero_tmul, smul_zero, add_zero]

/-- The R-matrix of the natural module on `v ⊗ F v`. -/
theorem endTensorEnd_rMatrix_natural_hw_low :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (M := WeylModule C B ζ x)
        (N := WeylModule C B ζ x) (rMatrixFormula χ v (fun i n => WeylModule.action C B ζ x
            (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n)) (fun i n => WeylModule.action C B ζ
            x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n)) (naturalProj C B ζ x hx) (fun i n
            => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n)) (fun i
            n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
            (naturalProj C B ζ x hx) [i]) ((WeylModule.highestWeightVector C B ζ x) ⊗ₜ[B]
                (lowVector C B ζ x)) =
      χ (fun _ => 1) (fun _ => -1) • ((WeylModule.highestWeightVector C B ζ x) ⊗ₜ[B] (lowVector C B
          ζ x)) := by
  rw [rMatrix_natural]
  simp only [map_mul, map_add, map_smul, map_one, Module.endTensorEndAlgHom_apply,
    Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, Module.End.one_apply,
    action_E_one_highestWeightVector,
    action_F_one_lowVector C B ζ x hx,
    naturalProj_one_highestWeightVector, naturalProj_neg_one_highestWeightVector,
    naturalProj_one_lowVector, naturalProj_neg_one_lowVector, TensorProduct.tmul_zero,
    TensorProduct.zero_tmul, smul_zero, add_zero, zero_add]

/-- The R-matrix of the natural module on `F v ⊗ v`. -/
theorem endTensorEnd_rMatrix_natural_low_hw :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (M := WeylModule C B ζ x)
        (N := WeylModule C B ζ x) (rMatrixFormula χ v (fun i n => WeylModule.action C B ζ x
            (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n)) (fun i n => WeylModule.action C B ζ
            x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n)) (naturalProj C B ζ x hx) (fun i n
            => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n)) (fun i
            n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
            (naturalProj C B ζ x hx) [i]) ((lowVector C B ζ x) ⊗ₜ[B]
                (WeylModule.highestWeightVector C B ζ x)) =
      χ (fun _ => -1) (fun _ => 1) • ((lowVector C B ζ x) ⊗ₜ[B] (WeylModule.highestWeightVector C B
          ζ x)) +
        (χ (fun _ => 1) (fun _ => -1) * ((v i : B) - ((v i)⁻¹ : Bˣ))) •
          ((WeylModule.highestWeightVector C B ζ x) ⊗ₜ[B] (lowVector C B ζ x)) := by
  rw [rMatrix_natural]
  simp only [map_mul, map_add, map_smul, map_one, Module.endTensorEndAlgHom_apply,
    Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, Module.End.one_apply,
    action_F_one_highestWeightVector,
    action_E_one_lowVector C B ζ x hx,
    naturalProj_one_highestWeightVector, naturalProj_neg_one_highestWeightVector,
    naturalProj_one_lowVector, naturalProj_neg_one_lowVector, TensorProduct.tmul_zero,
    TensorProduct.zero_tmul, smul_zero, add_zero, zero_add]
  module

/-- The R-matrix of the natural module on `F v ⊗ F v`. -/
theorem endTensorEnd_rMatrix_natural_low_low :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (M := WeylModule C B ζ x)
        (N := WeylModule C B ζ x) (rMatrixFormula χ v (fun i n => WeylModule.action C B ζ x
            (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n)) (fun i n => WeylModule.action C B ζ
            x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n)) (naturalProj C B ζ x hx) (fun i n
            => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n)) (fun i
            n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
            (naturalProj C B ζ x hx) [i]) ((lowVector C B ζ x) ⊗ₜ[B] (lowVector C B ζ x)) =
      χ (fun _ => -1) (fun _ => -1) • ((lowVector C B ζ x) ⊗ₜ[B] (lowVector C B ζ x)) := by
  rw [rMatrix_natural]
  simp only [map_mul, map_add, map_smul, map_one, Module.endTensorEndAlgHom_apply,
    Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, Module.End.one_apply,
    action_E_one_lowVector C B ζ x hx, action_F_one_lowVector C B ζ x hx,
    naturalProj_one_lowVector, naturalProj_neg_one_lowVector, TensorProduct.tmul_zero,
    TensorProduct.zero_tmul, smul_zero, add_zero, zero_add]

/-- The diagonal factor of the natural module on `v ⊗ v`. -/
theorem endTensorEnd_rMatrix_nil_natural_hw_hw :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (M := WeylModule C B ζ x)
        (N := WeylModule C B ζ x) (rMatrixFormula χ v (fun i n => WeylModule.action C B ζ x
            (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n)) (fun i n => WeylModule.action C B ζ
            x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n)) (naturalProj C B ζ x hx) (fun i n
            => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n)) (fun i
            n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
            (naturalProj C B ζ x hx) []) ((WeylModule.highestWeightVector C B ζ x) ⊗ₜ[B]
                (WeylModule.highestWeightVector C B ζ x)) =
      χ (fun _ => 1) (fun _ => 1) • ((WeylModule.highestWeightVector C B ζ x) ⊗ₜ[B]
          (WeylModule.highestWeightVector C B ζ x)) := by
  rw [rMatrix_nil, finsum_naturalProj]
  simp only [map_add, map_smul, Module.endTensorEndAlgHom_apply, LinearMap.add_apply,
    LinearMap.smul_apply, TensorProduct.AlgebraTensorModule.map_tmul,
    naturalProj_one_highestWeightVector, naturalProj_neg_one_highestWeightVector,
    TensorProduct.tmul_zero,
    TensorProduct.zero_tmul, smul_zero, add_zero]

/-- The diagonal factor of the natural module on `F v ⊗ v`. -/
theorem endTensorEnd_rMatrix_nil_natural_low_hw :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (M := WeylModule C B ζ x)
        (N := WeylModule C B ζ x) (rMatrixFormula χ v (fun i n => WeylModule.action C B ζ x
            (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n)) (fun i n => WeylModule.action C B ζ
            x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n)) (naturalProj C B ζ x hx) (fun i n
            => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n)) (fun i
            n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
            (naturalProj C B ζ x hx) []) ((lowVector C B ζ x) ⊗ₜ[B] (WeylModule.highestWeightVector
                C B ζ x)) =
      χ (fun _ => -1) (fun _ => 1) • ((lowVector C B ζ x) ⊗ₜ[B] (WeylModule.highestWeightVector C B
          ζ x)) := by
  rw [rMatrix_nil, finsum_naturalProj]
  simp only [map_add, map_smul, Module.endTensorEndAlgHom_apply, LinearMap.add_apply,
    LinearMap.smul_apply, TensorProduct.AlgebraTensorModule.map_tmul,
    naturalProj_one_highestWeightVector, naturalProj_neg_one_highestWeightVector,
    naturalProj_one_lowVector, naturalProj_neg_one_lowVector, TensorProduct.tmul_zero,
    TensorProduct.zero_tmul, smul_zero, add_zero, zero_add]

/-- The element `∑ β g α`, for the R-matrix `∑ α ⊗ β` of the natural module and a pivot `g` with
`g v = γ v`, on the highest weight vector. -/
theorem mul'_comm_rMatrix_natural_hw (g : Module.End B (WeylModule C B ζ x)) (γ : B)
    (hg : g (WeylModule.highestWeightVector C B ζ x) = γ • (WeylModule.highestWeightVector C B ζ
        x)) :
    LinearMap.mul' B (Module.End B (WeylModule C B ζ x))
        (TensorProduct.comm B (Module.End B (WeylModule C B ζ x))
          (Module.End B (WeylModule C B ζ x)) ((g ⊗ₜ[B] 1) *
        rMatrixFormula χ v (fun i n => WeylModule.action C B ζ x (RestrictedUq.E
        (RootDatum.rootLattice C) B ζ i n)) (fun i n => WeylModule.action C B ζ x (RestrictedUq.F
        (RootDatum.rootLattice C) B ζ i n)) (naturalProj C B ζ x hx) (fun i n => WeylModule.action
        C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n)) (fun i n => WeylModule.action C
        B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n)) (naturalProj C B ζ x hx) [i]))
            (WeylModule.highestWeightVector C B ζ x)
        = (χ (fun _ => 1) (fun _ => 1) * γ) • (WeylModule.highestWeightVector C B ζ x) := by
  rw [rMatrix_natural]
  simp only [mul_add, mul_one, add_mul, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, map_add, map_smul, TensorProduct.comm_tmul,
    LinearMap.mul'_apply, one_mul, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.mul_apply, hg,
    action_E_one_highestWeightVector,
    naturalProj_one_highestWeightVector, naturalProj_neg_one_highestWeightVector,
    smul_zero, add_zero,
    map_zero]
  module

/-- The element `∑ β g α`, for the R-matrix `∑ α ⊗ β` of the natural module and a pivot `g` with
`g v = γ v` and `g (F v) = δ F v`, on the vector `F v`. -/
theorem mul'_comm_rMatrix_natural_low (g : Module.End B (WeylModule C B ζ x)) (γ δ : B)
    (hg : g (WeylModule.highestWeightVector C B ζ x) = γ • (WeylModule.highestWeightVector C B ζ
        x)) (hg' : g (lowVector C B ζ x) = δ • (lowVector C B ζ x)) :
    LinearMap.mul' B (Module.End B (WeylModule C B ζ x))
        (TensorProduct.comm B (Module.End B (WeylModule C B ζ x))
          (Module.End B (WeylModule C B ζ x)) ((g ⊗ₜ[B] 1) *
        rMatrixFormula χ v (fun i n => WeylModule.action C B ζ x (RestrictedUq.E
        (RootDatum.rootLattice C) B ζ i n)) (fun i n => WeylModule.action C B ζ x (RestrictedUq.F
        (RootDatum.rootLattice C) B ζ i n)) (naturalProj C B ζ x hx) (fun i n => WeylModule.action
        C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n)) (fun i n => WeylModule.action C
        B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n)) (naturalProj C B ζ x hx) [i]))
            (lowVector C B ζ x) =
      (χ (fun _ => -1) (fun _ => -1) * δ +
        χ (fun _ => 1) (fun _ => -1) * ((v i : B) - ((v i)⁻¹ : Bˣ)) * γ) • (lowVector C B ζ x) := by
  rw [rMatrix_natural]
  simp only [mul_add, mul_one, add_mul, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, map_add, map_smul, TensorProduct.comm_tmul,
    LinearMap.mul'_apply, one_mul, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.mul_apply, hg, hg',
    action_F_one_highestWeightVector,
    action_E_one_lowVector C B ζ x hx,
    naturalProj_one_highestWeightVector, naturalProj_neg_one_highestWeightVector,
    naturalProj_one_lowVector, naturalProj_neg_one_lowVector, smul_zero, add_zero, zero_add,
    map_zero]
  module

/-- The element `∑ g α β`, for the R-matrix `∑ α ⊗ β` of the natural module and a pivot `g` with
`g v = γ v`, on the highest weight vector: the product of the two legs in the other order than in
`mul'_comm_rMatrix_natural_hw`, which brings in the term of the root vectors. -/
theorem mul'_rMatrix_natural_hw (g : Module.End B (WeylModule C B ζ x)) (γ : B)
    (hg : g (WeylModule.highestWeightVector C B ζ x) = γ • (WeylModule.highestWeightVector C B ζ
        x)) :
    LinearMap.mul' B (Module.End B (WeylModule C B ζ x)) ((g ⊗ₜ[B] 1) *
        rMatrixFormula χ v (fun i n => WeylModule.action C B ζ x (RestrictedUq.E
        (RootDatum.rootLattice C) B ζ i n)) (fun i n => WeylModule.action C B ζ x (RestrictedUq.F
        (RootDatum.rootLattice C) B ζ i n)) (naturalProj C B ζ x hx) (fun i n => WeylModule.action
        C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n)) (fun i n => WeylModule.action C
        B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n)) (naturalProj C B ζ x hx) [i])
            (WeylModule.highestWeightVector C B ζ x) =
      ((χ (fun _ => 1) (fun _ => 1) +
        χ (fun _ => 1) (fun _ => -1) * ((v i : B) - ((v i)⁻¹ : Bˣ))) * γ) •
          (WeylModule.highestWeightVector C B ζ x) := by
  rw [rMatrix_natural]
  simp only [mul_add, mul_one, add_mul, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, map_add, map_smul,
    LinearMap.mul'_apply, one_mul, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.mul_apply, hg,
    action_F_one_highestWeightVector,
    action_E_one_lowVector C B ζ x hx,
    naturalProj_one_highestWeightVector, naturalProj_neg_one_highestWeightVector,
    naturalProj_one_lowVector, naturalProj_neg_one_lowVector,
    smul_zero, add_zero, zero_add, map_zero]
  module

include hx in
/-- On the natural module the sum over `t` of the terms `c t • E^(t) ⊗ F^(t)` of one root has two
terms, whatever the coefficients are: `c 0 • 1 + c 1 • E ⊗ F`. -/
theorem finsum_smul_action_tmul_natural (c : ℕ → B) :
    ∑ᶠ t : ℕ, c t •
        (WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i t) ⊗ₜ[B]
          WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i t)) =
      c 0 • (1 : Module.End B (WeylModule C B ζ x) ⊗[B] Module.End B (WeylModule C B ζ x)) +
        c 1 • (WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i 1) ⊗ₜ[B]
          WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i 1)) := by
  rw [finsum_nat_eq_sum_range _ 2]
  · rw [Finset.sum_range_succ, Finset.sum_range_one, action_E_zero C B ζ x hx i,
      action_F_zero C B ζ x hx i, Algebra.TensorProduct.one_def]
  · intro t ht
    rw [action_E_of_two_le C B ζ x hx i ht, TensorProduct.zero_tmul, smul_zero]

/-- The diagonal factor of the natural module times `c₀ + c₁ E ⊗ F`, on `F v ⊗ v`: the image is
`χ(-1, 1) c₀ F v ⊗ v + χ(1, -1) c₁ v ⊗ F v`. -/
theorem endTensorEnd_finsum_naturalProj_mul_low_hw (c₀ c₁ : B) :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (M := WeylModule C B ζ x)
        (N := WeylModule C B ζ x)
        ((∑ᶠ y : (I → ℤ) × (I → ℤ), χ y.1 y.2 •
            (naturalProj C B ζ x hx y.1 ⊗ₜ[B] naturalProj C B ζ x hx y.2)) *
          (c₀ • (1 : Module.End B (WeylModule C B ζ x) ⊗[B] Module.End B (WeylModule C B ζ x)) +
            c₁ • (WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i 1)
              ⊗ₜ[B]
              WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i 1))))
        ((lowVector C B ζ x) ⊗ₜ[B] (WeylModule.highestWeightVector C B ζ x)) =
      (χ (fun _ => -1) (fun _ => 1) * c₀) •
          ((lowVector C B ζ x) ⊗ₜ[B] (WeylModule.highestWeightVector C B ζ x)) +
        (χ (fun _ => 1) (fun _ => -1) * c₁) •
          ((WeylModule.highestWeightVector C B ζ x) ⊗ₜ[B] (lowVector C B ζ x)) := by
  rw [finsum_naturalProj]
  simp only [map_mul, map_add, map_smul, map_one, Module.endTensorEndAlgHom_apply,
    Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, Module.End.one_apply,
    action_F_one_highestWeightVector,
    action_E_one_lowVector C B ζ x hx,
    naturalProj_one_highestWeightVector, naturalProj_neg_one_highestWeightVector,
    naturalProj_one_lowVector, naturalProj_neg_one_lowVector, TensorProduct.tmul_zero,
    TensorProduct.zero_tmul, smul_zero, add_zero, zero_add]
  module

end Natural

end WeylModule

end Tilting
