import Canon.Lemmas.GroupTheory.MagnusExpansion
import Canon.Lemmas.RingTheory.FreeAlgebraWords

/-!
# Word coefficients of power series in non-commuting variables

The completed free algebra `GradedCompletion (FreeAlgebra.gradedPart R X)` consists of the formal
power series in the non-commuting variables `X`. Such a series is determined by its coefficients
on the words in the letters `X`, and for a finite alphabet every family of coefficients occurs.
This file makes the word coefficients available as linear functionals and computes them on
products, units and inverses, so that identities between series can be checked word by word.

## Main definitions

* `FreeAlgebra.wordCoeffL R w`: the coefficient of the word `w`, as a linear functional on the
  series; it is `FreeAlgebra.wordCoeff` bundled (`FreeAlgebra.wordCoeffL_eq_wordCoeff`).
* `FreeAlgebra.ofWordCoeff R c`: for a finite alphabet, the series with coefficients `c`.
* `FreeAlgebra.wordCoeffEquiv R X`: for a finite alphabet, the series are the functions on words.

## Main results

* `FreeAlgebra.ext_wordCoeffL`: a series is determined by its word coefficients.
* `FreeAlgebra.component_eq_zero_iff`, `FreeAlgebra.mem_degreeGE_iff`: a term, respectively all
  terms below a degree, vanish exactly when the coefficients of the words of these lengths do.
* `FreeAlgebra.wordCoeffL_mul`: the coefficient of a word in a product is the sum over the ways
  of cutting the word in two of the products of the coefficients of the pieces.
* `FreeAlgebra.wordCoeffL_one`, `FreeAlgebra.wordCoeffL_algebraMap`,
  `FreeAlgebra.wordCoeffL_magnusVar`, `FreeAlgebra.wordCoeffL_ofHomogeneous`: coefficients of
  constants, of the variables and of homogeneous polynomials.
* `FreeAlgebra.isUnit_of_wordCoeffL_one`: a series with constant term `1` is invertible;
  `FreeAlgebra.wordCoeffL_of_mul_eq_one`, `FreeAlgebra.wordCoeffL_of_mul_eq_one'`: the
  coefficients of a right, respectively left, inverse, by recursion on the length of the word.
-/

open GradedCompletion

namespace FreeAlgebra

variable (R : Type*) [CommRing R] {X : Type*}

/-- The coefficient of the word `w` in a power series in non-commuting variables, as a linear
functional on the series: the coordinate on `w` of the term whose degree is the length of `w`,
in the basis of the free algebra formed by the words. -/
noncomputable def wordCoeffL (w : FreeMonoid X) :
    GradedCompletion (gradedPart R X) →ₗ[R] R :=
  (Finsupp.lapply w ∘ₗ ((basisFreeMonoid R X).repr : FreeAlgebra R X →ₗ[R] FreeMonoid X →₀ R)) ∘ₗ
    component (gradedPart R X) w.length

/-- The coefficient of the word `w` in a series is the coordinate on `w` of the term whose degree is
the length of `w`. -/
theorem wordCoeffL_apply (w : FreeMonoid X) (x : GradedCompletion (gradedPart R X)) :
    wordCoeffL R w x = (basisFreeMonoid R X).repr (component (gradedPart R X) w.length x) w :=
  rfl

/-- The linear functional `wordCoeffL` is the coefficient function `wordCoeff`. -/
theorem wordCoeffL_eq_wordCoeff (w : FreeMonoid X) (x : GradedCompletion (gradedPart R X)) :
    wordCoeffL R w x = wordCoeff R (FreeMonoid.toList w) x :=
  rfl

variable {R}

/-- The coefficient of a word of length `d` is read off the term of degree `d`. -/
theorem wordCoeffL_apply_of_length {w : FreeMonoid X} {d : ℕ} (h : w.length = d)
    (x : GradedCompletion (gradedPart R X)) :
    wordCoeffL R w x = (basisFreeMonoid R X).repr (component (gradedPart R X) d x) w := by
  subst h
  rfl

/-- In the term of degree `d` of a series only words of length `d` occur. -/
theorem repr_component_eq_zero {w : FreeMonoid X} {d : ℕ} (h : w.length ≠ d)
    (x : GradedCompletion (gradedPart R X)) :
    (basisFreeMonoid R X).repr (component (gradedPart R X) d x) w = 0 :=
  repr_eq_zero_of_mem_gradedPart (component_mem d x) h

/-- The term of degree `d` of a series vanishes exactly when the coefficients of all words of
length `d` vanish. -/
theorem component_eq_zero_iff {d : ℕ} {x : GradedCompletion (gradedPart R X)} :
    component (gradedPart R X) d x = 0 ↔
      ∀ w : FreeMonoid X, w.length = d → wordCoeffL R w x = 0 := by
  constructor
  · intro h w hw
    rw [wordCoeffL_apply_of_length hw, h, map_zero, Finsupp.zero_apply]
  · intro h
    rw [← (basisFreeMonoid R X).repr.map_eq_zero_iff]
    ext w
    rw [Finsupp.zero_apply]
    by_cases hw : w.length = d
    · rw [← wordCoeffL_apply_of_length hw]
      exact h w hw
    · exact repr_component_eq_zero hw x

/-- Two terms of degree `d` agree exactly when the coefficients of all words of length `d`
agree. -/
theorem component_eq_component_iff {d : ℕ} {x y : GradedCompletion (gradedPart R X)} :
    component (gradedPart R X) d x = component (gradedPart R X) d y ↔
      ∀ w : FreeMonoid X, w.length = d → wordCoeffL R w x = wordCoeffL R w y := by
  rw [← sub_eq_zero, ← map_sub, component_eq_zero_iff]
  refine forall₂_congr fun w _ => ?_
  rw [map_sub, sub_eq_zero]

/-- A power series in non-commuting variables is determined by its word coefficients. -/
theorem ext_wordCoeffL {x y : GradedCompletion (gradedPart R X)}
    (h : ∀ w : FreeMonoid X, wordCoeffL R w x = wordCoeffL R w y) : x = y :=
  GradedCompletion.ext fun _ => component_eq_component_iff.mpr fun w _ => h w

/-- A series has no term of degree less than `n` exactly when the coefficients of all words
of length less than `n` vanish. -/
theorem mem_degreeGE_iff {n : ℕ} {x : GradedCompletion (gradedPart R X)} :
    x ∈ degreeGE (gradedPart R X) n ↔
      ∀ w : FreeMonoid X, w.length < n → wordCoeffL R w x = 0 := by
  rw [mem_degreeGE]
  constructor
  · intro h w hw
    exact component_eq_zero_iff.mp (h w.length hw) w rfl
  · intro h d hd
    exact component_eq_zero_iff.mpr fun w hw => h w (hw ▸ hd)

/-- The coefficient of a word `w` in a product of two series: the sum over the ways of cutting
`w` in two of the products of the coefficients of the two pieces. -/
theorem wordCoeffL_mul (w : FreeMonoid X) (x y : GradedCompletion (gradedPart R X)) :
    wordCoeffL R w (x * y) =
      ∑ i ∈ Finset.range (w.length + 1),
        wordCoeffL R (FreeMonoid.ofList ((FreeMonoid.toList w).take i)) x *
          wordCoeffL R (FreeMonoid.ofList ((FreeMonoid.toList w).drop i)) y := by
  rw [wordCoeffL_apply, component_mul, map_sum, Finsupp.finsetSum_apply,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ (FreeMonoid.toList w).length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : (FreeMonoid.ofList ((FreeMonoid.toList w).take i)).length = i := by
    change ((FreeMonoid.toList w).take i).length = i
    rw [List.length_take]
    exact min_eq_left hi'
  have h2 : (FreeMonoid.ofList ((FreeMonoid.toList w).drop i)).length = w.length - i := by
    change ((FreeMonoid.toList w).drop i).length = (FreeMonoid.toList w).length - i
    rw [List.length_drop]
  rw [repr_mul_of_mem_gradedPart (component_mem i x), wordCoeffL_apply_of_length h1,
    wordCoeffL_apply_of_length h2]

/-- The constant term of a product is the product of the constant terms. -/
theorem wordCoeffL_one_mul (x y : GradedCompletion (gradedPart R X)) :
    wordCoeffL R 1 (x * y) = wordCoeffL R 1 x * wordCoeffL R 1 y := by
  rw [wordCoeffL_mul]
  exact Finset.sum_range_one _

variable (R) in
/-- The series `1` has constant term `1` and no other term. -/
theorem wordCoeffL_one (w : FreeMonoid X) [Decidable (w = 1)] :
    wordCoeffL R w (1 : GradedCompletion (gradedPart R X)) = if w = 1 then 1 else 0 := by
  rw [wordCoeffL_apply, component_one]
  by_cases h : w = 1
  · subst h
    rw [if_pos rfl, if_pos FreeMonoid.length_one]
    exact repr_one_nil R
  · rw [if_neg h, if_neg fun h0 => h (FreeMonoid.length_eq_zero.mp h0), map_zero,
      Finsupp.zero_apply]

/-- A constant series has the constant as its constant term and no other term. -/
theorem wordCoeffL_algebraMap (w : FreeMonoid X) [Decidable (w = 1)] (r : R) :
    wordCoeffL R w (algebraMap R (GradedCompletion (gradedPart R X)) r) =
      if w = 1 then r else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, wordCoeffL_one, smul_eq_mul, mul_ite, mul_one,
    mul_zero]

/-- The coefficients of a homogeneous polynomial, viewed as a series, are its coordinates in
the basis of words. -/
theorem wordCoeffL_ofHomogeneous (w : FreeMonoid X) (d : ℕ) (a : gradedPart R X d) :
    wordCoeffL R w (ofHomogeneous (gradedPart R X) d a) =
      (basisFreeMonoid R X).repr (a : FreeAlgebra R X) w := by
  rw [wordCoeffL_apply, component_ofHomogeneous]
  split_ifs with h
  · rfl
  · rw [map_zero, Finsupp.zero_apply, repr_eq_zero_of_mem_gradedPart a.2 h]

variable (R) in
/-- The variable `X_x` has coefficient `1` on the one-letter word `x` and no other term. -/
theorem wordCoeffL_magnusVar (w : FreeMonoid X) (x : X) [Decidable (w = FreeMonoid.of x)] :
    wordCoeffL R w (FreeGroup.magnusVar R X x) = if w = FreeMonoid.of x then 1 else 0 := by
  classical
  have hι : ι R x = basisFreeMonoid R X (FreeMonoid.of x) := by
    rw [basisFreeMonoid_apply, FreeMonoid.lift_eval_of]
  rw [FreeGroup.magnusVar, wordCoeffL_ofHomogeneous]
  change (basisFreeMonoid R X).repr (ι R x) w = _
  rw [hι, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-! ## Series with prescribed coefficients -/

section OfWordCoeff

variable [Fintype X]

/-- The homogeneous polynomial of degree `d` with prescribed coefficients on the words of
length `d`, for a finite alphabet. -/
noncomputable def homogeneousOfWordCoeff (c : FreeMonoid X → R) (d : ℕ) : gradedPart R X d :=
  ⟨∑ v : Fin d → X, c (FreeMonoid.ofList (List.ofFn v)) •
      basisFreeMonoid R X (FreeMonoid.ofList (List.ofFn v)),
    Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ <| by
      have h := basisFreeMonoid_mem_gradedPart (K := R) (FreeMonoid.ofList (List.ofFn v))
      have hl : (FreeMonoid.ofList (List.ofFn v)).length = d := List.length_ofFn
      rwa [hl] at h⟩

/-- The coordinates of the homogeneous polynomial with prescribed coefficients. -/
theorem repr_homogeneousOfWordCoeff (c : FreeMonoid X → R) (w : FreeMonoid X) :
    (basisFreeMonoid R X).repr (homogeneousOfWordCoeff c w.length : FreeAlgebra R X) w = c w := by
  classical
  change (basisFreeMonoid R X).repr (∑ v : Fin w.length → X,
    c (FreeMonoid.ofList (List.ofFn v)) •
      basisFreeMonoid R X (FreeMonoid.ofList (List.ofFn v))) w = c w
  rw [map_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single (fun i : Fin w.length => (FreeMonoid.toList w).get i)]
  · have h : FreeMonoid.ofList (List.ofFn fun i : Fin w.length => (FreeMonoid.toList w).get i)
        = w := List.ofFn_get (FreeMonoid.toList w)
    rw [h, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  · intro v _ hv
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, if_neg,
      smul_zero]
    intro h
    apply hv
    have h' : List.ofFn v = List.ofFn fun i : Fin w.length => (FreeMonoid.toList w).get i :=
      (show List.ofFn v = FreeMonoid.toList w from h).trans (List.ofFn_get _).symm
    exact List.ofFn_injective h'
  · intro h
    exact absurd (Finset.mem_univ _) h

variable (R) in
/-- The power series in the non-commuting variables of a finite alphabet with prescribed word
coefficients. -/
noncomputable def ofWordCoeff (c : FreeMonoid X → R) : GradedCompletion (gradedPart R X) :=
  GradedCompletion.mk (gradedPart R X) (homogeneousOfWordCoeff c)

/-- The word coefficients of the series with prescribed coefficients. -/
@[simp]
theorem wordCoeffL_ofWordCoeff (c : FreeMonoid X → R) (w : FreeMonoid X) :
    wordCoeffL R w (ofWordCoeff R c) = c w := by
  rw [wordCoeffL_apply, ofWordCoeff, component_mk]
  exact repr_homogeneousOfWordCoeff c w

/-- A series over a finite alphabet is the series of its word coefficients. -/
@[simp]
theorem ofWordCoeff_wordCoeffL (x : GradedCompletion (gradedPart R X)) :
    ofWordCoeff R (fun w => wordCoeffL R w x) = x :=
  ext_wordCoeffL fun w => wordCoeffL_ofWordCoeff _ w

variable (R X) in
/-- For a finite alphabet, the power series in non-commuting variables are the functions on the
words: a series corresponds to the family of its word coefficients. -/
noncomputable def wordCoeffEquiv :
    GradedCompletion (gradedPart R X) ≃ₗ[R] (FreeMonoid X → R) where
  toFun x w := wordCoeffL R w x
  invFun := ofWordCoeff R
  map_add' x y := funext fun w => map_add (wordCoeffL R w) x y
  map_smul' r x := funext fun w => map_smul (wordCoeffL R w) r x
  left_inv := ofWordCoeff_wordCoeffL
  right_inv c := funext fun w => wordCoeffL_ofWordCoeff c w

/-- The function on the words of a series takes a word to its coefficient in the series. -/
@[simp]
theorem wordCoeffEquiv_apply (x : GradedCompletion (gradedPart R X)) (w : FreeMonoid X) :
    wordCoeffEquiv R X x w = wordCoeffL R w x :=
  rfl

/-- The series of a function on the words is the series with that function as its coefficients. -/
@[simp]
theorem wordCoeffEquiv_symm_apply (c : FreeMonoid X → R) :
    (wordCoeffEquiv R X).symm c = ofWordCoeff R c :=
  rfl

end OfWordCoeff

/-! ## Units and inverses -/

/-- The term of degree zero of a series is its constant term. -/
theorem component_zero_eq_algebraMap (x : GradedCompletion (gradedPart R X)) :
    component (gradedPart R X) 0 x = algebraMap R (FreeAlgebra R X) (wordCoeffL R 1 x) := by
  classical
  have h : component (gradedPart R X) 0 x =
      component (gradedPart R X) 0
        (algebraMap R (GradedCompletion (gradedPart R X)) (wordCoeffL R 1 x)) := by
    refine component_eq_component_iff.mpr fun w hw => ?_
    obtain rfl : w = 1 := FreeMonoid.length_eq_zero.mp hw
    rw [wordCoeffL_algebraMap, if_pos rfl]
  rw [h, component_algebraMap, if_pos rfl]

/-- A power series in non-commuting variables with constant term `1` is invertible. -/
theorem isUnit_of_wordCoeffL_one {x : GradedCompletion (gradedPart R X)}
    (hx : wordCoeffL R 1 x = 1) : IsUnit x :=
  isUnit_of_component_zero_eq_one x (by rw [component_zero_eq_algebraMap, hx, map_one])

/-- The coefficients of a right inverse `y` of a series `x` with constant term `1`: the constant
term is `1`, and the coefficient of a non-empty word is found from the coefficients of its
proper end pieces. -/
theorem wordCoeffL_of_mul_eq_one {x y : GradedCompletion (gradedPart R X)} (hxy : x * y = 1)
    (hx : wordCoeffL R 1 x = 1) (w : FreeMonoid X) [Decidable (w = 1)] :
    wordCoeffL R w y = if w = 1 then 1 else
      -∑ i ∈ Finset.range w.length,
        wordCoeffL R (FreeMonoid.ofList ((FreeMonoid.toList w).take (i + 1))) x *
          wordCoeffL R (FreeMonoid.ofList ((FreeMonoid.toList w).drop (i + 1))) y := by
  have h := wordCoeffL_mul w x y
  rw [hxy, wordCoeffL_one, Finset.sum_range_succ'] at h
  have h0 : wordCoeffL R (FreeMonoid.ofList ((FreeMonoid.toList w).take 0)) x *
      wordCoeffL R (FreeMonoid.ofList ((FreeMonoid.toList w).drop 0)) y = wordCoeffL R w y := by
    have e1 : FreeMonoid.ofList ((FreeMonoid.toList w).take 0) = 1 := rfl
    have e2 : FreeMonoid.ofList ((FreeMonoid.toList w).drop 0) = w := rfl
    rw [e1, e2, hx, one_mul]
  rw [h0] at h
  split_ifs with hw
  · subst hw
    rw [if_pos rfl] at h
    have hl : (1 : FreeMonoid X).length = 0 := rfl
    rw [hl, Finset.sum_range_zero, zero_add] at h
    exact h.symm
  · rw [if_neg hw] at h
    exact eq_neg_of_add_eq_zero_right h.symm

/-- The coefficients of a left inverse `y` of a series `x` with constant term `1`: the constant
term is `1`, and the coefficient of a non-empty word is found from the coefficients of its
proper initial pieces. -/
theorem wordCoeffL_of_mul_eq_one' {x y : GradedCompletion (gradedPart R X)} (hyx : y * x = 1)
    (hx : wordCoeffL R 1 x = 1) (w : FreeMonoid X) [Decidable (w = 1)] :
    wordCoeffL R w y = if w = 1 then 1 else
      -∑ i ∈ Finset.range w.length,
        wordCoeffL R (FreeMonoid.ofList ((FreeMonoid.toList w).take i)) y *
          wordCoeffL R (FreeMonoid.ofList ((FreeMonoid.toList w).drop i)) x := by
  have h := wordCoeffL_mul w y x
  rw [hyx, wordCoeffL_one, Finset.sum_range_succ] at h
  have h0 : wordCoeffL R (FreeMonoid.ofList ((FreeMonoid.toList w).take w.length)) y *
      wordCoeffL R (FreeMonoid.ofList ((FreeMonoid.toList w).drop w.length)) x =
        wordCoeffL R w y := by
    have e1 : FreeMonoid.ofList ((FreeMonoid.toList w).take w.length) = w :=
      List.take_length
    have e2 : FreeMonoid.ofList ((FreeMonoid.toList w).drop w.length) = 1 :=
      List.drop_length
    rw [e1, e2, hx, mul_one]
  rw [h0] at h
  split_ifs with hw
  · subst hw
    rw [if_pos rfl] at h
    have hl : (1 : FreeMonoid X).length = 0 := rfl
    rw [hl, Finset.sum_range_zero, zero_add] at h
    exact h.symm
  · rw [if_neg hw] at h
    exact eq_neg_of_add_eq_zero_right h.symm

/-- The inverse of an invertible series with constant term `1` has constant term `1`. -/
theorem wordCoeffL_one_inv {u : (GradedCompletion (gradedPart R X))ˣ}
    (hu : wordCoeffL R 1 (u : GradedCompletion (gradedPart R X)) = 1) :
    wordCoeffL R 1 ((u⁻¹ : (GradedCompletion (gradedPart R X))ˣ) :
      GradedCompletion (gradedPart R X)) = 1 := by
  classical
  rw [wordCoeffL_of_mul_eq_one (Units.mul_inv u) hu, if_pos rfl]

end FreeAlgebra
