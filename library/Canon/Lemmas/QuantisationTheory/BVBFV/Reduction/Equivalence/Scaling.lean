/-
Substitutions that scale the complement of a projection.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Equivalence.Space
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleFormalImage
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Scaling the complement of a projection

Substitutions of residual coordinates along matrices compose.  Those along `E + s (1 - E)`, for a
projection `E`, multiply the coordinates of the complement by `s`.  They are polynomial in `s`, so
a finite combination of them divides each part of a formal functional by its number of
complementary coordinates.

## Main definitions

* `QuantisationTheory.BVBFV.scalingMatrix`: the matrix `E + s (1 - E)`.
* `QuantisationTheory.BVBFV.divideByNumber`: the division.

## Main results

* `QuantisationTheory.BVBFV.comap_comap_substitutionMap`: substitutions compose.
* `QuantisationTheory.BVBFV.divideByNumber_derivation`: it inverts the derivation that counts the
  complementary coordinates.
* `QuantisationTheory.BVBFV.HasCombinations.divideByNumber_comm`: it commutes with operators that
  commute with the substitutions.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical Matrix
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W W' W'' : ResidualSpace P}
  {F : List (W.gaugeData.variables ι).Point → StateRing}

/-- A residual coordinate passes a substitution. -/
theorem insertion_comap_substitutionMap {B : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ}
    (hB : ∀ x y, coordinateDegree W.deg y ≠ coordinateDegree W'.deg x → B x y = 0)
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) (x : Bool × ι × W'.Res) :
    insertion (coordinatePoint W' x) (comap (substitutionMap B) F) =
      ∑ y, algebraMap ℝ StateRing (B x y) •
        comap (substitutionMap B) (insertion (coordinatePoint W y) F) := by
  funext l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def]
  exact (comap_coordinate_cons hB hF x 1 l).trans (one_smul ℝ _)

/-- A composite field in front of a substitution. -/
theorem comap_composite_cons (B : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ)
    (F : List (W.gaugeData.variables ι).Point → StateRing)
    (a : Bool × {I : List ι // I ≠ []} × ℕ)
    (v : sideForms n P.N (bif a.1 then P.aPart else P.aPartᶜ) a.2.2)
    (l : List (W'.gaugeData.variables ι).Point) :
    comap (substitutionMap B) F ((⟨Sum.inr a, v⟩ : (W'.gaugeData.variables ι).Point) :: l) =
      comap (substitutionMap B) (insertion (⟨Sum.inr a, v⟩ : (W.gaugeData.variables ι).Point) F)
        l :=
  (comap_cons _ _ _ _).trans (add_zero _)

/-- **Substitutions compose** on formal functionals. -/
theorem comap_comap_substitutionMap {B : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ}
    {B' : Bool × ι × W''.Res → Bool × ι × W'.Res → ℝ}
    (hB : ∀ x y, coordinateDegree W.deg y ≠ coordinateDegree W'.deg x → B x y = 0)
    (hB' : ∀ x y, coordinateDegree W'.deg y ≠ coordinateDegree W''.deg x → B' x y = 0)
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    comap (substitutionMap B') (comap (substitutionMap B) F) =
      comap (substitutionMap (Matrix.of B' * Matrix.of B)) F := by
  have hBB : ∀ x z, coordinateDegree W.deg z ≠ coordinateDegree W''.deg x →
      (Matrix.of B' * Matrix.of B) x z = 0 := fun x z h => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : coordinateDegree W'.deg y = coordinateDegree W''.deg x
    · rw [Matrix.of_apply, Matrix.of_apply, hB y z (hy ▸ h), mul_zero]
    · rw [Matrix.of_apply, hB' x y hy, zero_mul]
  funext l
  induction l generalizing F with
  | nil => simp
  | cons x l ih =>
    obtain ⟨x | a, v⟩ := x
    · obtain ⟨v, rfl⟩ : ∃ v₀ : ℝ, v₀ = v := ⟨v, rfl⟩
      refine (comap_coordinate_cons hB' (comap_mem _ hF) x v l).trans
        (Eq.trans ?_ (comap_coordinate_cons hBB hF x v l).symm)
      refine congrArg (v • ·) ?_
      simp only [insertion_comap_substitutionMap hB hF, comap_finset_sum, comap_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def, ih (insertion_mem hF _),
        Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
      exact Finset.sum_comm
    · refine (comap_composite_cons B' _ a v l).trans
        (Eq.trans ?_ (comap_composite_cons _ F a v l).symm)
      rw [← ih (insertion_mem hF _)]
      exact congrArg (comap (substitutionMap B') · l) (funext (comap_composite_cons B F a v))

/-- The substitution along the unit matrix is trivial on formal functionals. -/
theorem comap_substitutionMap_one (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    comap (substitutionMap (1 : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ)) F = F := by
  funext l
  induction l generalizing F with
  | nil => simp
  | cons x l ih =>
    obtain ⟨x | a, v⟩ := x
    · obtain ⟨v, rfl⟩ : ∃ v₀ : ℝ, v₀ = v := ⟨v, rfl⟩
      refine (comap_coordinate_cons (fun x y h => Matrix.one_apply_ne fun h' => h (h' ▸ rfl))
        hF x v l).trans (Eq.trans ?_ (apply_coordinate_cons hF x v l).symm)
      refine congrArg (v • ·) ?_
      rw [Finset.sum_eq_single x (fun y _ hy => by rw [Matrix.one_apply_ne hy.symm, zero_smul])
        fun h => absurd (Finset.mem_univ _) h, Matrix.one_apply_eq, one_smul,
        ih (insertion_mem hF _)]
      rfl
    · exact (comap_composite_cons _ F a v l).trans (ih (insertion_mem hF _))

/-! ### Scaling the complement -/

/-- The matrix that fixes the image of the projection `E` and multiplies its complement by `s`. -/
def scalingMatrix (E : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) (s : ℝ) :
    Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ :=
  E + s • (1 - E)

variable {E : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ} (hE : E * E = E)
  (hdeg : ∀ y z, coordinateDegree W.deg z ≠ coordinateDegree W.deg y → E y z = 0)

omit [Fintype ι] in
include hdeg in
theorem complement_eq_zero (y z : Bool × ι × W.Res)
    (h : coordinateDegree W.deg z ≠ coordinateDegree W.deg y) :
    (1 - E : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) y z = 0 := by
  rw [Matrix.sub_apply, hdeg y z h, Matrix.one_apply_ne fun h' => h (congrArg _ h'.symm), sub_zero]

omit [Fintype ι] in
include hdeg in
theorem scalingMatrix_eq_zero (s : ℝ) (y z : Bool × ι × W.Res)
    (h : coordinateDegree W.deg z ≠ coordinateDegree W.deg y) : scalingMatrix E s y z = 0 := by
  rw [scalingMatrix, Matrix.add_apply, Matrix.smul_apply, hdeg y z h, complement_eq_zero hdeg y z h,
    smul_zero, add_zero]

omit [Fintype ι] in
theorem scalingMatrix_apply (s : ℝ) (y z : Bool × ι × W.Res) :
    scalingMatrix E s y z = E y z + s * (1 - E : Matrix _ _ ℝ) y z :=
  rfl

include hE in
theorem scalingMatrix_mul_complement (s : ℝ) : scalingMatrix E s * (1 - E) = s • (1 - E) := by
  rw [scalingMatrix, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, hE, sub_self,
    zero_add, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hE, sub_self,
    sub_zero]

include hdeg in
/-- A residual coordinate passes the derivation that counts complementary coordinates. -/
theorem insertion_derivation_complement
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) (y : Bool × ι × W.Res) :
    insertion (coordinatePoint W y) (derivation (linearField (1 - E) 0) F) =
      (∑ z, algebraMap ℝ StateRing ((1 - E : Matrix _ _ ℝ) y z) •
        insertion (coordinatePoint W z) F) +
        derivation (linearField (1 - E) 0) (insertion (coordinatePoint W y) F) := by
  funext l
  refine (derivation_cons _ _ _ _).trans ?_
  rw [(hasMatrix_linearField (d := 0) fun y z h => complement_eq_zero hdeg y z
    (by rwa [add_zero] at h)).sum_apply hF, one_smul]
  simp [koszulSign, insertion, Algebra.smul_def]

include hE hdeg in
/-- **The substitutions that scale the complement are polynomial in the factor**, and the
derivation by the complement multiplies each part by its number of complementary coordinates. -/
theorem exists_polynomial_scaling
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (l : List (W.gaugeData.variables ι).Point) :
    ∃ p : Polynomial StateRing, p.natDegree ≤ l.length ∧
      (∀ s : ℝ, comap (substitutionMap (scalingMatrix E s)) F l =
        p.eval (algebraMap ℝ StateRing s)) ∧
      ∀ s : ℝ, comap (substitutionMap (scalingMatrix E s))
          (derivation (linearField (1 - E) 0) F) l =
        (Polynomial.X * Polynomial.derivative p).eval (algebraMap ℝ StateRing s) := by
  induction l generalizing F with
  | nil => exact ⟨Polynomial.C (F []), by simp⟩
  | cons x l ih =>
    obtain ⟨x | a, v⟩ := x
    · obtain ⟨v, rfl⟩ : ∃ v₀ : ℝ, v₀ = v := ⟨v, rfl⟩
      choose p hp h₁ h₂ using fun y => ih (insertion_mem hF (coordinatePoint W y))
      refine ⟨Polynomial.C (algebraMap ℝ StateRing v) * ∑ y,
        (Polynomial.C (algebraMap ℝ StateRing (E x y)) + Polynomial.C (algebraMap ℝ StateRing
          ((1 - E : Matrix _ _ ℝ) x y)) * Polynomial.X) * p y, ?_, fun s => ?_, fun s => ?_⟩
      · refine (Polynomial.natDegree_C_mul_le _ _).trans
          (Polynomial.natDegree_sum_le_of_forall_le _ _ fun y _ => ?_)
        exact (Polynomial.natDegree_mul_le_of_le (m := 1) (by compute_degree) (hp y)).trans
          (add_comm _ _).le
      · refine (comap_coordinate_cons (scalingMatrix_eq_zero hdeg s) hF x v l).trans ?_
        simp only [h₁, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
          Polynomial.eval_add, Polynomial.eval_X, Algebra.smul_def, scalingMatrix_apply, map_add,
          map_mul]
        exact congrArg _ (Finset.sum_congr rfl fun y _ => by ring)
      · refine (comap_coordinate_cons (scalingMatrix_eq_zero hdeg s) (derivation_mem _ hF) x v
          l).trans ?_
        have hsum : ∑ y, scalingMatrix E s x y • ∑ z, (1 - E : Matrix _ _ ℝ) y z •
            (p z).eval (algebraMap ℝ StateRing s) =
            ∑ z, (s • (1 - E : Matrix _ _ ℝ)) x z • (p z).eval (algebraMap ℝ StateRing s) := by
          rw [← scalingMatrix_mul_complement hE s]
          simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
          exact Finset.sum_comm
        simp only [insertion_derivation_complement hdeg hF, comap_add, comap_finset_sum, comap_smul,
          Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def, h₁, h₂,
          smul_add, Finset.sum_add_distrib, hsum]
        simp only [Matrix.smul_apply, smul_eq_mul, Algebra.smul_def, scalingMatrix_apply, map_add,
          map_mul, Polynomial.derivative_sum, Polynomial.derivative_mul, Polynomial.derivative_C,
          Polynomial.derivative_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_finsetSum, Polynomial.eval_add, zero_mul, zero_add, mul_one]
        rw [← mul_add, ← Finset.sum_add_distrib, mul_left_comm (algebraMap ℝ StateRing s)]
        refine congrArg _ ((Finset.sum_congr rfl fun y _ => ?_).trans (Finset.mul_sum ..).symm)
        ring
    · obtain ⟨p, hp, h₁, h₂⟩ :=
        ih (insertion_mem hF (⟨Sum.inr a, v⟩ : (W.gaugeData.variables ι).Point))
      refine ⟨p, hp.trans (Nat.le_succ _), fun s => (comap_composite_cons _ F a v l).trans (h₁ s),
        fun s => (comap_composite_cons _ _ a v l).trans (Eq.trans ?_ (h₂ s))⟩
      refine congrArg (comap (substitutionMap (scalingMatrix E s)) · l) (funext fun k => ?_)
      refine (derivation_cons _ _ _ _).trans ?_
      rw [show (linearField (1 - E) 0).apply (⟨Sum.inr a, v⟩ : (W.gaugeData.variables ι).Point) = []
        from rfl]
      simp [koszulSign]

/-! ### Division by the number of complementary coordinates -/

/-- There are weights for the values of polynomials of degree at most `m` at the first natural
numbers that divide each coefficient by its exponent. -/
theorem exists_divisionWeights (m : ℕ) : ∃ c : Fin (m + 1) → ℝ, ∀ j : Fin (m + 1),
    ∑ i, c i * ((i : ℕ) : ℝ) ^ (j : ℕ) = ((j : ℕ) : ℝ)⁻¹ := by
  set V := Matrix.vandermonde fun i : Fin (m + 1) => ((i : ℕ) : ℝ)
  have hV : IsUnit V.det := (Matrix.det_vandermonde_ne_zero_iff.2 fun i j h =>
    Fin.ext (Nat.cast_injective h)).isUnit
  refine ⟨(fun j : Fin (m + 1) => ((j : ℕ) : ℝ)⁻¹) ᵥ* V⁻¹, fun j => ?_⟩
  have h := congrFun (Matrix.vecMul_vecMul (fun j : Fin (m + 1) => ((j : ℕ) : ℝ)⁻¹) V⁻¹ V) j
  rw [Matrix.nonsing_inv_mul V hV, Matrix.vecMul_one] at h
  exact h

/-- These weights. -/
def divisionWeight (m : ℕ) : Fin (m + 1) → ℝ :=
  (exists_divisionWeights m).choose

/-- The weights divide the coefficients of polynomials over the states by their exponents. -/
theorem sum_divisionWeight {m : ℕ} {p : Polynomial StateRing} (hp : p.natDegree ≤ m) :
    ∑ i, algebraMap ℝ StateRing (divisionWeight m i) *
        p.eval (algebraMap ℝ StateRing ((i : ℕ) : ℝ)) =
      p.sum fun j a => algebraMap ℝ StateRing (j : ℝ)⁻¹ * a := by
  rw [Polynomial.sum_over_range' p (fun j => mul_zero _) (m + 1) (Nat.lt_succ_of_le hp)]
  simp only [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range (fun j => algebraMap ℝ StateRing (j : ℝ)⁻¹ *
    p.coeff j), ← Fin.sum_univ_eq_sum_range (fun j => ∑ i, algebraMap ℝ StateRing
      (divisionWeight m i) * (p.coeff j * algebraMap ℝ StateRing ((i : ℕ) : ℝ) ^ j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← (exists_divisionWeights m).choose_spec j, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, divisionWeight]
  ring

/-- The finite combinations of substitutions that divide each part of a functional by its number of
coordinates complementary to the projection `E`, on lists of length at most `m`. -/
def truncatedDivision (E : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) (m : ℕ)
    (F : List (W.gaugeData.variables ι).Point → StateRing) :
    List (W.gaugeData.variables ι).Point → StateRing :=
  ∑ i : Fin (m + 1), algebraMap ℝ StateRing (divisionWeight m i) •
    comap (substitutionMap (scalingMatrix E ((i : ℕ) : ℝ))) F

/-- The operator that divides each part of a functional by its number of coordinates complementary
to the projection `E`, and kills the part without any. -/
def divideByNumber (E : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ)
    (F : List (W.gaugeData.variables ι).Point → StateRing) :
    List (W.gaugeData.variables ι).Point → StateRing := fun l =>
  truncatedDivision E l.length F l

theorem truncatedDivision_apply (E : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) (m : ℕ)
    (F : List (W.gaugeData.variables ι).Point → StateRing)
    (l : List (W.gaugeData.variables ι).Point) :
    truncatedDivision E m F l = ∑ i : Fin (m + 1), algebraMap ℝ StateRing (divisionWeight m i) *
      comap (substitutionMap (scalingMatrix E ((i : ℕ) : ℝ))) F l := by
  simp only [truncatedDivision, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

include hE hdeg in
/-- On lists of bounded length the division is a combination of substitutions. -/
theorem divideByNumber_apply (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    {m : ℕ} {l : List (W.gaugeData.variables ι).Point} (hl : l.length ≤ m) :
    divideByNumber E F l = truncatedDivision E m F l := by
  obtain ⟨p, hp, h, -⟩ := exists_polynomial_scaling hE hdeg hF l
  simp only [divideByNumber, truncatedDivision_apply, h]
  rw [sum_divisionWeight hp, sum_divisionWeight (hp.trans hl)]

theorem truncatedDivision_mem (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (m : ℕ) : truncatedDivision E m F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (comap_mem _ hF)

include hE hdeg in
/-- The division keeps formal functionals. -/
theorem divideByNumber_mem (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    divideByNumber E F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing := by
  have h : ∀ pre (x : (W.gaugeData.variables ι).Point) post,
      divideByNumber E F (pre ++ x :: post) =
        truncatedDivision E (pre.length + (post.length + 1)) F (pre ++ x :: post) :=
    fun pre x post => divideByNumber_apply hE hdeg hF (by simp)
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · rw [h, h, h]
    exact (truncatedDivision_mem hF _).1 pre post i v v'
  · rw [h, h]
    exact (truncatedDivision_mem hF _).2.1 pre post i c v
  · rw [h, h]
    exact (truncatedDivision_mem hF _).2.2 pre post x y

include hE hdeg in
/-- The division keeps the functionals with boundedly many residual fields. -/
theorem divideByNumber_mem_boundedFunctionals (hF : F ∈ boundedFunctionals W ι) :
    divideByNumber E F ∈ boundedFunctionals W ι := by
  refine ⟨⟨divideByNumber_mem hE hdeg hF.1.1, fun pre post inA u v a b q α => ?_⟩, fun K C =>
    (hF.2 K C).imp fun m hm res k hres hk hlen j hj => ?_⟩
  · have h : ∀ x : (W.gaugeData.variables ι).Point, divideByNumber E F (pre ++ x :: post) =
        truncatedDivision E (pre.length + (post.length + 1)) F (pre ++ x :: post) := fun x => by
      rw [divideByNumber, List.length_append, List.length_cons]
    rw [h, h]
    exact isWordSymmetric_sum_smul _ (fun i _ => isWordSymmetric_comap_substitutionMap _ hF.1.2)
      pre post inA u v a b q α
  · rw [divideByNumber, truncatedDivision_apply, map_sum, map_zero]
    exact Finset.sum_eq_zero fun i _ => (AgreeUpTo.mul_left (hm.comap _ res k hres hk hlen) _ j
      hj).trans (by rw [mul_zero, map_zero])

/-- The division keeps degrees. -/
theorem hasDegree_divideByNumber {d : ℤ} (hF : HasDegree d F) :
    HasDegree d (divideByNumber E F) := fun l hl => by
  rw [divideByNumber, truncatedDivision_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [hasDegree_comap _ hF l hl, mul_zero]

include hE hdeg in
/-- **The division inverts the derivation that counts complementary coordinates.** -/
theorem divideByNumber_derivation
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    divideByNumber E (derivation (linearField (1 - E) 0) F) = F - comap (substitutionMap E) F := by
  funext l
  obtain ⟨p, hp, h₁, h₂⟩ := exists_polynomial_scaling hE hdeg hF l
  have hcoeff : ∀ j, (Polynomial.X * Polynomial.derivative p).coeff j = p.coeff j * (j : ℕ)
    | 0 => by simp
    | j + 1 => by rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; rfl
  have hX : (Polynomial.X * Polynomial.derivative p).natDegree ≤ l.length :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
      rw [hcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hN), zero_mul]
  have h0 := h₁ 0
  have h1 := h₁ 1
  rw [scalingMatrix, zero_smul, add_zero, map_zero, ← Polynomial.coeff_zero_eq_eval_zero] at h0
  rw [scalingMatrix, one_smul, add_sub_cancel, comap_substitutionMap_one hF, map_one,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_range_succ'] at h1
  simp only [divideByNumber, truncatedDivision_apply, h₂]
  rw [sum_divisionWeight hX, Pi.sub_apply, h1, h0,
    Polynomial.sum_over_range' _ (fun j => mul_zero _) (l.length + 1) (Nat.lt_succ_of_le hX),
    Finset.sum_range_succ']
  simp only [hcoeff, one_pow, mul_one, Nat.cast_zero, mul_zero, add_zero, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, ← map_natCast (algebraMap ℝ StateRing), ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 j.succ_ne_zero), map_one, mul_one]

theorem divideByNumber_add (F G : List (W.gaugeData.variables ι).Point → StateRing) :
    divideByNumber E (F + G) = divideByNumber E F + divideByNumber E G := by
  funext l
  simp only [divideByNumber, truncatedDivision_apply, comap_add, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem divideByNumber_smul (a : StateRing)
    (F : List (W.gaugeData.variables ι).Point → StateRing) :
    divideByNumber E (a • F) = a • divideByNumber E F := by
  funext l
  simp only [divideByNumber, truncatedDivision_apply, comap_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_left_comm a]

include hE hdeg in
/-- **An operator that commutes with the substitutions commutes with the division.** -/
theorem HasCombinations.divideByNumber_comm
    {T : (List (W.gaugeData.variables ι).Point → StateRing) →
      List (W.gaugeData.variables ι).Point → StateRing} (hT : HasCombinations T)
    (hcomm : ∀ s : ℝ, T (comap (substitutionMap (scalingMatrix E s)) F) =
      comap (substitutionMap (scalingMatrix E s)) (T F))
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (hTF : T F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    T (divideByNumber E F) = divideByNumber E (T F) := by
  funext l
  refine PowerSeries.ext fun K => ?_
  obtain ⟨q, hq⟩ := hT K l
  let m := l.length + (q.map fun c => c.2.length).sum
  have hm : ∀ c ∈ q, c.2.length ≤ m := fun c hc =>
    (List.single_le_sum (l := q.map fun c => c.2.length) (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem hc)).trans (Nat.le_add_left _ _)
  have h : listKernelValue q (divideByNumber E F) = listKernelValue q (truncatedDivision E m F) :=
    congrArg List.sum (List.map_congr_left fun c hc => congrArg (c.1 * ·)
      (divideByNumber_apply hE hdeg hF (hm c hc)))
  rw [hq _ K le_rfl, h, ← hq _ K le_rfl, truncatedDivision, hT.apply_sum,
    divideByNumber_apply hE hdeg hTF (Nat.le_add_right _ _ : l.length ≤ m), truncatedDivision]
  simp only [hcomm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

end QuantisationTheory.BVBFV
