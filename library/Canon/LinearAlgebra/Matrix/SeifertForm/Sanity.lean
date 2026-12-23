/-
Tests for the module and the Blanchfield form of an integer matrix.
-/
import Canon.LinearAlgebra.Matrix.SeifertForm
import Canon.Lemmas.SEquivalence.BlanchfieldForm
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Tests for the Blanchfield form of an integer matrix

* The form is additive, linear in the first vector and conjugate-linear in the second, and it
  only depends on the classes of the vectors when `V - T Vᵀ` is invertible.
* The empty matrix and the matrix of a stabilised disc have the zero module.
* The module of the trefoil's matrix is not zero, and the value on the first generator is minus the
  class of `T / (T² - T + 1)`, which is not zero and not its own negative.
* In the module of the trefoil's matrix the relation is the column `(1 - T, -1)`, not `(1 - T, T)`.
* The trefoil's form is non-degenerate; it is isometric to itself, not to that of its mirror
  image and not to the form of the empty matrix, from either side.
* Congruent matrices have isometric forms, as have the empty matrix and the matrix of a stabilised
  disc; being isometric is symmetric.
-/

noncomputable section

open LaurentPolynomial

namespace Matrix.SeifertFormSanity

/-- The field of rational functions. -/
private abbrev 𝕂 := FractionRing ℤ[T;T⁻¹]

variable {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ)

/-- The form is additive in the first vector. -/
theorem value_add_left (x x' y : Fin n → ℤ[T;T⁻¹]) :
    V.blanchfieldValue (x + x') y = V.blanchfieldValue x y + V.blanchfieldValue x' y := by
  rw [blanchfieldValue, blanchfieldValue, blanchfieldValue, ← Submodule.Quotient.mk_add, ← mul_add,
    ← add_dotProduct]
  congr 3
  ext i
  simp

/-- The form is additive in the second vector. -/
theorem value_add_right (x y y' : Fin n → ℤ[T;T⁻¹]) :
    V.blanchfieldValue x (y + y') = V.blanchfieldValue x y + V.blanchfieldValue x y' := by
  rw [blanchfieldValue, blanchfieldValue, blanchfieldValue, ← Submodule.Quotient.mk_add, ← mul_add,
    ← dotProduct_add, ← mulVec_add]
  congr 4
  ext i
  simp

/-- It is linear in the first and conjugate-linear in the second vector. -/
theorem value_smul_smul (r s : ℤ[T;T⁻¹]) (x y : Fin n → ℤ[T;T⁻¹]) :
    V.blanchfieldValue (r • x) (s • y) = (r * invert s) • V.blanchfieldValue x y := by
  rw [blanchfieldValue, blanchfieldValue, ← Submodule.Quotient.mk_smul]
  congr 1
  rw [show (fun i => algebraMap ℤ[T;T⁻¹] 𝕂 ((r • x) i)) =
      algebraMap ℤ[T;T⁻¹] 𝕂 r • fun i => algebraMap ℤ[T;T⁻¹] 𝕂 (x i) from funext fun i => by simp,
    show (fun i => algebraMap ℤ[T;T⁻¹] 𝕂 (invert ((s • y) i))) =
      algebraMap ℤ[T;T⁻¹] 𝕂 (invert s) • fun i => algebraMap ℤ[T;T⁻¹] 𝕂 (invert (y i)) from
        funext fun i => by simp,
    smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    Algebra.smul_def (r * invert s), map_mul]
  ring

/-- The form only depends on the classes, `V - T Vᵀ` being invertible. -/
theorem value_congr (hV : IsUnit (V - V.transpose).det) {x x' y y' : Fin n → ℤ[T;T⁻¹]}
    (hx : (Submodule.Quotient.mk x : V.seifertModule) = Submodule.Quotient.mk x')
    (hy : (Submodule.Quotient.mk y : V.seifertModule) = Submodule.Quotient.mk y') :
    V.blanchfieldValue x y = V.blanchfieldValue x' y' := by
  set a := algebraMap ℤ[T;T⁻¹] 𝕂 with ha
  have hA : (V.map C - (T 1 : ℤ[T;T⁻¹]) • V.transpose.map C).map a =
      -((seifertRel V).map a).transpose := by
    ext i j
    simp [seifertRel_apply]
  have hd : IsUnit (((seifertRel V).map a).transpose).det := by
    have h := isUnit_det_seifertForm 𝕂 hV
    rw [seifertForm, det_neg] at h
    exact (IsUnit.mul_iff.1 h).2
  have hd' : IsUnit (-((seifertRel V).map a).transpose).det := isUnit_det_seifertForm 𝕂 hV
  have left : ∀ z y, V.blanchfieldValue (seifertRel V *ᵥ z) y = 0 := fun z y => by
    rw [blanchfieldValue, hA, Submodule.Quotient.mk_eq_zero]
    refine ⟨-((T 1 - 1) * (z ⬝ᵥ fun i => invert (y i))), ?_⟩
    rw [show (fun i => a ((seifertRel V *ᵥ z) i)) =
      (fun i => a (z i)) ᵥ* ((seifertRel V).map a).transpose from funext fun i => by
        rw [vecMul_transpose]; exact RingHom.map_mulVec a _ z i,
      ← dotProduct_mulVec, mulVec_mulVec]
    have h1 : ((seifertRel V).map a).transpose * (-((seifertRel V).map a).transpose)⁻¹ = -1 := by
      have h := mul_nonsing_inv _ hd'
      rw [Matrix.neg_mul] at h
      exact neg_eq_iff_eq_neg.1 h
    rw [h1, neg_mulVec, one_mulVec, dotProduct_neg, Algebra.linearMap_apply, map_neg, map_mul,
      RingHom.map_dotProduct, mul_neg]
    rfl
  have right : ∀ x z, V.blanchfieldValue x (seifertRel V *ᵥ z) = 0 := fun x z => by
    rw [blanchfieldValue, hA, Submodule.Quotient.mk_eq_zero]
    refine ⟨(T 1 - 1) * (T (-1) * (x ⬝ᵥ fun i => invert (z i))), ?_⟩
    have h0 : (fun i => invert ((seifertRel V *ᵥ z) i)) =
        (seifertRel V).map invert *ᵥ fun i => invert (z i) := funext fun i => by
      simp [mulVec, dotProduct]
    rw [show (fun i => a (invert ((seifertRel V *ᵥ z) i))) =
      (a (T (-1)) • -((seifertRel V).map a).transpose) *ᵥ fun i => a (invert (z i)) from
        funext fun i => by
          rw [congr_fun h0 i, map_invert_seifertRel, RingHom.map_mulVec]
          refine congrFun (congrArg (· *ᵥ _) ?_) i
          ext k l
          simp [mul_comm],
      smul_mulVec, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hd', one_mulVec, dotProduct_smul,
      Algebra.linearMap_apply, map_mul, map_mul, RingHom.map_dotProduct, smul_eq_mul]
    rfl
  obtain ⟨z, hz⟩ := (Submodule.Quotient.eq _).1 hx
  obtain ⟨w, hw⟩ := (Submodule.Quotient.eq _).1 hy
  rw [mulVecLin_apply] at hz hw
  rw [show x = x' + seifertRel V *ᵥ z by rw [seifertRel, hz]; abel, value_add_left, left, add_zero,
    show y = y' + seifertRel V *ᵥ w by rw [seifertRel, hw]; abel, value_add_right, right, add_zero]

/-- The empty matrix has the zero module. -/
theorem subsingleton_empty : Subsingleton (0 : Matrix (Fin 0) (Fin 0) ℤ).seifertModule :=
  (Submodule.Quotient.mk_surjective _).subsingleton

/-- The matrix of a stabilised disc has the zero module. -/
theorem subsingleton_stabilised : Subsingleton (!![0, 1; 0, (0 : ℤ)]).seifertModule := by
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  intro x _
  refine ⟨![-x 1, T (-1) * x 0], funext fun i => ?_⟩
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, ← mul_assoc]

/-- The Seifert matrix of the trefoil of a genus one surface. -/
def trefoil : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 1; 0, -1]

/-- `T² - T + 1`. -/
def alexander : ℤ[T;T⁻¹] := T 1 * T 1 - T 1 + 1

/-- Evaluation at `T = -1` modulo three. -/
def atNegOne : ℤ[T;T⁻¹] →+* ZMod 3 := eval₂ (Int.castRingHom _) (-1)

/-- The evaluation does not see the involution. -/
theorem atNegOne_invert (r : ℤ[T;T⁻¹]) : atNegOne (invert r) = atNegOne r := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T k a => rcases Int.even_or_odd k with h | h <;> simp [atNegOne, h.neg_one_zpow]

/-- The Alexander polynomial of the trefoil is not zero. -/
theorem alexander_ne_zero : alexander ≠ 0 := fun h => by
  have h' := congrArg (eval₂ (RingHom.id ℤ) 1) h
  simp [alexander] at h'

/-- If `c T / (T² - T + 1)` is integral then `c` vanishes at `T = -1` modulo three. -/
theorem atNegOne_eq_zero {c : ℤ[T;T⁻¹]}
    (h : (Submodule.Quotient.mk (algebraMap ℤ[T;T⁻¹] 𝕂 (c * T 1) /
      algebraMap ℤ[T;T⁻¹] 𝕂 alexander) : 𝕂 ⧸ LinearMap.range (Algebra.linearMap ℤ[T;T⁻¹] 𝕂)) = 0) :
    atNegOne c = 0 := by
  obtain ⟨s, hs⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
  rw [Algebra.linearMap_apply, eq_div_iff ((map_ne_zero_iff _
    (IsFractionRing.injective ℤ[T;T⁻¹] 𝕂)).2 alexander_ne_zero), ← map_mul] at hs
  have h' := congrArg atNegOne (IsFractionRing.injective ℤ[T;T⁻¹] 𝕂 hs)
  simp [atNegOne, alexander] at h'
  simp only [atNegOne]
  revert h'
  generalize eval₂ (Int.castRingHom (ZMod 3)) (-1) c = u
  generalize eval₂ (Int.castRingHom (ZMod 3)) (-1) s = v
  revert u v
  decide

/-- The value of the trefoil's form on the first generator. -/
theorem trefoil_value :
    trefoil.blanchfieldValue (Pi.single 0 1) (Pi.single 0 1) =
      -Submodule.Quotient.mk (algebraMap ℤ[T;T⁻¹] 𝕂 (T 1) / algebraMap ℤ[T;T⁻¹] 𝕂 alexander) := by
  have hne : algebraMap ℤ[T;T⁻¹] 𝕂 alexander ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℤ[T;T⁻¹] 𝕂)).2 alexander_ne_zero
  rw [blanchfieldValue, ← Submodule.Quotient.mk_neg, Submodule.Quotient.eq]
  refine ⟨1, ?_⟩
  simp only [inv_def, adjugate_fin_two, det_fin_two, mulVec, dotProduct, Fin.sum_univ_two]
  simp [trefoil, alexander] at hne ⊢
  generalize algebraMap ℤ[T;T⁻¹] 𝕂 (T 1) = t at hne ⊢
  rw [show (-1 + t) * (-1 + t) + t = t * t - t + 1 by ring]
  generalize hD : t * t - t + 1 = D at hne ⊢
  field_simp
  linear_combination -hD

/-- The value on the first and second generator, which tells `V` from `Vᵀ`. -/
theorem trefoil_value_offdiag :
    trefoil.blanchfieldValue (Pi.single 0 1) (Pi.single 1 1) =
      Submodule.Quotient.mk
        (algebraMap ℤ[T;T⁻¹] 𝕂 (1 - T 1) / algebraMap ℤ[T;T⁻¹] 𝕂 alexander) := by
  have hne : algebraMap ℤ[T;T⁻¹] 𝕂 alexander ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℤ[T;T⁻¹] 𝕂)).2 alexander_ne_zero
  rw [blanchfieldValue, Submodule.Quotient.eq]
  refine ⟨0, ?_⟩
  simp only [inv_def, adjugate_fin_two, det_fin_two, mulVec, dotProduct, Fin.sum_univ_two]
  simp [trefoil, alexander] at hne ⊢
  generalize algebraMap ℤ[T;T⁻¹] 𝕂 (T 1) = t at hne ⊢
  rw [show (-1 + t) * (-1 + t) + t = t * t - t + 1 by ring]
  generalize t * t - t + 1 = D at hne ⊢
  field_simp
  ring

/-- That value is not zero. -/
theorem trefoil_value_ne_zero :
    trefoil.blanchfieldValue (Pi.single 0 1) (Pi.single 0 1) ≠ 0 := fun h => by
  have h' := atNegOne_eq_zero (c := 1) (by rw [one_mul]; exact neg_eq_zero.1 (trefoil_value.symm.trans h))
  simp at h'

/-- That value is not its own negative. -/
theorem trefoil_value_ne_neg :
    trefoil.blanchfieldValue (Pi.single 0 1) (Pi.single 0 1) ≠
      -trefoil.blanchfieldValue (Pi.single 0 1) (Pi.single 0 1) := fun h => by
  rw [eq_neg_iff_add_eq_zero, trefoil_value, ← neg_add, neg_eq_zero, ← Submodule.Quotient.mk_add,
    ← add_div, ← map_add, ← two_mul] at h
  have h' := atNegOne_eq_zero h
  rw [map_ofNat] at h'
  exact absurd h' (by decide)

/-- The module of the trefoil is not zero. -/
theorem nontrivial_trefoil : Nontrivial trefoil.seifertModule := by
  refine Submodule.Quotient.nontrivial_iff.2 fun h => ?_
  obtain ⟨z, hz⟩ := h.ge (Submodule.mem_top (x := Pi.single 0 1))
  have h0 := congrArg atNegOne (congrFun hz 0)
  have h1 := congrArg atNegOne (congrFun hz 1)
  simp [atNegOne, trefoil, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  revert h0 h1
  generalize eval₂ (Int.castRingHom (ZMod 3)) (-1) (z 0) = u
  generalize eval₂ (Int.castRingHom (ZMod 3)) (-1) (z 1) = v
  revert u v
  decide

/-- The columns of `T V - Vᵀ` are the relations of the trefoil's module. -/
theorem trefoil_relation :
    (Submodule.Quotient.mk ![1 - T 1, -1] : trefoil.seifertModule) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 ⟨Pi.single 0 1, funext fun i => by
    fin_cases i <;> simp [trefoil, neg_add_eq_sub]⟩

/-- The rows of `T V - Vᵀ` are not. -/
theorem trefoil_not_relation :
    (Submodule.Quotient.mk ![1 - T 1, T 1] : trefoil.seifertModule) ≠ 0 := by
  intro h
  obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
  have h0 := congrArg (eval₂ (Int.castRingHom (ZMod 7)) ⟨3, 5, rfl, rfl⟩) (congrFun hz 0)
  have h1 := congrArg (eval₂ (Int.castRingHom (ZMod 7)) ⟨3, 5, rfl, rfl⟩) (congrFun hz 1)
  simp [trefoil, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  revert h0 h1
  generalize eval₂ (Int.castRingHom (ZMod 7)) ⟨3, 5, rfl, rfl⟩ (z 0) = u
  generalize eval₂ (Int.castRingHom (ZMod 7)) ⟨3, 5, rfl, rfl⟩ (z 1) = v
  revert u v
  decide

/-- The form of the trefoil is non-degenerate. -/
theorem trefoil_nondegenerate (x : Fin 2 → ℤ[T;T⁻¹])
    (h : ∀ y, trefoil.blanchfieldValue x y = 0) :
    (Submodule.Quotient.mk x : trefoil.seifertModule) = 0 := by
  let r : ℤ[T;T⁻¹] := x 0 + (1 - T 1) * x 1
  have e : (Submodule.Quotient.mk x : trefoil.seifertModule) =
      Submodule.Quotient.mk (r • Pi.single 0 1) := by
    refine (Submodule.Quotient.eq _).2 ⟨Pi.single 0 (-x 1), funext fun i => ?_⟩
    fin_cases i <;> simp [trefoil, r]
    ring
  have hV : IsUnit (trefoil - trefoil.transpose).det := by simp [trefoil, det_fin_two]
  have h0 := (value_congr trefoil hV e (y := (1 : ℤ[T;T⁻¹]) • Pi.single 0 1) rfl).symm.trans (h _)
  rw [value_smul_smul, map_one, mul_one, trefoil_value, smul_neg, neg_eq_zero,
    ← Submodule.Quotient.mk_smul,
    Algebra.smul_def, ← mul_div_assoc, ← map_mul, Submodule.Quotient.mk_eq_zero] at h0
  obtain ⟨s, hs⟩ := h0
  rw [Algebra.linearMap_apply, eq_div_iff ((map_ne_zero_iff _
    (IsFractionRing.injective ℤ[T;T⁻¹] 𝕂)).2 alexander_ne_zero), ← map_mul] at hs
  have hs' := IsFractionRing.injective ℤ[T;T⁻¹] 𝕂 hs
  have hT : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add]; simp
  rw [e, Submodule.Quotient.mk_eq_zero]
  refine ⟨(s * T (-1)) • ![1 - T 1, 1], funext fun i => ?_⟩
  fin_cases i
  · simp [trefoil, mulVec, dotProduct, Fin.sum_univ_two]
    simp [alexander] at hs'
    linear_combination T (-1) * hs' + r * hT
  · simp [trefoil, mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination s * hT

/-- A form is isometric to itself. -/
theorem trefoil_isometric : trefoil.BlanchfieldIsometric trefoil := by
  have hV : IsUnit (trefoil - trefoil.transpose).det := by simp [trefoil, det_fin_two]
  exact ⟨LinearEquiv.refl _ _, fun x y x' y' hx hy => (value_congr trefoil hV hx hy).symm⟩

/-- The trefoil's form is not isometric to that of its mirror image. -/
theorem trefoil_not_isometric_mirror :
    ¬ trefoil.BlanchfieldIsometric (-trefoil) := by
  rintro ⟨φ, hφ⟩
  obtain ⟨x', hx'⟩ := Submodule.Quotient.mk_surjective _ (φ (Submodule.Quotient.mk (Pi.single 0 1)))
  let r : ℤ[T;T⁻¹] := x' 0 + (1 - T 1) * x' 1
  have e : (Submodule.Quotient.mk x' : (-trefoil).seifertModule) =
      Submodule.Quotient.mk (r • Pi.single 0 1) := by
    refine (Submodule.Quotient.eq _).2 ⟨Pi.single 0 (x' 1), funext fun i => ?_⟩
    fin_cases i <;> simp [trefoil, r]
    ring
  have hne : algebraMap ℤ[T;T⁻¹] 𝕂 alexander ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℤ[T;T⁻¹] 𝕂)).2 alexander_ne_zero
  have hW : (-trefoil).blanchfieldValue (Pi.single 0 1) (Pi.single 0 1) =
      -trefoil.blanchfieldValue (Pi.single 0 1) (Pi.single 0 1) := by
    rw [blanchfieldValue, blanchfieldValue, ← Submodule.Quotient.mk_neg]
    congr 1
    simp only [inv_def, adjugate_fin_two, det_fin_two, mulVec, dotProduct, Fin.sum_univ_two]
    simp [trefoil, alexander] at hne ⊢
    field_simp
    ring
  have h := hφ _ _ _ _ (hx'.symm.trans e) (hx'.symm.trans e)
  rw [value_smul_smul, hW, smul_neg, neg_eq_iff_add_eq_zero, trefoil_value, smul_neg, ← neg_add,
    neg_eq_zero,
    ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add, Algebra.smul_def, ← mul_div_assoc,
    ← add_div, ← map_mul, ← map_add, ← add_one_mul] at h
  have h' := atNegOne_eq_zero h
  rw [map_add, map_mul, map_one, atNegOne_invert] at h'
  revert h'
  generalize atNegOne r = u
  revert u
  decide

/-- Nor to the form of the empty matrix. -/
theorem trefoil_not_isometric_empty :
    ¬ trefoil.BlanchfieldIsometric (0 : Matrix (Fin 0) (Fin 0) ℤ) := by
  rintro ⟨φ, -⟩
  have := subsingleton_empty
  exact not_subsingleton_iff_nontrivial.2 nontrivial_trefoil φ.toEquiv.subsingleton

/-- The form of the empty matrix is not isometric to the trefoil's. -/
theorem empty_not_isometric_trefoil :
    ¬ (0 : Matrix (Fin 0) (Fin 0) ℤ).BlanchfieldIsometric trefoil := by
  rintro ⟨φ, -⟩
  have := subsingleton_empty
  exact not_subsingleton_iff_nontrivial.2 nontrivial_trefoil φ.symm.toEquiv.subsingleton

/-- Congruent matrices have isometric forms. -/
theorem isometric_congr (hV : IsUnit (V - V.transpose).det) (P : Matrix (Fin n) (Fin n) ℤ)
    (hP : IsUnit P.det) : V.BlanchfieldIsometric (P.transpose * V * P) :=
  blanchfieldIsometric_of_sEquivalent hV
    (Relation.EqvGen.rel _ _ (IsSEquivalent.Move.congr V P hP))

/-- A change of basis turns the trefoil's matrix into another one with an isometric form. -/
theorem trefoil_isometric_congr :
    trefoil.BlanchfieldIsometric !![-1, 0; -1, (-1 : ℤ)] := by
  have h := isometric_congr trefoil (by simp [trefoil, det_fin_two]) !![1, 1; 0, 1]
    (by simp [det_fin_two])
  rwa [show (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).transpose * trefoil * !![1, 1; 0, 1] =
    !![-1, 0; -1, -1] by decide] at h

/-- The empty matrix and the matrix of a stabilised disc, of different sizes, are isometric. -/
theorem empty_isometric_stabilised :
    (0 : Matrix (Fin 0) (Fin 0) ℤ).BlanchfieldIsometric !![0, 1; 0, (0 : ℤ)] := by
  refine blanchfieldIsometric_of_sEquivalent (by simp) (Relation.EqvGen.rel _ _ ?_)
  convert IsSEquivalent.Move.column (0 : Matrix (Fin 0) (Fin 0) ℤ) ![] using 3
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Being isometric is symmetric. -/
theorem isometric_symm {m : ℕ} {W : Matrix (Fin m) (Fin m) ℤ} (h : V.BlanchfieldIsometric W) :
    W.BlanchfieldIsometric V := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.symm, fun x y x' y' hx hy => (hφ x' y' x y (φ.symm_apply_eq.1 hx).symm
    (φ.symm_apply_eq.1 hy).symm).symm⟩

end Matrix.SeifertFormSanity

end
