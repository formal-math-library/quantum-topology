import Canon.Lemmas.Soergel.Model

/-!
# Rouquier's relations in the model

For a complex of graded bimodules `X` the complexes `Fp i j X` and `Fm i j X` are the models of
the tensor products of the Rouquier complexes of a positive and of a negative crossing of the
strands `i` and `j` with `X`. This file contains explicit homotopy equivalences over the
regular bimodule `R`:

* `fpFmData`, `fmFpData`: `Fp i j (Fm i j R) ≃ R` and `Fm i j (Fp i j R) ≃ R`;
* `farData`: `Fp i j (Fp l m R) ≃ Fp l m (Fp i j R)` for disjoint pairs of strands;
* `braidData`: `Fp i j (Fp j l (Fp i j R)) ≃ Fp j l (Fp i j (Fp j l R))`.

Every map is written through the coordinates of the model; a map commutes with the right
actions and has the right bidegree by construction (`IsRHom`), and the remaining identities
(left actions, differentials, homotopies) are identities between polynomials, checked
coordinate by coordinate. The maps were found by solving the linear equations for bimodule
maps of the given bidegrees; all their coefficients are `1` or `-1`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open TensorProduct

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The chain map of the homotopy equivalence between `Fp i j (Fm i j R)` and the regular bimodule
`R`. -/
def fpFmF (i j : Fin n) :
    (Fp i j (Fm i j (regular k n))).carrier →ₗ[k] (regular k n).carrier :=
  (-(Fm.p2 i j ∘ₗ Fp.p0 i j) - (regular k n).xl i ∘ₗ Fm.p2 i j ∘ₗ Fp.p1 i j + Fm.p0 i j ∘ₗ Fp.p2 i
    j)

/-- The chain map from `Fp i j (Fm i j R)` to the regular bimodule `R` commutes with the right
multiplications and is homogeneous of bidegree `(0, 0)`. -/
theorem fpFmF_isRHom (i j : Fin n) :
    IsRHom (Fp i j (Fm i j (regular k n))) (regular k n) 0 0 (fpFmF i j) :=
  ((((((Fm.p2_isRHom i j).comp (Fp.p0_isRHom i j)).congr_deg (by norm_num) (by norm_num)).neg.sub
    (((IsRHom.xl (regular k n) i).comp ((Fm.p2_isRHom i j).comp (Fp.p1_isRHom i j))).congr_deg (by
    norm_num) (by norm_num))).add (((Fm.p0_isRHom i j).comp (Fp.p2_isRHom i j)).congr_deg (by
    norm_num) (by norm_num))))

/-- The inverse chain map of the homotopy equivalence between `Fp i j (Fm i j R)` and the regular
bimodule `R`. -/
def fpFmG (i j : Fin n) :
    (regular k n).carrier →ₗ[k] (Fp i j (Fm i j (regular k n))).carrier :=
  (Fp.lift i j
    (Fm.lift i j
      (0)
      (-((regular k n).xl j))
      (0))
    (Fm.lift i j
      (0)
      (LinearMap.id)
      (0))
    (Fm.lift i j
      (LinearMap.id)
      (0)
      (0)))

/-- The inverse chain map from the regular bimodule `R` to `Fp i j (Fm i j R)` commutes with the
right multiplications and is homogeneous of bidegree `(0, 0)`. -/
theorem fpFmG_isRHom (i j : Fin n) :
    IsRHom (regular k n) (Fp i j (Fm i j (regular k n))) 0 0 (fpFmG i j) :=
  (Fp.lift_isRHom i j
    (Fm.lift_isRHom i j
      (IsRHom.zero _ _ _ _)
      (((IsRHom.xl (regular k n) j).congr_deg (by norm_num) (by norm_num)).neg)
      (IsRHom.zero _ _ _ _))
    (Fm.lift_isRHom i j
      (IsRHom.zero _ _ _ _)
      (((IsRHom.id (regular k n)).congr_deg (by norm_num) (by norm_num)))
      (IsRHom.zero _ _ _ _))
    (Fm.lift_isRHom i j
      (((IsRHom.id (regular k n)).congr_deg (by norm_num) (by norm_num)))
      (IsRHom.zero _ _ _ _)
      (IsRHom.zero _ _ _ _)))

/-- The homotopy on the source of the homotopy equivalence between `Fp i j (Fm i j R)` and the
regular bimodule `R`. -/
def fpFmH (i j : Fin n) :
    (Fp i j (Fm i j (regular k n))).carrier →ₗ[k] (Fp i j (Fm i j (regular k n))).carrier :=
  (Fp.lift i j
    (Fm.lift i j
      (-(Fm.p2 i j ∘ₗ Fp.p0 i j))
      (-(Fm.p1 i j ∘ₗ Fp.p2 i j))
      (0))
    (Fm.lift i j
      (-(Fm.p2 i j ∘ₗ Fp.p1 i j))
      (-(Fm.p2 i j ∘ₗ Fp.p2 i j))
      (0))
    (Fm.lift i j
      (0)
      (0)
      (0)))

/-- The homotopy on `Fp i j (Fm i j R)` commutes with the right multiplications and is
homogeneous of bidegree `(0, -1)`. -/
theorem fpFmH_isRHom (i j : Fin n) :
    IsRHom (Fp i j (Fm i j (regular k n))) (Fp i j (Fm i j (regular k n))) 0 (-1) (fpFmH i j) :=
  (Fp.lift_isRHom i j
    (Fm.lift_isRHom i j
      ((((Fm.p2_isRHom i j).comp (Fp.p0_isRHom i j)).congr_deg (by norm_num) (by norm_num)).neg)
      ((((Fm.p1_isRHom i j).comp (Fp.p2_isRHom i j)).congr_deg (by norm_num) (by norm_num)).neg)
      (IsRHom.zero _ _ _ _))
    (Fm.lift_isRHom i j
      ((((Fm.p2_isRHom i j).comp (Fp.p1_isRHom i j)).congr_deg (by norm_num) (by norm_num)).neg)
      ((((Fm.p2_isRHom i j).comp (Fp.p2_isRHom i j)).congr_deg (by norm_num) (by norm_num)).neg)
      (IsRHom.zero _ _ _ _))
    (Fm.lift_isRHom i j
      (IsRHom.zero _ _ _ _)
      (IsRHom.zero _ _ _ _)
      (IsRHom.zero _ _ _ _)))

/-- The homotopy on the target of the homotopy equivalence between `Fp i j (Fm i j R)` and the
regular bimodule `R`. -/
def fpFmK (i j : Fin n) :
    (regular k n).carrier →ₗ[k] (regular k n).carrier :=
  (0)

/-- The homotopy on the regular bimodule `R` commutes with the right multiplications and is
homogeneous of bidegree `(0, -1)`. -/
theorem fpFmK_isRHom (i j : Fin n) :
    IsRHom (regular k n) (regular k n) 0 (-1) (fpFmK i j) :=
  (IsRHom.zero _ _ _ _)

/-- The chain map from `Fp i j (Fm i j R)` to the regular bimodule `R` commutes with the left
multiplication by every variable, for `i ≠ j`. -/
theorem fpFmF_xl (i j : Fin n) (hij : i ≠ j) (p : Fin n) (v : (Fp i j (Fm i j (regular k
    n))).carrier) :
    fpFmF i j ((Fp i j (Fm i j (regular k n))).xl p v) = (regular k n).xl p (fpFmF i j v) := by
  all_goals
    refine toPoly_injective ?_
    simp only [fpFmF, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hij, hij.symm,
      Fp.p0_xl i j p, Fp.p1_xl i j p, Fm.p1_xl i j p, Fm.p2_xl i j p, MvPolynomial.smul_eq_C_mul]
    try ring

/-- The inverse chain map from the regular bimodule `R` to `Fp i j (Fm i j R)` commutes with the
left multiplication by every variable, for `i ≠ j`. -/
theorem fpFmG_xl (i j : Fin n) (hij : i ≠ j) (p : Fin n) (v : (regular k n).carrier) :
    fpFmG i j ((regular k n).xl p v) = (Fp i j (Fm i j (regular k n))).xl p (fpFmG i j v) := by
  refine (Fp.ext (Fm.ext ?_ ?_ ?_) (Fm.ext ?_ ?_ ?_) (Fm.ext ?_ ?_ ?_))
  all_goals
    refine toPoly_injective ?_
    simp only [fpFmG, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hij, hij.symm,
      Fp.p0_xl i j p, Fp.p1_xl i j p, Fm.p1_xl i j p, Fm.p2_xl i j p, MvPolynomial.smul_eq_C_mul]
    try ring

/-- The homotopy on `Fp i j (Fm i j R)` commutes with the left multiplication by every variable,
for `i ≠ j`. -/
theorem fpFmH_xl (i j : Fin n) (hij : i ≠ j) (p : Fin n) (v : (Fp i j (Fm i j (regular k
    n))).carrier) :
    fpFmH i j ((Fp i j (Fm i j (regular k n))).xl p v) = (Fp i j (Fm i j (regular k n))).xl p (fpFmH
      i j v) := by
  refine (Fp.ext (Fm.ext ?_ ?_ ?_) (Fm.ext ?_ ?_ ?_) (Fm.ext ?_ ?_ ?_))
  all_goals
    refine toPoly_injective ?_
    simp only [fpFmH, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hij, hij.symm,
      Fp.p0_xl i j p, Fp.p1_xl i j p, Fm.p1_xl i j p, Fm.p2_xl i j p, MvPolynomial.smul_eq_C_mul]
    try ring

/-- The homotopy on the regular bimodule `R` commutes with the left multiplication by every
variable, for `i ≠ j`. -/
theorem fpFmK_xl (i j : Fin n) (hij : i ≠ j) (p : Fin n) (v : (regular k n).carrier) :
    fpFmK i j ((regular k n).xl p v) = (regular k n).xl p (fpFmK i j v) := by
  all_goals
    refine toPoly_injective ?_
    simp only [fpFmK, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hij, hij.symm,
      Fp.p0_xl i j p, Fp.p1_xl i j p, Fm.p1_xl i j p, Fm.p2_xl i j p, MvPolynomial.smul_eq_C_mul]
    try ring

/-- The chain map from `Fp i j (Fm i j R)` to the regular bimodule `R` commutes with the
differentials, for `i ≠ j`. -/
theorem fpFmF_d (i j : Fin n) (hij : i ≠ j) (v : (Fp i j (Fm i j (regular k n))).carrier) :
    fpFmF i j ((Fp i j (Fm i j (regular k n))).d v) = (regular k n).d (fpFmF i j v) := by
  all_goals
    refine toPoly_injective ?_
    simp only [fpFmF, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hij, hij.symm]
    try ring

/-- The inverse chain map from the regular bimodule `R` to `Fp i j (Fm i j R)` commutes with the
differentials, for `i ≠ j`. -/
theorem fpFmG_d (i j : Fin n) (hij : i ≠ j) (v : (regular k n).carrier) :
    fpFmG i j ((regular k n).d v) = (Fp i j (Fm i j (regular k n))).d (fpFmG i j v) := by
  refine (Fp.ext (Fm.ext ?_ ?_ ?_) (Fm.ext ?_ ?_ ?_) (Fm.ext ?_ ?_ ?_))
  all_goals
    refine toPoly_injective ?_
    simp only [fpFmG, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hij, hij.symm]
    try ring

/-- On `Fp i j (Fm i j R)`, the composite of the chain map and its inverse differs from the
identity by the boundary `d ∘ h + h ∘ d` of the homotopy `h = fpFmH`, for `i ≠ j`. -/
theorem fpFmGF (i j : Fin n) (hij : i ≠ j) (v : (Fp i j (Fm i j (regular k n))).carrier) :
    fpFmG i j (fpFmF i j v) - v = (Fp i j (Fm i j (regular k n))).d (fpFmH i j v) + fpFmH i j ((Fp i
      j (Fm i j (regular k n))).d v) := by
  refine (Fp.ext (Fm.ext ?_ ?_ ?_) (Fm.ext ?_ ?_ ?_) (Fm.ext ?_ ?_ ?_))
  all_goals
    refine toPoly_injective ?_
    simp only [fpFmF, fpFmG, fpFmH, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hij, hij.symm]
    try ring

/-- On the regular bimodule `R`, the composite of the inverse chain map and the chain map differs
from the identity by the boundary `d ∘ h + h ∘ d` of the homotopy `h = fpFmK`, for `i ≠ j`. -/
theorem fpFmFG (i j : Fin n) (hij : i ≠ j) (v : (regular k n).carrier) :
    fpFmF i j (fpFmG i j v) - v = (regular k n).d (fpFmK i j v) + fpFmK i j ((regular k n).d v) :=
      by
  all_goals
    refine toPoly_injective ?_
    simp only [fpFmF, fpFmG, fpFmK, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hij, hij.symm]
    try ring

/-- The homotopy equivalence between `Fp i j (Fm i j R)` and the regular bimodule `R`. -/
def fpFmData (i j : Fin n) (hij : i ≠ j) :
    HtpyData (Fp i j (Fm i j (regular k n))) (regular k n) where
  f := fpFmF i j
  g := fpFmG i j
  h := fpFmH i j
  h' := fpFmK i j
  hf := (fpFmF_isRHom i j).isBimodHom (fpFmF_xl i j hij)
  hg := (fpFmG_isRHom i j).isBimodHom (fpFmG_xl i j hij)
  hh := (fpFmH_isRHom i j).isBimodHom (fpFmH_xl i j hij)
  hh' := (fpFmK_isRHom i j).isBimodHom (fpFmK_xl i j hij)
  f_d := fpFmF_d i j hij
  g_d := fpFmG_d i j hij
  gf := fpFmGF i j hij
  fg := fpFmFG i j hij

/-- The chain map of the homotopy equivalence between `Fm i j (Fp i j R)` and the regular bimodule
`R`. -/
def fmFpF (i j : Fin n) :
    (Fm i j (Fp i j (regular k n))).carrier →ₗ[k] (regular k n).carrier :=
  (Fp.p2 i j ∘ₗ Fm.p0 i j + Fp.p1 i j ∘ₗ Fm.p1 i j + (regular k n).xl i ∘ₗ Fp.p1 i j ∘ₗ Fm.p2 i j)

/-- The chain map from `Fm i j (Fp i j R)` to the regular bimodule `R` commutes with the right
multiplications and is homogeneous of bidegree `(0, 0)`. -/
theorem fmFpF_isRHom (i j : Fin n) :
    IsRHom (Fm i j (Fp i j (regular k n))) (regular k n) 0 0 (fmFpF i j) :=
  ((((((Fp.p2_isRHom i j).comp (Fm.p0_isRHom i j)).congr_deg (by norm_num) (by norm_num)).add
    (((Fp.p1_isRHom i j).comp (Fm.p1_isRHom i j)).congr_deg (by norm_num) (by norm_num))).add
    (((IsRHom.xl (regular k n) i).comp ((Fp.p1_isRHom i j).comp (Fm.p2_isRHom i j))).congr_deg (by
    norm_num) (by norm_num))))

/-- The inverse chain map of the homotopy equivalence between `Fm i j (Fp i j R)` and the regular
bimodule `R`. -/
def fmFpG (i j : Fin n) :
    (regular k n).carrier →ₗ[k] (Fm i j (Fp i j (regular k n))).carrier :=
  (Fm.lift i j
    (Fp.lift i j
      (0)
      (0)
      (LinearMap.id))
    (Fp.lift i j
      ((regular k n).xl j)
      (0)
      (0))
    (Fp.lift i j
      (-(LinearMap.id))
      (0)
      (0)))

/-- The inverse chain map from the regular bimodule `R` to `Fm i j (Fp i j R)` commutes with the
right multiplications and is homogeneous of bidegree `(0, 0)`. -/
theorem fmFpG_isRHom (i j : Fin n) :
    IsRHom (regular k n) (Fm i j (Fp i j (regular k n))) 0 0 (fmFpG i j) :=
  (Fm.lift_isRHom i j
    (Fp.lift_isRHom i j
      (IsRHom.zero _ _ _ _)
      (IsRHom.zero _ _ _ _)
      (((IsRHom.id (regular k n)).congr_deg (by norm_num) (by norm_num))))
    (Fp.lift_isRHom i j
      (((IsRHom.xl (regular k n) j).congr_deg (by norm_num) (by norm_num)))
      (IsRHom.zero _ _ _ _)
      (IsRHom.zero _ _ _ _))
    (Fp.lift_isRHom i j
      (((IsRHom.id (regular k n)).congr_deg (by norm_num) (by norm_num)).neg)
      (IsRHom.zero _ _ _ _)
      (IsRHom.zero _ _ _ _)))

/-- The homotopy on the source of the homotopy equivalence between `Fm i j (Fp i j R)` and the
regular bimodule `R`. -/
def fmFpH (i j : Fin n) :
    (Fm i j (Fp i j (regular k n))).carrier →ₗ[k] (Fm i j (Fp i j (regular k n))).carrier :=
  (Fm.lift i j
    (Fp.lift i j
      (-(Fp.p1 i j ∘ₗ Fm.p1 i j))
      (-(Fp.p1 i j ∘ₗ Fm.p2 i j))
      (0))
    (Fp.lift i j
      (-(Fp.p2 i j ∘ₗ Fm.p1 i j))
      (0)
      (0))
    (Fp.lift i j
      (-(Fp.p2 i j ∘ₗ Fm.p2 i j))
      (0)
      (0)))

/-- The homotopy on `Fm i j (Fp i j R)` commutes with the right multiplications and is
homogeneous of bidegree `(0, -1)`. -/
theorem fmFpH_isRHom (i j : Fin n) :
    IsRHom (Fm i j (Fp i j (regular k n))) (Fm i j (Fp i j (regular k n))) 0 (-1) (fmFpH i j) :=
  (Fm.lift_isRHom i j
    (Fp.lift_isRHom i j
      ((((Fp.p1_isRHom i j).comp (Fm.p1_isRHom i j)).congr_deg (by norm_num) (by norm_num)).neg)
      ((((Fp.p1_isRHom i j).comp (Fm.p2_isRHom i j)).congr_deg (by norm_num) (by norm_num)).neg)
      (IsRHom.zero _ _ _ _))
    (Fp.lift_isRHom i j
      ((((Fp.p2_isRHom i j).comp (Fm.p1_isRHom i j)).congr_deg (by norm_num) (by norm_num)).neg)
      (IsRHom.zero _ _ _ _)
      (IsRHom.zero _ _ _ _))
    (Fp.lift_isRHom i j
      ((((Fp.p2_isRHom i j).comp (Fm.p2_isRHom i j)).congr_deg (by norm_num) (by norm_num)).neg)
      (IsRHom.zero _ _ _ _)
      (IsRHom.zero _ _ _ _)))

/-- The homotopy on the target of the homotopy equivalence between `Fm i j (Fp i j R)` and the
regular bimodule `R`. -/
def fmFpK (i j : Fin n) :
    (regular k n).carrier →ₗ[k] (regular k n).carrier :=
  (0)

/-- The homotopy on the regular bimodule `R` commutes with the right multiplications and is
homogeneous of bidegree `(0, -1)`. -/
theorem fmFpK_isRHom (i j : Fin n) :
    IsRHom (regular k n) (regular k n) 0 (-1) (fmFpK i j) :=
  (IsRHom.zero _ _ _ _)

/-- The chain map from `Fm i j (Fp i j R)` to the regular bimodule `R` commutes with the left
multiplication by every variable, for `i ≠ j`. -/
theorem fmFpF_xl (i j : Fin n) (hij : i ≠ j) (p : Fin n) (v : (Fm i j (Fp i j (regular k
    n))).carrier) :
    fmFpF i j ((Fm i j (Fp i j (regular k n))).xl p v) = (regular k n).xl p (fmFpF i j v) := by
  all_goals
    refine toPoly_injective ?_
    simp only [fmFpF, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hij, hij.symm,
      Fm.p1_xl i j p, Fm.p2_xl i j p, Fp.p0_xl i j p, Fp.p1_xl i j p, MvPolynomial.smul_eq_C_mul]
    try ring

/-- The inverse chain map from the regular bimodule `R` to `Fm i j (Fp i j R)` commutes with the
left multiplication by every variable, for `i ≠ j`. -/
theorem fmFpG_xl (i j : Fin n) (hij : i ≠ j) (p : Fin n) (v : (regular k n).carrier) :
    fmFpG i j ((regular k n).xl p v) = (Fm i j (Fp i j (regular k n))).xl p (fmFpG i j v) := by
  refine (Fm.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_))
  all_goals
    refine toPoly_injective ?_
    simp only [fmFpG, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hij, hij.symm,
      Fm.p1_xl i j p, Fm.p2_xl i j p, Fp.p0_xl i j p, Fp.p1_xl i j p, MvPolynomial.smul_eq_C_mul]
    try ring

/-- The homotopy on `Fm i j (Fp i j R)` commutes with the left multiplication by every variable,
for `i ≠ j`. -/
theorem fmFpH_xl (i j : Fin n) (hij : i ≠ j) (p : Fin n) (v : (Fm i j (Fp i j (regular k
    n))).carrier) :
    fmFpH i j ((Fm i j (Fp i j (regular k n))).xl p v) = (Fm i j (Fp i j (regular k n))).xl p (fmFpH
      i j v) := by
  refine (Fm.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_))
  all_goals
    refine toPoly_injective ?_
    simp only [fmFpH, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hij, hij.symm,
      Fm.p1_xl i j p, Fm.p2_xl i j p, Fp.p0_xl i j p, Fp.p1_xl i j p, MvPolynomial.smul_eq_C_mul]
    try ring

/-- The homotopy on the regular bimodule `R` commutes with the left multiplication by every
variable, for `i ≠ j`. -/
theorem fmFpK_xl (i j : Fin n) (hij : i ≠ j) (p : Fin n) (v : (regular k n).carrier) :
    fmFpK i j ((regular k n).xl p v) = (regular k n).xl p (fmFpK i j v) := by
  all_goals
    refine toPoly_injective ?_
    simp only [fmFpK, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hij, hij.symm,
      Fm.p1_xl i j p, Fm.p2_xl i j p, Fp.p0_xl i j p, Fp.p1_xl i j p, MvPolynomial.smul_eq_C_mul]
    try ring

/-- The chain map from `Fm i j (Fp i j R)` to the regular bimodule `R` commutes with the
differentials, for `i ≠ j`. -/
theorem fmFpF_d (i j : Fin n) (hij : i ≠ j) (v : (Fm i j (Fp i j (regular k n))).carrier) :
    fmFpF i j ((Fm i j (Fp i j (regular k n))).d v) = (regular k n).d (fmFpF i j v) := by
  all_goals
    refine toPoly_injective ?_
    simp only [fmFpF, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hij, hij.symm]
    try ring

/-- The inverse chain map from the regular bimodule `R` to `Fm i j (Fp i j R)` commutes with the
differentials, for `i ≠ j`. -/
theorem fmFpG_d (i j : Fin n) (hij : i ≠ j) (v : (regular k n).carrier) :
    fmFpG i j ((regular k n).d v) = (Fm i j (Fp i j (regular k n))).d (fmFpG i j v) := by
  refine (Fm.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_))
  all_goals
    refine toPoly_injective ?_
    simp only [fmFpG, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hij, hij.symm]
    try ring

/-- On `Fm i j (Fp i j R)`, the composite of the chain map and its inverse differs from the
identity by the boundary `d ∘ h + h ∘ d` of the homotopy `h = fmFpH`, for `i ≠ j`. -/
theorem fmFpGF (i j : Fin n) (hij : i ≠ j) (v : (Fm i j (Fp i j (regular k n))).carrier) :
    fmFpG i j (fmFpF i j v) - v = (Fm i j (Fp i j (regular k n))).d (fmFpH i j v) + fmFpH i j ((Fm i
      j (Fp i j (regular k n))).d v) := by
  refine (Fm.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_))
  all_goals
    refine toPoly_injective ?_
    simp only [fmFpF, fmFpG, fmFpH, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hij, hij.symm]
    try ring

/-- On the regular bimodule `R`, the composite of the inverse chain map and the chain map differs
from the identity by the boundary `d ∘ h + h ∘ d` of the homotopy `h = fmFpK`, for `i ≠ j`. -/
theorem fmFpFG (i j : Fin n) (hij : i ≠ j) (v : (regular k n).carrier) :
    fmFpF i j (fmFpG i j v) - v = (regular k n).d (fmFpK i j v) + fmFpK i j ((regular k n).d v) :=
      by
  all_goals
    refine toPoly_injective ?_
    simp only [fmFpF, fmFpG, fmFpK, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hij, hij.symm]
    try ring

/-- The homotopy equivalence between `Fm i j (Fp i j R)` and the regular bimodule `R`. -/
def fmFpData (i j : Fin n) (hij : i ≠ j) :
    HtpyData (Fm i j (Fp i j (regular k n))) (regular k n) where
  f := fmFpF i j
  g := fmFpG i j
  h := fmFpH i j
  h' := fmFpK i j
  hf := (fmFpF_isRHom i j).isBimodHom (fmFpF_xl i j hij)
  hg := (fmFpG_isRHom i j).isBimodHom (fmFpG_xl i j hij)
  hh := (fmFpH_isRHom i j).isBimodHom (fmFpH_xl i j hij)
  hh' := (fmFpK_isRHom i j).isBimodHom (fmFpK_xl i j hij)
  f_d := fmFpF_d i j hij
  g_d := fmFpG_d i j hij
  gf := fmFpGF i j hij
  fg := fmFpFG i j hij

/-- The chain map of the isomorphism between `Fp i j (Fp l m R)` and `Fp l m (Fp i j R)` for
disjoint transpositions. -/
def farF (i j l m : Fin n) :
    (Fp i j (Fp l m (regular k n))).carrier →ₗ[k] (Fp l m (Fp i j (regular k n))).carrier :=
  (Fp.lift l m
    (Fp.lift i j
      (Fp.p0 l m ∘ₗ Fp.p0 i j)
      (Fp.p0 l m ∘ₗ Fp.p1 i j)
      (Fp.p0 l m ∘ₗ Fp.p2 i j))
    (Fp.lift i j
      (Fp.p1 l m ∘ₗ Fp.p0 i j)
      (Fp.p1 l m ∘ₗ Fp.p1 i j)
      (Fp.p1 l m ∘ₗ Fp.p2 i j))
    (Fp.lift i j
      (Fp.p2 l m ∘ₗ Fp.p0 i j)
      (Fp.p2 l m ∘ₗ Fp.p1 i j)
      (-(Fp.p2 l m ∘ₗ Fp.p2 i j))))

/-- The chain map from `Fp i j (Fp l m R)` to `Fp l m (Fp i j R)` commutes with the right
multiplications and is homogeneous of bidegree `(0, 0)`. -/
theorem farF_isRHom (i j l m : Fin n) :
    IsRHom (Fp i j (Fp l m (regular k n))) (Fp l m (Fp i j (regular k n))) 0 0 (farF i j l m) :=
  (Fp.lift_isRHom l m
    (Fp.lift_isRHom i j
      ((((Fp.p0_isRHom l m).comp (Fp.p0_isRHom i j)).congr_deg (by norm_num) (by norm_num)))
      ((((Fp.p0_isRHom l m).comp (Fp.p1_isRHom i j)).congr_deg (by norm_num) (by norm_num)))
      ((((Fp.p0_isRHom l m).comp (Fp.p2_isRHom i j)).congr_deg (by norm_num) (by norm_num))))
    (Fp.lift_isRHom i j
      ((((Fp.p1_isRHom l m).comp (Fp.p0_isRHom i j)).congr_deg (by norm_num) (by norm_num)))
      ((((Fp.p1_isRHom l m).comp (Fp.p1_isRHom i j)).congr_deg (by norm_num) (by norm_num)))
      ((((Fp.p1_isRHom l m).comp (Fp.p2_isRHom i j)).congr_deg (by norm_num) (by norm_num))))
    (Fp.lift_isRHom i j
      ((((Fp.p2_isRHom l m).comp (Fp.p0_isRHom i j)).congr_deg (by norm_num) (by norm_num)))
      ((((Fp.p2_isRHom l m).comp (Fp.p1_isRHom i j)).congr_deg (by norm_num) (by norm_num)))
      ((((Fp.p2_isRHom l m).comp (Fp.p2_isRHom i j)).congr_deg (by norm_num) (by norm_num)).neg)))

/-- The inverse chain map of the isomorphism between `Fp i j (Fp l m R)` and `Fp l m (Fp i j R)` for
disjoint transpositions. -/
def farG (i j l m : Fin n) :
    (Fp l m (Fp i j (regular k n))).carrier →ₗ[k] (Fp i j (Fp l m (regular k n))).carrier :=
  (Fp.lift i j
    (Fp.lift l m
      (Fp.p0 i j ∘ₗ Fp.p0 l m)
      (Fp.p0 i j ∘ₗ Fp.p1 l m)
      (Fp.p0 i j ∘ₗ Fp.p2 l m))
    (Fp.lift l m
      (Fp.p1 i j ∘ₗ Fp.p0 l m)
      (Fp.p1 i j ∘ₗ Fp.p1 l m)
      (Fp.p1 i j ∘ₗ Fp.p2 l m))
    (Fp.lift l m
      (Fp.p2 i j ∘ₗ Fp.p0 l m)
      (Fp.p2 i j ∘ₗ Fp.p1 l m)
      (-(Fp.p2 i j ∘ₗ Fp.p2 l m))))

/-- The inverse chain map from `Fp l m (Fp i j R)` to `Fp i j (Fp l m R)` commutes with the right
multiplications and is homogeneous of bidegree `(0, 0)`. -/
theorem farG_isRHom (i j l m : Fin n) :
    IsRHom (Fp l m (Fp i j (regular k n))) (Fp i j (Fp l m (regular k n))) 0 0 (farG i j l m) :=
  (Fp.lift_isRHom i j
    (Fp.lift_isRHom l m
      ((((Fp.p0_isRHom i j).comp (Fp.p0_isRHom l m)).congr_deg (by norm_num) (by norm_num)))
      ((((Fp.p0_isRHom i j).comp (Fp.p1_isRHom l m)).congr_deg (by norm_num) (by norm_num)))
      ((((Fp.p0_isRHom i j).comp (Fp.p2_isRHom l m)).congr_deg (by norm_num) (by norm_num))))
    (Fp.lift_isRHom l m
      ((((Fp.p1_isRHom i j).comp (Fp.p0_isRHom l m)).congr_deg (by norm_num) (by norm_num)))
      ((((Fp.p1_isRHom i j).comp (Fp.p1_isRHom l m)).congr_deg (by norm_num) (by norm_num)))
      ((((Fp.p1_isRHom i j).comp (Fp.p2_isRHom l m)).congr_deg (by norm_num) (by norm_num))))
    (Fp.lift_isRHom l m
      ((((Fp.p2_isRHom i j).comp (Fp.p0_isRHom l m)).congr_deg (by norm_num) (by norm_num)))
      ((((Fp.p2_isRHom i j).comp (Fp.p1_isRHom l m)).congr_deg (by norm_num) (by norm_num)))
      ((((Fp.p2_isRHom i j).comp (Fp.p2_isRHom l m)).congr_deg (by norm_num) (by norm_num)).neg)))

/-- The homotopy on the source of the isomorphism between `Fp i j (Fp l m R)` and `Fp l m (Fp i j
R)` for disjoint transpositions. -/
def farH (i j l m : Fin n) :
    (Fp i j (Fp l m (regular k n))).carrier →ₗ[k] (Fp i j (Fp l m (regular k n))).carrier :=
  (Fp.lift i j
    (Fp.lift l m
      (0)
      (0)
      (0))
    (Fp.lift l m
      (0)
      (0)
      (0))
    (Fp.lift l m
      (0)
      (0)
      (0)))

/-- The homotopy on `Fp i j (Fp l m R)` commutes with the right multiplications and is
homogeneous of bidegree `(0, -1)`. -/
theorem farH_isRHom (i j l m : Fin n) :
    IsRHom (Fp i j (Fp l m (regular k n))) (Fp i j (Fp l m (regular k n))) 0 (-1) (farH i j l m) :=
  (Fp.lift_isRHom i j
    (Fp.lift_isRHom l m
      (IsRHom.zero _ _ _ _)
      (IsRHom.zero _ _ _ _)
      (IsRHom.zero _ _ _ _))
    (Fp.lift_isRHom l m
      (IsRHom.zero _ _ _ _)
      (IsRHom.zero _ _ _ _)
      (IsRHom.zero _ _ _ _))
    (Fp.lift_isRHom l m
      (IsRHom.zero _ _ _ _)
      (IsRHom.zero _ _ _ _)
      (IsRHom.zero _ _ _ _)))

/-- The homotopy on the target of the isomorphism between `Fp i j (Fp l m R)` and `Fp l m (Fp i j
R)` for disjoint transpositions. -/
def farK (i j l m : Fin n) :
    (Fp l m (Fp i j (regular k n))).carrier →ₗ[k] (Fp l m (Fp i j (regular k n))).carrier :=
  (Fp.lift l m
    (Fp.lift i j
      (0)
      (0)
      (0))
    (Fp.lift i j
      (0)
      (0)
      (0))
    (Fp.lift i j
      (0)
      (0)
      (0)))

/-- The homotopy on `Fp l m (Fp i j R)` commutes with the right multiplications and is
homogeneous of bidegree `(0, -1)`. -/
theorem farK_isRHom (i j l m : Fin n) :
    IsRHom (Fp l m (Fp i j (regular k n))) (Fp l m (Fp i j (regular k n))) 0 (-1) (farK i j l m) :=
  (Fp.lift_isRHom l m
    (Fp.lift_isRHom i j
      (IsRHom.zero _ _ _ _)
      (IsRHom.zero _ _ _ _)
      (IsRHom.zero _ _ _ _))
    (Fp.lift_isRHom i j
      (IsRHom.zero _ _ _ _)
      (IsRHom.zero _ _ _ _)
      (IsRHom.zero _ _ _ _))
    (Fp.lift_isRHom i j
      (IsRHom.zero _ _ _ _)
      (IsRHom.zero _ _ _ _)
      (IsRHom.zero _ _ _ _)))

/-- The chain map from `Fp i j (Fp l m R)` to `Fp l m (Fp i j R)` commutes with the left
multiplication by every variable, when `i`, `j` are distinct from `l`, `m`. -/
theorem farF_xl (i j l m : Fin n) (hil : i ≠ l) (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) (p : Fin
    n) (v : (Fp i j (Fp l m (regular k n))).carrier) :
    farF i j l m ((Fp i j (Fp l m (regular k n))).xl p v) = (Fp l m (Fp i j (regular k n))).xl p
      (farF i j l m v) := by
  refine (Fp.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_))
  all_goals
    refine toPoly_injective ?_
    simp only [farF, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hil, hil.symm,
      him, him.symm,
      hjl, hjl.symm,
      hjm, hjm.symm,
      Fp.p0_xl i j p, Fp.p1_xl i j p, Fp.p0_xl l m p, Fp.p1_xl l m p, MvPolynomial.smul_eq_C_mul]
    try ring

/-- The inverse chain map from `Fp l m (Fp i j R)` to `Fp i j (Fp l m R)` commutes with the left
multiplication by every variable, when `i`, `j` are distinct from `l`, `m`. -/
theorem farG_xl (i j l m : Fin n) (hil : i ≠ l) (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) (p : Fin
    n) (v : (Fp l m (Fp i j (regular k n))).carrier) :
    farG i j l m ((Fp l m (Fp i j (regular k n))).xl p v) = (Fp i j (Fp l m (regular k n))).xl p
      (farG i j l m v) := by
  refine (Fp.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_))
  all_goals
    refine toPoly_injective ?_
    simp only [farG, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hil, hil.symm,
      him, him.symm,
      hjl, hjl.symm,
      hjm, hjm.symm,
      Fp.p0_xl i j p, Fp.p1_xl i j p, Fp.p0_xl l m p, Fp.p1_xl l m p, MvPolynomial.smul_eq_C_mul]
    try ring

/-- The homotopy on `Fp i j (Fp l m R)` commutes with the left multiplication by every variable,
when `i`, `j` are distinct from `l`, `m`. -/
theorem farH_xl (i j l m : Fin n) (hil : i ≠ l) (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) (p : Fin
    n) (v : (Fp i j (Fp l m (regular k n))).carrier) :
    farH i j l m ((Fp i j (Fp l m (regular k n))).xl p v) = (Fp i j (Fp l m (regular k n))).xl p
      (farH i j l m v) := by
  refine (Fp.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_))
  all_goals
    refine toPoly_injective ?_
    simp only [farH, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hil, hil.symm,
      him, him.symm,
      hjl, hjl.symm,
      hjm, hjm.symm,
      Fp.p0_xl i j p, Fp.p1_xl i j p, Fp.p0_xl l m p, Fp.p1_xl l m p, MvPolynomial.smul_eq_C_mul]
    try ring

/-- The homotopy on `Fp l m (Fp i j R)` commutes with the left multiplication by every variable,
when `i`, `j` are distinct from `l`, `m`. -/
theorem farK_xl (i j l m : Fin n) (hil : i ≠ l) (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) (p : Fin
    n) (v : (Fp l m (Fp i j (regular k n))).carrier) :
    farK i j l m ((Fp l m (Fp i j (regular k n))).xl p v) = (Fp l m (Fp i j (regular k n))).xl p
      (farK i j l m v) := by
  refine (Fp.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_))
  all_goals
    refine toPoly_injective ?_
    simp only [farK, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hil, hil.symm,
      him, him.symm,
      hjl, hjl.symm,
      hjm, hjm.symm,
      Fp.p0_xl i j p, Fp.p1_xl i j p, Fp.p0_xl l m p, Fp.p1_xl l m p, MvPolynomial.smul_eq_C_mul]
    try ring

/-- The chain map from `Fp i j (Fp l m R)` to `Fp l m (Fp i j R)` commutes with the
differentials, when `i`, `j` are distinct from `l`, `m`. -/
theorem farF_d (i j l m : Fin n) (hil : i ≠ l) (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) (v : (Fp i
    j (Fp l m (regular k n))).carrier) :
    farF i j l m ((Fp i j (Fp l m (regular k n))).d v) = (Fp l m (Fp i j (regular k n))).d (farF i j
      l m v) := by
  refine (Fp.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_))
  all_goals
    refine toPoly_injective ?_
    simp only [farF, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hil, hil.symm,
      him, him.symm,
      hjl, hjl.symm,
      hjm, hjm.symm]
    try ring

/-- The inverse chain map from `Fp l m (Fp i j R)` to `Fp i j (Fp l m R)` commutes with the
differentials, when `i`, `j` are distinct from `l`, `m`. -/
theorem farG_d (i j l m : Fin n) (hil : i ≠ l) (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) (v : (Fp l
    m (Fp i j (regular k n))).carrier) :
    farG i j l m ((Fp l m (Fp i j (regular k n))).d v) = (Fp i j (Fp l m (regular k n))).d (farG i j
      l m v) := by
  refine (Fp.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_))
  all_goals
    refine toPoly_injective ?_
    simp only [farG, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hil, hil.symm,
      him, him.symm,
      hjl, hjl.symm,
      hjm, hjm.symm]
    try ring

/-- On `Fp i j (Fp l m R)`, the composite of the chain map and its inverse differs from the
identity by the boundary `d ∘ h + h ∘ d` of the homotopy `h = farH`, when `i`, `j` are distinct
from `l`, `m`. -/
theorem farGF (i j l m : Fin n) (hil : i ≠ l) (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) (v : (Fp i j
    (Fp l m (regular k n))).carrier) :
    farG i j l m (farF i j l m v) - v = (Fp i j (Fp l m (regular k n))).d (farH i j l m v) + farH i
      j l m ((Fp i j (Fp l m (regular k n))).d v) := by
  refine (Fp.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_))
  all_goals
    refine toPoly_injective ?_
    simp only [farF, farG, farH, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hil, hil.symm,
      him, him.symm,
      hjl, hjl.symm,
      hjm, hjm.symm]
    try ring

/-- On `Fp l m (Fp i j R)`, the composite of the inverse chain map and the chain map differs from
the identity by the boundary `d ∘ h + h ∘ d` of the homotopy `h = farK`, when `i`, `j` are
distinct from `l`, `m`. -/
theorem farFG (i j l m : Fin n) (hil : i ≠ l) (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) (v : (Fp l m
    (Fp i j (regular k n))).carrier) :
    farF i j l m (farG i j l m v) - v = (Fp l m (Fp i j (regular k n))).d (farK i j l m v) + farK i
      j l m ((Fp l m (Fp i j (regular k n))).d v) := by
  refine (Fp.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_))
  all_goals
    refine toPoly_injective ?_
    simp only [farF, farG, farK, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hil, hil.symm,
      him, him.symm,
      hjl, hjl.symm,
      hjm, hjm.symm]
    try ring

/-- The isomorphism between `Fp i j (Fp l m R)` and `Fp l m (Fp i j R)` for disjoint transpositions.
-/
def farData (i j l m : Fin n) (hil : i ≠ l) (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) :
    HtpyData (Fp i j (Fp l m (regular k n))) (Fp l m (Fp i j (regular k n))) where
  f := farF i j l m
  g := farG i j l m
  h := farH i j l m
  h' := farK i j l m
  hf := (farF_isRHom i j l m).isBimodHom (farF_xl i j l m hil him hjl hjm)
  hg := (farG_isRHom i j l m).isBimodHom (farG_xl i j l m hil him hjl hjm)
  hh := (farH_isRHom i j l m).isBimodHom (farH_xl i j l m hil him hjl hjm)
  hh' := (farK_isRHom i j l m).isBimodHom (farK_xl i j l m hil him hjl hjm)
  f_d := farF_d i j l m hil him hjl hjm
  g_d := farG_d i j l m hil him hjl hjm
  gf := farGF i j l m hil him hjl hjm
  fg := farFG i j l m hil him hjl hjm

/-- The chain map of the homotopy equivalence between `Fp i j (Fp j l (Fp i j R))` and `Fp j l (Fp i
j (Fp j l R))`. -/
def braidF (i j l : Fin n) :
    (Fp i j (Fp j l (Fp i j (regular k n)))).carrier →ₗ[k] (Fp j l (Fp i j (Fp j l (regular k
      n)))).carrier :=
  (Fp.lift j l
    (Fp.lift i j
      (Fp.lift j l
        (Fp.p0 i j ∘ₗ Fp.p0 j l ∘ₗ Fp.p0 i j - (regular k n).xl l ∘ₗ Fp.p1 i j ∘ₗ Fp.p0 j l ∘ₗ Fp.p0
          i j + (regular k n).xl l ∘ₗ Fp.p0 i j ∘ₗ Fp.p1 j l ∘ₗ Fp.p0 i j)
        (-((regular k n).xl i ∘ₗ Fp.p1 i j ∘ₗ Fp.p0 j l ∘ₗ Fp.p1 i j))
        (-((regular k n).xl l ∘ₗ Fp.p1 i j ∘ₗ Fp.p2 j l ∘ₗ Fp.p0 i j) + Fp.p0 i j ∘ₗ Fp.p0 j l ∘ₗ
          Fp.p2 i j))
      (Fp.lift j l
        (Fp.p1 i j ∘ₗ Fp.p0 j l ∘ₗ Fp.p0 i j + Fp.p0 i j ∘ₗ Fp.p0 j l ∘ₗ Fp.p1 i j - (regular k
          n).xl l ∘ₗ Fp.p1 i j ∘ₗ Fp.p0 j l ∘ₗ Fp.p1 i j + (regular k n).xl i ∘ₗ Fp.p1 i j ∘ₗ Fp.p0
          j l ∘ₗ Fp.p1 i j + (regular k n).xl l ∘ₗ Fp.p0 i j ∘ₗ Fp.p1 j l ∘ₗ Fp.p1 i j)
        (Fp.p1 i j ∘ₗ Fp.p0 j l ∘ₗ Fp.p1 i j)
        (-((regular k n).xl l ∘ₗ Fp.p1 i j ∘ₗ Fp.p2 j l ∘ₗ Fp.p1 i j) + Fp.p1 i j ∘ₗ Fp.p0 j l ∘ₗ
          Fp.p2 i j))
      (Fp.lift j l
        (-((regular k n).xl l ∘ₗ Fp.p1 i j ∘ₗ Fp.p2 j l ∘ₗ Fp.p0 i j) - (regular k n).xl i ∘ₗ
          (regular k n).xl l ∘ₗ Fp.p1 i j ∘ₗ Fp.p2 j l ∘ₗ Fp.p1 i j + Fp.p0 i j ∘ₗ Fp.p0 j l ∘ₗ
          Fp.p2 i j + (regular k n).xl i ∘ₗ Fp.p1 i j ∘ₗ Fp.p0 j l ∘ₗ Fp.p2 i j)
        (0)
        (0)))
    (Fp.lift i j
      (Fp.lift j l
        (Fp.p1 i j ∘ₗ Fp.p0 j l ∘ₗ Fp.p0 i j)
        (-((regular k n).xl i ∘ₗ Fp.p1 i j ∘ₗ Fp.p1 j l ∘ₗ Fp.p1 i j))
        (Fp.p1 i j ∘ₗ Fp.p2 j l ∘ₗ Fp.p0 i j + Fp.p0 i j ∘ₗ Fp.p1 j l ∘ₗ Fp.p2 i j))
      (Fp.lift j l
        (Fp.p1 i j ∘ₗ Fp.p1 j l ∘ₗ Fp.p0 i j + Fp.p1 i j ∘ₗ Fp.p0 j l ∘ₗ Fp.p1 i j + (regular k
          n).xl i ∘ₗ Fp.p1 i j ∘ₗ Fp.p1 j l ∘ₗ Fp.p1 i j)
        (Fp.p1 i j ∘ₗ Fp.p1 j l ∘ₗ Fp.p1 i j)
        (Fp.p1 i j ∘ₗ Fp.p2 j l ∘ₗ Fp.p1 i j + Fp.p1 i j ∘ₗ Fp.p1 j l ∘ₗ Fp.p2 i j))
      (Fp.lift j l
        (Fp.p1 i j ∘ₗ Fp.p2 j l ∘ₗ Fp.p0 i j + (regular k n).xl i ∘ₗ Fp.p1 i j ∘ₗ Fp.p2 j l ∘ₗ Fp.p1
          i j + Fp.p0 i j ∘ₗ Fp.p1 j l ∘ₗ Fp.p2 i j + (regular k n).xl i ∘ₗ Fp.p1 i j ∘ₗ Fp.p1 j l
          ∘ₗ Fp.p2 i j)
        (0)
        (0)))
    (Fp.lift i j
      (Fp.lift j l
        (Fp.p2 i j ∘ₗ Fp.p0 j l ∘ₗ Fp.p0 i j - (regular k n).xl l ∘ₗ Fp.p1 i j ∘ₗ Fp.p2 j l ∘ₗ Fp.p0
          i j)
        (Fp.p2 i j ∘ₗ Fp.p1 j l ∘ₗ Fp.p0 i j + Fp.p1 i j ∘ₗ Fp.p2 j l ∘ₗ Fp.p0 i j)
        (-(Fp.p2 i j ∘ₗ Fp.p2 j l ∘ₗ Fp.p0 i j) - Fp.p0 i j ∘ₗ Fp.p2 j l ∘ₗ Fp.p2 i j))
      (Fp.lift j l
        (Fp.p2 i j ∘ₗ Fp.p0 j l ∘ₗ Fp.p1 i j - (regular k n).xl l ∘ₗ Fp.p1 i j ∘ₗ Fp.p2 j l ∘ₗ Fp.p1
          i j)
        (Fp.p2 i j ∘ₗ Fp.p1 j l ∘ₗ Fp.p1 i j + Fp.p1 i j ∘ₗ Fp.p2 j l ∘ₗ Fp.p1 i j)
        (-(Fp.p2 i j ∘ₗ Fp.p2 j l ∘ₗ Fp.p1 i j) - Fp.p1 i j ∘ₗ Fp.p2 j l ∘ₗ Fp.p2 i j))
      (Fp.lift j l
        (-(Fp.p2 i j ∘ₗ Fp.p0 j l ∘ₗ Fp.p2 i j))
        (-(Fp.p2 i j ∘ₗ Fp.p1 j l ∘ₗ Fp.p2 i j))
        (Fp.p2 i j ∘ₗ Fp.p2 j l ∘ₗ Fp.p2 i j))))

/-- The chain map from `Fp i j (Fp j l (Fp i j R))` to `Fp j l (Fp i j (Fp j l R))` commutes with
the right multiplications and is homogeneous of bidegree `(0, 0)`. -/
theorem braidF_isRHom (i j l : Fin n) :
    IsRHom (Fp i j (Fp j l (Fp i j (regular k n)))) (Fp j l (Fp i j (Fp j l (regular k n)))) 0 0
      (braidF i j l) :=
  (Fp.lift_isRHom j l
    (Fp.lift_isRHom i j
      (Fp.lift_isRHom j l
        ((((((Fp.p0_isRHom i j).comp ((Fp.p0_isRHom j l).comp (Fp.p0_isRHom i j))).congr_deg (by
          norm_num) (by norm_num)).sub (((IsRHom.xl (regular k n) l).comp ((Fp.p1_isRHom i j).comp
          ((Fp.p0_isRHom j l).comp (Fp.p0_isRHom i j)))).congr_deg (by norm_num) (by norm_num))).add
          (((IsRHom.xl (regular k n) l).comp ((Fp.p0_isRHom i j).comp ((Fp.p1_isRHom j l).comp
          (Fp.p0_isRHom i j)))).congr_deg (by norm_num) (by norm_num))))
        ((((IsRHom.xl (regular k n) i).comp ((Fp.p1_isRHom i j).comp ((Fp.p0_isRHom j l).comp
          (Fp.p1_isRHom i j)))).congr_deg (by norm_num) (by norm_num)).neg)
        (((((IsRHom.xl (regular k n) l).comp ((Fp.p1_isRHom i j).comp ((Fp.p2_isRHom j l).comp
          (Fp.p0_isRHom i j)))).congr_deg (by norm_num) (by norm_num)).neg.add (((Fp.p0_isRHom i
          j).comp ((Fp.p0_isRHom j l).comp (Fp.p2_isRHom i j))).congr_deg (by norm_num) (by
          norm_num)))))
      (Fp.lift_isRHom j l
        ((((((((Fp.p1_isRHom i j).comp ((Fp.p0_isRHom j l).comp (Fp.p0_isRHom i j))).congr_deg (by
          norm_num) (by norm_num)).add (((Fp.p0_isRHom i j).comp ((Fp.p0_isRHom j l).comp
          (Fp.p1_isRHom i j))).congr_deg (by norm_num) (by norm_num))).sub (((IsRHom.xl (regular k
          n) l).comp ((Fp.p1_isRHom i j).comp ((Fp.p0_isRHom j l).comp (Fp.p1_isRHom i
          j)))).congr_deg (by norm_num) (by norm_num))).add (((IsRHom.xl (regular k n) i).comp
          ((Fp.p1_isRHom i j).comp ((Fp.p0_isRHom j l).comp (Fp.p1_isRHom i j)))).congr_deg (by
          norm_num) (by norm_num))).add (((IsRHom.xl (regular k n) l).comp ((Fp.p0_isRHom i j).comp
          ((Fp.p1_isRHom j l).comp (Fp.p1_isRHom i j)))).congr_deg (by norm_num) (by norm_num))))
        ((((Fp.p1_isRHom i j).comp ((Fp.p0_isRHom j l).comp (Fp.p1_isRHom i j))).congr_deg (by
          norm_num) (by norm_num)))
        (((((IsRHom.xl (regular k n) l).comp ((Fp.p1_isRHom i j).comp ((Fp.p2_isRHom j l).comp
          (Fp.p1_isRHom i j)))).congr_deg (by norm_num) (by norm_num)).neg.add (((Fp.p1_isRHom i
          j).comp ((Fp.p0_isRHom j l).comp (Fp.p2_isRHom i j))).congr_deg (by norm_num) (by
          norm_num)))))
      (Fp.lift_isRHom j l
        (((((((IsRHom.xl (regular k n) l).comp ((Fp.p1_isRHom i j).comp ((Fp.p2_isRHom j l).comp
          (Fp.p0_isRHom i j)))).congr_deg (by norm_num) (by norm_num)).neg.sub (((IsRHom.xl (regular
          k n) i).comp ((IsRHom.xl (regular k n) l).comp ((Fp.p1_isRHom i j).comp ((Fp.p2_isRHom j
          l).comp (Fp.p1_isRHom i j))))).congr_deg (by norm_num) (by norm_num))).add (((Fp.p0_isRHom
          i j).comp ((Fp.p0_isRHom j l).comp (Fp.p2_isRHom i j))).congr_deg (by norm_num) (by
          norm_num))).add (((IsRHom.xl (regular k n) i).comp ((Fp.p1_isRHom i j).comp ((Fp.p0_isRHom
          j l).comp (Fp.p2_isRHom i j)))).congr_deg (by norm_num) (by norm_num))))
        (IsRHom.zero _ _ _ _)
        (IsRHom.zero _ _ _ _)))
    (Fp.lift_isRHom i j
      (Fp.lift_isRHom j l
        ((((Fp.p1_isRHom i j).comp ((Fp.p0_isRHom j l).comp (Fp.p0_isRHom i j))).congr_deg (by
          norm_num) (by norm_num)))
        ((((IsRHom.xl (regular k n) i).comp ((Fp.p1_isRHom i j).comp ((Fp.p1_isRHom j l).comp
          (Fp.p1_isRHom i j)))).congr_deg (by norm_num) (by norm_num)).neg)
        (((((Fp.p1_isRHom i j).comp ((Fp.p2_isRHom j l).comp (Fp.p0_isRHom i j))).congr_deg (by
          norm_num) (by norm_num)).add (((Fp.p0_isRHom i j).comp ((Fp.p1_isRHom j l).comp
          (Fp.p2_isRHom i j))).congr_deg (by norm_num) (by norm_num)))))
      (Fp.lift_isRHom j l
        ((((((Fp.p1_isRHom i j).comp ((Fp.p1_isRHom j l).comp (Fp.p0_isRHom i j))).congr_deg (by
          norm_num) (by norm_num)).add (((Fp.p1_isRHom i j).comp ((Fp.p0_isRHom j l).comp
          (Fp.p1_isRHom i j))).congr_deg (by norm_num) (by norm_num))).add (((IsRHom.xl (regular k
          n) i).comp ((Fp.p1_isRHom i j).comp ((Fp.p1_isRHom j l).comp (Fp.p1_isRHom i
          j)))).congr_deg (by norm_num) (by norm_num))))
        ((((Fp.p1_isRHom i j).comp ((Fp.p1_isRHom j l).comp (Fp.p1_isRHom i j))).congr_deg (by
          norm_num) (by norm_num)))
        (((((Fp.p1_isRHom i j).comp ((Fp.p2_isRHom j l).comp (Fp.p1_isRHom i j))).congr_deg (by
          norm_num) (by norm_num)).add (((Fp.p1_isRHom i j).comp ((Fp.p1_isRHom j l).comp
          (Fp.p2_isRHom i j))).congr_deg (by norm_num) (by norm_num)))))
      (Fp.lift_isRHom j l
        (((((((Fp.p1_isRHom i j).comp ((Fp.p2_isRHom j l).comp (Fp.p0_isRHom i j))).congr_deg (by
          norm_num) (by norm_num)).add (((IsRHom.xl (regular k n) i).comp ((Fp.p1_isRHom i j).comp
          ((Fp.p2_isRHom j l).comp (Fp.p1_isRHom i j)))).congr_deg (by norm_num) (by norm_num))).add
          (((Fp.p0_isRHom i j).comp ((Fp.p1_isRHom j l).comp (Fp.p2_isRHom i j))).congr_deg (by
          norm_num) (by norm_num))).add (((IsRHom.xl (regular k n) i).comp ((Fp.p1_isRHom i j).comp
          ((Fp.p1_isRHom j l).comp (Fp.p2_isRHom i j)))).congr_deg (by norm_num) (by norm_num))))
        (IsRHom.zero _ _ _ _)
        (IsRHom.zero _ _ _ _)))
    (Fp.lift_isRHom i j
      (Fp.lift_isRHom j l
        (((((Fp.p2_isRHom i j).comp ((Fp.p0_isRHom j l).comp (Fp.p0_isRHom i j))).congr_deg (by
          norm_num) (by norm_num)).sub (((IsRHom.xl (regular k n) l).comp ((Fp.p1_isRHom i j).comp
          ((Fp.p2_isRHom j l).comp (Fp.p0_isRHom i j)))).congr_deg (by norm_num) (by norm_num))))
        (((((Fp.p2_isRHom i j).comp ((Fp.p1_isRHom j l).comp (Fp.p0_isRHom i j))).congr_deg (by
          norm_num) (by norm_num)).add (((Fp.p1_isRHom i j).comp ((Fp.p2_isRHom j l).comp
          (Fp.p0_isRHom i j))).congr_deg (by norm_num) (by norm_num))))
        (((((Fp.p2_isRHom i j).comp ((Fp.p2_isRHom j l).comp (Fp.p0_isRHom i j))).congr_deg (by
          norm_num) (by norm_num)).neg.sub (((Fp.p0_isRHom i j).comp ((Fp.p2_isRHom j l).comp
          (Fp.p2_isRHom i j))).congr_deg (by norm_num) (by norm_num)))))
      (Fp.lift_isRHom j l
        (((((Fp.p2_isRHom i j).comp ((Fp.p0_isRHom j l).comp (Fp.p1_isRHom i j))).congr_deg (by
          norm_num) (by norm_num)).sub (((IsRHom.xl (regular k n) l).comp ((Fp.p1_isRHom i j).comp
          ((Fp.p2_isRHom j l).comp (Fp.p1_isRHom i j)))).congr_deg (by norm_num) (by norm_num))))
        (((((Fp.p2_isRHom i j).comp ((Fp.p1_isRHom j l).comp (Fp.p1_isRHom i j))).congr_deg (by
          norm_num) (by norm_num)).add (((Fp.p1_isRHom i j).comp ((Fp.p2_isRHom j l).comp
          (Fp.p1_isRHom i j))).congr_deg (by norm_num) (by norm_num))))
        (((((Fp.p2_isRHom i j).comp ((Fp.p2_isRHom j l).comp (Fp.p1_isRHom i j))).congr_deg (by
          norm_num) (by norm_num)).neg.sub (((Fp.p1_isRHom i j).comp ((Fp.p2_isRHom j l).comp
          (Fp.p2_isRHom i j))).congr_deg (by norm_num) (by norm_num)))))
      (Fp.lift_isRHom j l
        ((((Fp.p2_isRHom i j).comp ((Fp.p0_isRHom j l).comp (Fp.p2_isRHom i j))).congr_deg (by
          norm_num) (by norm_num)).neg)
        ((((Fp.p2_isRHom i j).comp ((Fp.p1_isRHom j l).comp (Fp.p2_isRHom i j))).congr_deg (by
          norm_num) (by norm_num)).neg)
        ((((Fp.p2_isRHom i j).comp ((Fp.p2_isRHom j l).comp (Fp.p2_isRHom i j))).congr_deg (by
          norm_num) (by norm_num))))))

/-- The inverse chain map of the homotopy equivalence between `Fp i j (Fp j l (Fp i j R))` and `Fp j
l (Fp i j (Fp j l R))`. -/
def braidG (i j l : Fin n) :
    (Fp j l (Fp i j (Fp j l (regular k n)))).carrier →ₗ[k] (Fp i j (Fp j l (Fp i j (regular k
      n)))).carrier :=
  (Fp.lift i j
    (Fp.lift j l
      (Fp.lift i j
        (Fp.p0 j l ∘ₗ Fp.p0 i j ∘ₗ Fp.p0 j l)
        (Fp.p0 j l ∘ₗ Fp.p0 i j ∘ₗ Fp.p1 j l)
        ((regular k n).xl j ∘ₗ (regular k n).xl l ∘ₗ Fp.p1 j l ∘ₗ Fp.p2 i j ∘ₗ Fp.p1 j l + Fp.p0 j l
          ∘ₗ Fp.p0 i j ∘ₗ Fp.p2 j l))
      (Fp.lift i j
        (Fp.p0 j l ∘ₗ Fp.p0 i j ∘ₗ Fp.p1 j l)
        (-(Fp.p1 j l ∘ₗ Fp.p1 i j ∘ₗ Fp.p0 j l) + Fp.p1 j l ∘ₗ Fp.p0 i j ∘ₗ Fp.p1 j l + Fp.p0 j l ∘ₗ
          Fp.p1 i j ∘ₗ Fp.p1 j l)
        (-(Fp.p1 j l ∘ₗ Fp.p2 i j ∘ₗ Fp.p0 j l) - (regular k n).xl l ∘ₗ Fp.p1 j l ∘ₗ Fp.p2 i j ∘ₗ
          Fp.p1 j l - (regular k n).xl j ∘ₗ Fp.p1 j l ∘ₗ Fp.p2 i j ∘ₗ Fp.p1 j l + Fp.p1 j l ∘ₗ Fp.p0
          i j ∘ₗ Fp.p2 j l))
      (Fp.lift i j
        (-((regular k n).xl j ∘ₗ Fp.p1 j l ∘ₗ Fp.p2 i j ∘ₗ Fp.p0 j l) - (regular k n).xl j ∘ₗ
          (regular k n).xl j ∘ₗ Fp.p1 j l ∘ₗ Fp.p2 i j ∘ₗ Fp.p1 j l + Fp.p0 j l ∘ₗ Fp.p0 i j ∘ₗ
          Fp.p2 j l + (regular k n).xl j ∘ₗ Fp.p1 j l ∘ₗ Fp.p0 i j ∘ₗ Fp.p2 j l)
        (0)
        (0)))
    (Fp.lift j l
      (Fp.lift i j
        (Fp.p1 j l ∘ₗ Fp.p0 i j ∘ₗ Fp.p0 j l + Fp.p0 j l ∘ₗ Fp.p1 i j ∘ₗ Fp.p0 j l - Fp.p0 j l ∘ₗ
          Fp.p0 i j ∘ₗ Fp.p1 j l)
        (Fp.p1 j l ∘ₗ Fp.p1 i j ∘ₗ Fp.p0 j l)
        (Fp.p1 j l ∘ₗ Fp.p2 i j ∘ₗ Fp.p0 j l + Fp.p0 j l ∘ₗ Fp.p1 i j ∘ₗ Fp.p2 j l))
      (Fp.lift i j
        (Fp.p1 j l ∘ₗ Fp.p1 i j ∘ₗ Fp.p0 j l)
        (Fp.p1 j l ∘ₗ Fp.p1 i j ∘ₗ Fp.p1 j l)
        (Fp.p1 j l ∘ₗ Fp.p2 i j ∘ₗ Fp.p1 j l + Fp.p1 j l ∘ₗ Fp.p1 i j ∘ₗ Fp.p2 j l))
      (Fp.lift i j
        (Fp.p1 j l ∘ₗ Fp.p2 i j ∘ₗ Fp.p0 j l + (regular k n).xl j ∘ₗ Fp.p1 j l ∘ₗ Fp.p2 i j ∘ₗ Fp.p1
          j l + Fp.p0 j l ∘ₗ Fp.p1 i j ∘ₗ Fp.p2 j l + (regular k n).xl j ∘ₗ Fp.p1 j l ∘ₗ Fp.p1 i j
          ∘ₗ Fp.p2 j l)
        (0)
        (0)))
    (Fp.lift j l
      (Fp.lift i j
        (Fp.p2 j l ∘ₗ Fp.p0 i j ∘ₗ Fp.p0 j l - (regular k n).xl j ∘ₗ Fp.p1 j l ∘ₗ Fp.p2 i j ∘ₗ Fp.p0
          j l)
        (Fp.p2 j l ∘ₗ Fp.p1 i j ∘ₗ Fp.p0 j l + Fp.p1 j l ∘ₗ Fp.p2 i j ∘ₗ Fp.p0 j l)
        (-(Fp.p2 j l ∘ₗ Fp.p2 i j ∘ₗ Fp.p0 j l) - Fp.p0 j l ∘ₗ Fp.p2 i j ∘ₗ Fp.p2 j l))
      (Fp.lift i j
        (Fp.p2 j l ∘ₗ Fp.p0 i j ∘ₗ Fp.p1 j l - (regular k n).xl j ∘ₗ Fp.p1 j l ∘ₗ Fp.p2 i j ∘ₗ Fp.p1
          j l)
        (Fp.p2 j l ∘ₗ Fp.p1 i j ∘ₗ Fp.p1 j l + Fp.p1 j l ∘ₗ Fp.p2 i j ∘ₗ Fp.p1 j l)
        (-(Fp.p2 j l ∘ₗ Fp.p2 i j ∘ₗ Fp.p1 j l) - Fp.p1 j l ∘ₗ Fp.p2 i j ∘ₗ Fp.p2 j l))
      (Fp.lift i j
        (-(Fp.p2 j l ∘ₗ Fp.p0 i j ∘ₗ Fp.p2 j l))
        (-(Fp.p2 j l ∘ₗ Fp.p1 i j ∘ₗ Fp.p2 j l))
        (Fp.p2 j l ∘ₗ Fp.p2 i j ∘ₗ Fp.p2 j l))))

/-- The inverse chain map from `Fp j l (Fp i j (Fp j l R))` to `Fp i j (Fp j l (Fp i j R))`
commutes with the right multiplications and is homogeneous of bidegree `(0, 0)`. -/
theorem braidG_isRHom (i j l : Fin n) :
    IsRHom (Fp j l (Fp i j (Fp j l (regular k n)))) (Fp i j (Fp j l (Fp i j (regular k n)))) 0 0
      (braidG i j l) :=
  (Fp.lift_isRHom i j
    (Fp.lift_isRHom j l
      (Fp.lift_isRHom i j
        ((((Fp.p0_isRHom j l).comp ((Fp.p0_isRHom i j).comp (Fp.p0_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)))
        ((((Fp.p0_isRHom j l).comp ((Fp.p0_isRHom i j).comp (Fp.p1_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)))
        (((((IsRHom.xl (regular k n) j).comp ((IsRHom.xl (regular k n) l).comp ((Fp.p1_isRHom j
          l).comp ((Fp.p2_isRHom i j).comp (Fp.p1_isRHom j l))))).congr_deg (by norm_num) (by
          norm_num)).add (((Fp.p0_isRHom j l).comp ((Fp.p0_isRHom i j).comp (Fp.p2_isRHom j
          l))).congr_deg (by norm_num) (by norm_num)))))
      (Fp.lift_isRHom i j
        ((((Fp.p0_isRHom j l).comp ((Fp.p0_isRHom i j).comp (Fp.p1_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)))
        ((((((Fp.p1_isRHom j l).comp ((Fp.p1_isRHom i j).comp (Fp.p0_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)).neg.add (((Fp.p1_isRHom j l).comp ((Fp.p0_isRHom i j).comp
          (Fp.p1_isRHom j l))).congr_deg (by norm_num) (by norm_num))).add (((Fp.p0_isRHom j l).comp
          ((Fp.p1_isRHom i j).comp (Fp.p1_isRHom j l))).congr_deg (by norm_num) (by norm_num))))
        (((((((Fp.p1_isRHom j l).comp ((Fp.p2_isRHom i j).comp (Fp.p0_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)).neg.sub (((IsRHom.xl (regular k n) l).comp ((Fp.p1_isRHom j
          l).comp ((Fp.p2_isRHom i j).comp (Fp.p1_isRHom j l)))).congr_deg (by norm_num) (by
          norm_num))).sub (((IsRHom.xl (regular k n) j).comp ((Fp.p1_isRHom j l).comp ((Fp.p2_isRHom
          i j).comp (Fp.p1_isRHom j l)))).congr_deg (by norm_num) (by norm_num))).add
          (((Fp.p1_isRHom j l).comp ((Fp.p0_isRHom i j).comp (Fp.p2_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)))))
      (Fp.lift_isRHom i j
        (((((((IsRHom.xl (regular k n) j).comp ((Fp.p1_isRHom j l).comp ((Fp.p2_isRHom i j).comp
          (Fp.p0_isRHom j l)))).congr_deg (by norm_num) (by norm_num)).neg.sub (((IsRHom.xl (regular
          k n) j).comp ((IsRHom.xl (regular k n) j).comp ((Fp.p1_isRHom j l).comp ((Fp.p2_isRHom i
          j).comp (Fp.p1_isRHom j l))))).congr_deg (by norm_num) (by norm_num))).add (((Fp.p0_isRHom
          j l).comp ((Fp.p0_isRHom i j).comp (Fp.p2_isRHom j l))).congr_deg (by norm_num) (by
          norm_num))).add (((IsRHom.xl (regular k n) j).comp ((Fp.p1_isRHom j l).comp ((Fp.p0_isRHom
          i j).comp (Fp.p2_isRHom j l)))).congr_deg (by norm_num) (by norm_num))))
        (IsRHom.zero _ _ _ _)
        (IsRHom.zero _ _ _ _)))
    (Fp.lift_isRHom j l
      (Fp.lift_isRHom i j
        ((((((Fp.p1_isRHom j l).comp ((Fp.p0_isRHom i j).comp (Fp.p0_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)).add (((Fp.p0_isRHom j l).comp ((Fp.p1_isRHom i j).comp
          (Fp.p0_isRHom j l))).congr_deg (by norm_num) (by norm_num))).sub (((Fp.p0_isRHom j l).comp
          ((Fp.p0_isRHom i j).comp (Fp.p1_isRHom j l))).congr_deg (by norm_num) (by norm_num))))
        ((((Fp.p1_isRHom j l).comp ((Fp.p1_isRHom i j).comp (Fp.p0_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)))
        (((((Fp.p1_isRHom j l).comp ((Fp.p2_isRHom i j).comp (Fp.p0_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)).add (((Fp.p0_isRHom j l).comp ((Fp.p1_isRHom i j).comp
          (Fp.p2_isRHom j l))).congr_deg (by norm_num) (by norm_num)))))
      (Fp.lift_isRHom i j
        ((((Fp.p1_isRHom j l).comp ((Fp.p1_isRHom i j).comp (Fp.p0_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)))
        ((((Fp.p1_isRHom j l).comp ((Fp.p1_isRHom i j).comp (Fp.p1_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)))
        (((((Fp.p1_isRHom j l).comp ((Fp.p2_isRHom i j).comp (Fp.p1_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)).add (((Fp.p1_isRHom j l).comp ((Fp.p1_isRHom i j).comp
          (Fp.p2_isRHom j l))).congr_deg (by norm_num) (by norm_num)))))
      (Fp.lift_isRHom i j
        (((((((Fp.p1_isRHom j l).comp ((Fp.p2_isRHom i j).comp (Fp.p0_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)).add (((IsRHom.xl (regular k n) j).comp ((Fp.p1_isRHom j l).comp
          ((Fp.p2_isRHom i j).comp (Fp.p1_isRHom j l)))).congr_deg (by norm_num) (by norm_num))).add
          (((Fp.p0_isRHom j l).comp ((Fp.p1_isRHom i j).comp (Fp.p2_isRHom j l))).congr_deg (by
          norm_num) (by norm_num))).add (((IsRHom.xl (regular k n) j).comp ((Fp.p1_isRHom j l).comp
          ((Fp.p1_isRHom i j).comp (Fp.p2_isRHom j l)))).congr_deg (by norm_num) (by norm_num))))
        (IsRHom.zero _ _ _ _)
        (IsRHom.zero _ _ _ _)))
    (Fp.lift_isRHom j l
      (Fp.lift_isRHom i j
        (((((Fp.p2_isRHom j l).comp ((Fp.p0_isRHom i j).comp (Fp.p0_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)).sub (((IsRHom.xl (regular k n) j).comp ((Fp.p1_isRHom j l).comp
          ((Fp.p2_isRHom i j).comp (Fp.p0_isRHom j l)))).congr_deg (by norm_num) (by norm_num))))
        (((((Fp.p2_isRHom j l).comp ((Fp.p1_isRHom i j).comp (Fp.p0_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)).add (((Fp.p1_isRHom j l).comp ((Fp.p2_isRHom i j).comp
          (Fp.p0_isRHom j l))).congr_deg (by norm_num) (by norm_num))))
        (((((Fp.p2_isRHom j l).comp ((Fp.p2_isRHom i j).comp (Fp.p0_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)).neg.sub (((Fp.p0_isRHom j l).comp ((Fp.p2_isRHom i j).comp
          (Fp.p2_isRHom j l))).congr_deg (by norm_num) (by norm_num)))))
      (Fp.lift_isRHom i j
        (((((Fp.p2_isRHom j l).comp ((Fp.p0_isRHom i j).comp (Fp.p1_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)).sub (((IsRHom.xl (regular k n) j).comp ((Fp.p1_isRHom j l).comp
          ((Fp.p2_isRHom i j).comp (Fp.p1_isRHom j l)))).congr_deg (by norm_num) (by norm_num))))
        (((((Fp.p2_isRHom j l).comp ((Fp.p1_isRHom i j).comp (Fp.p1_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)).add (((Fp.p1_isRHom j l).comp ((Fp.p2_isRHom i j).comp
          (Fp.p1_isRHom j l))).congr_deg (by norm_num) (by norm_num))))
        (((((Fp.p2_isRHom j l).comp ((Fp.p2_isRHom i j).comp (Fp.p1_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)).neg.sub (((Fp.p1_isRHom j l).comp ((Fp.p2_isRHom i j).comp
          (Fp.p2_isRHom j l))).congr_deg (by norm_num) (by norm_num)))))
      (Fp.lift_isRHom i j
        ((((Fp.p2_isRHom j l).comp ((Fp.p0_isRHom i j).comp (Fp.p2_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)).neg)
        ((((Fp.p2_isRHom j l).comp ((Fp.p1_isRHom i j).comp (Fp.p2_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)).neg)
        ((((Fp.p2_isRHom j l).comp ((Fp.p2_isRHom i j).comp (Fp.p2_isRHom j l))).congr_deg (by
          norm_num) (by norm_num))))))

/-- The homotopy on the source of the homotopy equivalence between `Fp i j (Fp j l (Fp i j R))` and
`Fp j l (Fp i j (Fp j l R))`. -/
def braidH (i j l : Fin n) :
    (Fp i j (Fp j l (Fp i j (regular k n)))).carrier →ₗ[k] (Fp i j (Fp j l (Fp i j (regular k
      n)))).carrier :=
  (Fp.lift i j
    (Fp.lift j l
      (Fp.lift i j
        (-((regular k n).xl l ∘ₗ Fp.p1 i j ∘ₗ Fp.p2 j l ∘ₗ Fp.p0 i j))
        (0)
        (0))
      (Fp.lift i j
        (Fp.p1 i j ∘ₗ Fp.p2 j l ∘ₗ Fp.p0 i j)
        (0)
        (0))
      (Fp.lift i j
        (Fp.p2 i j ∘ₗ Fp.p2 j l ∘ₗ Fp.p0 i j)
        (0)
        (0)))
    (Fp.lift j l
      (Fp.lift i j
        (-((regular k n).xl l ∘ₗ Fp.p1 i j ∘ₗ Fp.p2 j l ∘ₗ Fp.p1 i j))
        (0)
        (0))
      (Fp.lift i j
        (Fp.p1 i j ∘ₗ Fp.p2 j l ∘ₗ Fp.p1 i j)
        (0)
        (0))
      (Fp.lift i j
        (Fp.p2 i j ∘ₗ Fp.p2 j l ∘ₗ Fp.p1 i j)
        (0)
        (0)))
    (Fp.lift j l
      (Fp.lift i j
        (0)
        (0)
        (0))
      (Fp.lift i j
        (0)
        (0)
        (0))
      (Fp.lift i j
        (0)
        (0)
        (0))))

/-- The homotopy on `Fp i j (Fp j l (Fp i j R))` commutes with the right multiplications and is
homogeneous of bidegree `(0, -1)`. -/
theorem braidH_isRHom (i j l : Fin n) :
    IsRHom (Fp i j (Fp j l (Fp i j (regular k n)))) (Fp i j (Fp j l (Fp i j (regular k n)))) 0 (-1)
      (braidH i j l) :=
  (Fp.lift_isRHom i j
    (Fp.lift_isRHom j l
      (Fp.lift_isRHom i j
        ((((IsRHom.xl (regular k n) l).comp ((Fp.p1_isRHom i j).comp ((Fp.p2_isRHom j l).comp
          (Fp.p0_isRHom i j)))).congr_deg (by norm_num) (by norm_num)).neg)
        (IsRHom.zero _ _ _ _)
        (IsRHom.zero _ _ _ _))
      (Fp.lift_isRHom i j
        ((((Fp.p1_isRHom i j).comp ((Fp.p2_isRHom j l).comp (Fp.p0_isRHom i j))).congr_deg (by
          norm_num) (by norm_num)))
        (IsRHom.zero _ _ _ _)
        (IsRHom.zero _ _ _ _))
      (Fp.lift_isRHom i j
        ((((Fp.p2_isRHom i j).comp ((Fp.p2_isRHom j l).comp (Fp.p0_isRHom i j))).congr_deg (by
          norm_num) (by norm_num)))
        (IsRHom.zero _ _ _ _)
        (IsRHom.zero _ _ _ _)))
    (Fp.lift_isRHom j l
      (Fp.lift_isRHom i j
        ((((IsRHom.xl (regular k n) l).comp ((Fp.p1_isRHom i j).comp ((Fp.p2_isRHom j l).comp
          (Fp.p1_isRHom i j)))).congr_deg (by norm_num) (by norm_num)).neg)
        (IsRHom.zero _ _ _ _)
        (IsRHom.zero _ _ _ _))
      (Fp.lift_isRHom i j
        ((((Fp.p1_isRHom i j).comp ((Fp.p2_isRHom j l).comp (Fp.p1_isRHom i j))).congr_deg (by
          norm_num) (by norm_num)))
        (IsRHom.zero _ _ _ _)
        (IsRHom.zero _ _ _ _))
      (Fp.lift_isRHom i j
        ((((Fp.p2_isRHom i j).comp ((Fp.p2_isRHom j l).comp (Fp.p1_isRHom i j))).congr_deg (by
          norm_num) (by norm_num)))
        (IsRHom.zero _ _ _ _)
        (IsRHom.zero _ _ _ _)))
    (Fp.lift_isRHom j l
      (Fp.lift_isRHom i j
        (IsRHom.zero _ _ _ _)
        (IsRHom.zero _ _ _ _)
        (IsRHom.zero _ _ _ _))
      (Fp.lift_isRHom i j
        (IsRHom.zero _ _ _ _)
        (IsRHom.zero _ _ _ _)
        (IsRHom.zero _ _ _ _))
      (Fp.lift_isRHom i j
        (IsRHom.zero _ _ _ _)
        (IsRHom.zero _ _ _ _)
        (IsRHom.zero _ _ _ _))))

/-- The homotopy on the target of the homotopy equivalence between `Fp i j (Fp j l (Fp i j R))` and
`Fp j l (Fp i j (Fp j l R))`. -/
def braidK (i j l : Fin n) :
    (Fp j l (Fp i j (Fp j l (regular k n)))).carrier →ₗ[k] (Fp j l (Fp i j (Fp j l (regular k
      n)))).carrier :=
  (Fp.lift j l
    (Fp.lift i j
      (Fp.lift j l
        (0)
        (-(Fp.p1 j l ∘ₗ Fp.p2 i j ∘ₗ Fp.p0 j l))
        (0))
      (Fp.lift j l
        (Fp.p1 j l ∘ₗ Fp.p2 i j ∘ₗ Fp.p0 j l)
        (0)
        (0))
      (Fp.lift j l
        (Fp.p2 j l ∘ₗ Fp.p2 i j ∘ₗ Fp.p0 j l)
        (0)
        (0)))
    (Fp.lift i j
      (Fp.lift j l
        (0)
        (-(Fp.p1 j l ∘ₗ Fp.p2 i j ∘ₗ Fp.p1 j l))
        (0))
      (Fp.lift j l
        (Fp.p1 j l ∘ₗ Fp.p2 i j ∘ₗ Fp.p1 j l)
        (0)
        (0))
      (Fp.lift j l
        (Fp.p2 j l ∘ₗ Fp.p2 i j ∘ₗ Fp.p1 j l)
        (0)
        (0)))
    (Fp.lift i j
      (Fp.lift j l
        (0)
        (0)
        (0))
      (Fp.lift j l
        (0)
        (0)
        (0))
      (Fp.lift j l
        (0)
        (0)
        (0))))

/-- The homotopy on `Fp j l (Fp i j (Fp j l R))` commutes with the right multiplications and is
homogeneous of bidegree `(0, -1)`. -/
theorem braidK_isRHom (i j l : Fin n) :
    IsRHom (Fp j l (Fp i j (Fp j l (regular k n)))) (Fp j l (Fp i j (Fp j l (regular k n)))) 0 (-1)
      (braidK i j l) :=
  (Fp.lift_isRHom j l
    (Fp.lift_isRHom i j
      (Fp.lift_isRHom j l
        (IsRHom.zero _ _ _ _)
        ((((Fp.p1_isRHom j l).comp ((Fp.p2_isRHom i j).comp (Fp.p0_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)).neg)
        (IsRHom.zero _ _ _ _))
      (Fp.lift_isRHom j l
        ((((Fp.p1_isRHom j l).comp ((Fp.p2_isRHom i j).comp (Fp.p0_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)))
        (IsRHom.zero _ _ _ _)
        (IsRHom.zero _ _ _ _))
      (Fp.lift_isRHom j l
        ((((Fp.p2_isRHom j l).comp ((Fp.p2_isRHom i j).comp (Fp.p0_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)))
        (IsRHom.zero _ _ _ _)
        (IsRHom.zero _ _ _ _)))
    (Fp.lift_isRHom i j
      (Fp.lift_isRHom j l
        (IsRHom.zero _ _ _ _)
        ((((Fp.p1_isRHom j l).comp ((Fp.p2_isRHom i j).comp (Fp.p1_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)).neg)
        (IsRHom.zero _ _ _ _))
      (Fp.lift_isRHom j l
        ((((Fp.p1_isRHom j l).comp ((Fp.p2_isRHom i j).comp (Fp.p1_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)))
        (IsRHom.zero _ _ _ _)
        (IsRHom.zero _ _ _ _))
      (Fp.lift_isRHom j l
        ((((Fp.p2_isRHom j l).comp ((Fp.p2_isRHom i j).comp (Fp.p1_isRHom j l))).congr_deg (by
          norm_num) (by norm_num)))
        (IsRHom.zero _ _ _ _)
        (IsRHom.zero _ _ _ _)))
    (Fp.lift_isRHom i j
      (Fp.lift_isRHom j l
        (IsRHom.zero _ _ _ _)
        (IsRHom.zero _ _ _ _)
        (IsRHom.zero _ _ _ _))
      (Fp.lift_isRHom j l
        (IsRHom.zero _ _ _ _)
        (IsRHom.zero _ _ _ _)
        (IsRHom.zero _ _ _ _))
      (Fp.lift_isRHom j l
        (IsRHom.zero _ _ _ _)
        (IsRHom.zero _ _ _ _)
        (IsRHom.zero _ _ _ _))))

/-- The chain map from `Fp i j (Fp j l (Fp i j R))` to `Fp j l (Fp i j (Fp j l R))` commutes with
the left multiplication by every variable, for pairwise distinct `i`, `j`, `l`. -/
theorem braidF_xl (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (p : Fin n) (v : (Fp i j
    (Fp j l (Fp i j (regular k n)))).carrier) :
    braidF i j l ((Fp i j (Fp j l (Fp i j (regular k n)))).xl p v) = (Fp j l (Fp i j (Fp j l
      (regular k n)))).xl p (braidF i j l v) := by
  refine (Fp.ext (Fp.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_)) (Fp.ext (Fp.ext ?_
    ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_)) (Fp.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext
    ?_ ?_ ?_)))
  all_goals
    refine toPoly_injective ?_
    simp only [braidF, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hij, hij.symm,
      hil, hil.symm,
      hjl, hjl.symm,
      Fp.p0_xl i j p, Fp.p1_xl i j p, Fp.p0_xl j l p, Fp.p1_xl j l p, MvPolynomial.smul_eq_C_mul]
    try ring

/-- The inverse chain map from `Fp j l (Fp i j (Fp j l R))` to `Fp i j (Fp j l (Fp i j R))`
commutes with the left multiplication by every variable, for pairwise distinct `i`, `j`, `l`. -/
theorem braidG_xl (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (p : Fin n) (v : (Fp j l
    (Fp i j (Fp j l (regular k n)))).carrier) :
    braidG i j l ((Fp j l (Fp i j (Fp j l (regular k n)))).xl p v) = (Fp i j (Fp j l (Fp i j
      (regular k n)))).xl p (braidG i j l v) := by
  refine (Fp.ext (Fp.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_)) (Fp.ext (Fp.ext ?_
    ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_)) (Fp.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext
    ?_ ?_ ?_)))
  all_goals
    refine toPoly_injective ?_
    simp only [braidG, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hij, hij.symm,
      hil, hil.symm,
      hjl, hjl.symm,
      Fp.p0_xl i j p, Fp.p1_xl i j p, Fp.p0_xl j l p, Fp.p1_xl j l p, MvPolynomial.smul_eq_C_mul]
    try ring

/-- The homotopy on `Fp i j (Fp j l (Fp i j R))` commutes with the left multiplication by every
variable, for pairwise distinct `i`, `j`, `l`. -/
theorem braidH_xl (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (p : Fin n) (v : (Fp i j
    (Fp j l (Fp i j (regular k n)))).carrier) :
    braidH i j l ((Fp i j (Fp j l (Fp i j (regular k n)))).xl p v) = (Fp i j (Fp j l (Fp i j
      (regular k n)))).xl p (braidH i j l v) := by
  refine (Fp.ext (Fp.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_)) (Fp.ext (Fp.ext ?_
    ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_)) (Fp.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext
    ?_ ?_ ?_)))
  all_goals
    refine toPoly_injective ?_
    simp only [braidH, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hij, hij.symm,
      hil, hil.symm,
      hjl, hjl.symm,
      Fp.p0_xl i j p, Fp.p1_xl i j p, Fp.p0_xl j l p, Fp.p1_xl j l p, MvPolynomial.smul_eq_C_mul]
    try ring

/-- The homotopy on `Fp j l (Fp i j (Fp j l R))` commutes with the left multiplication by every
variable, for pairwise distinct `i`, `j`, `l`. -/
theorem braidK_xl (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (p : Fin n) (v : (Fp j l
    (Fp i j (Fp j l (regular k n)))).carrier) :
    braidK i j l ((Fp j l (Fp i j (Fp j l (regular k n)))).xl p v) = (Fp j l (Fp i j (Fp j l
      (regular k n)))).xl p (braidK i j l v) := by
  refine (Fp.ext (Fp.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_)) (Fp.ext (Fp.ext ?_
    ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_)) (Fp.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext
    ?_ ?_ ?_)))
  all_goals
    refine toPoly_injective ?_
    simp only [braidK, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hij, hij.symm,
      hil, hil.symm,
      hjl, hjl.symm,
      Fp.p0_xl i j p, Fp.p1_xl i j p, Fp.p0_xl j l p, Fp.p1_xl j l p, MvPolynomial.smul_eq_C_mul]
    try ring

/-- The chain map from `Fp i j (Fp j l (Fp i j R))` to `Fp j l (Fp i j (Fp j l R))` commutes with
the differentials, for pairwise distinct `i`, `j`, `l`. -/
theorem braidF_d (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (v : (Fp i j (Fp j l (Fp
    i j (regular k n)))).carrier) :
    braidF i j l ((Fp i j (Fp j l (Fp i j (regular k n)))).d v) = (Fp j l (Fp i j (Fp j l (regular k
      n)))).d (braidF i j l v) := by
  refine (Fp.ext (Fp.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_)) (Fp.ext (Fp.ext ?_
    ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_)) (Fp.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext
    ?_ ?_ ?_)))
  all_goals
    refine toPoly_injective ?_
    simp only [braidF, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hij, hij.symm,
      hil, hil.symm,
      hjl, hjl.symm]
    try ring

/-- The inverse chain map from `Fp j l (Fp i j (Fp j l R))` to `Fp i j (Fp j l (Fp i j R))`
commutes with the differentials, for pairwise distinct `i`, `j`, `l`. -/
theorem braidG_d (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (v : (Fp j l (Fp i j (Fp
    j l (regular k n)))).carrier) :
    braidG i j l ((Fp j l (Fp i j (Fp j l (regular k n)))).d v) = (Fp i j (Fp j l (Fp i j (regular k
      n)))).d (braidG i j l v) := by
  refine (Fp.ext (Fp.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_)) (Fp.ext (Fp.ext ?_
    ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_)) (Fp.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext
    ?_ ?_ ?_)))
  all_goals
    refine toPoly_injective ?_
    simp only [braidG, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hij, hij.symm,
      hil, hil.symm,
      hjl, hjl.symm]
    try ring

/-- On `Fp i j (Fp j l (Fp i j R))`, the composite of the chain map and its inverse differs from
the identity by the boundary `d ∘ h + h ∘ d` of the homotopy `h = braidH`, for pairwise distinct
`i`, `j`, `l`. -/
theorem braidGF (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (v : (Fp i j (Fp j l (Fp i
    j (regular k n)))).carrier) :
    braidG i j l (braidF i j l v) - v = (Fp i j (Fp j l (Fp i j (regular k n)))).d (braidH i j l v)
      + braidH i j l ((Fp i j (Fp j l (Fp i j (regular k n)))).d v) := by
  refine (Fp.ext (Fp.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_)) (Fp.ext (Fp.ext ?_
    ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_)) (Fp.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext
    ?_ ?_ ?_)))
  all_goals
    refine toPoly_injective ?_
    simp only [braidF, braidG, braidH, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.neg_apply, LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hij, hij.symm,
      hil, hil.symm,
      hjl, hjl.symm]
    try ring

/-- On `Fp j l (Fp i j (Fp j l R))`, the composite of the inverse chain map and the chain map
differs from the identity by the boundary `d ∘ h + h ∘ d` of the homotopy `h = braidK`, for
pairwise distinct `i`, `j`, `l`. -/
theorem braidFG (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (v : (Fp j l (Fp i j (Fp j
    l (regular k n)))).carrier) :
    braidF i j l (braidG i j l v) - v = (Fp j l (Fp i j (Fp j l (regular k n)))).d (braidK i j l v)
      + braidK i j l ((Fp j l (Fp i j (Fp j l (regular k n)))).d v) := by
  refine (Fp.ext (Fp.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_)) (Fp.ext (Fp.ext ?_
    ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_)) (Fp.ext (Fp.ext ?_ ?_ ?_) (Fp.ext ?_ ?_ ?_) (Fp.ext
    ?_ ?_ ?_)))
  all_goals
    refine toPoly_injective ?_
    simp only [braidF, braidG, braidK, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.neg_apply, LinearMap.zero_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
      LinearMap.map_smul,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
      Fp.p0_xl_left, Fp.p1_xl_left, Fp.p0_xl_right, Fp.p1_xl_right, Fp.p0_xl_of_ne,
      Fp.p1_xl_of_ne, Fp.p2_xl, Fm.p1_xl_left, Fm.p2_xl_left, Fm.p1_xl_right, Fm.p2_xl_right,
      Fm.p1_xl_of_ne, Fm.p2_xl_of_ne, Fm.p0_xl,
      Fp.p0_d, Fp.p1_d, Fp.p2_d, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      toPoly_xl, toPoly_d, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_zero,
      ne_eq, not_false_eq_true,
      hij, hij.symm,
      hil, hil.symm,
      hjl, hjl.symm]
    try ring

/-- The homotopy equivalence between `Fp i j (Fp j l (Fp i j R))` and `Fp j l (Fp i j (Fp j l R))`.
-/
def braidData (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    HtpyData (Fp i j (Fp j l (Fp i j (regular k n)))) (Fp j l (Fp i j (Fp j l (regular k n)))) where
  f := braidF i j l
  g := braidG i j l
  h := braidH i j l
  h' := braidK i j l
  hf := (braidF_isRHom i j l).isBimodHom (braidF_xl i j l hij hil hjl)
  hg := (braidG_isRHom i j l).isBimodHom (braidG_xl i j l hij hil hjl)
  hh := (braidH_isRHom i j l).isBimodHom (braidH_xl i j l hij hil hjl)
  hh' := (braidK_isRHom i j l).isBimodHom (braidK_xl i j l hij hil hjl)
  f_d := braidF_d i j l hij hil hjl
  g_d := braidG_d i j l hij hil hjl
  gf := braidGF i j l hij hil hjl
  fg := braidFG i j l hij hil hjl

/-- `Fp i j (Fm i j R)` is homotopy equivalent to `R`. -/
theorem htpyEquiv_Fp_Fm_regular (i j : Fin n) (hij : i ≠ j) :
    HtpyEquiv (Fp i j (Fm i j (regular k n))) (regular k n) :=
  ⟨fpFmData i j hij⟩

/-- `Fm i j (Fp i j R)` is homotopy equivalent to `R`. -/
theorem htpyEquiv_Fm_Fp_regular (i j : Fin n) (hij : i ≠ j) :
    HtpyEquiv (Fm i j (Fp i j (regular k n))) (regular k n) :=
  ⟨fmFpData i j hij⟩

/-- `Fp i j (Fp l m R)` is homotopy equivalent to `Fp l m (Fp i j R)` when the pairs of strands
`i, j` and `l, m` are disjoint. -/
theorem htpyEquiv_Fp_Fp_far (i j l m : Fin n) (hil : i ≠ l) (him : i ≠ m) (hjl : j ≠ l)
    (hjm : j ≠ m) :
    HtpyEquiv (Fp i j (Fp l m (regular k n))) (Fp l m (Fp i j (regular k n))) :=
  ⟨farData i j l m hil him hjl hjm⟩

/-- The braid relation: `Fp i j (Fp j l (Fp i j R))` is homotopy equivalent to
`Fp j l (Fp i j (Fp j l R))` for three distinct strands. -/
theorem htpyEquiv_Fp_braid (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    HtpyEquiv (Fp i j (Fp j l (Fp i j (regular k n))))
      (Fp j l (Fp i j (Fp j l (regular k n)))) :=
  ⟨braidData i j l hij hil hjl⟩

end BimoduleComplex

end Soergel
