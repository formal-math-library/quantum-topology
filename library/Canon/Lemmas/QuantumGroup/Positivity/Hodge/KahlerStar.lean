/-
The star operator of a form of degree two at a point.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Frame
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Calculus
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Kahler
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Contraction
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The star of a Kähler form at a point

A form `w` of degree two has the antisymmetric matrix `A` of its values on the coordinate fields,
halved, and gives the wedge with `w` and the double contraction with `P = A⁻¹ / 4`.  The star of
`w` is the composite of the reflection of this pair with the pullback along `i`.

## Main definitions and results

* `HodgeRiemann.Form.twoCoeff`, `HodgeRiemann.Form.inverseCoeff`: the two matrices.
* `HodgeRiemann.Form.lambda`, `HodgeRiemann.Form.star`, `HodgeRiemann.Form.starInv`: the
  contraction, the star and its inverse.
* `HodgeRiemann.Form.isUnit_twoMatrix`: positivity makes the matrix invertible.
* `HodgeRiemann.Form.contDiff_inverseCoeff`: the inverse matrix of a smooth field is smooth.
* `HodgeRiemann.Form.star_pullback`: the star is natural under complex linear isomorphisms.
-/

open Finset
open scoped Matrix ContDiff

noncomputable section

namespace HodgeRiemann

namespace Form

variable {d e l : ℕ}

/-- The coefficient of degree zero of a product with a covector. -/
@[simp]
theorem coordForm_mul_apply_empty (a : Coord d) (f : Form d) : (coordForm a * f) ∅ = 0 := by
  rw [coordForm_mul_eq_wedgeOne]
  rfl

/-- Pullback fixes the coefficient of degree zero. -/
@[simp]
theorem pullback_apply_empty (g : (Fin d → ℂ) →ₗ[ℝ] (Fin e → ℂ)) (f : Form e) :
    pullback g f ∅ = f ∅ := by
  have key : (⟨⟨fun h => pullback g h ∅, fun h h' => by simp [add_apply]⟩,
      fun r h => by simp [smul_apply]⟩ : Form e →ₗ[ℝ] ℝ) =
      ⟨⟨fun h => h ∅, fun h h' => add_apply h h' ∅⟩, fun r h => smul_apply r h ∅⟩ := by
    refine linearMap_ext ?_ fun a h _ => ?_
    · change pullback g 1 ∅ = (1 : Form e) ∅
      rw [map_one, ← monomial_empty, ← monomial_empty, monomial_apply, monomial_apply, if_pos rfl,
        if_pos rfl]
    · simp [pullback_coordForm, sum_mul, sum_apply, smul_apply]
  exact LinearMap.congr_fun key f

/-! ### The matrix of a form of degree two -/

/-- Half the value of the part of degree two on two coordinate fields. -/
def twoCoeff (w : Form d) (a b : Coord d) : ℝ :=
  (contract b (contract a w)) ∅ / 2

theorem twoCoeff_antisymm (w : Form d) (a b : Coord d) : twoCoeff w b a = -twoCoeff w a b := by
  have h : (contract a (contract b w)) ∅ + (contract b (contract a w)) ∅ = 0 :=
    congrFun (LinearMap.congr_fun (Coord.contract_mul_contract (R := ℝ) a b) w) ∅
  simp only [twoCoeff]
  linarith

theorem twoCoeff_self (w : Form d) (a : Coord d) : twoCoeff w a a = 0 := by
  linarith [twoCoeff_antisymm w a a]

theorem twoCoeff_of_lt (w : Form d) {a b : Coord d} (h : a < b) :
    twoCoeff w a b = w {a, b} / 2 := by
  have h1 : ∀ g : Form d, contract b g ∅ = g {b} := fun g => by
    change (if b ∈ (∅ : Finset (Coord d)) then (0 : ℝ) else
      Coord.placeSign b ∅ • g (insert b ∅)) = _
    simp [Coord.placeSign]
  have h2 : contract a w {b} = w {a, b} := by
    change (if a ∈ ({b} : Finset (Coord d)) then (0 : ℝ) else
      Coord.placeSign a {b} • w (insert a {b})) = _
    simp [Coord.placeSign, filter_singleton, h.not_gt, h.ne]
  rw [twoCoeff, h1, h2]

/-- A form of degree two is the sum of the products of covectors weighted by its matrix. -/
theorem sum_twoCoeff {w : Form d} (hw : w ∈ gr d 2) :
    (∑ a, ∑ b, twoCoeff w a b • (coordForm a * coordForm b)) = w := by
  have hsplit : ∀ a b, twoCoeff w a b • (coordForm a * coordForm b) =
      (if a < b then (w {a, b} / 2) • (coordForm a * coordForm b) else 0) +
        if b < a then (w {b, a} / 2) • (coordForm b * coordForm a) else 0 := by
    intro a b
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, h.not_gt, twoCoeff_of_lt w h]
    · simp [twoCoeff_self]
    · rw [twoCoeff_antisymm w b a, twoCoeff_of_lt w h, if_neg h.not_gt, if_pos h, zero_add,
        coordForm_mul_coordForm, neg_smul, smul_neg, neg_neg]
  simp only [hsplit, sum_add_distrib]
  rw [sum_comm (f := fun a b => if b < a then (w {b, a} / 2) • _ else 0), ← sum_add_distrib]
  conv_rhs => rw [← sum_pairs hw]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [← add_smul, add_halves]
  · rw [add_zero]

/-- The wedge with the matrix of a form of degree two is the product with the form. -/
theorem quadWedge_twoCoeff {w : Form d} (hw : w ∈ gr d 2) (f : Form d) :
    Coord.quadWedge (twoCoeff w) f = w * f := by
  conv_rhs => rw [← sum_twoCoeff hw]
  have h : ∀ f : Finset (Coord d) → ℝ, Coord.quadWedge (twoCoeff w) f =
      ∑ a, ∑ b, twoCoeff w a b • Coord.wedgeOne ℝ a (Coord.wedgeOne ℝ b f) := fun f => by
    simp only [Coord.quadWedge, LinearMap.sum_apply, Module.End.mul_apply]
    rfl
  refine (h f).trans ?_
  simp only [sum_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [smul_mul_assoc, mul_assoc, coordForm_mul_eq_wedgeOne, coordForm_mul_eq_wedgeOne]
  rfl

/-- The matrix of a real linear map in the coordinates. -/
def coordMatrix (g : (Fin d → ℂ) →ₗ[ℝ] (Fin e → ℂ)) : Matrix (Coord e) (Coord d) ℝ :=
  Matrix.of fun b a => coordFun b (g (coordVec a))

theorem coordMatrix_comp (g : (Fin e → ℂ) →ₗ[ℝ] (Fin l → ℂ))
    (h : (Fin d → ℂ) →ₗ[ℝ] (Fin e → ℂ)) :
    coordMatrix (g ∘ₗ h) = coordMatrix g * coordMatrix h := by
  ext c a
  conv_lhs => simp only [coordMatrix, Matrix.of_apply, LinearMap.comp_apply]
  rw [← sum_coordFun (h (coordVec a))]
  simp [coordMatrix, Matrix.mul_apply, mul_comm]

theorem coordMatrix_id :
    coordMatrix (LinearMap.id : (Fin d → ℂ) →ₗ[ℝ] Fin d → ℂ) = 1 := by
  ext b a
  simp [coordMatrix, coordFun_coordVec, Matrix.one_apply]

/-- The matrix of a form of degree two. -/
def twoMatrix (w : Form d) : Matrix (Coord d) (Coord d) ℝ :=
  Matrix.of (twoCoeff w)

theorem twoMatrix_transpose (w : Form d) : (twoMatrix w)ᵀ = -twoMatrix w :=
  Matrix.ext fun a b => twoCoeff_antisymm w a b

/-- Pullback acts on the matrix by congruence. -/
theorem twoMatrix_pullback (g : (Fin d → ℂ) →ₗ[ℝ] (Fin e → ℂ)) (w : Form e) :
    twoMatrix (pullback g w) = (coordMatrix g)ᵀ * twoMatrix w * coordMatrix g := by
  ext a b
  simp only [twoMatrix, Matrix.of_apply, twoCoeff, contract_pullback, map_sum, map_smul, sum_apply,
    smul_apply, pullback_apply_empty, sum_div, Matrix.mul_apply, Matrix.transpose_apply,
    sum_mul, mul_sum, coordMatrix]
  rw [sum_comm (γ := Coord e)]
  exact sum_congr rfl fun c _ => sum_congr rfl fun x _ => by ring

/-- Positivity on the complex lines makes the matrix of a form of degree two invertible. -/
theorem isUnit_twoMatrix {w : Form d}
    (hpos : ∀ v : Fin d → ℂ, v ≠ 0 → 0 < top 1 (pullback
      ((LinearMap.toSpanSingleton ℂ (Fin d → ℂ) v ∘ₗ
        LinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).restrictScalars ℝ) w)) :
    IsUnit (twoMatrix w) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (twoMatrix w).mulVecLin).2 fun x hx => ?_
  rw [Matrix.mulVecLin_apply] at hx
  by_contra hx0
  set v : Fin d → ℂ := ∑ a, x a • coordVec a with hv
  have hcoord : ∀ a, coordFun a v = x a := fun a => by simp [hv, coordFun_coordVec]
  have hv0 : v ≠ 0 := fun h => hx0 (funext fun a => by simp [← hcoord a, h])
  set g := (LinearMap.toSpanSingleton ℂ (Fin d → ℂ) v ∘ₗ
    LinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).restrictScalars ℝ with hg
  have hlt : (toLex (0, 0) : Coord 1) < toLex (0, 1) := by decide
  have huniv : (univ : Finset (Coord 1)) = {toLex (0, 0), toLex (0, 1)} := by decide
  have hcol : ∀ a, coordMatrix g a (toLex (0, 0)) = x a := fun a => by
    simp [coordMatrix, hg, coordVec, hcoord]
  have h := congrFun (congrFun (twoMatrix_pullback g w) (toLex (0, 1))) (toLex (0, 0))
  have hzero : ((coordMatrix g)ᵀ * twoMatrix w * coordMatrix g) (toLex (0, 1)) (toLex (0, 0)) =
      0 := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine sum_eq_zero fun c _ => mul_eq_zero_of_right _ ?_
    have := congrFun hx c
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hcol] using this
  rw [hzero, twoMatrix, Matrix.of_apply, twoCoeff_antisymm, twoCoeff_of_lt _ hlt, ← huniv] at h
  have ht := hpos v hv0
  change 0 < pullback g w univ at ht
  linarith

/-! ### The contraction, the star and its inverse -/

/-- A quarter of the inverse matrix of a form of degree two, and zero if there is none. -/
def inverseCoeff (w : Form d) (a b : Coord d) : ℝ :=
  (twoMatrix w)⁻¹ a b / 4

theorem inverseCoeff_antisymm (w : Form d) (a b : Coord d) :
    inverseCoeff w b a = -inverseCoeff w a b := by
  have h : ((twoMatrix w)⁻¹)ᵀ = -(twoMatrix w)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, twoMatrix_transpose]
    by_cases hu : IsUnit (twoMatrix w).det
    · exact Matrix.inv_eq_left_inv (by rw [neg_mul_neg, Matrix.nonsing_inv_mul _ hu])
    · rw [Matrix.nonsing_inv_apply_not_isUnit _ hu, neg_zero,
        Matrix.nonsing_inv_apply_not_isUnit]
      rwa [← twoMatrix_transpose, Matrix.det_transpose]
  have := congrFun (congrFun h a) b
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
  rw [inverseCoeff, inverseCoeff, this, neg_div]

theorem twoCoeff_mul_inverseCoeff {w : Form d} (hu : IsUnit (twoMatrix w)) (a b : Coord d) :
    ∑ c, twoCoeff w a c * inverseCoeff w c b = if a = b then 1 / 4 else 0 := by
  have h := congrFun (congrFun
    (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)) a) b
  simp only [Matrix.mul_apply, Matrix.one_apply, twoMatrix, Matrix.of_apply] at h
  simp only [inverseCoeff, twoMatrix, ← mul_div_assoc, ← sum_div, h, ite_div, zero_div]

theorem inverseCoeff_mul_twoCoeff {w : Form d} (hu : IsUnit (twoMatrix w)) (a b : Coord d) :
    ∑ c, inverseCoeff w a c * twoCoeff w c b = if a = b then 1 / 4 else 0 := by
  have h := congrFun (congrFun
    (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)) a) b
  simp only [Matrix.mul_apply, Matrix.one_apply, twoMatrix, Matrix.of_apply] at h
  simp only [inverseCoeff, twoMatrix, div_mul_eq_mul_div, ← sum_div, h, ite_div, zero_div]

/-- The double contraction of a form of degree two. -/
def lambda (w : Form d) : Form d →ₗ[ℝ] Form d :=
  Coord.quadContract (inverseCoeff w)

theorem lambda_apply (w f : Form d) :
    lambda w f = ∑ a, ∑ b, inverseCoeff w a b • contract a (contract b f) := by
  have h : ∀ f : Finset (Coord d) → ℝ, Coord.quadContract (inverseCoeff w) f =
      ∑ a, ∑ b, inverseCoeff w a b • Coord.contract ℝ a (Coord.contract ℝ b f) := fun f => by
    simp only [Coord.quadContract, LinearMap.sum_apply, Module.End.mul_apply]
    rfl
  exact h f

/-- The contraction is natural under isomorphisms. -/
theorem lambda_pullback {g h : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ)} (hgh : g ∘ₗ h = LinearMap.id)
    (w f : Form d) : lambda (pullback g w) (pullback g f) = pullback g (lambda w f) := by
  set G := coordMatrix g with hG
  have hGH : G * coordMatrix h = 1 := by rw [hG, ← coordMatrix_comp, hgh, coordMatrix_id]
  have hHG : coordMatrix h * G = 1 := mul_eq_one_comm.1 hGH
  have key : G * (twoMatrix (pullback g w))⁻¹ * Gᵀ = (twoMatrix w)⁻¹ := by
    rw [twoMatrix_pullback, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hHG,
      ← Matrix.transpose_nonsing_inv, Matrix.inv_eq_left_inv hHG]
    simp only [← Matrix.mul_assoc, hGH, Matrix.one_mul]
    rw [Matrix.mul_assoc _ _ Gᵀ, ← Matrix.transpose_mul, hGH, Matrix.transpose_one, Matrix.mul_one]
  have hk : ∀ x y, inverseCoeff w x y =
      ∑ a, ∑ b, inverseCoeff (pullback g w) a b * G x a * G y b := fun x y => by
    rw [inverseCoeff, ← key]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul, sum_div, inverseCoeff]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  simp only [lambda_apply, map_sum, map_smul, contract_pullback, smul_sum, smul_smul]
  simp only [hk, sum_smul]
  have h3 : ∀ F : Coord d → Coord d → Coord d → Form d,
      ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c :=
    fun F => (sum_congr rfl fun a _ => sum_comm).trans sum_comm
  rw [h3]
  refine (sum_congr rfl fun c _ => h3 _).trans (sum_comm.trans ?_)
  exact sum_congr rfl fun e _ => sum_congr rfl fun c _ => sum_congr rfl fun a _ =>
    sum_congr rfl fun b _ => by
      congr 1
      simp only [hG, coordMatrix, Matrix.of_apply]
      ring

/-- The reflection of the wedge and the contraction of a form of degree two. -/
def reflection (w : Form d) : Form d →ₗ[ℝ] Form d :=
  Coord.reflection (twoCoeff w) (inverseCoeff w)

/-- The reflection is natural under isomorphisms. -/
theorem reflection_pullback {g h : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ)} (hgh : g ∘ₗ h = LinearMap.id)
    {w : Form d} (hw : w ∈ gr d 2) (f : Form d) :
    reflection (pullback g w) (pullback g f) = pullback g (reflection w f) := by
  have hL := Coord.intertwine_exp (G := (pullback g).toLinearMap)
    (X := Coord.quadWedge (twoCoeff w)) (Y := Coord.quadWedge (twoCoeff (pullback g w)))
    (fun f => by
      exact ((congrArg (pullback g) (quadWedge_twoCoeff hw f)).trans (map_mul _ _ _)).trans
        (quadWedge_twoCoeff (pullback_mem_gr g hw) _).symm)
    (Coord.quadWedge_pow_eq_zero _) (Coord.quadWedge_pow_eq_zero _)
  have hΛ := Coord.intertwine_exp (G := (pullback g).toLinearMap)
    (X := -Coord.quadContract (inverseCoeff w))
    (Y := -Coord.quadContract (inverseCoeff (pullback g w)))
    (fun f => by
      exact (map_neg (pullback g) _).trans (congrArg Neg.neg (lambda_pullback hgh w f).symm))
    (Coord.neg_pow_eq_zero (Coord.quadContract_pow_eq_zero _))
    (Coord.neg_pow_eq_zero (Coord.quadContract_pow_eq_zero _))
  exact (((hL _).trans (congrArg _ ((hΛ _).trans (congrArg _ (hL f)))))).symm

/-- The star of a form of degree two. -/
def star (w : Form d) : Form d →ₗ[ℝ] Form d :=
  reflection w ∘ₗ (J d).toLinearMap

theorem star_apply (w f : Form d) : star w f = reflection w (J d f) := rfl

/-- The star is natural under complex linear isomorphisms. -/
theorem star_pullback {g h : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)} (hgh : g ∘ₗ h = LinearMap.id)
    {w : Form d} (hw : w ∈ gr d 2) (f : Form d) :
    star (pullback (g.restrictScalars ℝ) w) (pullback (g.restrictScalars ℝ) f) =
      pullback (g.restrictScalars ℝ) (star w f) := by
  rw [star_apply, star_apply, J_pullback, reflection_pullback (h := h.restrictScalars ℝ) ?_ hw]
  rw [← LinearMap.restrictScalars_comp, hgh]
  rfl

/-- Pullback along multiplication by `-i`, the inverse of `J`. -/
def Jinv (d : ℕ) : Form d →ₐ[ℝ] Form d :=
  pullback ((-Complex.I • LinearMap.id : (Fin d → ℂ) →ₗ[ℂ] Fin d → ℂ).restrictScalars ℝ)

@[simp]
theorem Jinv_J (f : Form d) : Jinv d (J d f) = f := by
  rw [Jinv, J, ← AlgHom.comp_apply, ← pullback_comp]
  refine (congrArg (fun g => pullback g f) (?_ : _ = LinearMap.id)).trans
    (AlgHom.congr_fun pullback_id f)
  exact LinearMap.ext fun v => by simp [smul_smul]

@[simp]
theorem J_Jinv (f : Form d) : J d (Jinv d f) = f := by
  rw [Jinv, J, ← AlgHom.comp_apply, ← pullback_comp]
  refine (congrArg (fun g => pullback g f) (?_ : _ = LinearMap.id)).trans
    (AlgHom.congr_fun pullback_id f)
  exact LinearMap.ext fun v => by simp [smul_smul]

/-- The inverse of the star of a form of degree two. -/
def starInv (w : Form d) : Form d →ₗ[ℝ] Form d :=
  (Jinv d).toLinearMap ∘ₗ
    Coord.reflection (fun a b => -twoCoeff w a b) (fun a b => -inverseCoeff w a b)

theorem reflection_mul_reflection_neg (w : Form d) :
    Coord.reflection (twoCoeff w) (inverseCoeff w) *
        Coord.reflection (fun a b => -twoCoeff w a b) (fun a b => -inverseCoeff w a b) = 1 ∧
      Coord.reflection (fun a b => -twoCoeff w a b) (fun a b => -inverseCoeff w a b) *
        Coord.reflection (twoCoeff w) (inverseCoeff w) = 1 := by
  have hn : ∀ A : Coord d → Coord d → ℝ,
      Coord.quadWedge (fun a b => -A a b) = -Coord.quadWedge A := fun A => by
    rw [eq_neg_iff_add_eq_zero]
    simp only [Coord.quadWedge, ← sum_add_distrib, ← add_mul, ← map_add, neg_add_cancel, map_zero,
      zero_mul, sum_const_zero]
  have hn' : ∀ P : Coord d → Coord d → ℝ,
      Coord.quadContract (fun a b => -P a b) = -Coord.quadContract P := fun P => by
    rw [eq_neg_iff_add_eq_zero]
    simp only [Coord.quadContract, ← sum_add_distrib, ← add_mul, ← map_add, neg_add_cancel,
      map_zero, zero_mul, sum_const_zero]
  simp only [Coord.reflection, hn, hn', neg_neg]
  have hL := Coord.isNilpotent_quadWedge (twoCoeff w)
  have hΛ := Coord.isNilpotent_quadContract (inverseCoeff w)
  constructor <;>
    simp only [mul_assoc] <;>
    simp only [IsNilpotent.exp_mul_exp_neg_self, IsNilpotent.exp_neg_mul_exp_self, hL, hΛ,
      ← mul_assoc, one_mul]

@[simp]
theorem starInv_star (w f : Form d) : starInv w (star w f) = f :=
  (congrArg (Jinv d) (LinearMap.congr_fun (reflection_mul_reflection_neg w).2 (J d f))).trans
    (Jinv_J f)

/-! ### Smoothness -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : E → Form d} {g : E → Form d}

/-- A linear map applied to a smooth field is smooth. -/
theorem contDiff_linearMap_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : Form d →ₗ[ℝ] F) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun z => T (g z) :=
  (LinearMap.toContinuousLinearMap T).contDiff.comp hg

theorem contDiff_twoCoeff (hw : ContDiff ℝ ∞ w) (a b : Coord d) :
    ContDiff ℝ ∞ fun z => twoCoeff (w z) a b :=
  ((coeffCLM ∅).contDiff.comp
    (contDiff_linearMap_apply (contract b ∘ₗ contract a) hw)).div_const 2

theorem contDiff_det {n : Type*} [Fintype n] [DecidableEq n] {M : E → Matrix n n ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ fun z => M z i j) : ContDiff ℝ ∞ fun z => (M z).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun a _ => hM _ _)

theorem contDiff_inverseCoeff (hw : ContDiff ℝ ∞ w) (hu : ∀ z, IsUnit (twoMatrix (w z)))
    (a b : Coord d) : ContDiff ℝ ∞ fun z => inverseCoeff (w z) a b := by
  have hadj : ContDiff ℝ ∞ fun z => (twoMatrix (w z)).adjugate a b := by
    simp only [Matrix.adjugate_apply]
    refine contDiff_det fun i j => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    exacts [contDiff_const, contDiff_twoCoeff hw i j]
  simp only [inverseCoeff, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact (((contDiff_det fun i j => contDiff_twoCoeff hw i j).inv fun z =>
    ((Matrix.isUnit_iff_isUnit_det _).1 (hu z)).ne_zero).mul hadj).div_const 4

end Smooth

end Form

end HodgeRiemann
