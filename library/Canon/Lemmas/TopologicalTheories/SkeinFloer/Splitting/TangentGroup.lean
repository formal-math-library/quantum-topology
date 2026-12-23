/-
Tangent vectors of the representations of a free group, as dual number points.
-/
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.Basic

/-!
# The Jacobian of a change of free basis is constant

A point of `SL₂(R[ε])` is a point of `SL₂(R)` with a right logarithmic derivative in `R³`.  The
values of the words of a new basis then depend linearly on those of the old one, and the
determinant is invertible for every ring `R`.  Over `R = ℂ[t]` invertible means constant, so on
`SL₂(ℂ)^g` the determinant is invariant under all transvections and is constant.

## Main results

* `FarTopology.SkeinFloer.exists_basisJacobian_eq`: the determinant is a non-zero constant.
-/

open Matrix Module TrivSqZeroExt
open scoped MatrixGroups DualNumber

noncomputable section

namespace FarTopology.SkeinFloer

variable {R S : Type*} [CommRing R] [CommRing S] {κ : Type*}

/-- The traceless matrix with coordinates `00`, `01`, `10`. -/
def tracelessOf (a : Fin 3 → R) : Matrix (Fin 2) (Fin 2) R :=
  !![a 0, a 1; a 2, -a 0]

/-- The `00` entry is the first coordinate. -/
@[simp]
theorem tracelessOf_zero_zero (a : Fin 3 → R) : tracelessOf a 0 0 = a 0 := rfl

/-- The `01` entry is the second coordinate. -/
@[simp]
theorem tracelessOf_zero_one (a : Fin 3 → R) : tracelessOf a 0 1 = a 1 := rfl

/-- The `10` entry is the third coordinate. -/
@[simp]
theorem tracelessOf_one_zero (a : Fin 3 → R) : tracelessOf a 1 0 = a 2 := rfl

/-- The trace vanishes, so the `11` entry is minus the first coordinate. -/
@[simp]
theorem tracelessOf_one_one (a : Fin 3 → R) : tracelessOf a 1 1 = -a 0 := rfl

/-- The coordinates `00`, `01`, `10` of a matrix. -/
def coordsOf (X : Matrix (Fin 2) (Fin 2) R) : Fin 3 → R :=
  ![X 0 0, X 0 1, X 1 0]

/-- The value of a dual number point. -/
def dualBase : SL(2, R[ε]) →* SL(2, R) :=
  SpecialLinearGroup.map (fstHom R R R).toRingHom

/-- The right logarithmic derivative of a dual number point. -/
def dualLog (Z : SL(2, R[ε])) : Fin 3 → R :=
  coordsOf (Z.1.map snd * (dualBase Z).1.adjugate)

/-- The dual number point with a given value and logarithmic derivative. -/
def dualPoint (y : SL(2, R)) (a : Fin 3 → R) : SL(2, R[ε]) :=
  ⟨y.1.map inl + (tracelessOf a * y.1).map inr, by
    have h := y.2
    rw [det_fin_two] at h ⊢
    refine TrivSqZeroExt.ext ?_ ?_
    · simpa using h
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring⟩

/-- The entries of a dual number point have as constant parts those of its value. -/
@[simp]
theorem fst_dualPoint (y : SL(2, R)) (a : Fin 3 → R) (r c : Fin 2) :
    fst ((dualPoint y a).1 r c) = y.1 r c := by
  simp [dualPoint]

/-- The first order parts of a dual number point are its logarithmic derivative times its
value. -/
@[simp]
theorem snd_dualPoint (y : SL(2, R)) (a : Fin 3 → R) (r c : Fin 2) :
    snd ((dualPoint y a).1 r c) = (tracelessOf a * y.1) r c := by
  simp [dualPoint]

/-- The value of a dual number point consists of the constant parts of its entries. -/
@[simp]
theorem dualBase_apply (Z : SL(2, R[ε])) (r c : Fin 2) :
    (dualBase Z).1 r c = fst (Z.1 r c) := rfl

/-- The value of the dual number point with a given value is that value. -/
@[simp]
theorem dualBase_dualPoint (y : SL(2, R)) (a : Fin 3 → R) : dualBase (dualPoint y a) = y := by
  ext r c
  simp

/-- The derivative of the determinant vanishes. -/
theorem snd_det_eq_zero (Z : SL(2, R[ε])) :
    fst (Z.1 0 0) * snd (Z.1 1 1) + snd (Z.1 0 0) * fst (Z.1 1 1) -
      (fst (Z.1 0 1) * snd (Z.1 1 0) + snd (Z.1 0 1) * fst (Z.1 1 0)) = 0 := by
  have h := congrArg snd ((det_fin_two Z.1).symm.trans Z.2)
  simpa using h

/-- A point is determined by its value and derivative. -/
theorem dualPoint_dualBase_dualLog (Z : SL(2, R[ε])) : dualPoint (dualBase Z) (dualLog Z) = Z := by
  have h := snd_det_eq_zero Z
  have hd := (dualBase Z).2
  rw [det_fin_two] at hd
  simp only [dualBase_apply] at hd
  ext r c
  · fin_cases r <;> fin_cases c <;> simp
  · fin_cases r <;> fin_cases c <;>
      simp [dualLog, coordsOf, Matrix.mul_apply, Fin.sum_univ_two,
        adjugate_fin_two]
    · linear_combination snd (Z.1 0 0) * hd
    · linear_combination snd (Z.1 0 1) * hd
    · linear_combination snd (Z.1 1 0) * hd - fst (Z.1 1 0) * h
    · linear_combination snd (Z.1 1 1) * hd - fst (Z.1 1 1) * h

/-- The logarithmic derivative of a point. -/
theorem dualLog_dualPoint (y : SL(2, R)) (a : Fin 3 → R) : dualLog (dualPoint y a) = a := by
  have hd := y.2
  rw [det_fin_two] at hd
  funext i
  fin_cases i <;>
    simp [dualLog, coordsOf, Matrix.mul_apply, Fin.sum_univ_two,
      adjugate_fin_two]
  · linear_combination a 0 * hd
  · linear_combination a 1 * hd
  · linear_combination a 2 * hd

/-- Conjugation of coordinates. -/
def conjCoords (y : SL(2, R)) : (Fin 3 → R) →ₗ[R] Fin 3 → R where
  toFun a := coordsOf (y.1 * tracelessOf a * y.1.adjugate)
  map_add' a b := by
    funext i
    fin_cases i <;>
      simp [coordsOf, Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two] <;> ring
  map_smul' t a := by
    funext i
    fin_cases i <;>
      simp [coordsOf, Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two] <;> ring

/-- Leibniz' rule. -/
theorem dualLog_mul (Z W : SL(2, R[ε])) :
    dualLog (Z * W) = dualLog Z + conjCoords (dualBase Z) (dualLog W) := by
  rw [← dualPoint_dualBase_dualLog Z, ← dualPoint_dualBase_dualLog W]
  have hd := (dualBase W).2
  have hd' := (dualBase Z).2
  rw [det_fin_two] at hd hd'
  generalize dualBase Z = y at *
  generalize dualBase W = z at *
  generalize dualLog Z = a
  generalize dualLog W = b
  simp only [dualLog_dualPoint, dualBase_dualPoint]
  rw [dualLog, map_mul, dualBase_dualPoint, dualBase_dualPoint, SpecialLinearGroup.coe_mul,
    SpecialLinearGroup.coe_mul, adjugate_mul_distrib]
  have hmap : ((dualPoint y a).1 * (dualPoint z b).1).map snd =
      y.1 * (tracelessOf b * z.1) + tracelessOf a * y.1 * z.1 := by
    ext r c
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hz : z.1 * z.1.adjugate = 1 := by rw [mul_adjugate, z.2, one_smul]
  have hy : y.1 * y.1.adjugate = 1 := by rw [mul_adjugate, y.2, one_smul]
  rw [hmap, Matrix.add_mul, Matrix.mul_assoc y.1, Matrix.mul_assoc (tracelessOf b),
    ← Matrix.mul_assoc z.1, hz, Matrix.one_mul, Matrix.mul_assoc (tracelessOf a * y.1),
    ← Matrix.mul_assoc z.1, hz, Matrix.one_mul, Matrix.mul_assoc (tracelessOf a), hy,
    Matrix.mul_one, add_comm, ← Matrix.mul_assoc]
  funext i
  fin_cases i <;> simp [coordsOf, conjCoords]

/-- The unit point has no derivative. -/
theorem dualLog_one : dualLog (1 : SL(2, R[ε])) = 0 := by
  funext i
  fin_cases i <;> simp [dualLog, coordsOf, Matrix.mul_apply]

/-- The derivative of an inverse. -/
theorem dualLog_inv (Z : SL(2, R[ε])) :
    dualLog Z⁻¹ = -conjCoords (dualBase Z)⁻¹ (dualLog Z) := by
  have h := dualLog_mul Z⁻¹ Z
  rw [inv_mul_cancel, dualLog_one, map_inv] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- A dual number point of the representations of the free group. -/
def dualLift (y : κ → SL(2, R)) (a : κ → Fin 3 → R) : FreeGroup κ →* SL(2, R[ε]) :=
  FreeGroup.lift fun i => dualPoint (y i) (a i)

/-- The value of a word at a dual number point is the word at the values of the letters. -/
@[simp]
theorem dualBase_dualLift (y : κ → SL(2, R)) (a : κ → Fin 3 → R) (u : FreeGroup κ) :
    dualBase (dualLift y a u) = FreeGroup.lift y u :=
  DFunLike.congr_fun (FreeGroup.ext_hom (dualBase.comp (dualLift y a)) (FreeGroup.lift y)
    fun i => by simp [dualLift]) u

/-- The logarithmic derivative of a word depends linearly on those of its letters. -/
theorem exists_linearMap_dualLift (y : κ → SL(2, R)) (u : FreeGroup κ) :
    ∃ L : (κ → Fin 3 → R) →ₗ[R] Fin 3 → R, ∀ a, dualLog (dualLift y a u) = L a := by
  induction u using FreeGroup.induction_on with
  | C1 => exact ⟨0, fun a => by simp [dualLog_one]⟩
  | of i => exact ⟨LinearMap.proj i, fun a => by simp [dualLift, dualLog_dualPoint]⟩
  | inv_of i _ =>
    exact ⟨-(conjCoords (y i)⁻¹ ∘ₗ LinearMap.proj i), fun a => by
      simp [dualLift, dualLog_inv, dualLog_dualPoint]⟩
  | mul u v hu hv =>
    obtain ⟨L, hL⟩ := hu
    obtain ⟨M, hM⟩ := hv
    exact ⟨L + conjCoords (FreeGroup.lift y u) ∘ₗ M, fun a => by
      simp [dualLog_mul, hL, hM]⟩

/-- The derivative of the values of a family of words. -/
def basisDeriv (φ : κ → FreeGroup κ) (y : κ → SL(2, R)) :
    (κ → Fin 3 → R) →ₗ[R] κ → Fin 3 → R :=
  LinearMap.pi fun j => (exists_linearMap_dualLift y (φ j)).choose

/-- The derivative sends the derivatives of the letters to those of the words. -/
theorem basisDeriv_apply (φ : κ → FreeGroup κ) (y : κ → SL(2, R)) (a : κ → Fin 3 → R) (j : κ) :
    basisDeriv φ y a j = dualLog (dualLift y a (φ j)) :=
  ((exists_linearMap_dualLift y (φ j)).choose_spec a).symm

variable [Fintype κ] [DecidableEq κ]

/-- The determinant of the derivative of the values of a family of words. -/
def basisJacobian (φ : κ → FreeGroup κ) (y : κ → SL(2, R)) : R :=
  (LinearMap.toMatrix ((Pi.basis fun _ : κ => Pi.basisFun R (Fin 3)).reindex
      (Equiv.sigmaEquivProd κ (Fin 3)))
    ((Pi.basis fun _ : κ => Pi.basisFun R (Fin 3)).reindex (Equiv.sigmaEquivProd κ (Fin 3)))
    (basisDeriv φ y)).det

/-- **The determinant is invertible** when the words have inverse words. -/
theorem isUnit_basisJacobian (φ ψ : κ → FreeGroup κ)
    (h : ∀ j, FreeGroup.lift φ (ψ j) = FreeGroup.of j) (y : κ → SL(2, R)) :
    IsUnit (basisJacobian φ y) := by
  set z : κ → SL(2, R) := fun j => FreeGroup.lift y (φ j) with hz
  have hhom : ∀ a, dualLift z (basisDeriv φ y a) = (dualLift y a).comp (FreeGroup.lift φ) :=
    fun a => FreeGroup.ext_hom _ _ fun j => by
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, dualLift, FreeGroup.lift_apply_of,
        basisDeriv_apply, hz]
      dsimp only
      rw [← dualBase_dualLift y a, dualPoint_dualBase_dualLog]
  have hcomp : basisDeriv ψ z ∘ₗ basisDeriv φ y = LinearMap.id := by
    refine LinearMap.ext fun a => funext fun j => ?_
    rw [LinearMap.comp_apply, LinearMap.id_apply, basisDeriv_apply, hhom, MonoidHom.comp_apply, h,
      dualLift, FreeGroup.lift_apply_of, dualLog_dualPoint]
  refine IsUnit.of_mul_eq_one_right (basisJacobian ψ z) ?_
  rw [basisJacobian, basisJacobian, ← det_mul, ← LinearMap.toMatrix_comp, hcomp,
    LinearMap.toMatrix_id, det_one]

/-- The map of dual numbers of a map of rings. -/
def dualMap (f : R →+* S) : R[ε] →+* S[ε] where
  toFun x := inl (f (fst x)) + inr (f (snd x))
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

/-- The determinant is natural in the ring. -/
theorem map_basisJacobian (f : R →+* S) (φ : κ → FreeGroup κ) (y : κ → SL(2, R)) :
    f (basisJacobian φ y) = basisJacobian φ fun i => SpecialLinearGroup.map f (y i) := by
  rw [basisJacobian, basisJacobian, RingHom.map_det]
  congr 1
  ext ⟨j, p⟩ ⟨i, q⟩
  set a : κ → Fin 3 → R := Pi.single i (Pi.single q 1) with ha
  have ha' : (Pi.single i (Pi.single q 1) : κ → Fin 3 → S) = fun l m => f (a l m) := by
    funext l m
    rcases eq_or_ne l i with rfl | hl <;> rcases eq_or_ne m q with rfl | hm <;> simp [a, *]
  have hhom : (SpecialLinearGroup.map (dualMap f)).comp (dualLift y a) =
      dualLift (fun l => SpecialLinearGroup.map f (y l))
        (Pi.single i (Pi.single q 1)) := by
    refine FreeGroup.ext_hom _ _ fun l => ?_
    rw [ha']
    ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [dualLift, dualMap, FreeGroup.lift_apply_of, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [RingHom.mapMatrix_apply, map_apply, LinearMap.toMatrix_apply,
    Basis.coe_reindex, Function.comp_apply, Basis.repr_reindex_apply, Pi.basis_apply,
    Pi.basis_repr, Equiv.sigmaEquivProd_symm_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    basisDeriv_apply, ← hhom, MonoidHom.comp_apply, ← ha]
  fin_cases p <;>
    simp [dualLog, coordsOf, dualMap, Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two,
      -dualBase_dualLift]

/-- **The Jacobian of a change of free basis is a non-zero constant.** -/
theorem exists_basisJacobian_eq (φ ψ : κ → FreeGroup κ)
    (h : ∀ j, FreeGroup.lift φ (ψ j) = FreeGroup.of j) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y : κ → SL(2, ℂ), basisJacobian φ y = c := by
  have hmove : ∀ (A : SL(2, ℂ)) (i : κ) (y : κ → SL(2, ℂ)),
      basisJacobian φ (Function.update y i (y i * A)) = basisJacobian φ y := by
    intro A
    induction A using SL2.transvection_induction with
    | htransvec p q hpq t =>
      intro i y
      let yX : κ → SL(2, Polynomial ℂ) :=
        Function.update (fun l => SpecialLinearGroup.map Polynomial.C (y l)) i
          (SpecialLinearGroup.map Polynomial.C (y i) *
            SpecialLinearGroup.transvection hpq Polynomial.X)
      obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.1 (isUnit_basisJacobian φ ψ h yX)
      have he : ∀ s : ℂ, (fun l => SpecialLinearGroup.map (Polynomial.evalRingHom s) (yX l)) =
          Function.update y i (y i * SpecialLinearGroup.transvection hpq s) := by
        intro s
        funext l
        rcases eq_or_ne l i with rfl | hl
        · have hT : SpecialLinearGroup.map (Polynomial.evalRingHom s)
              (SpecialLinearGroup.transvection hpq Polynomial.X) =
                SpecialLinearGroup.transvection hpq s := by
            ext a b
            fin_cases p <;> fin_cases q <;> first | exact absurd rfl hpq | skip
            all_goals
              fin_cases a <;> fin_cases b <;>
                simp [Matrix.SpecialLinearGroup.transvection_coe]
          have hC : SpecialLinearGroup.map (Polynomial.evalRingHom s)
              (SpecialLinearGroup.map Polynomial.C (y l)) = y l := by
            ext a b
            simp
          simp only [yX, Function.update_self, map_mul, hC, hT]
        · ext a b
          simp [yX, hl]
      have hval : ∀ s : ℂ, basisJacobian φ
          (Function.update y i (y i * SpecialLinearGroup.transvection hpq s)) = r := fun s => by
        rw [← he, ← map_basisJacobian, ← hr, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      rw [hval, ← hval 0, Matrix.SpecialLinearGroup.transvection_coeff_zero, mul_one,
        Function.update_eq_self]
    | hmul A B hA hB =>
      intro i y
      have e := hB i (Function.update y i (y i * A))
      rwa [Function.update_self, Function.update_idem, mul_assoc, hA i y] at e
  refine ⟨basisJacobian φ fun _ => 1, (isUnit_basisJacobian φ ψ h _).ne_zero, fun y => ?_⟩
  have hall : ∀ s : Finset κ,
      basisJacobian φ (fun l => if l ∈ s then y l else 1) = basisJacobian φ fun _ => 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [← ih, ← hmove (y i) i (fun l => if l ∈ s then y l else 1)]
      congr 1
      funext l
      rcases eq_or_ne l i with rfl | hl <;> simp [*]
  simpa using hall Finset.univ

end FarTopology.SkeinFloer
