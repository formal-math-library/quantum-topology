/-
Gradings by the integers from coactions of the ring of Laurent polynomials.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Algebra.DirectSum.Module

/-!
# Coactions of the multiplicative group

An algebra map `ρ : R → R[T;T⁻¹]` which is counital and coassociative is the same as a grading of
`R` by the integers: the piece of degree `d` consists of the `r` with `ρ r = r T ^ d`.

## Main definitions and results

* `LaurentCoaction.IsCoaction`, `LaurentCoaction.piece`
* `LaurentCoaction.gradedAlgebra`: the grading of a coaction.
* `LaurentCoaction.isCoaction_of_comp_eq`: coassociativity as an equality of two maps.
-/

noncomputable section

open LaurentPolynomial

namespace LaurentCoaction

variable {k R R' : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

/-- The unit `T`. -/
def unitT (R : Type*) [CommRing R] : (R[T;T⁻¹])ˣ := (isUnit_T 1).unit

/-- Its underlying element. -/
theorem coe_unitT : (unitT R : R[T;T⁻¹]) = T 1 := (isUnit_T 1).unit_spec

/-- Its integral powers. -/
theorem coe_unitT_zpow (d : ℤ) : ((unitT R ^ d : (R[T;T⁻¹])ˣ) : R[T;T⁻¹]) = T d := by
  induction d using Int.induction_on with
  | zero => simp [T_zero]
  | succ d ih => rw [zpow_add, zpow_one, Units.val_mul, ih, coe_unitT, ← T_add]
  | pred d ih =>
    have h : ((unitT R)⁻¹ : (R[T;T⁻¹])ˣ) = (T (-1) : R[T;T⁻¹]) :=
      Units.inv_eq_of_mul_eq_one_right (by rw [coe_unitT, ← T_add, add_neg_cancel, T_zero])
    rw [zpow_sub_one, Units.val_mul, ih, h, ← T_add, sub_eq_add_neg]

/-- The coefficients of `r T ^ d`. -/
theorem coeff_C_mul_T (r : R) (d e : ℤ) :
    (C r * T d).coeff e = if e = d then r else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [eq_comm]

/-- Applying a ring map `g` to the coefficients and keeping the variable. -/
theorem coeff_eval₂_C_comp (g : R →+* R') (f : R[T;T⁻¹]) (d : ℤ) :
    (eval₂ (C.comp g) (unitT R') f).coeff d = g (f.coeff d) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n a =>
    rw [eval₂_C_mul_T, coe_unitT_zpow, RingHom.comp_apply, coeff_C_mul_T, coeff_C_mul_T]
    split_ifs <;> simp

/-- Substituting `T U` for `T`, the coefficient at `U ^ d` is the term of degree `d`. -/
theorem coeff_eval₂_diagonal (f : R[T;T⁻¹]) (d : ℤ) :
    (eval₂ (C.comp C) (Units.map (C : R[T;T⁻¹] →+* _) (unitT R) * unitT R[T;T⁻¹]) f).coeff d =
      C (f.coeff d) * T d := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_mul]
  | C_mul_T n a =>
    rw [eval₂_C_mul_T, (Commute.all _ (unitT R[T;T⁻¹])).mul_zpow, Units.val_mul, ← map_zpow, Units.coe_map, coe_unitT_zpow,
      coe_unitT_zpow, RingHom.comp_apply, coeff_C_mul_T, ← mul_assoc]
    show (C (C a) * C (T n : R[T;T⁻¹]) * T n).coeff d = _
    rw [← map_mul, coeff_C_mul_T]
    split_ifs with h
    · rw [h]
    · simp

variable (ρ : R →ₐ[k] R[T;T⁻¹])

/-- A coaction of the multiplicative group: the components of each element add up to it and are
homogeneous. -/
def IsCoaction : Prop :=
  (∀ r, eval₂ (RingHom.id R) 1 (ρ r) = r) ∧
    ∀ r d, ρ ((ρ r).coeff d) = C ((ρ r).coeff d) * T d

/-- The piece of degree `d`. -/
def piece (d : ℤ) : Submodule k R where
  carrier := {r | ρ r = C r * T d}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, map_add, add_mul]
  zero_mem' := by simp
  smul_mem' a r hr := by
    simp only [Set.mem_ofPred_eq] at hr ⊢
    rw [map_smul, hr, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    rfl

/-- Membership in a piece. -/
theorem mem_piece {d : ℤ} {r : R} : r ∈ piece ρ d ↔ ρ r = C r * T d :=
  Iff.rfl

variable {ρ}

/-- Coassociativity as an equality of two maps into Laurent polynomials in two variables. -/
theorem isCoaction_of_comp_eq (h₁ : ∀ r, eval₂ (RingHom.id R) 1 (ρ r) = r)
    (h₂ : ∀ r, eval₂ (C.comp ρ.toRingHom) (unitT R[T;T⁻¹]) (ρ r) =
      eval₂ (C.comp C) (Units.map (C : R[T;T⁻¹] →+* _) (unitT R) * unitT R[T;T⁻¹]) (ρ r)) :
    IsCoaction ρ :=
  ⟨h₁, fun r d => by
    rw [← coeff_eval₂_diagonal, ← h₂, coeff_eval₂_C_comp]
    rfl⟩

/-- The pieces multiply. -/
instance gradedMonoid : SetLike.GradedMonoid (piece ρ) where
  one_mem := by rw [mem_piece, map_one, map_one, one_mul, T_zero]
  mul_mem i j a b ha hb := by
    rw [mem_piece] at *
    rw [map_mul, ha, hb, map_mul, T_add]
    ring

/-- The components lie in the pieces. -/
theorem coeff_mem_piece (h : IsCoaction ρ) (r : R) (d : ℤ) : (ρ r).coeff d ∈ piece ρ d :=
  h.2 r d

/-- The pieces span. -/
theorem iSup_piece (h : IsCoaction ρ) : ⨆ d, piece ρ d = ⊤ := by
  refine eq_top_iff.2 fun r _ => ?_
  have hsum : ∀ f : R[T;T⁻¹], (∀ d, f.coeff d ∈ piece ρ d) →
      eval₂ (RingHom.id R) 1 f ∈ ⨆ d, piece ρ d := fun f hf => by
    rw [← AddMonoidAlgebra.sum_coeff_single f]
    rw [Finsupp.sum, map_sum]
    refine sum_mem fun d _ => ?_
    rw [single_eq_C_mul_T, eval₂_C_mul_T, one_zpow, Units.val_one, mul_one]
    exact Submodule.mem_iSup_of_mem d (hf d)
  exact h.1 r ▸ hsum _ (coeff_mem_piece h r)

/-- The pieces are independent. -/
theorem iSupIndep_piece : iSupIndep (piece ρ) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv h0 d hd
  have h1 := congrArg (fun f => (ρ f).coeff d) h0
  simp only [map_sum, map_zero, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
  rw [Finset.sum_eq_single d (fun e he hed => ?_) (fun h => absurd hd h), hv d hd,
    coeff_C_mul_T, if_pos rfl] at h1
  · exact h1
  · rw [hv e he, coeff_C_mul_T, if_neg hed.symm]

/-- A coaction is a grading. -/
theorem isInternal_piece (h : IsCoaction ρ) : DirectSum.IsInternal (piece ρ) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨iSupIndep_piece, iSup_piece h⟩

/-- The grading of a coaction. -/
@[reducible]
def gradedAlgebra (h : IsCoaction ρ) : GradedAlgebra (piece ρ) :=
  { gradedMonoid, (isInternal_piece h).chooseDecomposition with }

/-- An equivariant map respects the pieces. -/
theorem map_mem_piece {ρ' : R' →ₐ[k] R'[T;T⁻¹]} (φ : R →ₐ[k] R')
    (hφ : ∀ r, ρ' (φ r) = eval₂ (C.comp φ.toRingHom) (unitT R') (ρ r)) {r : R} {d : ℤ}
    (hr : r ∈ piece ρ d) : φ r ∈ piece ρ' d := by
  rw [mem_piece] at *
  rw [hφ, hr, eval₂_C_mul_T, coe_unitT_zpow]
  rfl

end LaurentCoaction
