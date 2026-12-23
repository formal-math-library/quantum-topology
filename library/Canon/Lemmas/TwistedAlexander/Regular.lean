import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Matrix.Notation
import Canon.Lemmas.TwistedAlexander.Laurent

/-!
# Twisted coefficients for a homomorphism to a group

Let `φ : π → ℤ` and `α : π → G` be homomorphisms of groups and `R` a commutative ring. The group
`π` acts on the free `R[t^{±1}]`-module with basis `G` by `g • (h ⊗ p) = α(g) h ⊗ t^{φ(g)} p`
(`TwistedAlexanderB.regularRep`). This module is the tensor product `R[t^{±1}] ⊗_R R[G]`
(`TwistedAlexanderB.tensorFinsuppEquiv`), and every action of `π` on the tensor product that is
given on pure tensors by `g • (p ⊗ v) = t^{φ(g)} p ⊗ α(g) v`, with `α(g)` acting on `R[G]` by left
multiplication, has the same homology (`TwistedAlexanderB.homologyEquivRegular`).

The elements of the kernel of `α` act on the free module as multiplication by powers of `t`
(`TwistedAlexanderB.regularRep_of_mem_ker`), and over a domain `R` an element `g` with `φ(g) ≠ 0`
fixes no non-zero vector (`TwistedAlexanderB.eq_zero_of_regularRep_eq_self`).
-/

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace TwistedAlexanderB

variable {π G : Type} [Group π] [Group G] (R : Type) [CommRing R]

/-- The action of `π` on the free `R[t^{±1}]`-module with basis `G` given by the homomorphisms
`φ : π → ℤ` and `α : π → G`: an element `g` of `π` sends the basis vector `h` with coefficient
`p` to the basis vector `α(g) h` with coefficient `t^{φ(g)} p`. -/
def regularRep (φ : π →* Multiplicative ℤ) (α : π →* G) :
    Representation R[T;T⁻¹] π (G →₀ R[T;T⁻¹]) where
  toFun g := (LaurentPolynomial.T (φ g).toAdd : R[T;T⁻¹]) •
    Finsupp.lmapDomain R[T;T⁻¹] R[T;T⁻¹] (α g * ·)
  map_one' := by
    ext h : 2
    simp [Finsupp.lmapDomain_apply]
  map_mul' g g' := by
    ext h : 2
    simp only [map_mul, toAdd_mul, Finsupp.lmapDomain_apply, LinearMap.coe_comp,
      Function.comp_apply, Finsupp.lsingle_apply, LinearMap.smul_apply, Finsupp.mapDomain_single,
      Finsupp.smul_single, smul_eq_mul, mul_one, Module.End.mul_apply, LaurentPolynomial.T_add,
      mul_assoc]

/-- The first homology of `π` with coefficients in the free `ℤ[t^{±1}]`-module with basis `G`
and the action `TwistedAlexanderB.regularRep`, a module over `ℤ[t^{±1}]`. -/
def regularModule (φ : π →* Multiplicative ℤ) (α : π →* G) : ModuleCat ℤ[T;T⁻¹] :=
  groupHomology (Rep.of (regularRep ℤ φ α)) 1

/-- The action on a basis vector: `g • (h ⊗ p) = α(g) h ⊗ t^{φ(g)} p`. -/
theorem regularRep_single (φ : π →* Multiplicative ℤ) (α : π →* G) (g : π) (h : G)
    (p : R[T;T⁻¹]) :
    regularRep R φ α g (Finsupp.single h p) =
      Finsupp.single (α g * h) (LaurentPolynomial.T (φ g).toAdd * p) := by
  simp [regularRep, Finsupp.lmapDomain_apply]

variable (X : Type)

/-- The tensor product `R[t^{±1}] ⊗_R R[X]` is the free `R[t^{±1}]`-module with basis `X`. -/
def tensorFinsuppEquiv : R[T;T⁻¹] ⊗[R] MonoidAlgebra R X ≃ₗ[R[T;T⁻¹]] (X →₀ R[T;T⁻¹]) :=
  open Classical in
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R[T;T⁻¹] R[T;T⁻¹])
    (MonoidAlgebra.coeffLinearEquiv R)) ≪≫ₗ
    TensorProduct.finsuppScalarRight R R[T;T⁻¹] R[T;T⁻¹] X

/-- The pure tensor of `p` and the basis vector `x` with coefficient `r` corresponds to the
basis vector `x` with coefficient `r p`. -/
theorem tensorFinsuppEquiv_tmul_single (p : R[T;T⁻¹]) (x : X) (r : R) :
    tensorFinsuppEquiv R X (p ⊗ₜ[R] MonoidAlgebra.single x r) = Finsupp.single x (r • p) := by
  classical
  ext y : 1
  simp [tensorFinsuppEquiv, Finsupp.single_apply]

variable {R} in
/-- Two linear maps out of `R[t^{±1}] ⊗_R R[X]` agree if they agree on the pure tensors of a
Laurent polynomial and a basis vector. -/
theorem tensor_monoidAlgebra_hom_ext {N : Type} [AddCommGroup N] [Module R[T;T⁻¹] N] {X : Type}
    {f f' : R[T;T⁻¹] ⊗[R] MonoidAlgebra R X →ₗ[R[T;T⁻¹]] N}
    (h : ∀ (p : R[T;T⁻¹]) (x : X), f (p ⊗ₜ[R] MonoidAlgebra.single x 1)
      = f' (p ⊗ₜ[R] MonoidAlgebra.single x 1)) : f = f' := by
  refine LinearMap.ext fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul p v =>
    induction v using MonoidAlgebra.induction_linear with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
    | add v w hv hw => rw [TensorProduct.tmul_add, map_add, map_add, hv, hw]
    | single x r =>
      have e : p ⊗ₜ[R] MonoidAlgebra.single x r
          = (r • p) ⊗ₜ[R] MonoidAlgebra.single x (1 : R) := by
        rw [TensorProduct.smul_tmul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [e, h]

variable {R} (φ : π →* Multiplicative ℤ) (α : π →* G)

/-- The homology of `π` with coefficients in `R[t^{±1}] ⊗_R R[G]`, for an action that is given
on pure tensors by `g • (p ⊗ v) = t^{φ(g)} p ⊗ α(g) v`, is the homology with coefficients in the
free `R[t^{±1}]`-module with basis `G` and the action `TwistedAlexanderB.regularRep`. -/
def homologyEquivRegular (ρ : Representation R[T;T⁻¹] π (R[T;T⁻¹] ⊗[R] MonoidAlgebra R G))
    (hρ : ∀ (g : π) (p : R[T;T⁻¹]) (v : MonoidAlgebra R G), ρ g (p ⊗ₜ[R] v) =
      (LaurentPolynomial.T (φ g).toAdd * p) ⊗ₜ[R] Representation.leftRegular R G (α g) v)
    (n : ℕ) :
    groupHomology (Rep.of ρ) n ≃ₗ[R[T;T⁻¹]] groupHomology (Rep.of (regularRep R φ α)) n :=
  (groupHomology.mapIso (A := Rep.of ρ) (B := Rep.of (regularRep R φ α)) (MulEquiv.refl π)
    (tensorFinsuppEquiv R G) (fun g => by
      apply tensor_monoidAlgebra_hom_ext
      intro p x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, MulEquiv.refl_apply]
      change tensorFinsuppEquiv R G (ρ g (p ⊗ₜ[R] MonoidAlgebra.single x 1)) = _
      rw [hρ, Representation.ofMulAction_single, tensorFinsuppEquiv_tmul_single,
        tensorFinsuppEquiv_tmul_single]
      change _ = regularRep R φ α g (Finsupp.single x ((1 : R) • p))
      rw [regularRep_single, one_smul, one_smul, smul_eq_mul]) n).toLinearEquiv

/-- The coefficient of `g • x` at `α(g) h` is `t^{φ(g)}` times the coefficient of `x` at `h`. -/
theorem regularRep_apply_mul (g : π) (x : G →₀ R[T;T⁻¹]) (h : G) :
    regularRep R φ α g x (α g * h) = LaurentPolynomial.T (φ g).toAdd * x h := by
  simp only [regularRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply,
    Finsupp.lmapDomain_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Finsupp.mapDomain_apply (mul_right_injective (α g))]

/-- The inverse of an element `g` acts by `(g⁻¹ • x)(h) = t^{-φ(g)} x(α(g) h)`. -/
theorem regularRep_inv_apply (g : π) (x : G →₀ R[T;T⁻¹]) (h : G) :
    regularRep R φ α g⁻¹ x h = LaurentPolynomial.T (-(φ g).toAdd) * x (α g * h) := by
  have h1 := regularRep_apply_mul φ α g⁻¹ x (α g * h)
  rwa [map_inv α, inv_mul_cancel_left, map_inv φ, toAdd_inv] at h1

/-- An element in the kernel of `α` acts as multiplication by `t^{φ(g)}`. -/
theorem regularRep_of_mem_ker (g : π) (hg : α g = 1) (x : G →₀ R[T;T⁻¹]) :
    regularRep R φ α g x = (LaurentPolynomial.T (φ g).toAdd : R[T;T⁻¹]) • x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, smul_add]
  | single h p => rw [regularRep_single, hg, one_mul, Finsupp.smul_single, smul_eq_mul]

/-- Over a domain, an element `g` with `φ(g) ≠ 0` fixes no non-zero vector. -/
theorem eq_zero_of_regularRep_eq_self [IsDomain R] (g : π) (hg : φ g ≠ 1) (x : G →₀ R[T;T⁻¹])
    (hx : regularRep R φ α g x = x) : x = 0 := by
  refine eq_zero_of_apply_mul_eq_T_mul x (α g) (n := (φ g).toAdd) ?_ fun b => ?_
  · intro h
    exact hg (toAdd_eq_zero.mp h)
  · rw [← regularRep_apply_mul, hx]

open LaurentPolynomial in
/-- The matrix of `1 - V + V²` in the coordinates of `ℤ[G][t^{±1}]`, `G` of order two, where
`V` is the action of the inverse of a generator of the trefoil group. -/
theorem zmodTwoCoordinates_trefoil
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1)
    (α : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →*
        Multiplicative (ZMod 2))
    (hα : ∀ i, α (PresentedGroup.of i) = Multiplicative.ofAdd 1)
    (x : Multiplicative (ZMod 2) →₀ ℤ[T;T⁻¹]) :
    zmodTwoCoordinates ((LinearMap.id - regularRep ℤ φ α (PresentedGroup.of 0)⁻¹ +
        regularRep ℤ φ α (PresentedGroup.of 0)⁻¹ ∘ₗ regularRep ℤ φ α (PresentedGroup.of 0)⁻¹ :
          (Multiplicative (ZMod 2) →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]]
            (Multiplicative (ZMod 2) →₀ ℤ[T;T⁻¹])) x)
      = (!![1 + T (-2), -T (-1); -T (-1), 1 + T (-2)] : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹]).mulVec
          (zmodTwoCoordinates x) := by
  have hV : ∀ (y : Multiplicative (ZMod 2) →₀ ℤ[T;T⁻¹]) (h : Multiplicative (ZMod 2)),
      regularRep ℤ φ α (PresentedGroup.of 0)⁻¹ y h = T (-1) * y (Multiplicative.ofAdd 1 * h) := by
    intro y h
    rw [regularRep_inv_apply, hφ, hα, toAdd_ofAdd]
  have hsq : ∀ h : Multiplicative (ZMod 2),
      Multiplicative.ofAdd (1 : ZMod 2) * (Multiplicative.ofAdd 1 * h) = h := by
    decide
  have h01 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (ZMod.finEquiv 2 0)
      = Multiplicative.ofAdd (ZMod.finEquiv 2 1) := by
    decide
  have h10 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (ZMod.finEquiv 2 1)
      = Multiplicative.ofAdd (ZMod.finEquiv 2 0) := by
    decide
  funext i
  rw [zmodTwoCoordinates_apply]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    Finsupp.add_apply, Finsupp.sub_apply, hV, hsq, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    zmodTwoCoordinates_apply]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, h01]
    rw [← mul_assoc, ← T_add]
    have h2 : (-1 : ℤ) + -1 = -2 := by norm_num
    rw [h2]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, h10]
    rw [← mul_assoc, ← T_add]
    have h2 : (-1 : ℤ) + -1 = -2 := by norm_num
    rw [h2]
    ring

end TwistedAlexanderB
