import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.CentralVariables
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.PolynomialExtension
import Mathlib.Algebra.Module.Rat

/-!
# Cohomology of forms with polynomial coefficients

Let a Lie–Rinehart ring `L` act on polynomials with coefficients in a flat connection `N`, in
variables with derivatives `c j`.  If the variables have dual central elements of `L` that kill `N`,
then finite generation of the cohomology of forms and exactness pass from `N` to the polynomials.
For one variable, finite generation passes from the polynomials to `N`.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Fibres.PolynomialExtension.constants`: the constant polynomials.
* `SatakeTheory.CoarseFunctor.Fibres.PolynomialExtension.isOntoOnForms_constants`: central elements.
* `SatakeTheory.CoarseFunctor.Fibres.PolynomialExtension.finite_homology`: one variable.
-/

universe u v w t

noncomputable section

open CategoryTheory ClassicalLanglands ClassicalLanglands.DeRhamForm

namespace SatakeTheory.CoarseFunctor.Fibres.PolynomialExtension

open Finsupp (single)

section Integral

variable {A L S : Type*} [CommRing A] [LieRing L] [Module A L] [CommRing S] [Module A S]
  [LieRingModule L S] {ι : Type*} (c : ι → oneCocycles A L S) (N : Type*) [AddCommGroup N]
  [Module ℚ N]

/-- Integration in one of the variables. -/
def integral (j : ι) : PolynomialExtension c N →+ PolynomialExtension c N :=
  Finsupp.liftAddHom fun m => (monomial c (m + single j 1)).comp
    (DistribSMul.toAddMonoidHom N (m j + 1 : ℚ)⁻¹)

variable {c N}

theorem integral_monomial (j : ι) (m : ι →₀ ℕ) (n : N) :
    integral c N j (monomial c m n) = monomial c (m + single j 1) ((m j + 1 : ℚ)⁻¹ • n) :=
  Finsupp.liftAddHom_apply_single _ m n

theorem deriv_integral (j : ι) (p : PolynomialExtension c N) :
    deriv c N j (integral c N j p) = p := by
  suffices h : (deriv c N j).comp (integral c N j) = .id _ from DFunLike.congr_fun h p
  ext m n : 2
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, integral_monomial, deriv_monomial,
    ← map_nsmul, add_tsub_cancel_right, Finsupp.add_apply, Finsupp.single_eq_same,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_add_one, mul_inv_cancel₀, one_smul]
  · rfl
  · positivity

theorem deriv_integral_of_ne {i j : ι} (h : i ≠ j) (p : PolynomialExtension c N) :
    deriv c N i (integral c N j p) = integral c N j (deriv c N i p) := by
  suffices h : (deriv c N i).comp (integral c N j) = (integral c N j).comp (deriv c N i) from
    DFunLike.congr_fun h p
  ext m n : 2
  simp only [AddMonoidHom.comp_apply, integral_monomial, deriv_monomial, map_nsmul,
    Finsupp.add_apply, Finsupp.single_eq_of_ne h, Finsupp.coe_tsub, Pi.sub_apply, add_zero,
    Finsupp.single_eq_of_ne h.symm, tsub_zero]
  rcases Nat.eq_zero_or_pos (m i) with h₀ | h₀
  · simp [h₀]
  · rw [tsub_add_eq_add_tsub (Finsupp.single_le_iff.2 h₀)]

theorem integral_smul {R : Type*} [Semiring R] [Module R N] (r : R) (j : ι)
    (p : PolynomialExtension c N) : integral c N j (r • p) = r • integral c N j p := by
  suffices h : (integral c N j).comp (DistribSMul.toAddMonoidHom _ r) =
      (DistribSMul.toAddMonoidHom _ r).comp (integral c N j) from DFunLike.congr_fun h p
  ext m n : 2
  simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply, smul_monomial,
    integral_monomial, smul_comm r]

end Integral

section Linear

variable {A L S : Type*} [CommRing A] [LieRing L] [Module A L] [CommRing S] [Module A S]
  [LieRingModule L S] {ι : Type*} (c : ι → oneCocycles A L S) (N : Type*) [AddCommGroup N]
  [Module A N]

/-- The constant polynomials. -/
def constants : N →ₗ[A] PolynomialExtension c N where
  toFun := monomial c 0
  map_add' := map_add _
  map_smul' a n := (smul_monomial a 0 n).symm

theorem injective_constants : Function.Injective (constants c N) :=
  Finsupp.single_injective _

/-- The partial derivatives as linear maps. -/
def linearDeriv (j : ι) : PolynomialExtension c N →ₗ[A] PolynomialExtension c N where
  toFun := deriv c N j
  map_add' := map_add _
  map_smul' a p := deriv_smul a j p

theorem mem_range_constants_iff [Algebra ℚ A] {p : PolynomialExtension c N} :
    p ∈ LinearMap.range (constants c N) ↔ ∀ j, linearDeriv c N j p = 0 := by
  let : Module ℚ N := Module.compHom N (algebraMap ℚ A)
  have := IsAddTorsionFree.of_module_rat (M := N)
  refine ⟨?_, fun h => ⟨coeff 0 p, deriv_eq_zero_iff.1 h⟩⟩
  rintro ⟨n, rfl⟩ j
  exact (deriv_monomial j 0 n).trans (zero_smul _ _)

end Linear

section Horizontal

variable {A L S : Type*} [CommRing A] [LieRing L] [Module A L] [CommRing S] [Module A S]
  [LieRingModule L S] {ι : Type*} [Fintype ι] (c : ι → oneCocycles A L S) (N : Type*)
  [AddCommGroup N] [Module A N] [Module S N] [LieRingModule L N] {Λ : Type*} [Ring Λ] [Module Λ N]

omit [Fintype ι] [Module A N] [Module S N] [LieRingModule L N] in
instance {R : Type*} [Semiring R] [Module R N] [SMulCommClass R Λ N] :
    SMulCommClass R Λ (PolynomialExtension c N) where
  smul_comm a r p := ext fun m => smul_comm a r (coeff m p)

omit [Module A N] in
instance [SMulCommClass S Λ N] [IsHorizontalSMul Λ L N] :
    IsHorizontalSMul Λ L (PolynomialExtension c N) where
  lie_smul_comm x r p := ext fun m => by
    simp only [coeff_lie, coeff_smul, IsHorizontalSMul.lie_smul_comm, smul_add, Finset.smul_sum,
      smul_comm _ r]

variable [IsEquivariantModule S L N]

theorem isHorizontal_constants : IsHorizontal Λ L (constants c N : N →ₗ[A] _) where
  map_lie x n := (lie_monomial_zero x n).symm
  map_smul r n := (smul_monomial r 0 n).symm

theorem isHorizontal_linearDeriv (j : ι) :
    IsHorizontal Λ L (linearDeriv c N j : PolynomialExtension c N →ₗ[A] _) where
  map_lie x p := deriv_lie j x p
  map_smul r p := deriv_smul r j p

end Horizontal

section Forms

variable {A : Type u} [CommRing A] [Algebra ℚ A] {L : Type v} [LieRing L] [Module A L]
  [LieRingModule L A] [LieRinehartRing A L] {S : Type*} [CommRing S] [Algebra A S]
  [LieRingModule L S] {ι : Type} [Fintype ι] (c : ι → oneCocycles A L S) (N : Type w)
  [AddCommGroup N] [Module S N] [LieRingModule L N] [IsEquivariantModule S L N] [Module A N]
  [IsScalarTower A S N] [IsFlatConnection A L N]

/-- **Forms with polynomial coefficients** in variables that have dual central elements: closed
forms have constant coefficients, up to exact forms. -/
theorem isOntoOnForms_constants [DecidableEq ι] {z : ι → L} (hz : ∀ (x : L) i, ⁅x, z i⁆ = 0)
    (hc : ∀ i j, (c i).1 (z j) = if i = j then 1 else 0) (hN : ∀ i (n : N), ⁅z i, n⁆ = 0) :
    IsOntoOnForms L (constants c N) := by
  let : Module ℚ N := Module.compHom N (algebraMap ℚ A)
  let I (j : ι) : PolynomialExtension c N →ₗ[A] PolynomialExtension c N :=
    { toFun := integral c N j
      map_add' := map_add _
      map_smul' := fun a p => integral_smul a j p }
  have h : IsPolynomialIn A L z (PolynomialExtension c N) (linearDeriv c N) I :=
    { lie_eq_zero := hz
      apply_eq := fun i p => by
        have h₀ : map c (lieAddHom N (z i)) p = 0 := ext fun m => hN i (coeff m p)
        simp only [lie_def, h₀, hc, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
          Finset.mem_univ, if_true, zero_add]
        rfl
      right_inv := fun i p => deriv_integral i p
      comm := fun h p => deriv_integral_of_ne h p }
  exact h.isOntoOnForms (fun x n => (lie_monomial_zero x n).symm) (injective_constants c N)
    fun p => (mem_range_constants_iff c N).2

variable {Λ : Type t} [Ring Λ] [Module Λ N] [SMulCommClass A Λ N] [SMulCommClass S Λ N]
  [IsHorizontalSMul Λ L N]

variable {c N} in
/-- Finite generation of cohomology passes from the polynomials in one variable to the
coefficients. -/
theorem finite_homology [Unique ι] [IsNoetherianRing Λ] [Module.Finite A L] [Module.Free A L]
    (h : ∀ p, Module.Finite Λ ((formsComplex A Λ L (PolynomialExtension c N)).homology p)) (p : ℕ) :
    Module.Finite Λ ((formsComplex A Λ L N).homology p) := by
  let : Module ℚ N := Module.compHom N (algebraMap ℚ A)
  exact finite_homology_X₁ (shortExact_forms (isHorizontal_constants (Λ := Λ) c N)
    (isHorizontal_linearDeriv (Λ := Λ) c N default)
    (fun p => (mem_range_constants_iff c N).trans Unique.forall_iff |>.symm)
    (injective_constants c N) fun p => ⟨_, deriv_integral default p⟩) h h p

end Forms

end SatakeTheory.CoarseFunctor.Fibres.PolynomialExtension
