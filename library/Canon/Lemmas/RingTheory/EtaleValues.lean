/-
Elements of separable extensions of a residue field as values on étale neighbourhoods.
-/
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.Integral

/-!
# Values of functions on étale neighbourhoods

Let `Ω` be a separable algebraic extension of the residue field of a prime `p` of `R`.  Every
element of `Ω` is the value, at a point over `p`, of a function on an étale neighbourhood of `p`,
and every element of the fibre of an algebra over `Ω` extends to such a neighbourhood.

## Main results

* `Algebra.Etale.exists_algHom_subset_range`
* `Algebra.Etale.exists_algHom_map_eq`
-/

open Polynomial

universe u

/-- An element of a separable extension of the residue field of a prime is a value of a function on
an étale neighbourhood of this prime. -/
theorem Algebra.Etale.exists_algHom_apply_eq {R : Type u} {Ω : Type*} [CommRing R] (p : Ideal R)
    [p.IsPrime] [Field Ω] [Algebra R Ω] [Algebra p.ResidueField Ω]
    [IsScalarTower R p.ResidueField Ω] [Algebra.IsSeparable p.ResidueField Ω] (ω : Ω) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (φ : S →ₐ[R] Ω), Algebra.Etale R S ∧
      ∃ s, φ s = ω := by
  let κ := p.ResidueField
  let q := minpoly κ ω
  have hq : q.Monic := minpoly.monic (Algebra.IsSeparable.isIntegral κ ω)
  obtain ⟨f, b, hf, hb, hfq⟩ : ∃ (f : R[X]) (b : R), f.Monic ∧ algebraMap R κ b ≠ 0 ∧
      f.map (algebraMap R κ) = q.scaleRoots (algebraMap R κ b) := by
    obtain ⟨g, hg, -, hgm⟩ := lifts_and_natDegree_eq_and_monic
      (IsLocalization.scaleRoots_commonDenom_mem_lifts (nonZeroDivisors (R ⧸ p)) q
        (hq.leadingCoeff ▸ ⟨1, map_one _⟩)) ((monic_scaleRoots_iff _).2 hq)
    obtain ⟨f, rfl, -, hf⟩ := lifts_and_natDegree_eq_and_monic
      (mem_lifts_of_surjective Ideal.Quotient.mk_surjective g) hgm
    generalize IsLocalization.commonDenom (nonZeroDivisors (R ⧸ p)) q.support q.coeff = d at hg
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective d.1
    refine ⟨f, b, hf, ?_, ?_⟩
    · rw [IsScalarTower.algebraMap_apply R (R ⧸ p) κ, Ideal.Quotient.algebraMap_eq, hb]
      exact IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors κ le_rfl d.2
    · rw [map_map] at hg
      rw [IsScalarTower.algebraMap_apply R (R ⧸ p) κ, Ideal.Quotient.algebraMap_eq, hb]
      exact hg
  have hb' : algebraMap R Ω b ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R κ Ω]
    exact (_root_.map_ne_zero _).2 hb
  obtain ⟨x, hx⟩ : ∃ x, x = algebraMap R Ω b * ω := ⟨_, rfl⟩
  have hroot : aeval x f = 0 := by
    rw [hx, ← aeval_map_algebraMap κ, hfq, IsScalarTower.algebraMap_apply R κ Ω]
    exact scaleRoots_aeval_eq_zero (minpoly.aeval κ ω)
  have hder : aeval x (derivative f) ≠ 0 := fun h0 => by
    have h1 : (q.scaleRoots (algebraMap R κ b)).comp (C (algebraMap R κ b) * X) =
        C (algebraMap R κ b ^ q.natDegree) * q := by
      refine (scaleRoots_eval₂_mul C X (algebraMap R κ b)).trans ?_
      rw [eval₂_C_X, C_pow]
    have h2 := congrArg (aeval ω) (congrArg derivative h1)
    rw [derivative_comp, map_mul, aeval_comp, map_mul (aeval ω), aeval_C, aeval_X, ← hfq,
      derivative_map, aeval_map_algebraMap, ← IsScalarTower.algebraMap_apply, ← hx, h0, mul_zero,
      derivative_C_mul, map_mul, aeval_C, zero_eq_mul, _root_.map_eq_zero] at h2
    exact h2.elim (pow_ne_zero _ hb)
      ((Algebra.IsSeparable.isSeparable κ ω).aeval_derivative_ne_zero (minpoly.aeval κ ω))
  let P : StandardEtalePair R := ⟨f, hf, C b * derivative f, ⟨C b, 0, 1, by ring⟩⟩
  have hP : P.HasMap x := ⟨hroot, by
    rw [map_mul, aeval_C]
    exact IsUnit.mk0 _ (mul_ne_zero hb' hder)⟩
  have hu : IsUnit (algebraMap R P.Ring b) :=
    isUnit_of_mul_isUnit_left (y := aeval P.X (derivative f)) (by
      have := P.hasMap_X.2
      rwa [map_mul, aeval_C] at this)
  refine ⟨P.Ring, inferInstance, inferInstance, P.lift _ hP, inferInstance, ↑hu.unit⁻¹ * P.X,
    mul_left_cancel₀ hb' ?_⟩
  rw [← hx, map_mul, StandardEtalePair.lift_X, ← mul_assoc, ← (P.lift x hP).commutes, ← map_mul,
    IsUnit.mul_val_inv, map_one, one_mul]

section Points

open TensorProduct

variable {R : Type u} {Ω : Type*} [CommRing R] (p : Ideal R) [p.IsPrime] [Field Ω] [Algebra R Ω]
  [Algebra p.ResidueField Ω] [IsScalarTower R p.ResidueField Ω]
  [Algebra.IsSeparable p.ResidueField Ω]

include p

/-- Finitely many elements of a separable extension of the residue field of a prime are values of
functions on an étale neighbourhood of this prime. -/
theorem Algebra.Etale.exists_algHom_subset_range {t : Set Ω} (ht : t.Finite) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (φ : S →ₐ[R] Ω), Algebra.Etale R S ∧
      t ⊆ φ.range := by
  induction t, ht using Set.Finite.induction_on with
  | empty => exact ⟨R, inferInstance, inferInstance, Algebra.ofId R Ω, inferInstance, by simp⟩
  | @insert ω t _ _ h =>
    obtain ⟨S, _, _, φ, _, hφ⟩ := h
    obtain ⟨S', _, _, φ', _, s, hs⟩ := Algebra.Etale.exists_algHom_apply_eq p ω
    have : Algebra.Etale S (S ⊗[R] S') := inferInstance
    refine ⟨S ⊗[R] S', inferInstance, inferInstance,
      Algebra.TensorProduct.lift φ φ' fun _ _ => .all _ _, .comp R S _, ?_⟩
    rintro _ (rfl | hx)
    · exact ⟨1 ⊗ₜ s, by simp [hs]⟩
    · obtain ⟨y, rfl⟩ := hφ hx
      exact ⟨y ⊗ₜ 1, by simp⟩

/-- Finitely many elements of the fibre of an algebra over a separable extension of the residue
field of a prime extend to an étale neighbourhood of this prime. -/
theorem Algebra.Etale.exists_algHom_map_eq {A ι : Type*} [Ring A] [Algebra R A] [Finite ι]
    (x : ι → Ω ⊗[R] A) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (φ : S →ₐ[R] Ω) (a : ι → S ⊗[R] A),
      Algebra.Etale R S ∧ ∀ i, Algebra.TensorProduct.map φ (AlgHom.id R A) (a i) = x i := by
  obtain ⟨M, hM, hx⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite (Set.range x)
    (Set.finite_range x)
  obtain ⟨t, ht⟩ := Module.Finite.iff_fg.1 hM
  obtain ⟨S, _, _, φ, _, hφ⟩ := exists_algHom_subset_range (R := R) p t.finite_toSet
  have h : M ≤ φ.toLinearMap.range := ht ▸ Submodule.span_le.2 hφ
  suffices h : ∀ i, ∃ a, Algebra.TensorProduct.map φ (AlgHom.id R A) a = x i by
    choose a ha using h
    exact ⟨S, _, _, φ, a, inferInstance, ha⟩
  intro i
  obtain ⟨y, hy⟩ := hx ⟨i, rfl⟩
  obtain ⟨z, hz⟩ := LinearMap.rTensor_surjective A φ.toLinearMap.surjective_rangeRestrict
    ((Submodule.inclusion h).rTensor A y)
  have h1 := congrArg (φ.toLinearMap.range.subtype.rTensor A) hz
  rw [← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply] at h1
  exact ⟨z, h1.trans hy⟩

end Points
