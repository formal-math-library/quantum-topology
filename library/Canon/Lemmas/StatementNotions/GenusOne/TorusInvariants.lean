/-
The germs at the unit of a torus over the invariants of a finite group.
-/
import Canon.Lemmas.StatementNotions.GenusOne.TorusGerm
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Germs on a torus over the invariants of a finite group

A group `W` of automorphisms of the lattice `Λ` acts on the germs `torusGerm k Λ` at the unit of the
torus.  If it is finite, the invariants are a local ring with residue field `k`, and the germs are
finite over them.

## Main results

* `StatementNotions.GenusOne.finite_of_isIntegral`: integral algebras that are essentially of finite
  type are finite.
* `StatementNotions.GenusOne.torusGerm.exists_sub_algebraMap_mem_invariants`: the residue field of the
  invariants.
-/

open IsLocalRing Module Multiplicative

namespace StatementNotions.GenusOne

/-- Integral algebras that are essentially of finite type are finite. -/
theorem finite_of_isIntegral (A K : Type*) [CommRing A] [CommRing K] [Algebra A K]
    [Algebra.IsIntegral A K] [Algebra.EssFiniteType A K] : Module.Finite A K := by
  let B := Algebra.EssFiniteType.subalgebra A K
  have : Algebra.IsIntegral A B := ⟨fun x =>
    (isIntegral_algHom_iff B.val Subtype.val_injective).1 (Algebra.IsIntegral.isIntegral (x : K))⟩
  have : Module.Finite A B := Algebra.IsIntegral.finite
  have : Algebra.IsIntegral B K := Algebra.IsIntegral.tower_top (R := A)
  let e := IsLocalization.atUnits B (Algebra.EssFiniteType.submonoid A K) (S := K) fun x hx =>
    IsUnit.of_map (algebraMap B K) x hx
  exact Module.Finite.equiv (e.toLinearEquiv.restrictScalars A)

namespace torusGerm

variable {k Λ : Type*} [Field k] [AddCommGroup Λ]

section Finite

variable [Module.Finite ℤ Λ]

instance : Algebra.FiniteType k (AddMonoidAlgebra k Λ) := by
  have := AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 ‹Module.Finite ℤ Λ›)
  infer_instance

instance : Algebra.EssFiniteType k (torusGerm k Λ) := by
  have := Algebra.EssFiniteType.of_isLocalization (torusGerm k Λ) (unitIdeal k Λ).primeCompl
  exact Algebra.EssFiniteType.comp k (AddMonoidAlgebra k Λ) (torusGerm k Λ)

instance : IsNoetherianRing (torusGerm k Λ) := by
  have := Algebra.FiniteType.isNoetherianRing k (AddMonoidAlgebra k Λ)
  exact IsLocalization.isNoetherianRing (unitIdeal k Λ).primeCompl (torusGerm k Λ) this

end Finite

/-- Different characters have different germs. -/
theorem char_injective [Module.Free ℤ Λ] : Function.Injective (char k Λ) := by
  have : TwoUniqueSums Λ := TwoUniqueSums.of_injective_addHom
    (Module.Free.chooseBasis ℤ Λ).repr.toAddEquiv.toAddHom
    (Module.Free.chooseBasis ℤ Λ).repr.injective inferInstance
  have h : Function.Injective (algebraMap (AddMonoidAlgebra k Λ) (torusGerm k Λ)) :=
    IsLocalization.injective _ (unitIdeal k Λ).primeCompl_le_nonZeroDivisors
  exact h.comp AddMonoidAlgebra.of_injective

variable (W : Subgroup (Λ ≃ₗ[ℤ] Λ))

instance [Module.Free ℤ Λ] :
    IsGaloisGroup W (FixedPoints.subalgebra k (torusGerm k Λ) W) (torusGerm k Λ) where
  faithful := ⟨fun {e d} h => Subtype.ext (LinearEquiv.ext fun x =>
    ofAdd.injective (char_injective (k := k) (by
      have h := h (char k Λ (ofAdd x))
      rwa [Subgroup.smul_def, Subgroup.smul_def, smul_char, smul_char] at h)))⟩
  commutes := inferInstance
  isInvariant := ⟨fun x hx => ⟨⟨x, hx⟩, rfl⟩⟩

/-- A germ is a constant up to a germ that vanishes at the unit. -/
theorem exists_sub_algebraMap_mem_maximalIdeal (g : torusGerm k Λ) :
    ∃ c : k, g - algebraMap k _ c ∈ maximalIdeal (torusGerm k Λ) := by
  obtain ⟨⟨f, q⟩, h⟩ := IsLocalization.surj (unitIdeal k Λ).primeCompl g
  let c := Bialgebra.counitAlgHom k _ f / Bialgebra.counitAlgHom k _ (q : AddMonoidAlgebra k Λ)
  refine ⟨c, ?_⟩
  have hq : Bialgebra.counitAlgHom k _ (q : AddMonoidAlgebra k Λ) ≠ 0 := q.2
  have hu := IsLocalization.map_units (torusGerm k Λ) q
  refine (Ideal.mul_unit_mem_iff_mem _ hu).1 ?_
  rw [sub_mul, h, IsScalarTower.algebraMap_apply k (AddMonoidAlgebra k Λ) (torusGerm k Λ),
    ← map_mul, ← map_sub, IsLocalization.AtPrime.to_map_mem_maximal_iff _ (unitIdeal k Λ),
    RingHom.mem_ker, map_sub, map_mul, AlgHom.commutes]
  change _ - c * _ = 0
  rw [div_mul_cancel₀ _ hq, sub_self]

instance :
    IsLocalHom (algebraMap (FixedPoints.subalgebra k (torusGerm k Λ) W) (torusGerm k Λ)) where
  map_nonunit a ha := by
    obtain ⟨u, hu⟩ := ha
    refine IsUnit.of_mul_eq_one ⟨(u⁻¹ : (torusGerm k Λ)ˣ), fun w => ?_⟩ (Subtype.ext ?_)
    · have h : w • (u : torusGerm k Λ) = u := by rw [hu]; exact a.2 w
      refine u.isUnit.mul_left_cancel ?_
      conv_lhs => rw [← h, ← smul_mul', u.mul_inv, smul_one]
      exact u.mul_inv.symm
    · exact (congrArg (· * _) hu.symm).trans u.mul_inv

instance : IsLocalRing (FixedPoints.subalgebra k (torusGerm k Λ) W) :=
  RingHom.domain_isLocalRing (algebraMap _ (torusGerm k Λ))

/-- The residue field of the invariants. -/
theorem exists_sub_algebraMap_mem_invariants (a : FixedPoints.subalgebra k (torusGerm k Λ) W) :
    ∃ c : k, a - algebraMap k _ c ∈ maximalIdeal (FixedPoints.subalgebra k (torusGerm k Λ) W) := by
  obtain ⟨c, hc⟩ := exists_sub_algebraMap_mem_maximalIdeal (a : torusGerm k Λ)
  refine ⟨c, ?_⟩
  rw [mem_maximalIdeal, mem_nonunits_iff] at hc ⊢
  exact fun h => hc (h.map (algebraMap _ (torusGerm k Λ)))

instance [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Finite W] :
    Module.Finite (FixedPoints.subalgebra k (torusGerm k Λ) W) (torusGerm k Λ) := by
  have : Algebra.IsIntegral (FixedPoints.subalgebra k (torusGerm k Λ) W) (torusGerm k Λ) :=
    Algebra.IsInvariant.isIntegral _ _ W
  have := Algebra.EssFiniteType.of_comp k (FixedPoints.subalgebra k (torusGerm k Λ) W)
    (torusGerm k Λ)
  exact finite_of_isIntegral _ _

end torusGerm

end StatementNotions.GenusOne
