/-
Étale algebras over regular rings.
-/
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Unramified.LocalRing

/-!
# Étale algebras over regular rings are regular

The étale algebras of this file are essentially of finite type, such as the local rings of étale
algebras.

## Main results

* `Algebra.FormallySmooth.flat_of_essFiniteType`: smooth algebras are flat.
* `IsRegularRing.of_formallyEtale`
-/

open IsLocalRing

/-- Formally smooth algebras that are essentially of finite type are flat. -/
theorem Algebra.FormallySmooth.flat_of_essFiniteType (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [IsNoetherianRing A] [Algebra.EssFiniteType A B] [Algebra.FormallySmooth A B] :
    Module.Flat A B := by
  let B' := Algebra.EssFiniteType.subalgebra A B
  let M := Algebra.EssFiniteType.submonoid A B
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    (inferInstance : Algebra.FiniteType A B')
  let N := M.comap f
  let P := Localization N
  let g : P →ₐ[A] B := IsLocalization.liftAlgHom (M := N)
    (f := (IsScalarTower.toAlgHom A B' B).comp f) fun x => by
      simpa using IsLocalization.map_units (M := M) B ⟨f x.1, x.2⟩
  have hg : Function.Surjective g := fun x => by
    obtain ⟨x, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq M x
    obtain ⟨x, rfl⟩ := hf x
    obtain ⟨s, rfl⟩ := hf s
    refine ⟨IsLocalization.mk' (M := N) _ x ⟨s, hs⟩, ?_⟩
    simp only [IsLocalization.liftAlgHom_apply, IsLocalization.lift_mk', g,
      Units.mul_inv_eq_iff_eq_mul, IsUnit.liftRight]
    exact (IsLocalization.mk'_spec B (f x) ⟨f s, hs⟩).symm
  have : Module.Flat A P := .trans A (MvPolynomial (Fin n) A) P
  have : IsNoetherianRing P := IsLocalization.isNoetherianRing N _ inferInstance
  exact flat_of_algHom_of_isNoetherianRing g hg

/-- **Étale algebras over regular rings are regular.** -/
theorem IsRegularRing.of_formallyEtale (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [IsRegularRing A] [Algebra.EssFiniteType A B] [Algebra.FormallyEtale A B] :
    IsRegularRing B := by
  have : IsNoetherianRing B := Algebra.EssFiniteType.isNoetherianRing A B
  have : Module.Flat A B := Algebra.FormallySmooth.flat_of_essFiniteType A B
  refine isRegularRing_iff.2 fun q hq => ?_
  let p := q.under A
  let Ap := Localization.AtPrime p
  let Bq := Localization.AtPrime q
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : Algebra.FormallyUnramified A Bq := .comp A B Bq
  have : Algebra.FormallyUnramified Ap Bq := .of_restrictScalars A Ap Bq
  have : Algebra.EssFiniteType A Bq := .comp A B Bq
  have : Algebra.EssFiniteType Ap Bq := .of_comp A Ap Bq
  refine .of_spanFinrank_maximalIdeal_le _ ?_
  rw [← Algebra.FormallyUnramified.map_maximalIdeal (R := Ap) (S := Bq),
    IsLocalization.AtPrime.ringKrullDim_eq_height q Bq]
  calc _ ≤ ((maximalIdeal Ap).spanFinrank : WithBot ℕ∞) := by
        exact_mod_cast Ideal.spanFinrank_map_le_of_fg (algebraMap Ap Bq)
          (IsNoetherian.noetherian (maximalIdeal Ap))
    _ ≤ _ := by
      rw [IsRegularLocalRing.spanFinrank_maximalIdeal,
        IsLocalization.AtPrime.ringKrullDim_eq_height p Ap,
        Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p q]
      exact_mod_cast le_self_add
