import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Roots of units on étale coverings

In characteristic zero finitely many units have roots of given positive orders over a faithfully
flat étale algebra.

## Main results

* `SatakeTheory.exists_etale_roots`: finitely many units have roots over one étale algebra.
-/

noncomputable section

universe u

open CategoryTheory Polynomial

namespace SatakeTheory

/-- The polynomial of the roots of a unit, with its derivative invertible. -/
def rootPair {R : Type u} [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : n ≠ 0) (β : Rˣ) :
    StandardEtalePair R where
  f := X ^ n - C (β : R)
  monic_f := monic_X_pow_sub_C _ hn
  g := 1
  cond := by
    refine ⟨C (((β⁻¹ : Rˣ) : R) * algebraMap ℚ R (n : ℚ)⁻¹) * X, - C ((β⁻¹ : Rˣ) : R), 1, ?_⟩
    have h : C (algebraMap ℚ R (n : ℚ)⁻¹) * C (n : R) = 1 := by
      rw [← C_mul, ← map_natCast (algebraMap ℚ R), ← map_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), map_one, C_1]
    have hβ : C ((β⁻¹ : Rˣ) : R) * C (β : R) = 1 := by rw [← C_mul, Units.inv_mul, C_1]
    have hX : (X : R[X]) ^ (n - 1) * X = X ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn)]
    simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, C_mul, pow_one]
    linear_combination (C ((β⁻¹ : Rˣ) : R) * X ^ (n - 1) * X) * h + C ((β⁻¹ : Rˣ) : R) * hX + hβ

/-- The spectrum of the algebra of roots is onto. -/
theorem comap_rootPair_surjective {R : Type u} [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : n ≠ 0)
    (β : Rˣ) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap R (rootPair hn β).Ring)) := fun p => by
  let L := AlgebraicClosure p.asIdeal.ResidueField
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap R L β) (Nat.pos_of_ne_zero hn)
  have hP : (rootPair hn β).HasMap x := ⟨by simp [rootPair, hx], by simp [rootPair]⟩
  let φ := (rootPair hn β).lift x hP
  refine ⟨⟨RingHom.ker φ.toRingHom, RingHom.ker_isPrime _⟩, PrimeSpectrum.ext
    (Ideal.ext fun a => ?_)⟩
  refine (Eq.congr_left (φ.commutes a)).trans (Iff.trans ?_
    (Ideal.algebraMap_residueField_eq_zero (I := p.asIdeal) (x := a)))
  rw [IsScalarTower.algebraMap_apply R p.asIdeal.ResidueField L]
  exact map_eq_zero_iff _ (algebraMap p.asIdeal.ResidueField L).injective

variable {k : Type u} [Field k] [CharZero k]

/-- A unit has a root of positive order over a faithfully flat étale algebra. -/
theorem exists_etale_root {R : CommAlgCat.{u} k} {n : ℕ} (hn : n ≠ 0) (β : Rˣ) :
    ∃ (R' : CommAlgCat.{u} k) (f : R ⟶ R') (r : R'ˣ), f.hom.toRingHom.Etale ∧
      f.hom.toRingHom.FaithfullyFlat ∧ r ^ n = Units.map f.hom.toRingHom.toMonoidHom β := by
  have := DivisionRing.toRatAlgebra (R := k)
  let : Algebra ℚ R := ((algebraMap k R).comp (algebraMap ℚ k)).toAlgebra
  let P := rootPair hn β
  let : Algebra k P.Ring := ((algebraMap R P.Ring).comp (algebraMap k R)).toAlgebra
  let f : R →ₐ[k] P.Ring := { algebraMap R P.Ring with commutes' := fun _ => rfl }
  have hX : P.X ^ n = algebraMap R P.Ring β := by
    have h : aeval P.X (X ^ n - C (β : R)) = 0 := P.hasMap_X.1
    rwa [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h
  have hE : (algebraMap R P.Ring).Etale := RingHom.etale_algebraMap.2 inferInstance
  have hF : (algebraMap R P.Ring).FaithfullyFlat := RingHom.faithfullyFlat_algebraMap_iff.2
    (Module.FaithfullyFlat.of_comap_surjective (comap_rootPair_surjective hn β))
  have hu : IsUnit P.X := (isUnit_pow_iff hn).1 (hX ▸ (Units.isUnit β).map (algebraMap R P.Ring))
  exact ⟨CommAlgCat.of k P.Ring, CommAlgCat.ofHom f, hu.unit, hE, hF, Units.ext hX⟩

/-- **Finitely many units have roots** of given positive orders over a faithfully flat étale
algebra. -/
theorem exists_etale_roots {ι : Type} (s : Finset ι) {n : ι → ℕ} (hn : ∀ i ∈ s, n i ≠ 0)
    {R : CommAlgCat.{u} k} (β : ι → Rˣ) :
    ∃ (R' : CommAlgCat.{u} k) (f : R ⟶ R'), f.hom.toRingHom.Etale ∧
      f.hom.toRingHom.FaithfullyFlat ∧
        ∀ i ∈ s, ∃ r : R'ˣ, r ^ n i = Units.map f.hom.toRingHom.toMonoidHom (β i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨R, 𝟙 R, RingHom.Etale.of_bijective Function.bijective_id,
      .of_bijective Function.bijective_id, by simp⟩
  | insert i s _ ih =>
    obtain ⟨R₁, f, hE, hF, hf⟩ := ih fun j hj => hn j (Finset.mem_insert_of_mem hj)
    obtain ⟨R₂, g, r, hE', hF', hr⟩ := exists_etale_root (hn i (Finset.mem_insert_self i s))
      (Units.map f.hom.toRingHom.toMonoidHom (β i))
    refine ⟨R₂, f ≫ g, RingHom.Etale.stableUnderComposition _ _ hE hE',
      RingHom.FaithfullyFlat.stableUnderComposition _ _ hF hF', fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact ⟨r, hr⟩
    · obtain ⟨r', hr'⟩ := hf j hj
      exact ⟨Units.map g.hom.toRingHom.toMonoidHom r', by rw [← map_pow, hr']; rfl⟩

end SatakeTheory

end
