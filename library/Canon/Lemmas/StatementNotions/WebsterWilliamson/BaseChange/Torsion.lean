import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.AlgebraicClosure
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ScalarExtensionZero

/-!
# Objects that vanish over the algebraic closure

Let `C` be a category that is linear over the ring of integers of a finite extension of the field of
`ℓ`-adic numbers. The objects that vanish over the algebraic closure are those that a power of `ℓ`
kills.

## Main results

* `WebsterWilliamson.ScalarExtension.isZero_iff`
-/

open CategoryTheory Limits Idempotents

/-- If a number kills an object, then it kills the values of additive functors. -/
theorem WebsterWilliamson.nsmul_id_eq_zero_of_iso {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] {G : C ⥤ D} [G.Additive] {X : C} {V : D} (e : G.obj X ≅ V)
    {n : ℕ} (h : n • 𝟙 X = 0) : n • 𝟙 V = 0 := by
  rw [← e.inv_hom_id, ← Category.id_comp e.hom, ← CategoryTheory.Functor.map_id,
    ← Preadditive.comp_nsmul, ← Preadditive.nsmul_comp, ← G.map_nsmul, h, G.map_zero, zero_comp,
    comp_zero]

namespace WebsterWilliamson.ScalarExtension

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] {C : Type*} [Category* C] [Preadditive C] [Linear (IntegerRing E) C]
  {X Y : C}

/-- An element of a module over the integers of `E` is torsion if and only if a power of `ℓ` kills
it. -/
theorem exists_smul_eq_zero_iff {M : Type*} [AddCommGroup M] [Module (IntegerRing E) M] {x : M} :
    (∃ r : IntegerRing E, r ≠ 0 ∧ r • x = 0) ↔ ∃ m : ℕ, ℓ ^ m • x = 0 := by
  constructor
  · rintro ⟨r, hr, h⟩
    obtain ⟨a, ha, s, hs⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ_[ℓ]) r).exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero hr)
    rw [PadicInt.unitCoeff_spec ha, map_mul, map_pow, map_natCast] at hs
    refine ⟨a.valuation, ((PadicInt.unitCoeff ha).isUnit.map
      (algebraMap ℤ_[ℓ] (IntegerRing E))).smul_eq_zero.1 ?_⟩
    rw [← Nat.cast_smul_eq_nsmul (IntegerRing E), Nat.cast_pow, smul_smul, hs, mul_comm, mul_smul,
      h, smul_zero]
  · rintro ⟨m, h⟩
    exact ⟨(ℓ ^ m : ℕ), Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero),
      (Nat.cast_smul_eq_nsmul ..).trans h⟩

/-- A map vanishes over the algebraic closure if and only if a power of `ℓ` kills it. -/
theorem of_map_eq_zero_iff_exists_pow {f : X ⟶ Y} :
    (of (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) C).map f = 0 ↔ ∃ m : ℕ, ℓ ^ m • f = 0 :=
  of_map_eq_zero_iff.trans exists_smul_eq_zero_iff

/-- An object vanishes over the algebraic closure if and only if a power of `ℓ` kills it. -/
theorem isZero_iff :
    IsZero ((of (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) C ⋙ toKaroubi _).obj X) ↔
      ∃ m : ℕ, ℓ ^ m • 𝟙 X = 0 := by
  rw [← of_map_eq_zero_iff_exists_pow (E := E), IsZero.iff_id_eq_zero]
  exact ⟨fun h ↦ congr(Karoubi.Hom.f $h), fun h ↦ Karoubi.hom_ext _ _ h⟩

end WebsterWilliamson.ScalarExtension
