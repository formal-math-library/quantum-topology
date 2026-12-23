import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Canon.Lemmas.StatementNotions.EtaleCohomology.CurveClassGroup.Series
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Power series on a torus

The units of the power series over an algebraically closed field of characteristic zero are
divisible.  So there are points of a maximal torus over the power series with given values at the
simple roots.

## Main results

* `SatakeTheory.HeckeSlices.exists_powerSeries_character`
-/

universe u

open HopfAlgebra HopfAlgebra.BorelTorus

/-- **Units of power series have roots** over an algebraically closed field of characteristic
zero. -/
theorem PowerSeries.exists_units_pow_eq {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (x : (PowerSeries k)ˣ) {n : ℕ} (hn : n ≠ 0) : ∃ y : (PowerSeries k)ˣ, y ^ n = x := by
  have hc : constantCoeff x.1 ≠ 0 := (x.isUnit.map constantCoeff).ne_zero
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (constantCoeff x.1) (Nat.pos_of_ne_zero hn)
  obtain ⟨w, hw, -⟩ := StatementNotions.CurveField.Divisible.exists_pow_eq (Nat.cast_ne_zero.2 hn)
    (p := C (constantCoeff x.1)⁻¹ * x.1) (by simp [hc])
  have h : (C z * w) ^ n = x.1 := by
    rw [mul_pow, hw, ← map_pow, hz, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  exact ⟨((isUnit_pow_iff hn).1 (h ▸ x.isUnit)).unit, Units.ext (by simpa using h)⟩

/-- **Maps to a divisible group** have any values at independent elements. -/
theorem LinearIndependent.exists_addMonoidHom_eq {ι A M : Type*} [AddCommGroup A] [AddCommGroup M]
    [DivisibleBy A ℤ] {v : ι → M} (hv : LinearIndependent ℤ v) (a : ι → A) :
    ∃ f : M →+ A, ∀ i, f (v i) = a i := by
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible A).extension_property
    (Finsupp.linearCombination ℤ v) hv (Finsupp.linearCombination ℤ a)
  exact ⟨f.toAddMonoidHom, fun i => by simpa using LinearMap.congr_fun hf (.single i 1)⟩

namespace SatakeTheory.HeckeSlices

/-- **Points of the torus over power series** with given values at the simple roots. -/
theorem exists_powerSeries_character {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hG : IsReductive k H)
    (P : BorelTorus k H Λ) (q : P.simpleRoots → PowerSeries k) (hq : ∀ α, IsUnit (q α)) :
    ∃ θ : Multiplicative Λ →* PowerSeries k, ∀ α : P.simpleRoots,
      θ (Multiplicative.ofAdd α.1) = q α := by
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hG.exists_rootDecomposition P.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hG hξ
  obtain ⟨b, hb⟩ := F.exists_base_borel_eq
  have hv : LinearIndependent ℤ (Subtype.val : P.simpleRoots → Λ) := by
    rw [F.simpleRoots_eq hb]
    exact b.linearIndepOn_root.id_image
  let _ : DivisibleBy (Additive (PowerSeries k)ˣ) ℕ :=
    divisibleByOfSMulRightSurj _ _ fun hn x => PowerSeries.exists_units_pow_eq x.toMul hn
  let _ := AddGroup.divisibleByIntOfDivisibleByNat (Additive (PowerSeries k)ˣ)
  obtain ⟨f, hf⟩ := hv.exists_addMonoidHom_eq fun α => Additive.ofMul (hq α).unit
  exact ⟨(Units.coeHom _).comp f.toMultiplicativeLeft, fun α =>
    congrArg (fun x : Additive (PowerSeries k)ˣ => (x.toMul : PowerSeries k)) (hf α)⟩

end SatakeTheory.HeckeSlices
