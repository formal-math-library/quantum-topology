import Canon.Other.Proofs.Lemmas.KnotPolynomial.TwistedFirstHomology
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.CoefficientSequence
import Mathlib.Algebra.Algebra.Basic

/-!
# The Alexander polynomial on rational twisted homology

`ℚ[T;T⁻¹]` is the localisation of `ℤ[T;T⁻¹]` at the nonzero integers, so the integral twisted
homology maps to the rational one with torsion kernel and spanning image. Hence the Alexander
polynomial is, up to the variable's inversion and a unit, the characteristic polynomial of `T` on
the first homology with coefficients twisted in `ℚ[T;T⁻¹]`.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial

namespace Canon

/-- The rational Laurent polynomials are the integral ones with the nonzero integers inverted. -/
theorem isLocalization_laurentIntToRat :
    @IsLocalization ℤ[T;T⁻¹] _ ((nonZeroDivisors ℤ).map (C : ℤ →+* ℤ[T;T⁻¹])) ℚ[T;T⁻¹] _
      laurentIntToRat.toAlgebra := by
  let := laurentIntToRat.toAlgebra
  refine ⟨?_, fun z => ?_, fun {x y} h => ?_⟩
  · rintro ⟨_, n, hn, rfl⟩
    show IsUnit (laurentIntToRat (C n))
    rw [show laurentIntToRat (C n) = C (n : ℚ) from by simp]
    exact (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hn)).isUnit.map C
  · obtain ⟨N, r, hN, hr⟩ := exists_laurentIntToRat_eq_smul z
    refine ⟨⟨r, ⟨C (N : ℤ), (N : ℤ), mem_nonZeroDivisors_iff_ne_zero.2 (by exact_mod_cast hN),
        rfl⟩⟩, ?_⟩
    show z * laurentIntToRat (C (N : ℤ)) = laurentIntToRat r
    rw [hr, mul_comm, map_natCast C, map_natCast]
  · refine ⟨1, ?_⟩
    have hinj : Function.Injective laurentIntToRat :=
      AddMonoidAlgebra.map_injective _ Int.cast_injective
    rw [hinj (h : laurentIntToRat x = laurentIntToRat y)]

namespace EdgeTwist

variable {N : Type} [TopologicalSpace N] (θ : EdgeTwist N ℤ[T;T⁻¹]) (A B : Set N) (k : ℕ)

/-- A class whose rationalisation vanishes is torsion. -/
theorem exists_nsmul_eq_zero_of_changeRing {z : θ.PairHomology A B k}
    (hz : θ.changeRing laurentIntToRat A B k z = 0) : ∃ n : ℕ, n ≠ 0 ∧ n • z = 0 := by
  let := laurentIntToRat.toAlgebra
  have := isLocalization_laurentIntToRat
  obtain ⟨_, ⟨n, hn, rfl⟩, h⟩ := θ.exists_smul_eq_zero_of_changeRing
    ((nonZeroDivisors ℤ).map (C : ℤ →+* ℤ[T;T⁻¹])) (R' := ℚ[T;T⁻¹]) hz
  refine ⟨n.natAbs, Int.natAbs_ne_zero.2 (nonZeroDivisors.ne_zero hn), natAbs_nsmul_eq_zero.2 ?_⟩
  rwa [eq_intCast C n, Int.cast_smul_eq_zsmul] at h

/-- The integral classes span the rational homology over `ℚ`. -/
theorem span_range_changeRing :
    Submodule.span ℚ (Set.range (θ.changeRing laurentIntToRat A B k)) = ⊤ := by
  let := laurentIntToRat.toAlgebra
  have := isLocalization_laurentIntToRat
  refine Submodule.eq_top_iff'.2 fun y => ?_
  obtain ⟨_, z, ⟨n, hn, rfl⟩, h⟩ := θ.exists_changeRing_eq_smul
    ((nonZeroDivisors ℤ).map (C : ℤ →+* ℤ[T;T⁻¹])) y
  have h' : θ.changeRing laurentIntToRat A B k z = (n : ℚ) • y := by
    refine h.trans ?_
    show laurentIntToRat (C n) • y = _
    rw [show laurentIntToRat (C n) = algebraMap ℚ ℚ[T;T⁻¹] (n : ℚ) from by
      simp, algebraMap_smul]
  rw [show y = (n : ℚ)⁻¹ • θ.changeRing laurentIntToRat A B k z by
    rw [h', inv_smul_smul₀ (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hn))]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, rfl⟩)

namespace Exponent

variable {θ} (e : θ.Exponent) [PathConnectedSpace N] {x₀ : N}

/-- The Alexander polynomial, with the variable inverted if need be, has value `±1` at `1` and is,
up to a unit, the characteristic polynomial of `T` on the first homology twisted in `ℚ[T;T⁻¹]`,
on which `T - 1` is surjective. -/
theorem finite_and_associated_charpoly_rat
    [Module.Finite ℤ[T;T⁻¹] (θ.PairHomology Set.univ ∅ 1)]
    {t : FundamentalGroup N x₀} (ht : Subgroup.zpowers (Abelianization.of t) = ⊤)
    {g : FundamentalGroup N x₀} (hg : e.qDeg g = 1) {Δ : ℤ[T;T⁻¹]}
    (hΔ : IsGroupAlexanderPolynomial t Δ) :
    ∃ h : Module.Finite ℚ ((θ.mapRing laurentIntToRat).PairHomology Set.univ ∅ 1),
      ∃ Δ' : ℤ[T;T⁻¹], (Δ' = Δ ∨ Δ' = LaurentPolynomial.invert Δ) ∧
        IsUnit (eval₂ (RingHom.id ℤ) (1 : ℤˣ) Δ') ∧ Associated (laurentIntToRat Δ')
          (Polynomial.toLaurent (@LinearMap.charpoly ℚ _ _ _ _ _ h
            (Algebra.lsmul ℚ ℚ ((θ.mapRing laurentIntToRat).PairHomology Set.univ ∅ 1)
              (T 1 : ℚ[T;T⁻¹])))) := by
  let V := (θ.mapRing laurentIntToRat).PairHomology Set.univ ∅ 1
  let E := θ.homologyEquivEmpty Set.univ 1
  have : Module.Finite ℤ[T;T⁻¹] (θ.Homology Set.univ 1) := Module.Finite.equiv E.symm
  have h1 : (T 1 : ℚ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
  have h1' : (T (-1) : ℚ[T;T⁻¹]) * T 1 = 1 := by rw [mul_comm, h1]
  let φ : V ≃ₗ[ℚ] V :=
    LinearEquiv.ofLinearMap (Algebra.lsmul ℚ ℚ V (T 1 : ℚ[T;T⁻¹]))
      (Algebra.lsmul ℚ ℚ V (T (-1) : ℚ[T;T⁻¹]))
      (by
        rw [← Module.End.mul_eq_comp, ← map_mul, h1, map_one]; rfl)
      (by
        rw [← Module.End.mul_eq_comp, ← map_mul, h1', map_one]; rfl)
  let ι : θ.Homology Set.univ 1 →+ V :=
    (θ.changeRing laurentIntToRat Set.univ ∅ 1).toAddMonoidHom.comp E.toLinearMap.toAddMonoidHom
  have hspan : Submodule.span ℚ (Set.range ι) = ⊤ := by
    rw [show Set.range ι = Set.range (θ.changeRing laurentIntToRat Set.univ ∅ 1) from
      E.surjective.range_comp _]
    exact θ.span_range_changeRing _ _ _
  exact e.finite_and_associated_charpoly_of_isGroupAlexanderPolynomial ht hg hΔ φ ι (fun m => by
    show θ.changeRing laurentIntToRat Set.univ ∅ 1 (E ((T 1 : ℤ[T;T⁻¹]) • m)) =
      (T 1 : ℚ[T;T⁻¹]) • θ.changeRing laurentIntToRat Set.univ ∅ 1 (E m)
    rw [map_smul, map_smulₛₗ, laurentIntToRat_T]) (fun m hm => by
    obtain ⟨n, hn, h0⟩ := θ.exists_nsmul_eq_zero_of_changeRing _ _ _ hm
    exact ⟨n, hn, E.injective (by rw [map_nsmul, map_zero]; exact h0)⟩) hspan

end Exponent

end EdgeTwist

end Canon

end
