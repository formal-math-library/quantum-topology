/-
Traces of endomorphisms with a scalar power over the field of rational functions.
-/
import Canon.Lemmas.LinearAlgebra.TraceRootsOfUnity
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.LinearAlgebra.Trace

/-!
# Traces of endomorphisms with a scalar power

An endomorphism `g` of a finite-dimensional space over a field of characteristic zero with
`g ^ m = 1` has a trace that is integral over `ℤ` (`Module.End.isIntegral_trace_of_pow_eq_one`);
over the field `ℚ(X)` the trace is then an integer.  Hence, if `g ^ m = u ^ m` for a unit `u` of
`ℚ(X)`, every power of `g` has as trace the same power of `u` times an integer
(`RatFunc.exists_intCast_trace_zpow_of_pow_eq_smul`).  This separates the variable from the
roots of unity in the eigenvalues of a torus braid.
-/

namespace Module.End

/-- Over a field of characteristic zero the trace of an endomorphism of finite order is integral
over `ℤ`. -/
theorem isIntegral_trace_of_pow_eq_one {K V : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {g : Module.End K V} {m : ℕ} (hm : 0 < m)
    (hg : g ^ m = 1) : IsIntegral ℤ (LinearMap.trace K V g) := by
  have : NeZero (m : AlgebraicClosure K) := ⟨Nat.cast_ne_zero.2 hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) m
  have hgK : (g.baseChange (AlgebraicClosure K)) ^ m = 1 := by
    rw [← LinearMap.baseChange_pow, hg, LinearMap.baseChange_one]
  have h := trace_pow_eq_sum_of_pow_eq_one hm hζ hgK 1
  rw [pow_one, LinearMap.trace_baseChange] at h
  refine (isIntegral_algebraMap_iff (algebraMap K (AlgebraicClosure K)).injective).1 ?_
  rw [h]
  exact IsIntegral.sum _ fun i _ => (isIntegral_natCast _).mul ((hζ.isIntegral hm).pow _)

end Module.End

namespace RatFunc

/-- A rational function over `ℚ` that is integral over `ℤ` is an integer. -/
theorem exists_intCast_eq_of_isIntegral {x : RatFunc ℚ} (hx : IsIntegral ℤ x) :
    ∃ r : ℤ, x = r := by
  obtain ⟨p, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.tower_top (A := Polynomial ℚ))
  have hp : IsIntegral ℤ p :=
    (isIntegral_algebraMap_iff (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ))).1 hx
  obtain ⟨P, hP, hPp⟩ := hp
  have hcomp : (P.map (Int.castRingHom ℚ)).comp p = 0 := by
    rw [Polynomial.comp, Polynomial.eval₂_map]
    rw [← hPp]
    congr 1
  have hdeg : p.natDegree = 0 := by
    by_contra hd
    have h := Polynomial.leadingCoeff_comp (p := P.map (Int.castRingHom ℚ)) hd
    rw [hcomp, Polynomial.leadingCoeff_zero, (hP.map _).leadingCoeff, one_mul] at h
    refine pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.2 fun h0 => hd ?_) h.symm
    rw [h0, Polynomial.natDegree_zero]
  obtain ⟨a, rfl⟩ := Polynomial.natDegree_eq_zero.1 hdeg
  have ha : IsIntegral ℤ a :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := Polynomial ℚ) Polynomial.C_injective).1
      ⟨P, hP, hPp⟩
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 ha
  refine ⟨r, ?_⟩
  rw [← hr]
  simp

/-- If the `m`-th power of an automorphism `g` of a finite-dimensional space over `ℚ(X)` is the
scalar `u ^ m`, then for every integer `n` the trace of `g ^ n` is `u ^ n` times an integer. -/
theorem exists_intCast_trace_zpow_of_pow_eq_smul {V : Type*} [AddCommGroup V]
    [Module (RatFunc ℚ) V] [FiniteDimensional (RatFunc ℚ) V] (g : (Module.End (RatFunc ℚ) V)ˣ)
    {m : ℕ} (hm : 0 < m) (u : (RatFunc ℚ)ˣ)
    (hg : (g : Module.End (RatFunc ℚ) V) ^ m =
      ((u ^ m : (RatFunc ℚ)ˣ) : RatFunc ℚ) • (1 : Module.End (RatFunc ℚ) V)) (n : ℤ) :
    ∃ r : ℤ, LinearMap.trace (RatFunc ℚ) V ((g ^ n : (Module.End (RatFunc ℚ) V)ˣ) :) =
      ((u ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) * r := by
  set z : (Module.End (RatFunc ℚ) V)ˣ :=
    Units.map (algebraMap (RatFunc ℚ) (Module.End (RatFunc ℚ) V)).toMonoidHom u with hz
  have hzc : Commute g z :=
    Units.ext (Algebra.commutes (u : RatFunc ℚ) (g : Module.End (RatFunc ℚ) V)).symm
  have hgm : g ^ m = z ^ m := by
    rw [hz, ← map_pow]
    refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val, hg]
    exact (Algebra.algebraMap_eq_smul_one _).symm
  have hord : (((g * z⁻¹) ^ n : (Module.End (RatFunc ℚ) V)ˣ) : Module.End (RatFunc ℚ) V) ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul, zpow_natCast,
      hzc.inv_right.mul_pow, hgm]
    simp
  obtain ⟨r, hr⟩ := exists_intCast_eq_of_isIntegral
    (x := LinearMap.trace (RatFunc ℚ) V
      (((g * z⁻¹) ^ n : (Module.End (RatFunc ℚ) V)ˣ) : Module.End (RatFunc ℚ) V))
    (by
      convert Module.End.isIntegral_trace_of_pow_eq_one hm hord using 1
      exact Subsingleton.elim _ _)
  refine ⟨r, ?_⟩
  rw [← hr, ← smul_eq_mul, ← map_smul]
  congr 1
  rw [Algebra.smul_def]
  change ((g ^ n : (Module.End (RatFunc ℚ) V)ˣ) : Module.End (RatFunc ℚ) V) =
    (Units.map (algebraMap (RatFunc ℚ) (Module.End (RatFunc ℚ) V)).toMonoidHom (u ^ n) : _) *
      ((g * z⁻¹) ^ n : (Module.End (RatFunc ℚ) V)ˣ)
  rw [map_zpow, ← hz, ← Units.val_mul, ← (hzc.symm.mul_right (Commute.refl z).inv_right).mul_zpow,
    ← mul_assoc, ← hzc.eq, mul_inv_cancel_right]

end RatFunc
