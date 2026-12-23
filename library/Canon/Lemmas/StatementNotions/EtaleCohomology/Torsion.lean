/-
Torsion in the cohomology of units: cohomology of roots of unity.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Framework
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Etale.Weakly

/-!
# Torsion elements of a resolution of units

For a resolution `J` of the functor of units and an invertible integer `N`, the elements `x` of `J`
with `N x = 0` resolve the functor of `N`-th roots of unity: torsion cocycles are differentials of
torsion elements on an étale cover, because units have `N`-th roots there.

## Main results

* `EtaleCohomology.exists_cover_pow_eq`: Kummer covers.
* `EtaleCohomology.UnitsResolution.exists_cover_torsion`: torsion cocycles are locally coboundaries
  of torsion elements.
* `EtaleCohomology.UnitsResolution.exists_torsion_d_eq`: torsion classes vanish if the cohomology of
  units vanishes in their degree and is divisible in the degree before.
-/

universe u

open Polynomial

namespace StatementNotions.EtaleCohomology

/-- **Kummer covers**: units have `N`-th roots on an étale cover if `N` is invertible. -/
theorem exists_cover_pow_eq {R : Type u} [CommRing R] {N : ℕ} (hN0 : N ≠ 0) (hN : IsUnit (N : R))
    (c : Rˣ) : ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra.Etale R S)
      (_ : Module.FaithfullyFlat R S) (w : Sˣ), w ^ N = Units.map (algebraMap R S : R →* S) c := by
  obtain ⟨b, hb⟩ := hN.exists_right_inv
  let P : StandardEtalePair R :=
    { f := X ^ N - C (c : R)
      monic_f := monic_X_pow_sub_C _ hN0
      g := 1
      cond := by
        refine ⟨C (b * (↑c⁻¹ : R)) * X, -C (↑c⁻¹ : R), 1, ?_⟩
        have h1 : (X : R[X]) ^ (N - 1) * X = X ^ N := pow_sub_one_mul hN0 _
        have h2 : (C (N : R) : R[X]) * C b = 1 := by rw [← C_mul, hb, C_1]
        have h3 : (C (c : R) : R[X]) * C (↑c⁻¹ : R) = 1 := by rw [← C_mul, Units.mul_inv, C_1]
        rw [derivative_sub, derivative_C, derivative_X_pow, C_mul]
        linear_combination (C (N : R) * C b * C (↑c⁻¹ : R)) * h1 +
          (C (↑c⁻¹ : R) * X ^ N) * h2 + h3 }
  have hf (A : Type u) [CommRing A] [Algebra R A] (x : A) :
      P.HasMap x ↔ x ^ N = algebraMap R A c := by
    simp [StandardEtalePair.HasMap, P, sub_eq_zero]
  have hff : Module.FaithfullyFlat R P.Ring := by
    refine Module.FaithfullyFlat.of_comap_surjective fun p => ?_
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq
      (algebraMap R (AlgebraicClosure p.asIdeal.ResidueField) c) (Nat.pos_of_ne_zero hN0)
    let φ : P.Ring →ₐ[R] AlgebraicClosure p.asIdeal.ResidueField := P.lift x ((hf _ x).2 hx)
    refine ⟨⟨RingHom.ker φ, RingHom.ker_isPrime _⟩, PrimeSpectrum.ext (Ideal.ext fun r => ?_)⟩
    change φ (algebraMap R _ r) = 0 ↔ _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R p.asIdeal.ResidueField,
      map_eq_zero, Ideal.algebraMap_residueField_eq_zero]
  have hX : P.X ^ N = algebraMap R P.Ring c := (hf _ _).1 StandardEtalePair.hasMap_X
  have hu : IsUnit P.X := (isUnit_pow_iff hN0).1 (hX ▸ (c.isUnit.map _))
  exact ⟨P.Ring, inferInstance, inferInstance, inferInstance, hff, hu.unit, Units.ext hX⟩

namespace UnitsResolution

variable {k : Type u} [CommRing k] (J : UnitsResolution k)

/-- A torsion primitive on a cover of a cover. -/
private lemma exists_cover_trans {n N : ℕ} {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra k R] [Algebra k S] [Algebra k T] [Algebra R S] [IsScalarTower k R S]
    [Algebra.Etale R S] [Module.FaithfullyFlat R S] [Algebra S T] [IsScalarTower k S T]
    [Algebra.Etale S T] [Module.FaithfullyFlat S T] {x : J.obj (n + 1) R} {y : J.obj n T}
    (hNy : N • y = 0) (hy : J.d n T y = J.map (n + 1) (IsScalarTower.toAlgHom k S T)
      (J.map (n + 1) (IsScalarTower.toAlgHom k R S) x)) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra k T) (_ : Algebra R T) (_ : IsScalarTower k R T)
      (_ : Algebra.Etale R T) (_ : Module.FaithfullyFlat R T) (y : J.obj n T), N • y = 0 ∧
      J.d n T y = J.map (n + 1) (IsScalarTower.toAlgHom k R T) x := by
  let : Algebra R T := Algebra.compHom T (algebraMap R S)
  have : IsScalarTower R S T := .of_algebraMap_eq' rfl
  have : IsScalarTower k R T := .of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq k S T, IsScalarTower.algebraMap_eq k R S, ← RingHom.comp_assoc]
    rfl)
  refine ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, .comp R S T,
    .trans R S T, y, hNy, hy.trans ?_⟩
  rw [← J.map_comp]
  rfl

/-- Torsion cocycles are differentials of torsion elements on a cover. -/
theorem exists_cover_torsion {N : ℕ} (hN0 : N ≠ 0) {R : Type u} [CommRing R] [Algebra k R]
    (hN : IsUnit (N : R)) {n : ℕ} {x : J.obj (n + 1) R} (hNx : N • x = 0)
    (hx : J.d (n + 1) R x = 0) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra R S) (_ : IsScalarTower k R S)
      (_ : Algebra.Etale R S) (_ : Module.FaithfullyFlat R S) (y : J.obj n S), N • y = 0 ∧
      J.d n S y = J.map (n + 1) (IsScalarTower.toAlgHom k R S) x := by
  obtain ⟨S, _, _, _, _, _, _, y, hy⟩ := J.exists_cover x hx
  have hNy : J.d n S (N • y) = 0 := by rw [map_nsmul, hy, ← map_nsmul, hNx, map_zero]
  cases n with
  | zero =>
    obtain ⟨c, hc⟩ := (J.d_eq_zero_iff _).1 hNy
    have hNS : IsUnit (N : S) := by simpa using hN.map (algebraMap R S)
    obtain ⟨T, _, _, _, _, w, hw⟩ := exists_cover_pow_eq hN0 hNS c.toMul
    let : Algebra k T := Algebra.compHom T (algebraMap k S)
    have : IsScalarTower k S T := .of_algebraMap_eq' rfl
    refine J.exists_cover_trans (S := S) (T := T)
      (y := J.map 0 (IsScalarTower.toAlgHom k S T) y - J.ε T (.ofMul w)) ?_ ?_
    · rw [smul_sub, ← map_nsmul, ← hc, ← map_nsmul, ← ofMul_pow, hw, ← ofMul_toMul c, J.map_ε]
      exact sub_self _
    · rw [map_sub, (J.d_eq_zero_iff _).2 ⟨_, rfl⟩, sub_zero, J.d_map, hy]
  | succ n =>
    obtain ⟨T, _, _, _, _, _, _, z, hz⟩ := J.exists_cover _ hNy
    obtain ⟨z, rfl⟩ := J.exists_nsmul_eq hN0 z
    refine J.exists_cover_trans (S := S) (T := T)
      (y := J.map _ (IsScalarTower.toAlgHom k S T) y - J.d n T z) ?_ ?_
    · rw [smul_sub, ← map_nsmul, ← map_nsmul, hz, sub_self]
    · rw [map_sub, J.d_d, sub_zero, J.d_map, hy]

variable {J} in
/-- Torsion classes vanish if the cohomology of units vanishes in their degree and is divisible in
the degree before. -/
theorem exists_torsion_d_eq {N : ℕ} (hN0 : N ≠ 0) {R : Type u} [CommRing R] [Algebra k R] {n : ℕ}
    (h1 : ∀ a : J.obj (n + 1) R, J.d (n + 1) R a = 0 →
      ∃ a', J.d (n + 1) R a' = 0 ∧ ∃ r, a = N • a' + J.d n R r)
    {x : J.obj (n + 2) R} (hNx : N • x = 0) (hx : ∃ y, J.d (n + 1) R y = x) :
    ∃ y, N • y = 0 ∧ J.d (n + 1) R y = x := by
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨a, ha, r, hr⟩ := h1 (N • y) (by rw [map_nsmul, hNx])
  obtain ⟨r, rfl⟩ := J.exists_nsmul_eq hN0 r
  refine ⟨y - a - J.d n R r, ?_, by rw [map_sub, map_sub, ha, J.d_d, sub_zero, sub_zero]⟩
  rw [smul_sub, smul_sub, hr, map_nsmul]
  abel

end UnitsResolution

end StatementNotions.EtaleCohomology
