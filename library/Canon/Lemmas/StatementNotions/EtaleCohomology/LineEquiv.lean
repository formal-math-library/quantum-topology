/-
Change of the constants in the cohomology of roots of unity on the line and the punctured line.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Curve.Torsion
import Canon.Lemmas.StatementNotions.EtaleCohomology.Line
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Acyclic
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Closed
import Canon.Lemmas.Tame.Laurent

/-!
# Change of constants

The cohomology of roots of unity on the line and on the punctured line over an algebraically closed
field does not depend on the field.

## Main results

* `EtaleCohomology.UnitsResolution.isTorsionAcyclic_polynomial`: the line has no cohomology.
* `EtaleCohomology.UnitsResolution.isTorsionEquiv_polynomial`,
  `EtaleCohomology.UnitsResolution.isTorsionEquiv_away`: independence of the field.
-/

universe u v

open Polynomial nonZeroDivisors

namespace StatementNotions.EtaleCohomology.UnitsResolution

variable {k : Type u} [CommRing k] (J : UnitsResolution.{u, v} k) {N : ℕ}

section Units

variable (K : Type u) [Field K] [IsAlgClosed K] {B : Type u} [CommRing B] [IsDomain B]
  [Algebra k B] [Algebra K[X] B] [FaithfulSMul K[X] B] [Algebra.IsAlgebraic K[X] B]

include K in
/-- The cohomology of units of the field of functions of an algebraic extension of the line
vanishes. -/
theorem exists_d_eq_fractionRing {n : ℕ} {x : J.obj (n + 1) (FractionRing B)}
    (hx : J.d (n + 1) _ x = 0) : ∃ y, J.d n _ y = x := by
  let F := FractionRing B
  let K' := FractionRing K[X]
  have := CurveTorsor.isCurveField_of_isDedekindDomain (k := K) K' (Polynomial.not_isField K)
  have : FaithfulSMul K[X] F := .trans K[X] B F
  let := FractionRing.liftAlgebra K[X] F
  have := FractionRing.isScalarTower_liftAlgebra K[X] F
  have : Algebra.IsAlgebraic B F := IsLocalization.isAlgebraic F B⁰
  have : Algebra.IsAlgebraic K[X] F := .trans K[X] B F
  have : Algebra.IsAlgebraic K' F :=
    (IsFractionRing.comap_isAlgebraic_iff (A := K[X])).1 inferInstance
  exact J.exists_d_eq_of_isAlgebraic K K' hx

end Units

section Line

variable {L K : Type u} [Field L] [Field K] [IsAlgClosed L] [IsAlgClosed K] [Algebra k L]
  [Algebra k K]

/-- Homomorphisms between domains over algebraically closed fields are surjective on roots of
unity. -/
private lemma exists_pow_eq_one_map_eq {B B' : Type u} [CommRing B] [CommRing B'] [IsDomain B']
    (i : L →+* B) (f : B →+* B') (hN0 : N ≠ 0) {y : B'} (hy : y ^ N = 1) :
    ∃ x, x ^ N = 1 ∧ f x = y := by
  let := (f.comp i).toAlgebra
  obtain ⟨x, hx, rfl⟩ := IsIntegrallyClosed.exists_isRoot_algebraMap_eq L L
    (monic_X_pow_sub_C 1 hN0) (x := y) (by simp [hy])
  exact ⟨i x, by rw [← map_pow, show x ^ N = 1 by simpa [sub_eq_zero] using hx, map_one], rfl⟩

/-- The line has no torsion cohomology. -/
theorem isTorsionAcyclic_polynomial (hN : (N : K) ≠ 0) : J.IsTorsionAcyclic N K[X] := by
  intro n x hNx hx
  cases n with
  | zero =>
    exact J.exists_torsion_d_eq_of_forall_pow
      (exists_pow_eq_unit_polynomial fun h => hN (by rw [h, Nat.cast_zero])) hNx
      (J.exists_d_eq_of_isPrincipalIdealRing (FractionRing K[X])
        (fun _ => J.exists_d_eq_fractionRing K) hx)
  | succ n => exact J.isTorsionBoundary_of_etale_polynomial hN hNx hx

/-- The cohomology of roots of unity of the line does not depend on the constants. -/
theorem isTorsionEquiv_polynomial (hN : (N : L) ≠ 0) (f : L[X] →ₐ[k] K[X]) :
    J.IsTorsionEquiv N f := by
  have hN0 : N ≠ 0 := fun h => hN (by rw [h, Nat.cast_zero])
  have hNL : IsUnit (N : L[X]) := by simpa using hN.isUnit.map (C : L →+* L[X])
  have hNK : (N : K) ≠ 0 := by
    simpa using ((hNL.map f).map (evalRingHom (0 : K))).ne_zero
  exact isTorsionEquiv_of_isTorsionAcyclic hN0 (J.isTorsionAcyclic_polynomial hN)
    (J.isTorsionAcyclic_polynomial hNK)
    (fun _ hx h => eq_one_of_pow_eq_one_of_map_eq_one f.toRingHom hNL hx h)
    fun _ hy => exists_pow_eq_one_map_eq C f.toRingHom hN0 hy

end Line

section PuncturedLine

variable {L K B B' : Type u} [Field L] [Field K] [IsAlgClosed L] [IsAlgClosed K] [Algebra k L]
  [Algebra k K] [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B'] [Algebra L[X] B]
  [Algebra K[X] B'] [IsScalarTower k L[X] B] [IsScalarTower k K[X] B']
  [IsLocalization.Away (X : L[X]) B] [IsLocalization.Away (X : K[X]) B']

variable (L) in
include L in
omit [IsAlgClosed L] in
private lemma isDomain_away : IsDomain B :=
  IsLocalization.isDomain_of_le_nonZeroDivisors B
    (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero (R := L)))

variable (L) in
include L in
omit [Algebra k L] [IsScalarTower k L[X] B] in
/-- The first cohomology of units of the punctured line vanishes. -/
theorem exists_d_eq_away {x : J.obj 1 B} (hx : J.d 1 B x = 0) : ∃ y, J.d 0 B y = x := by
  have : IsDomain B := isDomain_away L
  have : IsPrincipalIdealRing B :=
    Skein.isPrincipalIdealRing_of_isLocalization (.powers (X : L[X])) B
  have : FaithfulSMul L[X] B := (faithfulSMul_iff_algebraMap_injective _ _).2
    (IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero (R := L))))
  have : Algebra.IsAlgebraic L[X] B := IsLocalization.isAlgebraic B (.powers (X : L[X]))
  exact J.exists_d_eq_of_isPrincipalIdealRing (FractionRing B)
    (fun _ => J.exists_d_eq_fractionRing L) hx

/-- The cohomology of roots of unity of the punctured line does not depend on the constants. -/
theorem isTorsionEquiv_away (hN : (N : L) ≠ 0) (f : B →ₐ[k] B')
    (hf : f (algebraMap L[X] B X) = algebraMap K[X] B' X) : J.IsTorsionEquiv N f := by
  have : IsDomain B := isDomain_away L
  have : IsDomain B' := isDomain_away K
  have hN0 : N ≠ 0 := fun h => hN (by rw [h, Nat.cast_zero])
  have hNB : IsUnit (N : B) := by
    simpa using hN.isUnit.map ((algebraMap L[X] B).comp C)
  have hNK : (N : K) ≠ 0 := fun h => by
    have h1 := hNB.map f
    rw [map_natCast, ← map_natCast ((algebraMap K[X] B').comp C), h, map_zero] at h1
    exact not_isUnit_zero h1
  have hinj (x : B) (hx : x ^ N = 1) (h : f x = 1) : x = 1 :=
    eq_one_of_pow_eq_one_of_map_eq_one f.toRingHom hNB hx h
  have hsurj (y : B') (hy : y ^ N = 1) : ∃ x, x ^ N = 1 ∧ f x = y :=
    exists_pow_eq_one_map_eq ((algebraMap L[X] B).comp C) f.toRingHom hN0 hy
  have : Algebra.Etale L[X] B := .of_isLocalizationAway X
  have : Algebra.Etale K[X] B' := .of_isLocalizationAway X
  let τ : Bˣ := (IsLocalization.Away.algebraMap_isUnit (X : L[X])).unit
  let τ' : B'ˣ := (IsLocalization.Away.algebraMap_isUnit (X : K[X])).unit
  obtain ⟨t, ht⟩ := J.exists_nsmul_eq hN0 (J.ε B (.ofMul τ))
  have ht' : N • J.map 0 f t = J.ε B' (.ofMul τ') := by
    rw [← map_nsmul, ht, J.map_ε]
    exact congr_arg (fun u => J.ε B' (.ofMul u)) (Units.ext hf)
  constructor
  · intro n x hNx hx h
    match n with
    | 0 => exact eq_zero_of_map_eq_zero hinj hNx hx h
    | 1 =>
      obtain ⟨m, y, hNy, rfl⟩ := J.exists_torsion_add_zsmul_eq hN0 rfl ht hNx
        (J.exists_d_eq_away L hx)
      obtain ⟨z, hNz, hz⟩ := h
      obtain ⟨j, rfl⟩ := J.dvd_of_torsion_d_eq rfl ht' (m := m) (y := z - J.map 0 f y)
        (by rw [smul_sub, hNz, ← map_nsmul, hNy, map_zero, sub_zero])
        (by rw [map_sub, hz, ← J.d_map, ← map_sub, ← map_sub, add_sub_cancel_left, map_zsmul,
          map_zsmul, J.d_map])
      refine ⟨y, hNy, ?_⟩
      rw [map_add, mul_comm, mul_smul, natCast_zsmul, ht, map_zsmul, (J.d_eq_zero_iff _).2 ⟨_, rfl⟩,
        smul_zero, add_zero]
    | n + 2 => exact J.isTorsionBoundary_of_etale_polynomial hN hNx hx
  · intro n y hNy hy
    match n with
    | 0 =>
      obtain ⟨x, hNx, hx, rfl⟩ := exists_map_eq_of_nsmul_eq_zero hN0 hsurj hNy hy
      exact ⟨x, hNx, hx, by rw [sub_self]; exact .zero⟩
    | 1 =>
      obtain ⟨m, z, hNz, rfl⟩ := J.exists_torsion_add_zsmul_eq hN0 rfl ht' hNy
        (J.exists_d_eq_away K hy)
      refine ⟨J.d 0 B (m • t), ?_, J.d_d _ _, z, hNz, ?_⟩
      · rw [← map_nsmul, smul_comm, ht, map_zsmul, (J.d_eq_zero_iff _).2 ⟨_, rfl⟩, smul_zero]
      · rw [← J.d_map, ← map_sub, map_zsmul, add_sub_cancel_right]
    | n + 2 =>
      refine ⟨0, smul_zero N, map_zero _, ?_⟩
      rw [map_zero, sub_zero]
      exact J.isTorsionBoundary_of_etale_polynomial hNK hNy hy

end PuncturedLine

end StatementNotions.EtaleCohomology.UnitsResolution
