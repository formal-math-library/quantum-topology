import Canon.Lemmas.SatakeTheory.CohomologyNotions.AffineCurve
import Canon.Lemmas.SatakeTheory.CohomologyNotions.TotalRank
import Canon.Lemmas.SatakeTheory.CohomologyNotions.UpperBound

/-!
# De Rham cohomology of the punctured line

On the affine line without the origin over a field of characteristic zero the functions without
derivative are the constants, and every function is a derivative up to a multiple of the inverse of
the coordinate. So `Hom(O, O)` and `Ext¹(O, O)` are lines, and the pushforward of `O` to the point
is a line in the degrees `-1` and `0` and zero in all others.

## Main results

* `SatakeTheory.finrank_ext_zero_puncturedLine`, `SatakeTheory.finrank_ext_one_puncturedLine`.
* `SatakeTheory.finrank_pointPushforward_puncturedLine`: the degrees of the pushforward.
* `SatakeTheory.finrank_totalPointPushforward_puncturedLine`: the whole pushforward.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement MvPolynomial

namespace SatakeTheory

section Inverse

variable {k : Type*} [Field k] {B : Type*} [CommRing B]
  [Algebra (MvPolynomial (Fin 1) k) B] [Algebra k B] [IsScalarTower k (MvPolynomial (Fin 1) k) B]
  [IsLocalization.Away (X 0 : MvPolynomial (Fin 1) k) B]

/-- The derivative of a fraction whose denominator is a power of the variable. -/
theorem deriv_mul_invSelf_pow (p : MvPolynomial (Fin 1) k) (N : ℕ) :
    ((polynomialCoordinates k 1).localization (.powers (X 0)) B).deriv 0
        (algebraMap _ B p * IsLocalization.Away.invSelf (X 0 : MvPolynomial (Fin 1) k) ^ N) =
      algebraMap _ B (X 0 * pderiv 0 p - C (N : k) * p) *
        IsLocalization.Away.invSelf (X 0 : MvPolynomial (Fin 1) k) ^ (N + 1) := by
  let D := ((polynomialCoordinates k 1).localization (.powers (X 0)) B).deriv 0
  let s : B := IsLocalization.Away.invSelf (X 0 : MvPolynomial (Fin 1) k)
  let t : B := algebraMap _ B (X 0 : MvPolynomial (Fin 1) k)
  have hD : ∀ p : MvPolynomial (Fin 1) k, D (algebraMap _ B p) = algebraMap _ B (pderiv 0 p) :=
    deriv_localization_algebraMap 0 0
  have hts : t * s = 1 := IsLocalization.Away.mul_invSelf (X 0 : MvPolynomial (Fin 1) k)
  have hs : D s = -s ^ 2 := by
    have h := congrArg D hts
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, show D t = 1 by
      rw [hD, pderiv_X_self, map_one], smul_eq_mul, smul_eq_mul, mul_one] at h
    linear_combination s * h - D s * hts
  have hpow : D (s ^ N) = -(N * s ^ (N + 1)) := by
    rw [Derivation.leibniz_pow, hs]
    cases N with
    | zero => simp
    | succ N =>
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      ring
  have e : D (algebraMap _ B p * s ^ N) =
      algebraMap _ B p * D (s ^ N) + s ^ N * D (algebraMap _ B p) := D.leibniz _ _
  refine e.trans ?_
  rw [hpow, hD, map_sub, map_mul, map_mul, map_natCast, map_natCast]
  change _ = (t * _ - _) * s ^ (N + 1)
  linear_combination -(s ^ N * algebraMap _ B (pderiv 0 p)) * hts

variable [CharZero k]

omit [Algebra k B] [IsScalarTower k (MvPolynomial (Fin 1) k) B] [CharZero k] in
/-- A function on the punctured line is a fraction. -/
theorem exists_mul_invSelf_pow_eq (b : B) : ∃ (p : MvPolynomial (Fin 1) k) (N : ℕ),
    algebraMap _ B p * IsLocalization.Away.invSelf (X 0 : MvPolynomial (Fin 1) k) ^ N = b := by
  obtain ⟨N, p, hp⟩ := IsLocalization.Away.surj (X 0 : MvPolynomial (Fin 1) k) b
  refine ⟨p, N, ?_⟩
  rw [← hp, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]

/-- A function on the punctured line without derivative is a constant. -/
theorem exists_algebraMap_eq_of_deriv_eq_zero {b : B}
    (hb : ((polynomialCoordinates k 1).localization (.powers (X 0)) B).deriv 0 b = 0) :
    ∃ a : k, algebraMap k B a = b := by
  obtain ⟨p, N, rfl⟩ := exists_mul_invSelf_pow_eq (k := k) b
  rw [deriv_mul_invSelf_pow] at hb
  have hts : ∀ n, IsLocalization.Away.invSelf (X 0 : MvPolynomial (Fin 1) k) ^ n *
      algebraMap _ B (X 0 : MvPolynomial (Fin 1) k) ^ n = 1 := fun n => by
    rw [← mul_pow, mul_comm, IsLocalization.Away.mul_invSelf, one_pow]
  have h0 : X 0 * pderiv 0 p - C (N : k) * p = 0 := by
    refine IsLocalization.injective B
      (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero (0 : Fin 1))) ?_
    have h := congrArg (· * algebraMap _ B (X 0 : MvPolynomial (Fin 1) k) ^ (N + 1)) hb
    rwa [mul_assoc, hts, mul_one, zero_mul, ← map_zero (algebraMap (MvPolynomial (Fin 1) k) B)] at h
  have hp : p = C (coeff (Finsupp.single 0 N) p) * X 0 ^ N := by
    ext m
    have hm := congrArg (coeff m) h0
    rw [coeff_sub, coeff_X_mul_pderiv, coeff_C_mul, coeff_zero, ← sub_mul] at hm
    rw [coeff_C_mul, coeff_X_pow]
    split_ifs with h
    · rw [mul_one, h]
    · refine ((mul_eq_zero.1 hm).resolve_left fun h' => h ?_).trans (mul_zero _).symm
      rw [sub_eq_zero, Nat.cast_inj] at h'
      exact Finsupp.ext fun i => by rw [Subsingleton.elim i 0, Finsupp.single_eq_same, h']
  refine ⟨coeff (Finsupp.single 0 N) p, ?_⟩
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 1) k) B, MvPolynomial.algebraMap_eq]
  nth_rw 2 [hp]
  rw [map_mul, map_pow, mul_assoc, mul_comm (_ ^ N), hts, mul_one]

/-- Up to a multiple of the inverse of the coordinate every function on the punctured line is a
derivative. -/
theorem exists_smul_invSelf_add_deriv_eq (b : B) : ∃ (a : k) (h : B),
    a • IsLocalization.Away.invSelf (X 0 : MvPolynomial (Fin 1) k) +
      ((polynomialCoordinates k 1).localization (.powers (X 0)) B).deriv 0 h = b := by
  obtain ⟨p, N, rfl⟩ := exists_mul_invSelf_pow_eq (k := k) b
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    have hts : algebraMap _ B (X 0 : MvPolynomial (Fin 1) k) *
        IsLocalization.Away.invSelf (X 0 : MvPolynomial (Fin 1) k) = 1 :=
      IsLocalization.Away.mul_invSelf _
    have hm : monomial m c = C c * X 0 ^ m 0 := by
      rw [C_mul_X_pow_eq_monomial]
      exact congrArg (monomial · c) (Finsupp.unique_ext (by simp))
    by_cases hj : m 0 + 1 = N
    · refine ⟨c, 0, ?_⟩
      rw [map_zero, add_zero, hm, map_mul, map_pow, ← hj, pow_succ, mul_assoc, ← mul_assoc (_ ^ _),
        ← mul_pow, hts, one_pow, one_mul, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
    · have h0 : ((m 0 + 1 : ℕ) - N : k) ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hj)
      let a : k := c / ((m 0 + 1 : ℕ) - N)
      refine ⟨0, algebraMap (MvPolynomial (Fin 1) k) B (C a * X 0 ^ (m 0 + 1)) *
        IsLocalization.Away.invSelf (X 0 : MvPolynomial (Fin 1) k) ^ N, ?_⟩
      have ha : (C a * C ((m 0 + 1 : ℕ) : k) - C (N : k) * C a : MvPolynomial (Fin 1) k) = C c := by
        rw [← C_mul, ← C_mul, ← C_sub, mul_comm (N : k), ← mul_sub, div_mul_cancel₀ _ h0]
      have e : X 0 * pderiv 0 (C a * X 0 ^ (m 0 + 1)) - C (N : k) * (C a * X 0 ^ (m 0 + 1)) =
          monomial m c * (X 0 : MvPolynomial (Fin 1) k) := by
        rw [hm, pderiv_C_mul, pderiv_pow, pderiv_X_self, mul_one, Nat.add_sub_cancel, ← ha,
          map_natCast C (m 0 + 1)]
        ring
      rw [zero_smul, zero_add, deriv_mul_invSelf_pow, e, map_mul, pow_succ', mul_assoc,
        ← mul_assoc (algebraMap _ B (X 0)), hts, one_mul]
  | add p q hp hq =>
    obtain ⟨a, h, e⟩ := hp
    obtain ⟨a', h', e'⟩ := hq
    exact ⟨a + a', h + h', by rw [map_add, map_add, add_mul, ← e, ← e', add_smul]; abel⟩

end Inverse


attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

variable (k : Type u) [Field k] [CharZero k]

omit [CharZero k] in
/-- The functions of the punctured line are the polynomials with the variable inverted. -/
theorem exists_isLocalization_puncturedLine :
    ∃ (_ : Algebra (MvPolynomial (Fin 1) k) Γ((puncturedSpace k 0).left, ⊤))
      (_ : IsScalarTower k (MvPolynomial (Fin 1) k) Γ((puncturedSpace k 0).left, ⊤)),
      IsLocalization.Away (X 0 : MvPolynomial (Fin 1) k) Γ((puncturedSpace k 0).left, ⊤) :=
  exists_isLocalization_puncturedSpace k 0

/-- **The endomorphisms of the functions of the punctured line are a line.** -/
theorem finrank_ext_zero_puncturedLine :
    Module.finrank k (Ext (structureModule (puncturedSpace k 0))
      (structureModule (puncturedSpace k 0)) 0) = 1 := by
  obtain ⟨_, _, _⟩ := exists_isLocalization_puncturedLine k
  let B := Γ((puncturedSpace k 0).left, ⊤)
  let c := (polynomialCoordinates k 1).localization (.powers (X 0)) B
  have : Nontrivial B := (IsLocalization.injective B
    (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero (0 : Fin 1) (R := k)))).nontrivial
  let e : k ≃ₗ[k] (structureModule (puncturedSpace k 0) ⟶ structureModule (puncturedSpace k 0)) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 _))
      (bijective_smul_id_of_deriv (isAffineOpen_puncturedSpace k 0) c
        fun f hf => exists_algebraMap_eq_of_deriv_eq_zero (hf 0))
  exact ((Ext.linearEquiv₀ (R := k)).trans e.symm).finrank_eq.trans (Module.finrank_self k)

set_option maxHeartbeats 400000 in
/-- **The classes of degree one of the punctured line are a line.** -/
theorem finrank_ext_one_puncturedLine :
    Module.finrank k (Ext (structureModule (puncturedSpace k 0))
      (structureModule (puncturedSpace k 0)) 1) = 1 := by
  obtain ⟨_, _, _⟩ := exists_isLocalization_puncturedLine k
  let B := Γ((puncturedSpace k 0).left, ⊤)
  let c := (polynomialCoordinates k 1).localization (.powers (X 0)) B
  let φ := functionClass (isAffineOpen_puncturedSpace k 0) c
  let s : B := IsLocalization.Away.invSelf (X 0 : MvPolynomial (Fin 1) k)
  have hs : φ s ≠ 0 := fun h =>
    let ⟨g, hg⟩ := (functionClass_eq_zero_iff _ c s).1 h
    deriv_ne_invSelf 0 g hg
  refine (finrank_eq_one_iff_of_nonzero' _ hs).2 fun x => ?_
  obtain ⟨f, rfl⟩ := functionClass_surjective (isAffineOpen_puncturedSpace k 0) c x
  obtain ⟨a, g, rfl⟩ := exists_smul_invSelf_add_deriv_eq (k := k) f
  exact ⟨a, by rw [map_add, map_smul, (functionClass_eq_zero_iff _ c _).2 ⟨g, rfl⟩, add_zero]⟩

/-- The pushforward of the functions of the punctured line has no other cohomology. -/
theorem subsingleton_pointPushforward_puncturedLine {e : ℤ} (he : e ≠ -1) (he' : e ≠ 0) :
    Subsingleton ((pointPushforward (puncturedSpace k 0) e).obj
      (structureModule (puncturedSpace k 0))) := by
  have : IsAffine (puncturedSpace k 0).left := inferInstanceAs (IsAffine (Spec _))
  rcases lt_or_gt_of_ne he' with h | h
  · exact subsingleton_pointPushforward_of_lt_neg _ 1 _ (by omega)
  · exact subsingleton_pointPushforward_of_pos _ 1 (DModule.structureSheaf _).property h

/-- **The pushforward of the functions of the punctured line to the point** is a line in the degrees
`-1` and `0` and zero in all others. -/
theorem finrank_pointPushforward_puncturedLine (e : ℤ) :
    Module.finrank k ((pointPushforward (puncturedSpace k 0) e).obj
      (structureModule (puncturedSpace k 0))) = if e = -1 ∨ e = 0 then 1 else 0 := by
  split_ifs with h
  · rcases h with rfl | rfl
    · exact (pointPushforwardEquiv (puncturedSpace k 0) 1 _ (m := 0) (by simp)).finrank_eq.trans
        (finrank_ext_zero_puncturedLine k)
    · exact (pointPushforwardEquiv (puncturedSpace k 0) 1 _ (m := 1) (by simp)).finrank_eq.trans
        (finrank_ext_one_puncturedLine k)
  · rw [not_or] at h
    have := subsingleton_pointPushforward_puncturedLine k h.1 h.2
    exact Module.finrank_zero_of_subsingleton

/-- **The total pushforward of the functions of the punctured line has dimension two.** -/
theorem finrank_totalPointPushforward_puncturedLine :
    Module.finrank k ((totalPointPushforward (puncturedSpace k 0)).obj
      (structureModule (puncturedSpace k 0))) = 2 := by
  rw [finrank_totalPointPushforward _ _ {-1, 0}]
  · rw [Finset.sum_pair (by simp), finrank_pointPushforward_puncturedLine,
      finrank_pointPushforward_puncturedLine, if_pos (.inl rfl), if_pos (.inr rfl)]
  · exact fun e he => subsingleton_pointPushforward_puncturedLine k (by simp_all) (by simp_all)
  · exact fun e he => Module.finite_of_finrank_pos (by
      rw [finrank_pointPushforward_puncturedLine, if_pos (by simpa using he)]
      exact one_pos)

end SatakeTheory

end
