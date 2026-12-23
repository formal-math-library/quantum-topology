/-
Basic facts on the invariant of Witten, Reshetikhin and Turaev of an integral homology sphere at
a root of unity.
-/
import Canon.WRT.HomologySphereValue
import Canon.Lemmas.WRT.LinkValue
import Canon.Lemmas.WRT.ValueField
import Canon.Lemmas.WRT.FourthRoot
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# The invariant of an integral homology sphere at a root of unity: basic facts

## Main results

* `WRT.isHomologySphereValue_iff_of_isPrimitiveRoot`: at a root of unity `ζ` of order `r ≥ 2` the
  values of `τ_ζ(M)` are the values of the invariant of level `r` of `M` formed with the fourth
  roots of `ζ` that are primitive `4r`-th roots of unity.
* `WRT.isHomologySphereValue_one_iff`: at `ζ = 1` an integral homology sphere has the value `1`
  and no other.
* `WRT.isHomologySphereValue_neg_one_iff`: at `ζ = -1` an integral homology sphere obtained by
  surgery on a framed link has the value `1` and no other.
* `WRT.isHomologySphereValue_of_isValue`: a value of the invariant of level `r` of an integral
  homology sphere, formed with a primitive `4r`-th root of unity `A`, is a value of `τ_ζ` at
  `ζ = A ^ 4`.
* `WRT.isHomologySphereValue_sphere`: the 3-sphere has the value `1` at every root of unity.
* `WRT.IsHomologySphereValue.isOfFinOrder`, `WRT.IsHomologySphereValue.exists_isSurgery`,
  `WRT.IsHomologySphereValue.isAlgebraic`: only roots of unity have values; away from `ζ = 1` only
  results of surgery on framed links have values; the values are algebraic numbers.
-/

open scoped Manifold ContDiff
open Metric

namespace WRT

variable {ζ τ : ℂ} {r : ℕ} {A : ℂˣ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- The fourth power of a primitive `4r`-th root of unity is a primitive `r`-th root of unity. -/
theorem isPrimitiveRoot_pow_four {a : ℂ} (hr : r ≠ 0) (ha : IsPrimitiveRoot a (4 * r)) :
    IsPrimitiveRoot (a ^ 4) r :=
  ha.pow (by omega) rfl

/-- A manifold with a value of `τ_ζ` is an integral homology sphere. -/
theorem IsHomologySphereValue.isIntegralHomologySphere (h : IsHomologySphereValue ζ M o τ) :
    Manifold3.IsIntegralHomologySphere I M :=
  h.1

/-- A number `ζ` at which some manifold has a value of `τ_ζ` is a root of unity. -/
theorem IsHomologySphereValue.isOfFinOrder (h : IsHomologySphereValue ζ M o τ) :
    IsOfFinOrder ζ := by
  obtain ⟨-, ⟨rfl, -⟩ | ⟨r, A, hr, hA, rfl, -⟩⟩ := h
  · exact IsOfFinOrder.one
  · exact isOfFinOrder_iff_pow_eq_one.2
      ⟨r, by omega, (isPrimitiveRoot_pow_four (by omega) hA).pow_eq_one⟩

/-- At a root of unity `ζ` of order `r ≥ 2` the values of `τ_ζ(M)` are the values of the
invariant of level `r` of the integral homology sphere `M` formed with the fourth roots of `ζ`
that are primitive `4r`-th roots of unity. -/
theorem isHomologySphereValue_iff_of_isPrimitiveRoot (hζ : IsPrimitiveRoot ζ r) (hr : 2 ≤ r) :
    IsHomologySphereValue ζ M o τ ↔ Manifold3.IsIntegralHomologySphere I M ∧
      ∃ A : ℂˣ, IsPrimitiveRoot (A : ℂ) (4 * r) ∧ (A : ℂ) ^ 4 = ζ ∧ IsValue r A M o τ := by
  constructor
  · rintro ⟨hM, ⟨rfl, -⟩ | ⟨s, A, hs, hA, rfl, h⟩⟩
    · have := IsPrimitiveRoot.one_left_iff.1 hζ
      omega
    · obtain rfl := (isPrimitiveRoot_pow_four (by omega) hA).unique hζ
      exact ⟨hM, A, hA, rfl, h⟩
  · rintro ⟨hM, A, hA, hAζ, h⟩
    exact ⟨hM, Or.inr ⟨r, A, hr, hA, hAζ, h⟩⟩

/-- A value of the invariant of level `r ≥ 2` of an integral homology sphere, formed with a
primitive `4r`-th root of unity `A`, is a value of `τ_ζ` at the root of unity `ζ = A ^ 4`. -/
theorem isHomologySphereValue_of_isValue (hM : Manifold3.IsIntegralHomologySphere I M)
    (hr : 2 ≤ r) (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (h : IsValue r A M o τ) :
    IsHomologySphereValue ((A : ℂ) ^ 4) M o τ :=
  ⟨hM, Or.inr ⟨r, A, hr, hA, rfl, h⟩⟩

/-- At `ζ = 1` an integral homology sphere has the value `1` and no other. -/
theorem isHomologySphereValue_one_iff :
    IsHomologySphereValue 1 M o τ ↔ Manifold3.IsIntegralHomologySphere I M ∧ τ = 1 := by
  constructor
  · rintro ⟨hM, ⟨-, h⟩ | ⟨s, A, hs, hA, hA1, -⟩⟩
    · exact ⟨hM, h⟩
    · have h1 := isPrimitiveRoot_pow_four (by omega) hA
      rw [hA1] at h1
      have := IsPrimitiveRoot.one_left_iff.1 h1
      omega
  · rintro ⟨hM, rfl⟩
    exact ⟨hM, Or.inl ⟨rfl, rfl⟩⟩

/-- At `ζ = -1` an integral homology sphere obtained by surgery on a framed link in the 3-sphere
has the value `1` and no other. -/
theorem isHomologySphereValue_neg_one_iff :
    IsHomologySphereValue (-1) M o τ ↔ Manifold3.IsIntegralHomologySphere I M ∧ τ = 1 ∧
      ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
        Kirby.IsSurgery L M o := by
  have h2 : IsPrimitiveRoot (-1 : ℂ) 2 := IsPrimitiveRoot.neg_one 0 (by norm_num)
  rw [isHomologySphereValue_iff_of_isPrimitiveRoot h2 le_rfl]
  constructor
  · rintro ⟨hM, A, -, -, h⟩
    exact ⟨hM, isValue_two_iff.1 h⟩
  · rintro ⟨hM, h⟩
    obtain ⟨A, hA, hprim⟩ := exists_isPrimitiveRoot_pow_four_eq (ζ := -1)
      (isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, by norm_num⟩)
    rw [← h2.eq_orderOf] at hprim
    exact ⟨hM, A, hprim, hA, isValue_two_iff.2 h⟩

/-- Away from `ζ = 1`, a manifold with a value of `τ_ζ` is obtained by surgery on a framed link
in the 3-sphere. -/
theorem IsHomologySphereValue.exists_isSurgery (h : IsHomologySphereValue ζ M o τ) (hζ : ζ ≠ 1) :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      Kirby.IsSurgery L M o := by
  obtain ⟨-, ⟨rfl, -⟩ | ⟨r, A, -, -, -, h⟩⟩ := h
  · exact absurd rfl hζ
  · exact h.exists_isSurgery

/-- The values of `τ_ζ` are algebraic numbers. -/
theorem IsHomologySphereValue.isAlgebraic (h : IsHomologySphereValue ζ M o τ) :
    IsAlgebraic ℚ τ := by
  obtain ⟨-, ⟨-, rfl⟩ | ⟨r, A, -, hA, -, h⟩⟩ := h
  · exact isAlgebraic_one
  · exact h.isAlgebraic hA

/-- The 3-sphere, with its standard orientation, has the value `1` at every root of unity. -/
theorem isHomologySphereValue_sphere (hζ : IsOfFinOrder ζ) :
    IsHomologySphereValue ζ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) 1 := by
  have hS : Manifold3.IsIntegralHomologySphere (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    haveI : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
      Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv⟩
  have hr : 0 < orderOf ζ := orderOf_pos_iff.mpr hζ
  rcases Nat.lt_or_ge (orderOf ζ) 2 with h | h
  · exact ⟨hS, Or.inl ⟨orderOf_eq_one_iff.1 (by omega), rfl⟩⟩
  · obtain ⟨A, hA, hprim⟩ := exists_isPrimitiveRoot_pow_four_eq hζ
    exact ⟨hS, Or.inr ⟨orderOf ζ, A, h, hprim, hA, isValue_sphere_one _ A (by omega)⟩⟩

end WRT
