/-
The cyclic relations between the classes of three curves of the once-punctured torus, and the
product of two Chebyshev-threaded curves at a root of unity.
-/
import Canon.Lemmas.Skein.Punctured.RelatorSign
import Canon.Lemmas.Algebra.CyclicTriple

/-!
# Chebyshev-threaded curves of the once-punctured torus

Let the inclusion of the once-punctured torus into the torus carry the orientation to the
standard one, let `u`, `v` be two slopes with `det (u, v) = 1`, and write `a`, `b`, `c`, `d` for
the classes of the curves of slopes `u`, `v`, `u + v`, `u - v` in the skein algebra.

* The product rule for curves crossing once gives the cyclic relations
  `A a b - A⁻¹ b a = (A² - A⁻²) c`, `A b c - A⁻¹ c b = (A² - A⁻²) a`,
  `A c a - A⁻¹ a c = (A² - A⁻²) b` and `d = A a b - A² c`.
* In every algebra with three elements satisfying these relations at `A = ξ`, with `ξ⁴` a
  primitive `N`-th root of unity, `T_N (a) T_N (b) = ξ^(N²) T_N (c) + ξ^(-N²) T_N (ξ a b - ξ² c)`
  (`CyclicRelations.chebyshev_mul_of_cyclicTriple`); hence the same holds for the four classes in
  the skein algebra of the punctured torus.

## Main results

* `Skein.Punctured.cyclic_slopeClass`: the three cyclic relations.
* `Skein.Punctured.slopeClass_sub`: the fourth curve `d = A a b - A² c`.
* `Skein.Punctured.chebyshev_slopeClass_mul`: for `ξ⁴` a primitive `N`-th root of unity,
  `T_N (a) T_N (b) = ξ^(N²) T_N (c) + ξ^(-N²) T_N (d)` in the skein algebra at `ξ`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

variable {o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus}
  (R : Type*) [CommRing R] (A : Rˣ)

/-- **The cyclic relations.**  When the inclusion of the once-punctured torus into the torus
carries the orientation to the standard one and `det (u, v) = 1`, the classes `a`, `b`, `c` of the
curves of slopes `u`, `v`, `u + v` satisfy `A a b - A⁻¹ b a = (A² - A⁻²) c`,
`A b c - A⁻¹ c b = (A² - A⁻²) a` and `A c a - A⁻¹ a c = (A² - A⁻²) b`. -/
theorem cyclic_slopeClass
    (hp : o'.Preserves Surface.torusOrientation
      (Subtype.val : Surface.puncturedTorus → Circle × Circle))
    {u v : ℤ × ℤ} (h : u.1 * v.2 - u.2 * v.1 = 1) :
    ((A : R) • (slopeClass o' R A u * slopeClass o' R A v) -
          ((A⁻¹ : Rˣ) : R) • (slopeClass o' R A v * slopeClass o' R A u) =
        ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • slopeClass o' R A (u + v)) ∧
      ((A : R) • (slopeClass o' R A v * slopeClass o' R A (u + v)) -
          ((A⁻¹ : Rˣ) : R) • (slopeClass o' R A (u + v) * slopeClass o' R A v) =
        ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • slopeClass o' R A u) ∧
      ((A : R) • (slopeClass o' R A (u + v) * slopeClass o' R A u) -
          ((A⁻¹ : Rˣ) : R) • (slopeClass o' R A u * slopeClass o' R A (u + v)) =
        ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • slopeClass o' R A v) := by
  obtain ⟨u₁, u₂⟩ := u
  obtain ⟨v₁, v₂⟩ := v
  simp only at h
  have hnu : slopeClass o' R A (-(u₁, u₂)) = slopeClass o' R A (u₁, u₂) :=
    slopeClass_neg o' R A ⟨v₂, -v₁, by linear_combination h⟩
  have hnv : slopeClass o' R A (-(v₁, v₂)) = slopeClass o' R A (v₁, v₂) :=
    slopeClass_neg o' R A ⟨-u₂, u₁, by linear_combination h⟩
  have hnuv : slopeClass o' R A (-((u₁, u₂) - (v₁, v₂))) =
      slopeClass o' R A ((u₁, u₂) - (v₁, v₂)) :=
    slopeClass_neg o' R A (u := (u₁, u₂) - (v₁, v₂)) ⟨v₂, -v₁, by
      simp only [Prod.mk_sub_mk]; linear_combination h⟩
  have hnc : slopeClass o' R A (-((u₁, u₂) + (v₁, v₂))) =
      slopeClass o' R A ((u₁, u₂) + (v₁, v₂)) :=
    slopeClass_neg o' R A (u := (u₁, u₂) + (v₁, v₂)) ⟨v₂, -v₁, by
      simp only [Prod.mk_add_mk]; linear_combination h⟩
  -- the six products
  have hab := slopeClass_mul_slopeClass_of_preserves R A hp (u := (u₁, u₂)) (v := (v₁, v₂)) h
  have hba := slopeClass_mul_slopeClass_of_preserves R A hp (u := (v₁, v₂)) (v := -(u₁, u₂))
    (by simp only [Prod.neg_mk]; linear_combination h)
  have hbc := slopeClass_mul_slopeClass_of_preserves R A hp (u := (v₁, v₂))
    (v := -((u₁, u₂) + (v₁, v₂))) (by simp only [Prod.neg_mk, Prod.mk_add_mk]; linear_combination h)
  have hcb := slopeClass_mul_slopeClass_of_preserves R A hp (u := (u₁, u₂) + (v₁, v₂))
    (v := (v₁, v₂)) (by simp only [Prod.mk_add_mk]; linear_combination h)
  have hca := slopeClass_mul_slopeClass_of_preserves R A hp (u := (u₁, u₂) + (v₁, v₂))
    (v := -(u₁, u₂)) (by simp only [Prod.neg_mk, Prod.mk_add_mk]; linear_combination h)
  have hac := slopeClass_mul_slopeClass_of_preserves R A hp (u := (u₁, u₂))
    (v := (u₁, u₂) + (v₁, v₂)) (by simp only [Prod.mk_add_mk]; linear_combination h)
  rw [hnu, show (v₁, v₂) + -(u₁, u₂) = -((u₁, u₂) - (v₁, v₂)) by abel, hnuv,
    show (v₁, v₂) - -(u₁, u₂) = (u₁, u₂) + (v₁, v₂) by abel] at hba
  rw [hnc, show (v₁, v₂) + -((u₁, u₂) + (v₁, v₂)) = -(u₁, u₂) by abel, hnu,
    show (v₁, v₂) - -((u₁, u₂) + (v₁, v₂)) = (u₁, u₂) + (v₁, v₂) + (v₁, v₂) by abel] at hbc
  rw [show (u₁, u₂) + (v₁, v₂) - (v₁, v₂) = (u₁, u₂) by abel] at hcb
  rw [hnu, show (u₁, u₂) + (v₁, v₂) + -(u₁, u₂) = (v₁, v₂) by abel,
    show (u₁, u₂) + (v₁, v₂) - -(u₁, u₂) = (u₁, u₂) + ((u₁, u₂) + (v₁, v₂)) by abel] at hca
  rw [show (u₁, u₂) - ((u₁, u₂) + (v₁, v₂)) = -(v₁, v₂) by abel, hnv] at hac
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hab, hba]
    simp only [smul_add, smul_smul, hA, mul_comm ((A⁻¹ : Rˣ) : R) (A : R), ← pow_two]
    module
  · rw [hbc, hcb]
    simp only [smul_add, smul_smul, hA, mul_comm ((A⁻¹ : Rˣ) : R) (A : R), ← pow_two]
    module
  · rw [hca, hac]
    simp only [smul_add, smul_smul, hA, mul_comm ((A⁻¹ : Rˣ) : R) (A : R), ← pow_two]
    module

/-- The class `d` of the curve of slope `u - v` is `A a b - A² c`, for the classes `a`, `b`, `c`
of the curves of slopes `u`, `v`, `u + v` with `det (u, v) = 1`, when the inclusion of the
once-punctured torus into the torus carries the orientation to the standard one. -/
theorem slopeClass_sub
    (hp : o'.Preserves Surface.torusOrientation
      (Subtype.val : Surface.puncturedTorus → Circle × Circle))
    {u v : ℤ × ℤ} (h : u.1 * v.2 - u.2 * v.1 = 1) :
    slopeClass o' R A (u - v) =
      (A : R) • (slopeClass o' R A u * slopeClass o' R A v) -
        (A : R) ^ 2 • slopeClass o' R A (u + v) := by
  have hab := slopeClass_mul_slopeClass_of_preserves R A hp h
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [hab]
  simp only [smul_add, smul_smul, hA, ← pow_two]
  module

end Skein.Punctured

namespace Skein.Punctured

open Polynomial

variable {o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus}

/-- **The product of two Chebyshev-threaded curves of the once-punctured torus.**  Let `ξ ^ 4` be
a primitive `N`-th root of unity, `N ≥ 1`, let the inclusion of the once-punctured torus into
the torus carry the orientation to the standard one, and let `det (u, v) = 1`.  In the skein
algebra at the parameter `ξ`, the classes `a`, `b`, `c`, `d` of the curves of slopes `u`, `v`,
`u + v`, `u - v` satisfy `T_N (a) T_N (b) = ξ ^ (N²) T_N (c) + ξ ^ (-N²) T_N (d)`. -/
theorem chebyshev_slopeClass_mul
    (hp : o'.Preserves Surface.torusOrientation
      (Subtype.val : Surface.puncturedTorus → Circle × Circle))
    (ξ : ℂˣ) {N : ℕ} (hN : 0 < N) (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N)
    {u v : ℤ × ℤ} (h : u.1 * v.2 - u.2 * v.1 = 1) :
    aeval (slopeClass o' ℂ ξ u) (Chebyshev.C ℂ N) *
        aeval (slopeClass o' ℂ ξ v) (Chebyshev.C ℂ N) =
      (ξ : ℂ) ^ ((N : ℤ) ^ 2) • aeval (slopeClass o' ℂ ξ (u + v)) (Chebyshev.C ℂ N) +
        (ξ : ℂ) ^ (-(N : ℤ) ^ 2) • aeval (slopeClass o' ℂ ξ (u - v)) (Chebyshev.C ℂ N) := by
  obtain ⟨h₁, h₂, h₃⟩ := cyclic_slopeClass ℂ ξ hp h
  rw [slopeClass_sub ℂ ξ hp h]
  exact CyclicRelations.chebyshev_mul_of_cyclicTriple ξ hN hξ h₁ h₂ h₃

end Skein.Punctured
