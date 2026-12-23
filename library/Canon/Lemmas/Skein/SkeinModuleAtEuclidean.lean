/-
The skein module of Euclidean 3-space at a non-zero complex number is a line.
-/
import Canon.Skein.SkeinModuleAt
import Canon.Lemmas.Skein.Bracket.Free

/-!
# The skein module of `ℝ³` at a non-zero complex number

On the skein module `S_ξ(M) = S(M) / (t - ξ) S(M)` of an oriented manifold at a non-zero complex
number `ξ`, a Laurent polynomial acts as the multiplication by its value at `t = ξ`, since the
difference of a Laurent polynomial and its value at `ξ` is a multiple of `t - ξ`.

The Kauffman bracket skein module of `ℝ³` over `ℂ[t, t⁻¹]` is free of rank one on the class of
the empty link.  So `S_ξ(ℝ³)` is a complex line on the class of the empty link: the linear map
`c ↦ c [∅]` from `ℂ` is bijective.

## Main results

* `Skein.SkeinModuleAt.sub_dvd_sub_C_eval₂`: `t - ξ` divides `p - p(ξ)`.
* `Skein.SkeinModuleAt.smul_eq_eval₂_smul`: `p x = p(ξ) x` in `S_ξ(M)`.
* `Skein.SkeinModuleAt.bijective_toSpanSingleton_mkQ_empty`: `c ↦ c [∅]` is a bijection from `ℂ`
  onto `S_ξ(ℝ³)`.
-/

open scoped Manifold ContDiff LaurentPolynomial
open LaurentPolynomial

noncomputable section

namespace Skein.SkeinModuleAt

/-- The difference of a Laurent polynomial and its value at `t = ξ` is a multiple of `t - ξ`. -/
theorem sub_dvd_sub_C_eval₂ (ξ : ℂˣ) (p : ℂ[T;T⁻¹]) :
    (T 1 - C (ξ : ℂ) : ℂ[T;T⁻¹]) ∣ p - C (eval₂ (RingHom.id ℂ) ξ p) := by
  have hT : ∀ n : ℤ, (T 1 - C (ξ : ℂ) : ℂ[T;T⁻¹]) ∣ T n - C (((ξ ^ n : ℂˣ) : ℂ)) := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      rw [T_zero, zpow_zero, Units.val_one, map_one, sub_self]
      exact dvd_zero _
    | succ n ih =>
      have h : (T (n + 1) - C (((ξ ^ (n + 1 : ℤ) : ℂˣ) : ℂ)) : ℂ[T;T⁻¹]) =
          T n * (T 1 - C (ξ : ℂ)) + C (ξ : ℂ) * (T n - C (((ξ ^ (n : ℤ) : ℂˣ) : ℂ))) := by
        rw [zpow_add, zpow_one, Units.val_mul, map_mul, T_add]
        ring
      rw [h]
      exact dvd_add (dvd_mul_left _ _) (Dvd.dvd.mul_left ih _)
    | pred n ih =>
      have h : (T (-(n : ℤ) - 1) - C (((ξ ^ (-(n : ℤ) - 1) : ℂˣ) : ℂ)) : ℂ[T;T⁻¹]) =
          T (-1) * (T (-(n : ℤ)) - C (((ξ ^ (-(n : ℤ)) : ℂˣ) : ℂ))) +
            (T 1 - C (ξ : ℂ)) * (-(C (((ξ ^ (-(n : ℤ) - 1) : ℂˣ) : ℂ)) * T (-1))) := by
        have h1 : (T 1 * T (-1) : ℂ[T;T⁻¹]) = 1 := by
          rw [← T_add, add_neg_cancel, T_zero]
        have h2 : (C (ξ : ℂ) * C (((ξ ^ (-(n : ℤ) - 1) : ℂˣ) : ℂ)) : ℂ[T;T⁻¹]) =
            C (((ξ ^ (-(n : ℤ)) : ℂˣ) : ℂ)) := by
          rw [← map_mul, ← Units.val_mul, ← zpow_one_add]
          congr 3
          ring
        rw [T_sub]
        linear_combination (C (((ξ ^ (-(n : ℤ) - 1) : ℂˣ) : ℂ)) : ℂ[T;T⁻¹]) * h1 -
          (T (-1) : ℂ[T;T⁻¹]) * h2
      rw [h]
      exact dvd_add (Dvd.dvd.mul_left ih _) (dvd_mul_right _ _)
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    have h : p + q - C (eval₂ (RingHom.id ℂ) ξ (p + q)) =
        p - C (eval₂ (RingHom.id ℂ) ξ p) + (q - C (eval₂ (RingHom.id ℂ) ξ q)) := by
      rw [map_add, map_add]
      ring
    rw [h]
    exact dvd_add hp hq
  | C_mul_T n a =>
    have h : (C a * T n - C (eval₂ (RingHom.id ℂ) ξ (C a * T n)) : ℂ[T;T⁻¹]) =
        C a * (T n - C (((ξ ^ n : ℂˣ) : ℂ))) := by
      rw [eval₂_C_mul_T, RingHom.id_apply, map_mul]
      ring
    rw [h]
    exact Dvd.dvd.mul_left (hT n) _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The quotient map onto `S_ξ(M)` is surjective. -/
theorem surjective_mkQ (o : Manifold.Orientation I M) (ξ : ℂˣ) :
    Function.Surjective (mkQ o ξ) :=
  Submodule.mkQ_surjective _

/-- The kernel of the quotient map onto `S_ξ(M)` consists of the products `(t - ξ) y`. -/
theorem mkQ_eq_zero_iff_exists_smul (o : Manifold.Orientation I M) (ξ : ℂˣ)
    (x : SkeinModule o ℂ[T;T⁻¹] laurentVariable) :
    mkQ o ξ x = 0 ↔ ∃ y : SkeinModule o ℂ[T;T⁻¹] laurentVariable, (T 1 - C (ξ : ℂ)) • y = x :=
  (Submodule.Quotient.mk_eq_zero (specializationSubmodule o ξ) (x := x)).trans Iff.rfl

/-- A Laurent polynomial acts on `S_ξ(M)` as the multiplication by its value at `t = ξ`. -/
theorem smul_eq_eval₂_smul (o : Manifold.Orientation I M) (ξ : ℂˣ) (p : ℂ[T;T⁻¹])
    (x : SkeinModuleAt o ξ) : p • x = eval₂ (RingHom.id ℂ) ξ p • x := by
  obtain ⟨y, rfl⟩ := surjective_mkQ o ξ x
  obtain ⟨q, hq⟩ := sub_dvd_sub_C_eval₂ ξ p
  rw [← algebraMap_smul ℂ[T;T⁻¹] (eval₂ (RingHom.id ℂ) ξ p), ← sub_eq_zero, ← sub_smul]
  change (p - C (eval₂ (RingHom.id ℂ) ξ p)) • mkQ o ξ y = 0
  rw [hq, ← map_smul, mkQ_eq_zero_iff_exists_smul, mul_smul]
  exact ⟨q • y, rfl⟩

/-- **The skein module of `ℝ³` at `ξ` is a complex line on the class of the empty link**: the
linear map `c ↦ c [∅]` from `ℂ` to `S_ξ(ℝ³)` is bijective. -/
theorem bijective_toSpanSingleton_mkQ_empty (ξ : ℂˣ) :
    Function.Bijective
      (LinearMap.toSpanSingleton ℂ (SkeinModuleAt (Manifold.Orientation.euclidean 3) ξ)
        (mkQ (Manifold.Orientation.euclidean 3) ξ
          (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable ∅))) := by
  have hb : SkeinModule.bracketEquiv (laurentVariable : ℂ[T;T⁻¹]ˣ)
      (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable ∅) = 1 := by
    rw [SkeinModule.bracketEquiv_mk, FramedLink.bracket_empty]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    rw [LinearMap.toSpanSingleton_apply, ← algebraMap_smul ℂ[T;T⁻¹] c] at hc
    change C c • mkQ (Manifold.Orientation.euclidean 3) ξ
      (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable ∅) = 0 at hc
    rw [← map_smul, mkQ_eq_zero_iff_exists_smul] at hc
    obtain ⟨y, hy⟩ := hc
    have h1 := congrArg (SkeinModule.bracketEquiv (laurentVariable : ℂ[T;T⁻¹]ˣ)) hy
    rw [map_smul, map_smul, hb, smul_eq_mul, smul_eq_mul, mul_one] at h1
    have h2 := congrArg (eval₂ (RingHom.id ℂ) ξ) h1
    rw [map_mul, map_sub, eval₂_T, eval₂_C, eval₂_C, zpow_one, RingHom.id_apply, sub_self,
      zero_mul, RingHom.id_apply] at h2
    exact h2.symm
  · intro x
    obtain ⟨y, rfl⟩ := surjective_mkQ (Manifold.Orientation.euclidean 3) ξ x
    have hy : y = SkeinModule.bracketEquiv (laurentVariable : ℂ[T;T⁻¹]ˣ) y •
        SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable ∅ := by
      apply (SkeinModule.bracketEquiv (laurentVariable : ℂ[T;T⁻¹]ˣ)).injective
      rw [map_smul, hb, smul_eq_mul, mul_one]
    refine ⟨eval₂ (RingHom.id ℂ) ξ (SkeinModule.bracketEquiv (laurentVariable : ℂ[T;T⁻¹]ˣ) y), ?_⟩
    rw [LinearMap.toSpanSingleton_apply, ← smul_eq_eval₂_smul, ← map_smul, ← hy]

end Skein.SkeinModuleAt
