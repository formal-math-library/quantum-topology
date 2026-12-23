/-
Homomorphisms to the real numbers that come from both handlebodies.
-/
import Canon.Lemmas.Casson.HomologyMatrix

/-!
# Real cohomology classes that come from both handlebodies

If the homology matrix of a splitting has a determinant other than `0`, as for a rational homology
sphere, then the only homomorphism from the group of the surface to the real numbers that comes from
both handlebodies is `0`.

## Main results

* `ComparisonTheorems.Walker.eq_zero_of_det_homologyMatrix_ne_zero`
-/

open Casson.IsCassonOrientation (homologyMatrix exponentSum)

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F G G₁ G₂ : Type*} [Group F] [Group G] [Group G₁] [Group G₂]

/-- The value of a homomorphism to the real numbers, from its values on a free basis. -/
theorem apply_eq_sum_exponentSum (x : FreeGroupBasis (Fin g) G) (f : Additive G →+ ℝ) (γ : G) :
    f (Additive.ofMul γ) = ∑ k, exponentSum x γ k * f (Additive.ofMul (x k)) := by
  let f' : Additive G →+ ℝ :=
    { toFun := fun γ => ∑ k, exponentSum x γ.toMul k * f (Additive.ofMul (x k))
      map_zero' := by simp [Casson.exponentSum_one]
      map_add' := fun γ δ => by
        simp [Casson.exponentSum_mul, add_mul, Finset.sum_add_distrib] }
  have h : f.toMultiplicativeRight = f'.toMultiplicativeRight := x.ext_hom _ _ fun l => by
    refine Multiplicative.toAdd.injective (Eq.symm ?_)
    simp [f', Casson.exponentSum_basis, Pi.single_apply]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h γ)

/-- Two homomorphisms from the groups of the handlebodies to the real numbers that agree on the
surface are `0`, if the determinant of the homology matrix is not `0`. -/
theorem eq_zero_of_det_homologyMatrix_ne_zero {c : Fin (2 * g) → F}
    {x₁ : FreeGroupBasis (Fin g) G₁} {x₂ : FreeGroupBasis (Fin g) G₂} {j₁ : F →* G₁}
    {j₂ : F →* G₂} (h : (homologyMatrix c x₁ x₂ j₁ j₂).det ≠ 0) {f₁ : Additive G₁ →+ ℝ}
    {f₂ : Additive G₂ →+ ℝ}
    (hf : ∀ γ, f₁ (Additive.ofMul (j₁ γ)) = f₂ (Additive.ofMul (j₂ γ))) : f₁ = 0 := by
  let v : Fin (2 * g) → ℝ := fun q =>
    if h : (q : ℕ) < g then f₁ (Additive.ofMul (x₁ ⟨q, h⟩))
    else -f₂ (Additive.ofMul (x₂ ⟨q - g, by omega⟩))
  have hv : v = 0 := by
    refine Matrix.eq_zero_of_vecMul_eq_zero
      (M := (homologyMatrix c x₁ x₂ j₁ j₂).map (Int.castRingHom ℝ)) ?_ (funext fun s => ?_)
    · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      simpa using h
    · rw [Matrix.vecMul, dotProduct, ← Equiv.sum_comp
        (finSumFinEquiv.trans (finCongr (two_mul g).symm)), Fintype.sum_sum_type]
      have h1 := hf (c s)
      rw [apply_eq_sum_exponentSum x₁, apply_eq_sum_exponentSum x₂, ← sub_eq_zero,
        sub_eq_add_neg, ← Finset.sum_neg_distrib] at h1
      refine Eq.trans ?_ h1
      congr 1 <;> exact Finset.sum_congr rfl fun k _ => by simp [v, homologyMatrix, mul_comm]
  have h0 : f₁.toMultiplicativeRight = (0 : Additive G₁ →+ ℝ).toMultiplicativeRight :=
    x₁.ext_hom _ _ fun k => Multiplicative.toAdd.injective
      (by simpa [v] using congrFun hv ⟨k, by omega⟩)
  exact AddMonoidHom.toMultiplicativeRight.injective h0

end ComparisonTheorems.Walker
