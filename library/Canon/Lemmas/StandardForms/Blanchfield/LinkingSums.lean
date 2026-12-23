/-
Linking numbers of integer combinations of classes of curves.
-/
import Canon.Lemmas.Knot.GaussFormula
import Canon.Lemmas.SingularHomology.CirclePower
import Canon.Lemmas.StandardForms.Blanchfield.CurveClass

/-!
# Linking numbers of combinations of curves

A closed curve run `m` times has `m` times the class and `m` times the linking numbers.  So the
linking number of two integer combinations of classes of curves is the combination of the linking
numbers of the curves.

## Main results

* `StandardForms.Blanchfield.curveClass_comp_zpowMap`: the class of a curve run `m` times.
* `StandardForms.Blanchfield.IsLinkingNumber.of_sums`: the linking number of two combinations.
-/

open CategoryTheory AlgebraicTopology Metric Set Knot Topology
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- Running two disjoint closed curves `u` and `v` times multiplies their linking number by
`u * v`. -/
theorem curveLinkingNumber_comp_int_mul {x y : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : ContDiff ℝ 1 x)
    (hy : ContDiff ℝ 1 y) (hpx : Function.Periodic x (2 * Real.pi))
    (hpy : Function.Periodic y (2 * Real.pi)) (hne : ∀ s t, x s ≠ y t) (u v : ℤ) :
    curveLinkingNumber (fun s => x (u * s)) (fun t => y (v * t)) =
      u * v * curveLinkingNumber x y := by
  have hu : ContDiff ℝ 1 fun s => x (u * s) := hx.comp (contDiff_const.mul contDiff_id)
  have hv : ContDiff ℝ 1 fun t => y (v * t) := hy.comp (contDiff_const.mul contDiff_id)
  obtain ⟨k, hk⟩ := exists_int_linkingIntegral hx hy hpx hpy hne
  have h : linkingIntegral (fun s => x (u * s)) (fun t => y (v * t)) =
      4 * Real.pi * (u * v * k : ℤ) := by
    rw [linkingIntegral_comp_int_mul_right hu hy hpy (fun s t => hne _ t) v,
      linkingIntegral_symm hu hy (fun s t => hne _ t),
      linkingIntegral_comp_int_mul_right hy hx hpx (fun s t => (hne t s).symm) u,
      ← linkingIntegral_symm hx hy hne, hk]
    push_cast
    ring
  have h4 : (4 * Real.pi) ≠ 0 := by positivity
  unfold curveLinkingNumber
  rw [h, hk, mul_div_cancel_left₀ _ h4, mul_div_cancel_left₀ _ h4, round_intCast, round_intCast]

end Knot

namespace StandardForms.Blanchfield

variable {X : Type} [TopologicalSpace X]

/-- A closed curve run `m` times has `m` times the class. -/
theorem curveClass_comp_zpowMap (c : C(Circle, X)) (m : ℤ) :
    curveClass (c.comp (Circle.zpowMap m)) = m • curveClass c := by
  have h := Hurewicz.circle_zpow_map (coeffEquiv.{0} ℤ) m (curveClass (ContinuousMap.id Circle))
  have h1 := homologyMap_curveClass (Circle.zpowMap m) (ContinuousMap.id Circle)
  have h2 := homologyMap_curveClass c (Circle.zpowMap m)
  have h3 := homologyMap_curveClass c (ContinuousMap.id Circle)
  rw [ContinuousMap.comp_id] at h1 h3
  rw [← h2, ← h3, ← map_zsmul, ← h1]
  exact congrArg _ h

variable {A B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- **Linking numbers are bilinear.**  For closed curves `α i` and `β j` of two disjoint sets that a
rotated chart shows as smooth curves `x i` and `y j` of `ℝ³`, the linking number of two integer
combinations of their classes is the combination of the linking numbers of the curves. -/
theorem IsLinkingNumber.of_sums (hAB : Disjoint A B)
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hR : LinearMap.det (R.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1) {p q : ℕ}
    (x : Fin p → ℝ → EuclideanSpace ℝ (Fin 3)) (y : Fin q → ℝ → EuclideanSpace ℝ (Fin 3))
    (α : Fin p → C(Circle, A)) (β : Fin q → C(Circle, B)) (hx : ∀ i, ContDiff ℝ ∞ (x i))
    (hy : ∀ j, ContDiff ℝ ∞ (y j))
    (hα : ∀ i s, ((α i (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = R (stereoInv (x i s)))
    (hβ : ∀ j s, ((β j (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = R (stereoInv (y j s))) (u : Fin p → ℤ) (v : Fin q → ℤ) :
    IsLinkingNumber (∑ i, u i • curveClass (α i)) (∑ j, v j • curveClass (β j))
      (∑ i, ∑ j, u i * v j * curveLinkingNumber (x i) (y j)) := by
  have hper : ∀ {Z : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {γ : C(Circle, Z)}
      {z : ℝ → EuclideanSpace ℝ (Fin 3)}, (∀ s, ((γ (Circle.exp s) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
          R (stereoInv (z s))) → Function.Periodic z (2 * Real.pi) := fun {Z γ z} h s => by
    refine stereoInv_injective (Subtype.ext (R.injective ?_))
    rw [← h, ← h, Circle.periodic_exp s]
  have hexp : ∀ (m : ℤ) (s : ℝ), Circle.zpowMap m (Circle.exp s) = Circle.exp (m * s) :=
    fun m s => Circle.ext (by
      show ((Circle.exp s ^ m : Circle) : ℂ) = _
      rw [Circle.coe_zpow, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_int_mul]
      congr 1
      push_cast
      ring)
  refine ⟨hAB, p, q, fun i => (α i).comp (Circle.zpowMap (u i)),
    fun j => (β j).comp (Circle.zpowMap (v j)),
    fun i j => u i * v j * curveLinkingNumber (x i) (y j),
    Finset.sum_congr rfl fun i _ => curveClass_comp_zpowMap _ _,
    Finset.sum_congr rfl fun j _ => curveClass_comp_zpowMap _ _, fun i j =>
      ⟨R, fun s => x i (u i * s), fun t => y j (v j * t), hR,
        (hx i).comp (contDiff_const.mul contDiff_id), (hy j).comp (contDiff_const.mul contDiff_id),
        fun s => ?_, fun s => ?_, ?_⟩, rfl⟩
  · rw [ContinuousMap.comp_apply, hexp, hα]
  · rw [ContinuousMap.comp_apply, hexp, hβ]
  · refine (curveLinkingNumber_comp_int_mul ((hx i).of_le (by simp)) ((hy j).of_le (by simp))
      (hper (hα i)) (hper (hβ j)) (fun s t h => ?_) (u i) (v j)).symm
    refine Set.disjoint_left.1 hAB (α i (Circle.exp s)).2 ?_
    have e : ((α i (Circle.exp s) : A) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        (β j (Circle.exp t) : B) := Subtype.ext (by rw [hα, hβ, h])
    rw [e]
    exact (β j (Circle.exp t)).2

end StandardForms.Blanchfield
