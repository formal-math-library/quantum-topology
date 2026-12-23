/-
Intersection signs and pulled-back orientations.
-/
import Canon.Lemmas.LinearAlgebra.Orientation.Congr
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# Intersection signs and pulled-back orientations

An injective map with bijective differentials keeps the signs of intersection points, its source
oriented by the pull-back: intersections in a domain can be computed in the space around it.

## Main results

* `Manifold.intersectionSign_comap_of_eq`, `Manifold.intersectionSign_comap`
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold

universe u u'

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN HN : Type u} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
  {EP HP : Type u'} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]
  {oA : Orientation IA A} {oB : Orientation IB B}

/-- **A map with bijective differentials keeps the sign of a common point**, for the pulled-back
orientation. -/
theorem intersectionSign_comap_of_eq (oP : Orientation IP P) {j : N → P} (hj : ContMDiff IN IP 1 j)
    (hj' : ∀ x, Function.Bijective (mfderiv IN IP j x))
    {f : A → N} {g : B → N} {a : A} {b : B} (he : f a = g b) (hf : MDifferentiableAt IA IN f a)
    (hg : MDifferentiableAt IB IN g b) :
    intersectionSign oA oB (oP.comap j hj hj') f g a b =
      intersectionSign oA oB oP (j ∘ f) (j ∘ g) a b := by
  classical
  let D : EN ≃ₗ[ℝ] EP := LinearEquiv.ofBijective
    (show EN →ₗ[ℝ] EP from (mfderiv IN IP j (f a)).toLinearMap) (hj' (f a))
  let φ := sumDeriv IA IB IN f g a b
  have hcomp : sumDeriv IA IB IP (j ∘ f) (j ∘ g) a b = D.toLinearMap.comp φ := by
    have h1 := mfderiv_comp a ((hj (f a)).mdifferentiableAt one_ne_zero) hf
    have h2 := mfderiv_comp b ((hj (g b)).mdifferentiableAt one_ne_zero) hg
    rw [← he] at h2
    refine LinearMap.ext fun p => ?_
    change (show EP from mfderiv IA IP (j ∘ f) a p.1) + (show EP from mfderiv IB IP (j ∘ g) b p.2) =
      D ((show EN from mfderiv IA IN f a p.1) + (show EN from mfderiv IB IN g b p.2))
    rw [map_add, h1, h2]
    rfl
  by_cases hb : Function.Bijective φ
  swap
  · rw [intersectionSign_of_not_bijective hb, intersectionSign_of_not_bijective]
    rw [hcomp]
    intro hc
    exact hb ((Function.Bijective.of_comp_iff' D.bijective _).1 hc)
  have hb' : Function.Bijective (sumDeriv IA IB IP (j ∘ f) (j ∘ g) a b) := by
    rw [hcomp]
    exact D.bijective.comp hb
  let L := LinearEquiv.ofBijective φ hb
  have heq : LinearEquiv.ofBijective _ hb' = L.trans D := LinearEquiv.toLinearMap_injective hcomp
  unfold intersectionSign
  rw [dif_pos ⟨he, hb⟩, dif_pos ⟨congrArg j he, hb'⟩]
  change (if _root_.Orientation.congr L (_root_.Orientation.prod _ _) =
      (_root_.Orientation.congr D).symm (oP.toFun (j (f a))) then (1 : ℤ) else -1) =
    (if _root_.Orientation.congr (LinearEquiv.ofBijective _ hb')
      (_root_.Orientation.prod _ _) = oP.toFun (j (f a)) then (1 : ℤ) else -1)
  rw [heq, _root_.Orientation.congr_trans_apply]
  exact if_congr (Equiv.eq_symm_apply _) rfl rfl

/-- **A map with bijective differentials keeps the signs**, for the pulled-back orientation. -/
theorem intersectionSign_comap (oP : Orientation IP P) {j : N → P} (hj : ContMDiff IN IP 1 j)
    (hj' : ∀ x, Function.Bijective (mfderiv IN IP j x)) (hinj : Function.Injective j)
    {f : A → N} {g : B → N} {a : A} {b : B} (hf : MDifferentiableAt IA IN f a)
    (hg : MDifferentiableAt IB IN g b) :
    intersectionSign oA oB (oP.comap j hj hj') f g a b =
      intersectionSign oA oB oP (j ∘ f) (j ∘ g) a b := by
  by_cases he : f a = g b
  · exact intersectionSign_comap_of_eq oP hj hj' he hf hg
  · rw [intersectionSign_of_ne he,
      intersectionSign_of_ne (f := j ∘ f) (g := j ∘ g) fun e => he (hinj e)]

end Manifold
