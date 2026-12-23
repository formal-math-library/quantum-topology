/-
Tests for immersed discs and framed immersed spheres.
-/
import Canon.Manifold.ImmersedSurface
import Canon.Lemmas.Manifold.HalfSpaceDiscExamples
import Canon.Lemmas.Manifold.HalfSpaceDiscVariants
import Canon.Lemmas.Manifold.HalfSpaceSphereFibre
import Canon.Lemmas.Manifold.HalfSpaceWrappedSphere
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.TubeIntersection.Stable
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Basic

/-!
# Tests for immersed discs and framed immersed spheres

In the half-space of `ℝ⁴`:

* the graph of `1 - |u|²` is a generic immersion of the disc, with a normal thickening;
* a disc lying in the boundary and a disc tangent to the boundary along the circle are not;
* neither is a disc with pinched boundary curve; a thickening leaving the boundary over the
  circle is none, nor is the thickening of a parallel disc;
* a disc crossing itself once is generic; tangent sheets and triple points are not allowed;
* a thickening folded away from the zero section is none;
* the round sphere with the product framing is a framed immersed sphere, and it has intersection
  number `0` with itself; wrapped around a plane it gives one whose core has double points.

In general a disc has no intersection with a sphere that it misses, the intersection number is
unique, and reversing the orientation of the manifold changes its sign.
-/

namespace Manifold
namespace ImmersedSurfaceSanity

open Set Function Filter Module
open scoped Manifold Topology ContDiff
open HalfSpace

noncomputable section

section Disc

open DiscModel

theorem norm_le_of_mem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) : ‖x‖ ≤ 1 := by
  simpa using hx

/-- The coordinates of the standard disc. -/
def discCoord (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) := thickCoord (u, 0)

theorem hasFDerivAt_discCoord (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt discCoord ((fderiv ℝ thickCoord (x, 0)).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))) x :=
  ((contDiff_thickCoord.differentiable (by simp)) (x, 0)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_left x 0)

/-- The differential of the standard disc within the closed disc. -/
theorem mfderivWithin_disc {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    mfderivWithin (𝓡 2) (𝓡∂ 4) disc (Metric.closedBall 0 1) x =
      (fderiv ℝ thickCoord (x, 0)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) :=
  (hasMFDerivWithinAt_symm_comp
    (hasFDerivAt_discCoord x).hasFDerivWithinAt.hasMFDerivWithinAt
    (thickCoord_zero_nonneg (norm_le_of_mem hx))
    fun _ hy => thickCoord_zero_nonneg (norm_le_of_mem hy)).mfderivWithin
      (uniqueMDiffWithinAt_closedDisc hx)

/-- The radial derivative of the height of the standard disc at a point of the circle is `-2`. -/
theorem fderiv_discCoord_radial {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1) :
    ((fderiv ℝ thickCoord (x, 0)).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))) x 0
      = -2 := by
  have h1 : HasFDerivAt (fun u => discCoord u 0)
      ((EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).comp
        ((fderiv ℝ thickCoord (x, 0)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2))))) x :=
    (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp x
      (hasFDerivAt_discCoord x)
  have hg : (fun u => discCoord u 0) = fun u : EuclideanSpace ℝ (Fin 2) => 1 - ‖u‖ ^ 2 := by
    funext u
    rw [discCoord, thickCoord_zero, norm_sq_eq]
    simp
  rw [hg] at h1
  have h2 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) => 1 - ‖u‖ ^ 2)
      (-(2 • innerSL ℝ x)) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_sub 1
  have h : (-(2 • innerSL ℝ x)) x = -2 := by
    rw [neg_apply, smul_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, hx]
    norm_num
  rw [← h, ← h1.unique h2]
  rfl

/-- The standard disc is a generic immersion. -/
theorem isGenericDiscImmersion_disc : IsGenericDiscImmersion disc where
  contMDiffOn := contMDiffOn_symm_comp
    (contDiff_thickCoord.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffOn
    fun _ hy => thickCoord_zero_nonneg (norm_le_of_mem hy)
  injective_mfderivWithin x hx := by
    have hinl : Injective (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))) := fun v w h => congrArg Prod.fst h
    have hinj := (injective_fderiv_thickCoord (p := (x, 0)) (norm_le_of_mem hx)).comp hinl
    rw [mfderivWithin_disc hx]
    exact hinj
  mem_boundary_iff x hx := by
    rw [HalfSpace.mem_boundary_iff, mem_sphere_zero_iff_norm]
    show (thick (x, 0)).1 0 = 0 ↔ _
    rw [val_thick (p := (x, 0)) (norm_le_of_mem hx)]
    exact thickCoord_zero_eq_zero_iff
  transverse_boundary x hx := by
    refine ⟨x, ?_⟩
    rw [mfderivWithin_disc (Metric.sphere_subset_closedBall hx)]
    intro h
    exact absurd ((fderiv_discCoord_radial (mem_sphere_zero_iff_norm.1 hx)).symm.trans h)
      (by norm_num)
  injOn_sphere x hx y hy h := by
    have h' : (thick (x, 0)).1 = (thick (y, 0)).1 := congrArg Subtype.val h
    rw [val_thick (p := (x, 0)) (le_of_eq (mem_sphere_zero_iff_norm.1 hx)),
      val_thick (p := (y, 0)) (le_of_eq (mem_sphere_zero_iff_norm.1 hy))] at h'
    exact congrArg Prod.fst (injective_thickCoord h')
  doublePoints := by
    have hinj : InjOn disc (Metric.ball 0 1) := fun x hx y hy h => by
      have h' : (thick (x, 0)).1 = (thick (y, 0)).1 := congrArg Subtype.val h
      rw [val_thick (p := (x, 0)) (mem_ball_zero_iff.1 hx).le, val_thick (p := (y, 0)) (mem_ball_zero_iff.1 hy).le] at h'
      exact congrArg Prod.fst (injective_thickCoord h')
    refine ⟨fun p => ?_, fun x hx y hy hne h => absurd (hinj hx hy h) hne⟩
    have hs : (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ disc ⁻¹' {p}).Subsingleton :=
      fun a ha b hb => hinj ha.1 hb.1 (ha.2.trans hb.2.symm)
    exact le_trans (Set.encard_le_one_iff_subsingleton.2 hs) (by norm_num)

/-- The rescaled standard disc thickens it. -/
theorem isNormalThickening_thick : IsNormalThickening disc thick where
  contMDiffOn := by
    refine contMDiffOn_symm_comp ?_ fun y hy => thickCoord_zero_nonneg (norm_le_of_mem hy.1)
    exact (contDiff_thickCoord.comp_contMDiff
      (contMDiff_fst.prodMk_space contMDiff_snd)).contMDiffOn
  bijective_mfderivWithin x hx v := by
    have hd : HasMFDerivWithinAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) thickCoord
        (Metric.closedBall 0 1 ×ˢ univ) (x, v) (fderiv ℝ thickCoord (x, v)) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact ((contDiff_thickCoord.differentiable (by simp)) (x, v)).hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt
    have h : mfderivWithin ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) thick
        (Metric.closedBall 0 1 ×ˢ univ) (x, v) = fderiv ℝ thickCoord (x, v) :=
      (hasMFDerivWithinAt_symm_comp hd (thickCoord_zero_nonneg (norm_le_of_mem hx))
        fun y hy => thickCoord_zero_nonneg (norm_le_of_mem hy.1)).mfderivWithin
        (uniqueMDiffWithinAt_closedDisc_prod hx)
    rw [h]
    exact bijective_fderiv_thickCoord (p := (x, v)) (norm_le_of_mem hx)
  apply_zero _ _ := rfl
  mem_boundary_iff x hx v := by
    rw [HalfSpace.mem_boundary_iff, val_thick (p := (x, v)) (norm_le_of_mem hx),
      mem_sphere_zero_iff_norm]
    exact thickCoord_zero_eq_zero_iff

/-- A map of the disc into the boundary is no generic immersion. -/
theorem not_isGenericDiscImmersion_of_mapsTo_boundary {f : EuclideanSpace ℝ (Fin 2) →
    EuclideanHalfSpace 4} (hf : ∀ x, f x ∈ (𝓡∂ 4).boundary (EuclideanHalfSpace 4)) :
    ¬ IsGenericDiscImmersion f := fun h => by
  have := (h.mem_boundary_iff 0 (by simp)).1 (hf 0)
  simp at this

open DiscVariants in
/-- A disc whose boundary curve touches itself is no generic immersion. -/
theorem not_isGenericDiscImmersion_figureEight :
    ¬ IsGenericDiscImmersion ((𝓡∂ 4).symm ∘ figureEightCoord) := fun h => by
  have he := h.injOn_sphere (x₁ := EuclideanSpace.single 1 1) (x₂ := EuclideanSpace.single 1 (-1))
    (by simp) (by simp) (congrArg (𝓡∂ 4).symm figureEightCoord_pinch)
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) he
  norm_num at h1

open DiscVariants in
/-- A thickening which leaves the boundary over the circle is no normal thickening. -/
theorem not_isNormalThickening_tilted :
    ¬ IsNormalThickening disc ((𝓡∂ 4).symm ∘ tiltedCoord) := fun h => by
  have hb := (h.mem_boundary_iff (EuclideanSpace.single 0 1) (by simp)
    (EuclideanSpace.single 1 1)).2 (by simp)
  rw [HalfSpace.mem_boundary_iff, comp_apply, val_symm (tiltedCoord_zero_nonneg (by simp)),
    tiltedCoord_zero] at hb
  simp at hb

open DiscVariants in
/-- A thickening of a parallel disc is no normal thickening of the disc. -/
theorem not_isNormalThickening_shifted :
    ¬ IsNormalThickening disc ((𝓡∂ 4).symm ∘ shiftedCoord) := fun h => by
  have h0 := congrArg (fun p : EuclideanHalfSpace 4 => p.1 3) (h.apply_zero 0 (by simp))
  simp only [comp_apply, disc] at h0
  rw [val_symm (y := shiftedCoord (0, 0)) (by rw [shiftedCoord_zero]; simp),
    val_symm (y := thickCoord (0, 0)) (by simp)] at h0
  simp [shiftedCoord_three] at h0

open DiscExamples in
/-- A disc tangent to the boundary along its circle is no generic immersion. -/
theorem not_isGenericDiscImmersion_tangentDisc :
    ¬ IsGenericDiscImmersion ((𝓡∂ 4).symm ∘ tangentDiscCoord) := by
  intro h
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hx1 : ‖x‖ = 1 := by simp [x]
  obtain ⟨v, hv⟩ := h.transverse_boundary x (by simp [hx1])
  rw [mfderivWithin_closedDisc (show x ∈ Metric.closedBall 0 1 by simp [hx1])
    (hasFDerivAt_tangentDiscCoord x) fun y _ => tangentDiscCoord_zero_nonneg y] at hv
  have h1 : HasFDerivAt (fun u => tangentDiscCoord u 0)
      ((EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).comp
        (fderiv ℝ tangentDiscCoord x)) x :=
    (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp x
      (hasFDerivAt_tangentDiscCoord x)
  rw [funext tangentDiscCoord_zero] at h1
  have h2 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) => (1 - ‖u‖ ^ 2) ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x := by
    refine (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1).pow 2).congr_fderiv ?_
    simp [hx1]
  exact hv (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) (h1.unique h2))

/-- A map of the solid cylinder which forgets the fibre is no thickening. -/
theorem not_isNormalThickening_projection :
    ¬ IsNormalThickening disc fun p => disc p.1 := by
  intro h
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp
  have hb := (h.bijective_mfderivWithin 0 h0 0).1
  have hg : MDifferentiableWithinAt (𝓡 2) (𝓡∂ 4) disc (Metric.closedBall 0 1) 0 :=
    (isGenericDiscImmersion_disc.contMDiffOn 0 h0).mdifferentiableWithinAt (by simp)
  have hcomp : HasMFDerivWithinAt ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4)
      (disc ∘ Prod.fst) (Metric.closedBall 0 1 ×ˢ univ) ((0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 2)))
      ((mfderivWithin (𝓡 2) (𝓡∂ 4) disc (Metric.closedBall 0 1) 0).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))) :=
    HasMFDerivWithinAt.comp (u := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ((0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 2)))
      hg.hasMFDerivWithinAt (hasMFDerivAt_fst
        ((0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 2)))).hasMFDerivWithinAt
      fun y hy => hy.1
  have he : mfderivWithin ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) (fun p : EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) => disc p.1) (Metric.closedBall 0 1 ×ˢ univ) (0, 0) = _ :=
    hcomp.mfderivWithin (uniqueMDiffWithinAt_closedDisc_prod h0)
  rw [he] at hb
  have := congrArg Prod.snd (@hb
    ((0 : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    ((0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 2))) rfl)
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) this
  simp at h1

/-- Only the values over the closed disc matter for a thickening. -/
theorem isNormalThickening_congr {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]
    {f : EuclideanSpace ℝ (Fin 2) → M}
    {F F' : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → M}
    (h : IsNormalThickening f F) (he : EqOn F' F (Metric.closedBall 0 1 ×ˢ univ)) :
    IsNormalThickening f F' where
  contMDiffOn := h.contMDiffOn.congr he
  bijective_mfderivWithin x hx v := by
    rw [mfderivWithin_congr he (he (x := (x, v)) (mk_mem_prod hx (mem_univ v)))]
    exact h.bijective_mfderivWithin x hx v
  apply_zero x hx :=
    (he (x := (x, 0)) (mk_mem_prod hx (mem_univ _))).trans (h.apply_zero x hx)
  mem_boundary_iff x hx v := by
    rw [he (x := (x, v)) (mk_mem_prod hx (mem_univ v))]
    exact h.mem_boundary_iff x hx v

/-- The fibres of the standard thickening, folded along a parallel of the zero section. -/
def fold (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (p.1, p.2 - (p.2 1) ^ 2 • EuclideanSpace.single 1 1)

/-- The differential of the fold on the folding parallel. -/
def foldDeriv : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.snd ℝ _ _ -
    ((EuclideanSpace.proj (1 : Fin 2)).comp (ContinuousLinearMap.snd ℝ _ _)).smulRight
      (EuclideanSpace.single 1 1))

theorem hasFDerivAt_fold {v : EuclideanSpace ℝ (Fin 2)} (hv : v 1 = 1 / 2) :
    HasFDerivAt fold foldDeriv ((0 : EuclideanSpace ℝ (Fin 2)), v) := by
  have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      (p.2 1) ^ 2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (((EuclideanSpace.proj (1 : Fin 2)).comp (ContinuousLinearMap.snd ℝ _ _)).smulRight
        (EuclideanSpace.single 1 1)) ((0 : EuclideanSpace ℝ (Fin 2)), v) := by
    refine (((((EuclideanSpace.proj (1 : Fin 2)).comp (ContinuousLinearMap.snd ℝ
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))).hasFDerivAt).pow 2).congr_fderiv
      ?_).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    simp [hv]
  exact (hasFDerivAt_fst (p := ((0 : EuclideanSpace ℝ (Fin 2)), v))).prodMk
    (hasFDerivAt_snd.sub h1)

theorem foldDeriv_single :
    foldDeriv ((0 : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single 1 1) = 0 := by
  simp [foldDeriv]

/-- A map which is a thickening near the zero section and folds further out is no thickening. -/
theorem not_isNormalThickening_folded : ¬ IsNormalThickening disc (thick ∘ fold) := by
  intro h
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 2), v 1 = 1 / 2 := ⟨!₂[0, 1 / 2], by simp⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp
  have hd : HasMFDerivWithinAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (thickCoord ∘ fold) (Metric.closedBall 0 1 ×ˢ univ) (0, v)
      ((fderiv ℝ thickCoord (fold (0, v))).comp foldDeriv) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (((contDiff_thickCoord.differentiable (by simp)) _).hasFDerivAt.comp _
      (hasFDerivAt_fold hv)).hasFDerivWithinAt.hasMFDerivWithinAt
  have hm := (hasMFDerivWithinAt_symm_comp hd (thickCoord_zero_nonneg (norm_le_of_mem h0))
      fun y hy => thickCoord_zero_nonneg (norm_le_of_mem hy.1)).mfderivWithin
      (uniqueMDiffWithinAt_closedDisc_prod h0)
  have hz : mfderivWithin ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) (thick ∘ fold)
      (Metric.closedBall 0 1 ×ˢ univ) (0, v)
        ((0 : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single 1 1) = 0 := by
    erw [hm]
    exact (congrArg (fderiv ℝ thickCoord (fold (0, v))) foldDeriv_single).trans (map_zero _)
  have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => q.2 1)
    ((h.bijective_mfderivWithin 0 h0 v).1 (hz.trans (map_zero _).symm))
  exact one_ne_zero (α := ℝ) (((PiLp.single_eq_same 2 _ _).symm.trans this).trans rfl)

open DiscExamples

/-- The disc with a cusp at the origin is no generic immersion. -/
theorem not_isGenericDiscImmersion_cusp :
    ¬ IsGenericDiscImmersion ((𝓡∂ 4).symm ∘ cuspCoord) := by
  intro h
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Metric.mem_closedBall_self zero_le_one
  have hi : Injective (fderiv ℝ cuspCoord (0 : EuclideanSpace ℝ (Fin 2))) :=
    (mfderivWithin_closedDisc h0 (hasFDerivAt_cuspCoord 0)
      fun y hy => cuspCoord_zero_nonneg hy) ▸ h.injective_mfderivWithin 0 h0
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
    (hi (fderiv_cuspCoord_zero.trans (map_zero _).symm))
  simp at this

/-- A disc which does not reach the boundary is no generic immersion. -/
theorem not_isGenericDiscImmersion_lifted :
    ¬ IsGenericDiscImmersion ((𝓡∂ 4).symm ∘ liftedCoord) := by
  intro h
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp [x]
  have := (h.mem_boundary_iff x hx).2 (by simp [x])
  rw [HalfSpace.mem_boundary_iff, comp_apply, val_symm (liftedCoord_zero_pos hx).le] at this
  exact (liftedCoord_zero_pos hx).ne' this

/-- A triple point is not a transverse double point, although each two sheets are transverse. -/
theorem not_hasTransverseDoublePointsOn_triple :
    ¬ HasTransverseDoublePointsOn (𝓡 2) ((𝓡∂ 4).symm ∘ tripleCoord) nodes := by
  rintro ⟨h, -⟩
  have hs : nodes ∩ ((𝓡∂ 4).symm ∘ tripleCoord) ⁻¹'
      {(𝓡∂ 4).symm (tripleCoord (nodePoint 0))} = nodes :=
    inter_eq_left.2 fun x hx => congrArg (𝓡∂ 4).symm (tripleCoord_node hx)
  have h3 := h ((𝓡∂ 4).symm (tripleCoord (nodePoint 0)))
  rw [hs, encard_nodes] at h3
  norm_num at h3

/-- A disc which crosses itself once, transversely, is a generic immersion. -/
theorem isGenericDiscImmersion_crossed :
    IsGenericDiscImmersion ((𝓡∂ 4).symm ∘ crossedCoord) where
  contMDiffOn := contMDiffOn_symm_comp contDiff_crossedCoord.contMDiff.contMDiffOn
    fun _ hy => crossedCoord_zero_nonneg hy
  injective_mfderivWithin x hx := by
    rw [mfderivWithin_closedDisc hx (hasFDerivAt_crossedCoord x)
      fun y hy => crossedCoord_zero_nonneg hy]
    exact injective_fderiv_crossedCoord x
  mem_boundary_iff x hx := by
    rw [HalfSpace.mem_boundary_iff, comp_apply, val_symm (crossedCoord_zero_nonneg hx),
      crossedCoord_zero, mem_sphere_zero_iff_norm, sub_eq_zero, eq_comm, sq_eq_one_iff]
    exact or_iff_left (by linarith [norm_nonneg x])
  transverse_boundary x hx := by
    refine ⟨x, ?_⟩
    rw [mfderivWithin_closedDisc (Metric.sphere_subset_closedBall hx) (hasFDerivAt_crossedCoord x)
      fun y hy => crossedCoord_zero_nonneg hy]
    exact (radial_apply_zero (hasFDerivAt_crossedCoord x) crossedCoord_zero
      (mem_sphere_zero_iff_norm.1 hx)).trans_ne (by norm_num)
  injOn_sphere a ha b hb h := by
    by_contra hne
    have h' : crossedCoord a = crossedCoord b :=
      (val_symm (crossedCoord_zero_nonneg (Metric.sphere_subset_closedBall ha))).symm.trans
        ((congrArg Subtype.val h).trans
          (val_symm (crossedCoord_zero_nonneg (Metric.sphere_subset_closedBall hb))))
    obtain ⟨h1, -, -, h4⟩ := crossedCoord_eq_iff hne h'
    have hn := DiscModel.norm_sq_eq a
    rw [mem_sphere_zero_iff_norm.1 ha, h1, h4] at hn
    norm_num at hn
  doublePoints := by
    have h0 : ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        0 ≤ crossedCoord x 0 := fun hx => crossedCoord_zero_nonneg (Metric.ball_subset_closedBall hx)
    have hval : ∀ {a b}, a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        b ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        ((𝓡∂ 4).symm ∘ crossedCoord) a = ((𝓡∂ 4).symm ∘ crossedCoord) b →
        crossedCoord a = crossedCoord b := fun ha hb h =>
      (val_symm (h0 ha)).symm.trans ((congrArg Subtype.val h).trans (val_symm (h0 hb)))
    refine ⟨fun p => ?_, fun x hx y hy hne h z => ?_⟩
    · rcases eq_empty_or_nonempty (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
        ((𝓡∂ 4).symm ∘ crossedCoord) ⁻¹' {p}) with he | ⟨a, ha, hap⟩
      · rw [he]
        simp
      · refine le_trans (encard_le_encard
          (t := {a, WithLp.toLp 2 ![-a 0, 0]}) fun b ⟨hb, hbp⟩ => ?_) (le_trans (encard_insert_le _ _)
            (by rw [encard_singleton]; norm_num))
        rcases eq_or_ne a b with rfl | hne
        · exact Or.inl rfl
        · obtain ⟨-, h2, h3, -⟩ := crossedCoord_eq_iff hne (hval ha hb (hap.trans hbp.symm))
          refine Or.inr ?_
          ext i
          fin_cases i <;> [exact h3; exact h2]
    · obtain ⟨u, w, huw⟩ := span_crossedCoord hne (hval hx hy h) z
      have hd : ∀ a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          mfderiv (𝓡 2) (𝓡∂ 4) ((𝓡∂ 4).symm ∘ crossedCoord) a = fderiv ℝ crossedCoord a :=
        fun a ha => by
          rw [← mfderivWithin_closedDisc (Metric.ball_subset_closedBall ha)
            (hasFDerivAt_crossedCoord a) fun y hy => crossedCoord_zero_nonneg hy]
          exact (mfderivWithin_of_mem_nhds
            (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ha)
              Metric.ball_subset_closedBall)).symm
      refine ⟨(u, w), ?_⟩
      unfold sumDeriv
      rw [hd x hx, hd y hy]
      exact huw

/-- Two sheets with a common tangent plane are no transverse double point. -/
theorem not_hasTransverseDoublePointsOn_tangent :
    ¬ HasTransverseDoublePointsOn (𝓡 2) ((𝓡∂ 4).symm ∘ tangentSheets)
      {nodePoint 0, nodePoint 1} := by
  rintro ⟨-, h⟩
  have h0 : ∀ a, 0 ≤ tangentSheets a 0 := fun _ => zero_le_one
  have hd : ∀ a : EuclideanSpace ℝ (Fin 2),
      mfderiv (𝓡 2) (𝓡∂ 4) ((𝓡∂ 4).symm ∘ tangentSheets) a = fderiv ℝ tangentSheets a := fun a =>
    (hasMFDerivWithinAt_univ.1 (hasMFDerivWithinAt_symm_comp
      ((contDiff_tangentSheets.differentiable (by simp)) a).hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt
      (h0 a) fun b _ => h0 b)).mfderiv
  obtain ⟨⟨u, w⟩, hz⟩ := h _ (Or.inl rfl) _ (Or.inr rfl) nodePoint_zero_ne_one
    (congrArg (𝓡∂ 4).symm tangentSheets_node) (EuclideanSpace.single 3 1)
  unfold sumDeriv at hz
  rw [hd, hd] at hz
  have h3 : fderiv ℝ tangentSheets (nodePoint 0) u 3 + fderiv ℝ tangentSheets (nodePoint 1) w 3 =
      (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) 3 :=
    congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 3) hz
  rw [fderiv_tangentSheets_three, fderiv_tangentSheets_three] at h3
  simp at h3

end Disc

section Sphere

open SphereModel

attribute [local instance] SphereModel.fact_finrank

/-- The round sphere with its product framing. -/
def roundSphere : FramedImmersedSphere (EuclideanHalfSpace 4) where
  toFun := framed
  contMDiff := contMDiff_framed
  bijective_mfderiv := bijective_mfderiv_framed
  mem_interior p := by
    rw [HalfSpace.mem_interior_iff, val_framed, coord_zero]
    exact Real.exp_pos _
  doublePoints := by
    have hinj : Injective fun x => framed (x, (0 : EuclideanSpace ℝ (Fin 2))) := fun x y h => by
      have h' := congrArg Subtype.val h
      rw [val_framed, val_framed] at h'
      exact congrArg Prod.fst (injective_coord h')
    refine ⟨fun p => ?_, fun x _ y _ hne h => absurd (hinj h) hne⟩
    have hs : ((univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∩
        (fun x => framed (x, (0 : EuclideanSpace ℝ (Fin 2)))) ⁻¹' {p}).Subsingleton :=
      fun a ha b hb => hinj (ha.2.trans hb.2.symm)
    exact le_trans (Set.encard_le_one_iff_subsingleton.2 hs) (by norm_num)

/-- The core of the round sphere lies at height `1` and is injective. -/
theorem val_core_roundSphere (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (roundSphere.core x).1 0 = 1 := by
  show (framed (x, 0)).1 0 = 1
  rw [val_framed, coord_zero]
  simp

theorem injective_core_roundSphere : Injective roundSphere.core := fun x y h => by
  have h' : (framed (x, 0)).1 = (framed (y, 0)).1 := congrArg Subtype.val h
  rw [val_framed, val_framed] at h'
  exact congrArg Prod.fst (injective_coord h')

/-- There is a framed sphere with embedded core. -/
theorem exists_framedImmersedSphere_injective :
    ∃ g : FramedImmersedSphere (EuclideanHalfSpace 4), Injective g.core :=
  ⟨roundSphere, injective_core_roundSphere⟩

/-- There is a framed sphere whose core is not injective. -/
theorem exists_framedImmersedSphere_not_injective :
    ∃ g : FramedImmersedSphere (EuclideanHalfSpace 4), ¬ Injective g.core :=
  WrappedSphere.exists_not_injective_core

/-- The immersion of a framed sphere is not constant along the fibres. -/
theorem not_exists_constant_on_fibres :
    ¬ ∃ g : FramedImmersedSphere (EuclideanHalfSpace 4),
      g.toFun = g.core ∘ Prod.fst := by
  rintro ⟨g, hg⟩
  have hb := (g.bijective_mfderiv (pole, 0)).1
  have hd := (g.contMDiff (pole, 0)).mdifferentiableAt (by simp)
  have hz : ∀ u : EuclideanSpace ℝ (Fin 2),
      mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) g.toFun (pole, 0) ((0 : EuclideanSpace ℝ (Fin 2)), u)
        = 0 := fun u => by
    refine (mfderiv_prod_eq_add_apply (v := ((0 : EuclideanSpace ℝ (Fin 2)), u)) hd).trans ?_
    have hc : (fun z : EuclideanSpace ℝ (Fin 2) => g.toFun (pole, z)) = fun _ => g.core pole :=
      funext fun z => congrFun hg (pole, z)
    rw [hc, mfderiv_const]
    exact (add_zero _).trans (map_zero _)
  have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => p.2 0)
    (@hb ((0 : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      ((0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 2)))
      ((hz _).trans (hz _).symm))
  simp at this

/-- For one orientation of the half-space the fibre has intersection number `1` with the round
sphere, and the same signed count of common points with its core. -/
theorem exists_hasIntersectionNumber_fibre_one :
    ∃ o : Orientation (𝓡∂ 4) (EuclideanHalfSpace 4),
      roundSphere.HasIntersectionNumber o (Orientation.euclidean 2) fibre 1 ∧
        intersectionNumber (Orientation.euclidean 2) (sphereOrientation 2) o fibre
          roundSphere.core = 1 := by
  obtain ⟨o, h⟩ := exists_orientation_fibre
  exact ⟨o, Eventually.of_forall fun v => h v, (h 0).2⟩

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- The plane has nonzero vectors arbitrarily near the origin. -/
theorem neBot_punctured : NeBot (𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2))) :=
  inferInstance

/-- A surface missing all the small pushoffs has intersection number `0`. -/
theorem hasIntersectionNumber_zero_of_disjoint (g : FramedImmersedSphere M)
    (o : Orientation (𝓡∂ 4) M) (oA : Orientation IA A) {f : A → M}
    (h : ∀ᶠ v in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)), ∀ a b, f a ≠ g.pushoff v b) :
    g.HasIntersectionNumber o oA f 0 :=
  h.mono fun _ hv => ⟨fun a b he => absurd he (hv a b),
    intersectionNumber_eq_zero_of_forall_ne _ _ _ hv⟩

/-- The round sphere has intersection number `0` with itself. -/
theorem hasIntersectionNumber_self_roundSphere
    (o : Orientation (𝓡∂ 4) (EuclideanHalfSpace 4)) :
    roundSphere.HasIntersectionNumber o (sphereOrientation 2) roundSphere.core 0 := by
  refine hasIntersectionNumber_zero_of_disjoint _ _ _ ?_
  filter_upwards [self_mem_nhdsWithin] with v hv a b h
  have h' : (framed (a, 0)).1 = (framed (b, v)).1 := congrArg Subtype.val h
  rw [val_framed, val_framed] at h'
  exact hv (congrArg Prod.snd (injective_coord h')).symm

/-- A framed sphere can have intersection number `0` with itself. -/
theorem exists_hasIntersectionNumber_self :
    ∃ (g : FramedImmersedSphere (EuclideanHalfSpace 4))
      (o : Orientation (𝓡∂ 4) (EuclideanHalfSpace 4)),
      g.HasIntersectionNumber o (sphereOrientation 2) g.core 0 :=
  ⟨roundSphere, halfSpaceOrientation, hasIntersectionNumber_self_roundSphere _⟩

/-- The intersection number is unique. -/
theorem hasIntersectionNumber_unique {g : FramedImmersedSphere M} {o : Orientation (𝓡∂ 4) M}
    {oA : Orientation IA A} {f : A → M} {k l : ℤ} (hk : g.HasIntersectionNumber o oA f k)
    (hl : g.HasIntersectionNumber o oA f l) : k = l := by
  obtain ⟨v, hv⟩ := (hk.and hl).exists
  exact hv.1.2.symm.trans hv.2.2

/-- A surface tangent to every pushoff has no intersection number. -/
theorem not_hasIntersectionNumber_of_not_transverse {g : FramedImmersedSphere M}
    {o : Orientation (𝓡∂ 4) M} {oA : Orientation IA A} {f : A → M} {k : ℤ}
    (h : ∀ v, ¬ Transverse IA (𝓡 2) (𝓡∂ 4) f (g.pushoff v)) :
    ¬ g.HasIntersectionNumber o oA f k := fun hk => by
  obtain ⟨v, hv⟩ := hk.exists
  exact h v hv.1

/-- Reversing the orientation of the manifold changes the sign. -/
theorem hasIntersectionNumber_neg {g : FramedImmersedSphere M} {o : Orientation (𝓡∂ 4) M}
    {oA : Orientation IA A} {f : A → M} {k : ℤ} (hk : g.HasIntersectionNumber o oA f k) :
    g.HasIntersectionNumber (-o) oA f (-k) :=
  hk.mono fun _ hv => ⟨hv.1, by rw [intersectionNumber_neg_target, hv.2]⟩

/-- Reversing the orientation of the surface changes the sign. -/
theorem hasIntersectionNumber_neg_source {g : FramedImmersedSphere M} {o : Orientation (𝓡∂ 4) M}
    {oA : Orientation IA A} {f : A → M} {k : ℤ} (hk : g.HasIntersectionNumber o oA f k) :
    g.HasIntersectionNumber o (-oA) f (-k) :=
  hk.mono fun _ hv => ⟨hv.1, by rw [intersectionNumber_neg_left, hv.2]⟩

/-- For a compact surface transverse to the core the intersection number read on the pushoffs is
the signed count of its common points with the core. -/
theorem hasIntersectionNumber_of_compactSpace [T2Space M] {B : Type*} [TopologicalSpace B]
    [T2Space B] [CompactSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]
    [IsManifold (𝓡 2) ∞ B] (g : FramedImmersedSphere M) (o : Orientation (𝓡∂ 4) M)
    (oB : Orientation (𝓡 2) B) {f : B → M} (hf : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ f)
    (htr : Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) f g.core) :
    g.HasIntersectionNumber o oB f
      (intersectionNumber oB (sphereOrientation 2) o f g.core) := by
  have hG : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ g.toFun := fun z =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun y => g.contMDiff y)
      (g.bijective_mfderiv z)
  exact (eventually_intersectionNumber_pushoff_eq (oA := oB) (oB := sphereOrientation 2) (oN := o)
    (v₀ := 0) hG hf isCompact_univ isCompact_univ
    (Eventually.of_forall fun _ _ _ _ => ⟨trivial, trivial⟩)
    (fun _ _ _ => by simp) htr).filter_mono nhdsWithin_le_nhds

/-- The core is the restriction of the immersion to `S² × 0`. -/
theorem core_apply (g : FramedImmersedSphere M)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : g.core x = g.toFun (x, 0) :=
  rfl

end Sphere

end

end ImmersedSurfaceSanity
end Manifold
