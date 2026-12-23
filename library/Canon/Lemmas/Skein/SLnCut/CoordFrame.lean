/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.SweepEnd
import Canon.Lemmas.Skein.SLnCut.SweepLevels

/-!
# Framed curves given in the coordinates of a window

A curve `Γ` and a vector field `Φ` along it in the coordinates of a fibre chart give a framed
curve.  In a sweep window a push acts on it by the affine map `(x, y, h) ↦ (x + w, y, h + ε y)`.

## Main definitions

* `Skein.SLnCut.coordFrame ψ q v`: the tangent vector with the coordinates `v` at `q`.

## Main results

* `Skein.SLnCut.isFramedCurve_coordFrame`: framed curves from coordinates.
* `Skein.SLnCut.IsSweepWindow.tangentMap_wallPush_coordFrame`: pushed vectors.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

noncomputable section

namespace Skein.SLnCut

open Fibred KRel

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The tangent vector with the coordinates `v` at the point with the coordinates `q`. -/
def coordFrame (ψ : Coords → M) (q v : Coords) : TangentBundle I M :=
  tangentMap 𝓘(ℝ, Coords) I ψ ⟨q, v⟩

variable [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] {o : Manifold.Orientation I M}
  {p : M → F} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → M}
  (hF : IsFibreChart o p e ψ)
include hF

/-- The coordinates of `coordFrame ψ q v` are `v`. -/
theorem fibreCoord_coordFrame (q v : Coords) :
    fibreCoord ψ (ψ q) (coordFrame (I := I) ψ q v).2 = v :=
  fibreCoord_mfderiv hF q v

/-- A tangent vector over the chart is given by its coordinates. -/
theorem coordFrame_fibreCoord {x : TangentBundle I M} (hx : x.proj ∈ range ψ) :
    coordFrame ψ (fibreInv ψ x.proj) (fibreCoord ψ x.proj x.2) = x := by
  obtain ⟨z, v⟩ := x
  obtain ⟨q, rfl⟩ := hx
  refine tangentBundle_ext (hF.apply_fibreInv (mem_range_self q)) ?_
  show @Eq E (fibreVec I ψ (fibreInv ψ (ψ q)) (fibreCoord ψ (ψ q) v)) v
  rw [hF.fibreInv_apply]
  exact mfderiv_fibreCoord hF q v

variable {Z : Type*} [TopologicalSpace Z] {Γ Φ : Z → Coords} {s : Set Z}

/-- Continuous coordinates give continuous tangent vectors. -/
theorem continuousOn_coordFrame (hΓ : ContinuousOn Γ s) (hΦ : ContinuousOn Φ s) :
    ContinuousOn (fun z => coordFrame (I := I) ψ (Γ z) (Φ z)) s :=
  (hF.contMDiff.continuous_tangentMap (by simp)).comp_continuousOn
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Coords)).symm.continuous.comp_continuousOn
      (hΓ.prodMk hΦ))

omit [TopologicalSpace Z] in
/-- The velocity in coordinates. -/
theorem curveVelocity_coordFrame_within {γ φ : ℝ → Coords} {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) (hγ : DifferentiableWithinAt ℝ γ s t) :
    @Eq E (curveVelocity (fun t => coordFrame (I := I) ψ (γ t) (φ t)) s t)
      (fibreVec I ψ (γ t) (derivWithin γ s t)) := by
  have h := (hF.contMDiff.mdifferentiableAt (by simp)
    (x := γ t)).hasMFDerivAt.comp_hasMFDerivWithinAt
    t hγ.hasDerivWithinAt.hasFDerivWithinAt.hasMFDerivWithinAt
  refine (congrArg (fun L : ℝ →L[ℝ] E => L 1) (h.mfderivWithin hs.uniqueMDiffWithinAt)).trans ?_
  exact congrArg (fun w => fibreVec I ψ (γ t) w) (one_smul ℝ (derivWithin γ s t))

omit [TopologicalSpace Z] in
/-- The velocity in coordinates at a time of an open set of times. -/
theorem curveVelocity_coordFrame {γ φ : ℝ → Coords} {s : Set ℝ} {t : ℝ} (hs : IsOpen s)
    (ht : t ∈ s) (hγ : ContDiffOn ℝ ∞ γ s) :
    @Eq E (curveVelocity (fun t => coordFrame (I := I) ψ (γ t) (φ t)) s t)
      (fibreVec I ψ (γ t) (deriv γ t)) := by
  rw [← derivWithin_of_isOpen hs ht]
  exact curveVelocity_coordFrame_within hF (hs.uniqueDiffWithinAt ht)
    (hγ.differentiableOn (by simp) t ht)

end Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}

/-- Coordinates on a set of times with unique derivatives give a framed curve. -/
theorem isFramedCurve_coordFrame_within (hψ : IsWallChart o A ch ψ) {γ φ : ℝ → Coords}
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hγ : ContDiffOn ℝ ∞ γ s) (hφ : ContinuousOn φ s)
    (hli : ∀ t ∈ s, LinearIndependent ℝ ![derivWithin γ s t, φ t]) :
    IsFramedCurve (fun t => coordFrame (I := I.prod 𝓘(ℝ, ℝ)) ψ (γ t) (φ t)) s := by
  have hF := hψ.isFibreChart
  refine ⟨hF.contMDiff.comp_contMDiffOn hγ.contMDiffOn,
    continuousOn_coordFrame hF hγ.continuousOn hφ, fun t ht => ?_⟩
  refine (linearIndependent_fibreCoord_iff hF (mem_range_self (γ t))).1 ?_
  have h1 : fibreCoord ψ (ψ (γ t))
      (show TangentSpace (I.prod 𝓘(ℝ, ℝ)) (ψ (γ t)) from
        curveVelocity (fun t => coordFrame (I := I.prod 𝓘(ℝ, ℝ)) ψ (γ t) (φ t)) s t) =
      derivWithin γ s t :=
    (congrArg (fun w : E × ℝ => fibreCoord (I := I.prod 𝓘(ℝ, ℝ)) ψ (ψ (γ t)) w)
      (curveVelocity_coordFrame_within hF (hs t ht) (hγ.differentiableOn (by simp) t ht))).trans
      (fibreCoord_mfderiv hF _ _)
  have h2 := fibreCoord_coordFrame (I := I.prod 𝓘(ℝ, ℝ)) hF (γ t) (φ t)
  have h3 := hli t ht
  rw [← h1, ← h2] at h3
  exact h3

/-- Coordinates on an open set of times give a framed curve. -/
theorem isFramedCurve_coordFrame (hψ : IsWallChart o A ch ψ) {γ φ : ℝ → Coords} {s : Set ℝ}
    (hs : IsOpen s) (hγ : ContDiffOn ℝ ∞ γ s) (hφ : ContinuousOn φ s)
    (hli : ∀ t ∈ s, LinearIndependent ℝ ![deriv γ t, φ t]) :
    IsFramedCurve (fun t => coordFrame (I := I.prod 𝓘(ℝ, ℝ)) ψ (γ t) (φ t)) s :=
  isFramedCurve_coordFrame_within hψ hs.uniqueDiffOn hγ hφ fun t ht => by
    rw [derivWithin_of_isOpen hs ht]
    exact hli t ht

/-- An upward vertical vector in coordinates. -/
theorem coordFrame_single_two (hψ : IsWallChart o A ch ψ) (q : Coords) (r : ℝ) :
    @Eq (E × ℝ) (coordFrame (I := I.prod 𝓘(ℝ, ℝ)) ψ q
      (r • EuclideanSpace.single (2 : Fin 3) 1)).2 ((0 : E), r) :=
  fibreVec_single_two hψ q r

namespace IsSweepWindow

variable {χ : Coords → ℝ} {U : Set Coords} {K : Set (S × ℝ)}
  (hw : IsSweepWindow o A ch ψ χ U K)
include hw

/-- Every push is smooth. -/
theorem contMDiff_wallPush [T2Space S] (a : ℝ × ℝ) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (wallPush ψ χ a) := by
  have hF := hw.isWallChart.isFibreChart
  have hj : ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun z : (ℝ × ℝ) × S × ℝ => implant ψ (fun r => r + pushDisp χ (z.1, r)) z.2 :=
    hF.contMDiff_implant (Φ := fun b r => r + pushDisp χ (b, r))
      (contDiff_snd.add (contDiff_pushDisp hw.contDiff)) hw.hasCompactSupport.isCompact
      fun b r hr => by rw [pushDisp_of_notMem_tsupport b hr, add_zero]
  have hs : ContMDiff (I.prod 𝓘(ℝ, ℝ)) ((𝓘(ℝ, ℝ × ℝ)).prod (I.prod 𝓘(ℝ, ℝ))) ∞
      fun x : S × ℝ => (a, x) := contMDiff_const.prodMk contMDiff_id
  intro x
  exact ContMDiffAt.comp (g := fun z : (ℝ × ℝ) × S × ℝ =>
    implant ψ (fun r => r + pushDisp χ (z.1, r)) z.2) (f := fun x : S × ℝ => (a, x)) x (hj _) (hs x)

/-- In the window a push acts on tangent vectors by the linear map
`(x, y, h) ↦ (x, y, h + ε y)`. -/
theorem tangentMap_wallPush_coordFrame [T2Space S] (a : ℝ × ℝ) {q : Coords} (hq : q ∈ U)
    (v : Coords) :
    tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (wallPush ψ χ a) (coordFrame ψ q v) =
      coordFrame ψ (q + (a.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (a.2 * q 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
        (v + (a.2 * v 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  have hF := hw.isWallChart.isFibreChart
  set G : Coords → Coords := fun r => r + (a.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    (a.2 * r 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) with hG
  have hGd : HasFDerivAt G (ContinuousLinearMap.id ℝ Coords +
      (a.2 • (EuclideanSpace.proj (1 : Fin 3) : Coords →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) q :=
    (hasFDerivAt_id q).add ((((EuclideanSpace.proj (1 : Fin 3) : Coords →L[ℝ] ℝ).hasFDerivAt
      (x := q)).const_mul a.2).smul_const _ |>.const_add _)
  have hPs : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (wallPush ψ χ a) :=
    hw.contMDiff_wallPush a
  have hP : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (wallPush ψ χ a) (ψ q) :=
    hPs.mdifferentiableAt (by simp)
  have h1 := mfderiv_comp q hP (hF.contMDiff.mdifferentiableAt (by simp) (x := q))
  have heq : wallPush ψ χ a ∘ ψ =ᶠ[𝓝 q] ψ ∘ G := by
    filter_upwards [hw.isOpen.mem_nhds hq] with r hr
    exact hw.wallPush_apply a hr
  have h2 := (hF.contMDiff.mdifferentiableAt (by simp) (x := G q)).hasMFDerivAt.comp q
    hGd.hasMFDerivAt
  rw [heq.mfderiv_eq, h2.mfderiv] at h1
  refine tangentBundle_ext (hw.wallPush_apply a hq) ?_
  refine (congrArg (fun L : Coords →L[ℝ] E × ℝ => L v) h1).symm.trans ?_
  show fibreVec (I.prod 𝓘(ℝ, ℝ)) ψ (G q) _ = fibreVec (I.prod 𝓘(ℝ, ℝ)) ψ (G q) _
  congr 1

end IsSweepWindow

end Skein.SLnCut
