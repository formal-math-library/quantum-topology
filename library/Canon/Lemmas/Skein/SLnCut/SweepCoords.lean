import Canon.Lemmas.Skein.SLnCut.SweepShift
import Canon.Lemmas.Skein.SLnCut.Turning

/-!
# Framed curves in the coordinates of a window

The velocity of a framed curve read in a fibre chart is the derivative of the curve read there,
coordinates of tangent vectors keep independence, and a shift of a window changes the coordinates
of a tangent vector by the differential of its field.

## Main definitions

* `Skein.SLnCut.coordX ψ F`: the coordinate `x` along a framed curve.

## Main results

* `Skein.SLnCut.hasDerivWithinAt_fibreInv`: velocities.
* `Skein.SLnCut.IsSweepWindow.fibreCoord_tangentMap_sweepShift`: shifted vectors.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

noncomputable section

namespace Skein.SLnCut

open Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  (hF : IsFibreChart o p e ψ)
include hF

/-- The velocity of a framed curve, in coordinates, is the derivative of the coordinates. -/
theorem hasDerivWithinAt_fibreInv {γ : ℝ → TangentBundle I M} {s : Set ℝ} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I (fun r => (γ r).proj) s t)
    (ht : (γ t).proj ∈ range ψ) :
    HasDerivWithinAt (fun r => fibreInv ψ (γ r).proj)
      (fibreCoord ψ (γ t).proj (curveVelocity γ s t)) s t := by
  have h := (((hF.contMDiffAt_fibreInv ht).mdifferentiableAt (by simp)).hasMFDerivAt
    ).comp_hasMFDerivWithinAt t hγ.hasMFDerivWithinAt
  have h' : HasFDerivWithinAt (fun r => fibreInv ψ (γ r).proj)
      (((mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fibreInv ψ) (γ t).proj).comp
        (mfderivWithin 𝓘(ℝ, ℝ) I (fun r => (γ r).proj) s t) :) :
          ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) s t :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h
  obtain ⟨L, hL, hL1⟩ : ∃ L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivWithinAt (fun r => fibreInv ψ (γ r).proj) L s t ∧
        L 1 = fibreCoord ψ (γ t).proj (curveVelocity γ s t) := ⟨_, h', rfl⟩
  exact hL1 ▸ hL.hasDerivWithinAt

/-- Coordinates are injective on each tangent space over the image of the chart. -/
theorem injective_fibreCoord {x : M} (hx : x ∈ range ψ) :
    Function.Injective (fibreCoord (I := I) ψ x) := by
  obtain ⟨q, rfl⟩ := hx
  exact Function.LeftInverse.injective
    (g := fun w => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ q w) (mfderiv_fibreCoord hF q)

/-- Two vectors are independent exactly if their coordinates are. -/
theorem linearIndependent_fibreCoord_iff {x : M} (hx : x ∈ range ψ) {v w : TangentSpace I x} :
    LinearIndependent ℝ ![fibreCoord ψ x v, fibreCoord ψ x w] ↔ LinearIndependent ℝ ![v, w] := by
  have h := (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fibreInv ψ) x).toLinearMap
    |>.linearIndependent_iff (v := ![v, w]) (LinearMap.ker_eq_bot.2 (injective_fibreCoord hF hx))
  refine Iff.trans ?_ h
  rw [show ![fibreCoord ψ x v, fibreCoord ψ x w] = _ ∘ ![v, w] from
    funext fun i => by fin_cases i <;> rfl]
  rfl

end Skein.SLnCut

namespace Skein.SLnCut.IsSweepWindow

open KRel Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {o : Manifold.Orientation I S} {A : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {χ : EuclideanSpace ℝ (Fin 3) → ℝ}
  {U : Set (EuclideanSpace ℝ (Fin 3))} {K : Set (S × ℝ)}
  {G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  (hw : IsSweepWindow o A e ψ χ U K)
include hw

/-- In the window a shift changes coordinates of tangent vectors by the differential of its
field. -/
theorem fibreCoord_tangentMap_sweepShift (hG : ContDiff ℝ ∞ G) (v : ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ U) (z : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (ψ q)) :
    fibreCoord ψ (sweepShift ψ χ G v (ψ q))
        (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (sweepShift ψ χ G v) (ψ q) z) =
      fibreCoord ψ (ψ q) z + v • fderiv ℝ G q (fibreCoord ψ (ψ q) z) := by
  have hF := hw.isWallChart.isFibreChart
  set Φ := sweepShift ψ χ G v
  have hΦ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ Φ :=
    (hw.contMDiff_sweepShift hG).comp (contMDiff_const.prodMk contMDiff_id)
  have hΦq : Φ (ψ q) ∈ range ψ := ⟨_, (hw.sweepShift_apply v q).symm⟩
  have h1 := mfderiv_comp (ψ q) ((hF.contMDiffAt_fibreInv hΦq).mdifferentiableAt (by simp))
    (hΦ.mdifferentiableAt (by simp) (x := ψ q))
  have hA : HasFDerivAt (fun r => r + v • G r)
      (ContinuousLinearMap.id ℝ _ + v • fderiv ℝ G q) (fibreInv ψ (ψ q)) := by
    rw [hF.fibreInv_apply]
    exact (hasFDerivAt_id q).add ((hG.differentiable (by simp) q).hasFDerivAt.const_smul v)
  have h2 := hA.hasMFDerivAt.comp (ψ q)
    ((hF.contMDiffAt_fibreInv (mem_range_self q)).mdifferentiableAt (by simp)).hasMFDerivAt
  have heq : fibreInv ψ ∘ Φ =ᶠ[𝓝 (ψ q)] (fun r => r + v • G r) ∘ fibreInv ψ := by
    filter_upwards [hw.isOpen_image.mem_nhds ⟨q, hq, rfl⟩] with x hx
    obtain ⟨r, hr, rfl⟩ := hx
    simp only [Function.comp_apply, Φ, hw.sweepShift_apply, hF.fibreInv_apply, hw.eq_one r hr,
      mul_one]
  rw [heq.mfderiv_eq, h2.mfderiv] at h1
  exact (congrArg (fun L : (E × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L z) h1).symm

end Skein.SLnCut.IsSweepWindow

namespace Skein.SLnCut

open Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The coordinate across the wall, in the chart `ψ`, along the framed curve `F`. -/
def coordX (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ)
    (F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (t : ℝ) : ℝ :=
  fibreInv ψ (F t).proj 0

end Skein.SLnCut
