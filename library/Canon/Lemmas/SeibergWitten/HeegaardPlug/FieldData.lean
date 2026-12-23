/-
The data of an exact field in the opposite frame.
-/
import Canon.Lemmas.MonopoleFloer.Levels.StationaryValue
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GrowingBounds
import Canon.Lemmas.SeibergWitten.LargeField.MeanValueFamily
import Canon.Lemmas.SeibergWitten.Reduction.Main

/-!
# The data of an exact field

The monopole equations for an exact field are read in the opposite frame, with a multiple of the
field as perturbation.  This is the exterior derivative of a one-form, so the perturbation is tame,
and the stationary pairs are solutions for the field.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.isTame_opposite`: the perturbation is tame.
* `SeibergWitten.HeegaardPlug.ExactField.isPath_of_isStationary`: the solutions.
* `SeibergWitten.HeegaardPlug.ExactField.exists_dataPath`: the data of a smooth family of fields.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open FurtherProofs.PropertyP (frameVolume_neg_frame isLocalFrameOn_neg_fun)
open SeibergWitten.LargeField (IsPath)
open SeibergWitten.VortexSurface (frameCurl_eq_of_extDeriv_apply)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug.ExactField

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {F : ExactField o}
  {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (h : f = fun k x => -F.frame k x)

include h

/-- The equations for multiples of the field, in both frames. -/
theorem areOpposite_smul (n : M → Fin 3 → ℝ) (r : ℝ) :
    AreOpposite f F.frame (fun x => ∑ k, n x k • f k x) (fun x => F.vector (n x) x)
      (fun _ => (r • F.field, 0)) fun _ => (r • F.field, 0) := by
  subst h
  refine ⟨funext₂ fun k x => (neg_neg _).symm, funext fun x => ?_, fun _ =>
    Prod.ext (neg_neg _).symm neg_zero.symm⟩
  change ∑ k, _ • F.frame k x = -∑ k, n x k • -F.frame k x
  simp only [smul_neg, Finset.sum_neg_distrib, neg_neg]

theorem frameVolume_opposite [MeasurableSpace M] [BorelSpace M] :
    frameVolume f = frameVolume F.frame := by
  rw [h, frameVolume_neg_frame F.isFrame]

/-- The opposite frames of two fields have the same frame matrix. -/
theorem frameMatrix_opposite {G : ExactField o} {f' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (h' : f' = fun k x => -G.frame k x) (x : M) :
    frameMatrix hf f' x = frameMatrix F.isFrame G.frame x :=
  frameMatrix_eq_of_forall_eq_sum_smul hf fun i => by
    rw [h, h']
    simp only [smul_neg, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (sum_frameMatrix_smul F.isFrame G.frame i x).symm

/-- The opposite frames of two fields have the same orientation. -/
theorem det_frameMatrix_opposite_pos {G : ExactField o}
    {f' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (h' : f' = fun k x => -G.frame k x) (x : M) :
    0 < (frameMatrix hf f' x).det := by
  rw [frameMatrix_opposite hf h h']
  exact det_frameMatrix_pos_of_orientation_eq F.isFrame G.isFrame _ x
    ((F.isPositiveFrame.orientation x).trans (G.isPositiveFrame.orientation x).symm)

/-- The field is the curl of its one-form in the opposite frame. -/
theorem frameCurl_opposite (k : Fin 3) (x : M) :
    frameCurl hf (fun k x => -F.form x fun _ => F.frame k x) k x = F.field x k := by
  have h1 : (fun k x => -F.form x fun _ => F.frame k x) = fun k x => F.form x fun _ => f k x :=
    funext₂ fun k x => by
      rw [h]
      exact (map_neg ((ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
        (0 : Fin 1)).symm (F.form x)) (F.frame k x)).symm
  rw [h1]
  refine frameCurl_eq_of_extDeriv_apply (he := hf) F.isSmoothForm (fun x a b => ?_) k x
  have h2 := F.extDeriv_apply x (-a) (-b)
  simp only [map_neg, LinearMap.neg_apply, neg_neg, Pi.neg_apply, neg_smul, ← smul_neg] at h2
  rw [h]
  exact h2

/-- Multiples of the field are exact. -/
theorem exactForm_opposite (r : ℝ) :
    exactForm hf (r • fun (x : M) k => -F.form x fun _ => F.frame k x) = r • F.field := by
  funext x k
  exact (frameCurl_const_mul hf r (fun j =>
    (contMDiff_pi_space.1 F.contMDiff_form.neg j x).mdifferentiableAt (by simp)) k).trans
      (congrArg (r * ·) (frameCurl_opposite hf h k x))

/-- **Multiples of the field are tame perturbations.** -/
theorem isTame_opposite [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (u : (x : M) → TangentSpace (𝓡 3) x) (r : ℝ) : IsTame hf u fun _ => (r • F.field, 0) := by
  have h1 : exactPerturbation hf (r • fun (x : M) k => -F.form x fun _ => F.frame k x) =
      fun _ => (r • F.field, 0) :=
    funext fun _ => Prod.ext (exactForm_opposite hf h r) rfl
  exact h1 ▸ isTame_exactPerturbation
    ((r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp F.contMDiff_form.neg)

/-- **Stationary pairs** in the opposite frame are solutions for the field. -/
theorem isPath_of_isStationary {n : M → Fin 3 → ℝ} {r : ℝ} (hr : 0 < r) {x : MonopoleFloer.Field M}
    (hx : IsStationary hf (fun x => ∑ k, n x k • f k x) (fun _ => (r • F.field, 0)) x) :
    IsPath F.isFrame (fun x => F.vector (n x) x) F.field 0 r fun _ => (-x.1, (√r)⁻¹ • x.2) := by
  have h1 : (fun _ => (r • F.field, 0)) = LargeField.perturbation F.field 0 r :=
    funext fun _ => Prod.ext (funext₂ fun y k => (sub_zero (r * F.field y k)).symm) rfl
  refine LargeField.isPath_of_isStationary (x := oppositeField x) hr
    (h1 ▸ ⟨⟨hx.smooth.1.neg, hx.smooth.2⟩, ?_⟩)
  refine ((areOpposite_smul h n r).gradient hf F.isFrame x).trans ?_
  rw [hx.gradient_eq_zero]
  exact Prod.ext (neg_neg _) neg_zero

omit h

/-- **The data of a smooth family of fields** in the opposite frames. -/
theorem exists_dataPath [CompactSpace M] [T2Space M] {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {G : V → ExactField o} (hE : LargeField.IsFrameFamily fun s => (G s).frame)
    (hG : IsSmoothFunctionFamily fun s => (G s).field) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn0 : ∀ x, n x ≠ 0) (r : ℝ) :
    ∃ P : DataPath M V, (∀ s, P.frame s = fun k x => -(G s).frame k x) ∧ P.direction = n ∧
      ∀ s, P.form s = r • (G s).field := by
  have hf (s : V) := isLocalFrameOn_neg_fun (G s).isFrame
  exact ⟨{
    frame := fun s k x => -(G s).frame k x
    isLocalFrameOn := hf
    contMDiff_frame := fun i j => (hE.frameMatrix (G 0).isFrame i j).congr fun p =>
      congrFun₂ (frameMatrix_opposite (hf 0) rfl rfl p.2) i j
    direction := n
    contMDiff_direction := hn
    direction_ne_zero := hn0
    form := fun s => r • (G s).field
    contMDiff_form := hG.const_smul r
    isTame := fun s => by
      borelize M
      exact isTame_opposite (hf s) rfl _ r }, fun _ => rfl, rfl, fun _ => rfl⟩

end SeibergWitten.HeegaardPlug.ExactField
