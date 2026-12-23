/-
Vacua in a rotated frame.
-/
import Canon.Lemmas.SeibergWitten.FrameRotation.Bounds
import Canon.Lemmas.SeibergWitten.FrameRotation.Field
import Canon.Lemmas.SeibergWitten.FrameRotation.SmoothJets
import Canon.Lemmas.SeibergWitten.LargeField.Vacuum

/-!
# Vacua in a rotated frame

Let two frames differ by a rotation at every point.  Then the vacua of one are those of the other,
and their curvatures are rotated.

## Main definition

* `SeibergWitten.LargeField.rotatedField`: a pair in the other frame.

## Main results

* `SeibergWitten.LargeField.starCurvature_rotatedField`: the curvature.
* `SeibergWitten.LargeField.IsVacuum.rotatedField`: the vacua.
-/

open Manifold MonopoleFloer Set
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The pair `x` in the rotated frame `e'`. -/
def rotatedField (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (u : (y : Y) → TangentSpace (𝓡 3) y)
    (x : MonopoleFloer.Field Y) : MonopoleFloer.Field Y :=
  (fun y => (rotatedConfiguration he e' u x.2 x.1 y).2,
    fun y => (rotatedConfiguration he e' u x.2 x.1 y).1)

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
  (hA : ∀ y, frameMatrix he e' y * (frameMatrix he e' y)ᵀ = 1)
  (hdet : ∀ y, (frameMatrix he e' y).det = 1) {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y)) (hu0 : ∀ y, u y ≠ 0)
  {x : MonopoleFloer.Field Y} {v : Y → Fin 3 → ℝ} {y : Y}

include he' hu hu0 in
/-- The pair in the rotated frame is smooth. -/
theorem contMDiffAt_rotatedField (h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ x.1 y)
    (h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x.2 y) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (rotatedField he e' u x).1 y ∧
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (rotatedField he e' u x).2 y := by
  have h := contMDiffAt_rotatedConfiguration he he' hu hu0 (w := fun y => (x.2 y, x.1 y))
    (h2.prodMk_space h1)
  exact ⟨(ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.contMDiffAt.comp y h,
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.contMDiffAt.comp y h⟩

include hA hdet hu hu0 in
/-- The curvature and the Dirac operator in the rotated frame. -/
private theorem seibergWittenAt_rotatedField (h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ x.1 y)
    (h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x.2 y) :
    let J (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (x : MonopoleFloer.Field Y) :=
      ((x.2 y, x.1 y), fun k => (frameDeriv e k x.2 y, frameDeriv e k x.1 y))
    seibergWittenAt he' u 0 y (J e' (rotatedField he e' u x)) =
      (rotQ (frameMatrix he e' y) (seibergWittenAt he u 0 y (J e x)).1,
        frameMatrix he e' y *ᵥ (seibergWittenAt he u 0 y (J e x)).2) := by
  intro J
  refine Eq.trans ?_ (seibergWittenAt_rotatedJet he he' hA hdet hu hu0 0 y (J e x))
  rw [rotatedJet_eq_jet_rotatedConfiguration he he' hA hu hu0 (h2.mdifferentiableAt (by simp))
    (h1.mdifferentiableAt (by simp))]
  rfl

/-- The equation for the curvature without a spinor. -/
private theorem seibergWittenAt_zero {a : Y → Fin 3 → ℝ} {d : Fin 3 → ℍ[ℝ]}
    (ha : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) a y) :
    (seibergWittenAt he u 0 y ((0, a y), fun k => (d k, frameDeriv e k a y))).2 =
      -starCurvature he u a y := by
  have h1 (i : Fin 3) : (fun j => frameDeriv e i (fun y => a y j) y) = frameDeriv e i a y :=
    funext fun j => frameDeriv_clm_apply e i
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) ha
  funext k
  simp only [seibergWittenAt, ← h1]
  simp [quadratic, spinorInner, spinorSMul]
  rfl

include he' hA hdet hu hu0 in
/-- **The curvature in a rotated frame.** -/
theorem starCurvature_rotatedField (hx : ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ x.1 y) :
    starCurvature he' u (rotatedField he e' u x).1 y =
      frameMatrix he e' y *ᵥ starCurvature he u x.1 y := by
  have h1 := congrArg Prod.snd (seibergWittenAt_rotatedField he he' hA hdet hu hu0 (x := (x.1, 0))
    hx contMDiffAt_const)
  have h2 := (contMDiffAt_rotatedField he he' hu hu0 (x := (x.1, 0)) hx contMDiffAt_const).1
  have h3 : (rotatedField he e' u (x.1, 0)).2 y = 0 := rotQ_zero _
  simp only [h3] at h1
  refine neg_injective ((seibergWittenAt_zero _ (h2.mdifferentiableAt (by simp))).symm.trans
    (h1.trans ?_))
  rw [← Matrix.mulVec_neg]
  exact congrArg _ (seibergWittenAt_zero _ (hx.mdifferentiableAt (by simp)))

include he' hA hdet hu hu0 in
/-- **Vacua in a rotated frame.** -/
theorem IsVacuum.rotatedField {S : Set Y} (hS : IsClosed S) (hx : IsVacuum he u v S x) :
    IsVacuum he' u (fun y => frameMatrix he e' y *ᵥ v y) S (rotatedField he e' u x) := by
  have h1 (y : Y) (hy : y ∉ S) := hx.contMDiffOn_form.contMDiffAt (hS.isOpen_compl.mem_nhds hy)
  have h2 (y : Y) (hy : y ∉ S) := hx.contMDiffOn_spinor.contMDiffAt (hS.isOpen_compl.mem_nhds hy)
  have h3 (y : Y) (hy : y ∉ S) := contMDiffAt_rotatedField he he' hu hu0 (h1 y hy) (h2 y hy)
  refine ⟨fun y hy => (h3 y hy).1.contMDiffWithinAt, fun y hy => (h3 y hy).2.contMDiffWithinAt,
    fun y hy => (norm_rotQ (hA y) _).trans (hx.norm_eq_one y hy), fun y hy => ?_, fun y hy => ?_⟩
  · rw [direction_eq_mulVec he he' (hA y), ← rotQ_imQ, ← rotQ_imQ]
    refine (rotQ_mul (hA y) (hdet y) _ _).symm.trans (Eq.trans ?_ (rotQ_mul (hA y) (hdet y) _ _))
    rw [hx.imQ_mul y hy]
  · exact (congrArg Prod.fst (seibergWittenAt_rotatedField he he' hA hdet hu hu0 (h1 y hy)
      (h2 y hy))).trans ((congrArg (rotQ _) (hx.dirac_eq_zero y hy)).trans (rotQ_zero _))

end SeibergWitten.LargeField
