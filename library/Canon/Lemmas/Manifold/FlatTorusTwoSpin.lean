/-
Two spin structures on the three-torus with different loops.
-/
import Canon.Lemmas.Manifold.FlatTorusSpin
import Canon.Lemmas.Manifold.TorusFramingChain
import Canon.Lemmas.Matrix.DetPosMul
import Canon.Lemmas.SpinTQFT.Rigid.SeamFrames
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Two spin structures on the three-torus

The translation invariant framing of `ℝ³ / ℤ³` and the framing that turns once around along the
first circle give spin structures in rigid form that differ on the loop of constant frames over
that circle.  So they are not isomorphic: a change of marks does not move the transport of a
loop.

## Main results

* `Manifold.FlatTorus.exists_rigidSpinStructure_three_invariant_ne`
* `Manifold.FlatTorus.exists_rigidSpinStructure_three_loop_ne`
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold.FlatTorus

/-- The three-torus has two spin structures in rigid form that differ on a loop of frames, the
first with a transport that sees only the matrices of the frames, so is invariant under
translations. -/
theorem exists_rigidSpinStructure_three_invariant_ne :
    ∃ (q q' : RigidSpinStructure (FlatTorus.orientation 3))
      (p : OrientedFrameBundle (FlatTorus.orientation 3)) (γ : Path p p),
      q.toFun γ ≠ q'.toFun γ ∧
        ∀ {a b a' b' : OrientedFrameBundle (FlatTorus.orientation 3)} (δ : Path a b)
          (δ' : Path a' b'), (∀ t, positiveMatrix (δ' t) = positiveMatrix (δ t)) →
            q.toFun δ' = q.toFun δ := by
  obtain ⟨τ, hτr, hτl⟩ := Matrix.exists_transport_detPos
    (n := finrank ℝ (EuclideanSpace ℝ (Fin 3))) finrank_euclideanSpace_fin
  let i₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨0, by simp⟩
  let i₁ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨1, by simp⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  let c : C(FlatTorus 3, Circle) :=
    ⟨fun x => AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero (x 0),
      (Homeomorph.continuous _).comp (continuous_apply 0)⟩
  let R : C(OrientedFrameBundle (FlatTorus.orientation 3),
      ↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))))) :=
    ((Matrix.rotationLoop i₀ i₁ h01).comp c).comp OrientedFrameBundle.proj
  have hrot : ∀ (p : OrientedFrameBundle (FlatTorus.orientation 3)) i j h z,
      positiveMatrix (OrientedFrameBundle.rotationLoop p i j h z) =
        positiveMatrix p * Matrix.rotationLoop i j h z := fun p i j h z => by
    rw [← OrientedFrameBundle.frameOfMatrix_rotationLoop]
    exact Subtype.ext (vectorsMatrix_frameOfMatrix p _)
  let q : RigidSpinStructure (FlatTorus.orientation 3) :=
    .ofTransport (τ.comap positiveMatrix) fun p i j h =>
      (τ.toFun_congr _ _ fun t => hrot p i j h _).trans (hτr (positiveMatrix p) i j h)
  let q' : RigidSpinStructure (FlatTorus.orientation 3) :=
    .ofTransport (τ.comap (R * positiveMatrix)) fun p i j h =>
      (τ.toFun_congr _ _ fun t => by
        show R _ * positiveMatrix (OrientedFrameBundle.rotationLoop p i j h _) = _
        rw [hrot, ← mul_assoc]
        rfl).trans (hτr (R p * positiveMatrix p) i j h)
  let ℓ : C(Circle, OrientedFrameBundle (FlatTorus.orientation 3)) := constantSection.comp
    ⟨fun z => Function.update (0 : FlatTorus 3) 0
      ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z),
      continuous_const.update 0 (Homeomorph.continuous _)⟩
  have hP : ∀ z, positiveMatrix (ℓ z) = 1 := fun z => Subtype.ext <| by
    show (frameBasis (d := 3)).toMatrix
      (fun k => ((1 : ℝ) • frameBasis k : EuclideanSpace ℝ (Fin 3))) = 1
    simp only [one_smul]
    exact Basis.toMatrix_self _
  have hR : ∀ z, R (ℓ z) = Matrix.rotationLoop i₀ i₁ h01 z := fun z => by
    show Matrix.rotationLoop i₀ i₁ h01 (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
      (Function.update (0 : FlatTorus 3) 0
        ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z) 0)) = _
    exact congrArg _ ((congrArg _ (Function.update_self (β := fun _ : Fin 3 => AddCircle (1 : ℝ))
      _ _ _)).trans (Homeomorph.apply_symm_apply _ _))
  refine ⟨q, q', ℓ 1, FundamentalGroup.circleLoop ℓ, ?_, fun δ δ' h => τ.toFun_congr _ _ h⟩
  have h1 : q.toFun (FundamentalGroup.circleLoop ℓ) = 1 :=
    (τ.toFun_congr _ (Path.refl 1) fun t => hP _).trans (τ.map_refl 1)
  have h2 : q'.toFun (FundamentalGroup.circleLoop ℓ) = -1 :=
    (τ.toFun_congr _ _ fun t => by
      show R (ℓ _) * positiveMatrix (ℓ _) = _
      rw [hR, hP]
      rfl).trans (hτl 1 i₀ i₁ h01)
  rw [h1, h2]
  decide

/-- The three-torus has two spin structures in rigid form that differ on a loop of frames. -/
theorem exists_rigidSpinStructure_three_loop_ne :
    ∃ (q q' : RigidSpinStructure (FlatTorus.orientation 3))
      (p : OrientedFrameBundle (FlatTorus.orientation 3)) (γ : Path p p),
      q.toFun γ ≠ q'.toFun γ :=
  let ⟨q, q', p, γ, h, _⟩ := exists_rigidSpinStructure_three_invariant_ne
  ⟨q, q', p, γ, h⟩

end Manifold.FlatTorus

end
