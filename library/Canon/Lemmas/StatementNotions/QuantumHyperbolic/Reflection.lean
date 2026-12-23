/-
The reflection of the 3-sphere reverses the orientations in singular homology.
-/
import Canon.Lemmas.QuantumHyperbolic.SouthFrame
import Canon.Lemmas.Knot.SphereMirrorReflected
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Knot.SphereMirror
import Canon.Lemmas.Knot.IsotopyExtensionLink

/-!
# The reflection of the 3-sphere and its orientations

The reflection `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)` fixes the south pole and is there a linear map
of determinant `-1` in stereographic coordinates, so it carries the orientation that is outward
normal first to the other one.

## Main results

* `StatementNotions.QuantumHyperbolic.isOrientationPreserving_sphereReflect`: the reflection
  carries an outward-first orientation to one that is not.
* `StatementNotions.QuantumHyperbolic.sphereReflect_image_carrier`: it carries a link to its mirror
  image.
-/

noncomputable section

open AlgebraicTopology Set Metric Matrix QuantumHyperbolic
open scoped Manifold
open SpineCalculus.DoubledSphere (affine_frame neg_val_ne exists_chart south)

namespace StatementNotions.QuantumHyperbolic

/-- The matrix of the reflection of the third coordinate of `ℝ³`. -/
def reflectionMatrix : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]

/-- It has determinant `-1`. -/
theorem det_reflectionMatrix : reflectionMatrix.det = -1 := by
  simp [reflectionMatrix, Matrix.det_diagonal, Fin.prod_univ_three]

/-- The reflection of the sphere turns the frame at the south pole into the reflected frame. -/
theorem sphereReflect_comp_sphereSimplex :
    (⟨Knot.sphereReflect, Knot.sphereReflect.continuous⟩ :
        C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).comp
        sphereSimplex =
      southChart.comp (linearSimplex reflectionMatrix) := by
  have hp : ∀ a b c : ℝ, Knot.mirrorMap !₂[a, b, c] =
      WithLp.toLp 2 (reflectionMatrix *ᵥ ![a, b, c]) := fun a b c => by
    ext i
    fin_cases i <;> simp [Knot.mirrorMap_apply, reflectionMatrix, Matrix.mulVec_diagonal]
  refine ContinuousMap.ext fun x => ?_
  exact (Knot.sphereReflect_stereoInv _).trans (congrArg Knot.stereoInv (hp _ _ _))

/-- The reflection carries an outward-first orientation to one that is not outward first. -/
theorem isOrientationPreserving_sphereReflect
    (μ : TopManifold.ROrientation ℤ 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hμ : IsOutwardFirstOrientation μ) :
    ∃ ν : TopManifold.ROrientation ℤ 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      ¬ IsOutwardFirstOrientation ν ∧ IsOrientationPreserving μ ν Knot.sphereReflect := by
  classical
  obtain ⟨ν, hν⟩ := μ.exists_neg
  have hν' : ¬ IsOutwardFirstOrientation ν := fun h => by
    refine neg_val_ne μ (Knot.stereoInv 0) ?_
    rw [← hν]
    exact h.symm.trans hμ
  refine ⟨ν, hν', ?_⟩
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := Subtype.preconnectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one).isPreconnected
  obtain ⟨ρ, hρ⟩ := ν.exists_map_eq Knot.sphereReflect Knot.sphereReflect.isOpenEmbedding
  -- at the south pole
  have hsouth : Knot.sphereReflect (Knot.stereoInv 0) = Knot.stereoInv 0 := by
    rw [Knot.sphereReflect_stereoInv]
    congr 1
    ext i
    fin_cases i <;> simp [Knot.mirrorMap_apply]
  obtain ⟨δ, hδ, hgap, hball⟩ :=
    exists_ball_ofSimplex_linear ν hν' reflectionMatrix (by rw [det_reflectionMatrix]; norm_num)
  have h0 := hball 0 (by simpa using hδ.le)
  rw [if_pos (by rw [det_reflectionMatrix]; norm_num)] at h0
  have hchart : southChart 0 = Knot.stereoInv 0 := congrArg Knot.stereoInv (WithLp.toLp_zero 2)
  have hbd : ∀ (i : Fin 4) (x : stdSimplex ℝ (Fin 3)),
      sphereSimplex (stdFace i x) ∈
        ({Knot.stereoInv 0}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := fun i x h => by
    have hx := hgap _ ⟨i, stdFace_apply_self i x⟩
    have e := DFunLike.congr_fun sphereReflect_comp_sphereSimplex (stdFace i x)
    rw [ContinuousMap.comp_apply, mem_singleton_iff.1 h, ContinuousMap.coe_mk, hsouth,
      ← hchart, ContinuousMap.comp_apply] at e
    rw [← isOpenEmbedding_southChart.injective e, norm_zero] at hx
    linarith
  have key : ∀ (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), p = Knot.stereoInv 0 →
      (hm : MapsTo Knot.sphereReflect ({Knot.stereoInv 0}ᶜ : Set _) ({p}ᶜ : Set _)) →
      (relativeHomology.map ℤ
        (⟨Knot.sphereReflect, Knot.sphereReflect.continuous⟩ :
          C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hm 3).hom
          (μ.toFun (Knot.stereoInv 0)).val = (ν.toFun p).val := by
    rintro p rfl hm
    rw [← hμ, relativeHomology.map_ofSimplex ℤ (subset_univ _) 3 _ (subset_univ _)
      (mapsTo_univ _ _) hm sphereSimplex (fun _ => mem_univ _)
      (isCycle_toRelativeChainComplex_ofSimplex ℤ _ _ _ 2 _ (fun _ => mem_univ _) hbd),
      sphereReflect_comp_sphereSimplex]
    rw [hchart] at h0
    exact h0
  have hat : (ρ.toFun (Knot.stereoInv 0)).val = (μ.toFun (Knot.stereoInv 0)).val :=
    (homologyAlong.bijective_map ℤ Knot.sphereReflect Knot.sphereReflect.isOpenEmbedding _ 3).1
      ((hρ _).trans (key _ hsouth _).symm)
  intro x
  have hall : (ρ.toFun x).val = (μ.toFun x).val :=
    IsLocallyConsistent.eq_of_eq exists_chart ρ.isLocallyConsistent μ.isLocallyConsistent
      (x₀ := Knot.stereoInv 0) hat x
  rw [← hall]
  exact hρ x

/-- The reflection of the sphere carries the carrier of a link to that of its mirror image. -/
theorem sphereReflect_image_carrier {k : ℕ}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) :
    Knot.sphereReflect '' K.carrier = K.sphereMirror.carrier := by
  have h : ∀ (c : Fin k) (t : ℝ), Knot.sphereReflect (K c t) = K.sphereMirror c t := fun c t => by
    refine Subtype.ext ?_
    show _ = Knot.sphereMirrorMap (K c t : EuclideanSpace ℝ (Fin 4))
    rw [Knot.sphereReflect_coe, Knot.sphereMirrorMap_apply]
  exact Knot.Link.image_carrier_eq_of_forall h

end StatementNotions.QuantumHyperbolic

end
