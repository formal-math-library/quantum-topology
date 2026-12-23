/-
The orientation of the total space of the line bundle of degree minus two is the complex one.
-/
import Canon.Lemmas.Manifold3.EightResolution.Blowup
import Canon.Manifold.ComplexOrientation

/-!
# The complex orientation of the total space of `O(-2)`

The total space of the line bundle of degree `-2` on the Riemann sphere is glued from two planes
`ℂ²` along a holomorphic map. Its orientation in the proofs
(`Manifold3.EightResolution.Ruled.orientation`) is obtained by gluing. It is the orientation of the
complex structure, in the sense of `Manifold.IsComplexOrientation`: the only one that both planes
carry from the complex orientation of `ℂ²`.

## Main results

* `Published3.Links.RuledOrientation.eq_orientation_iff`: the characterisation by the two planes.
-/

open Manifold3.EightResolution Module
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.RuledOrientation

/-- The two complex coordinates of a point of `ℂ²`. -/
def planeCoordinates : EuclideanSpace ℂ (Fin 2) ≃L[ℝ] ℂ × ℂ :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ ↦ ℂ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℂ)

/-- The point of a plane with two given coordinates depends differentiably on them. -/
theorem mdifferentiableAt_planeCoordinates (z : EuclideanSpace ℂ (Fin 2)) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) (𝓡∂ 4)
      (fun z : EuclideanSpace ℂ (Fin 2) ↦ Plane.mk (z 0, z 1)) z :=
  ((Plane.contMDiff_mk _).mdifferentiableAt (by simp)).comp z
    planeCoordinates.toContinuousLinearMap.mdifferentiableAt

/-- The real basis `e₁, i e₁, e₂, i e₂` of `ℂ²` is positive for the orientation of the planes. -/
theorem map_complexRealBasis_orientation :
    Orientation.reindex ℝ (ℂ × ℂ) (finCongr planeCoordinates.toLinearEquiv.finrank_eq)
      (Orientation.map (Fin (finrank ℝ (EuclideanSpace ℂ (Fin 2))))
        planeCoordinates.toLinearEquiv
        (Manifold.complexRealBasis 2).orientation) = Plane.standard := by
  rw [Plane.standard, ← Basis.orientation_map, ← Basis.orientation_reindex]
  refine congrArg Basis.orientation (Basis.eq_of_apply_eq fun i ↦ ?_)
  have e : finrank ℝ (ℂ × ℂ) = 4 := by rw [Plane.finrank_eq, finrank_euclideanSpace_fin]
  obtain ⟨j, rfl⟩ : ∃ j : Fin 4, i = Fin.cast e.symm j := ⟨Fin.cast e i, by simp⟩
  fin_cases j <;>
    simp [Manifold.complexRealBasis, finProdFinEquiv, Fin.divNat, Fin.modNat, planeCoordinates,
      coordinates, Complex.ext_iff]

/-- The complex coordinates carry the complex orientation of `ℂ²` to that of the planes. -/
theorem preserves_planeCoordinates
    {o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))}
    (ho : Manifold.IsComplexOrientation 2 o) :
    o.Preserves Plane.orientation (fun z ↦ Plane.mk (z 0, z 1)) := by
  intro z
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := Plane.coe) (Plane.preserves_coe _) ?_
    ((Plane.contMDiff_coe _).mdifferentiableAt (by simp)) (mdifferentiableAt_planeCoordinates z)
  refine ⟨planeCoordinates.toLinearEquiv, fun v ↦ ?_, ?_⟩
  · exact (DFunLike.congr_fun planeCoordinates.toContinuousLinearMap.mfderiv_eq v).symm
  · rw [ho z]
    exact map_complexRealBasis_orientation

/-- The orientation of the total space of `O(-2)` is the **complex orientation**: it is the only
one to which both coordinate planes carry the complex orientation `o` of `ℂ²`. -/
theorem eq_orientation_iff
    {o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))}
    (ho : Manifold.IsComplexOrientation 2 o) (o' : Manifold.Orientation (𝓡∂ 4) Ruled) :
    o' = Ruled.orientation ↔
      o.Preserves o' (fun z ↦ Ruled.inl (z 0, z 1)) ∧
        o.Preserves o' (fun z ↦ Ruled.inr (z 0, z 1)) := by
  have hd := mdifferentiableAt_planeCoordinates
  have hl := Manifold.OpenGluing.contMDiff_inl isSmooth_ruledGluing_one
  have hr := Manifold.OpenGluing.contMDiff_inr isSmooth_ruledGluing_one
  have hP := preserves_planeCoordinates ho
  have h1 : o.Preserves Ruled.orientation (fun z ↦ Ruled.inl (z 0, z 1)) := fun z ↦
    (Ruled.preserves_inl _).comp (hP z) ((hl _).mdifferentiableAt one_ne_zero) (hd z)
  have h2 : o.Preserves Ruled.orientation (fun z ↦ Ruled.inr (z 0, z 1)) := fun z ↦
    (Ruled.preserves_inr _).comp (hP z) ((hr _).mdifferentiableAt one_ne_zero) (hd z)
  refine ⟨fun h ↦ h ▸ ⟨h1, h2⟩, fun ⟨h1', h2'⟩ ↦ Manifold.Orientation.ext fun y ↦ ?_⟩
  have key : ∀ {f : EuclideanSpace ℂ (Fin 2) → Ruled}, o.Preserves o' f →
      o.Preserves Ruled.orientation f → ∀ z, o'.toFun (f z) = Ruled.orientation.toFun (f z) := by
    intro f h h' z
    obtain ⟨A, hA, hAo⟩ := h z
    obtain ⟨A', hA', hA'o⟩ := h' z
    have hAA' : A = A' := LinearEquiv.ext fun v ↦ (hA v).trans (hA' v).symm
    subst hAA'
    exact hAo.symm.trans hA'o
  obtain ⟨p, rfl | rfl⟩ := Ruled.exists_eq_inl_or_inr y
  · exact key h1' h1 !₂[p.1, p.2]
  · exact key h2' h2 !₂[p.1, p.2]

end Published3.Links.RuledOrientation
