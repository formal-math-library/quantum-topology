/-
A tube of a knot of three-space as a chart of the open solid torus.
-/
import Canon.Lemmas.Skein.CoreTwistChebyshev
import Canon.Lemmas.Knot.TubePreserves
import Canon.Manifold3.OrientedSurgery

/-!
# The solid torus chart of a tube

A tube `A` of a knot of `ℝ³` that preserves orientation gives a smooth injective
orientation-preserving map `T` of the open solid torus `(S¹ × ℝ) × ℝ`, with
`T ((e^{iθ}, u), v) = A (θ, v - u i)`: the band `((e^{iθ}, 0), v)` of the core of the annulus
goes to the band of the tube along its parallel.

## Main result

* `Knot.Tube.exists_solidChart`: the chart of a tube.
-/

open Set Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Knot.Tube

/-- The coordinates `q ↦ (2π q 0, q 2 - q 1 i)` of `ℝ × ℂ` on `ℝ³`. -/
def coordMap : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => (2 * Real.pi * q 0, ⟨q 2, -q 1⟩)
      map_add' := fun q q' => by
        refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [mul_add, add_comm]
      map_smul' := fun c q => by
        refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [mul_left_comm]
      invFun := fun p => !₂[p.1 / (2 * Real.pi), -p.2.im, p.2.re]
      left_inv := fun q => by
        have hpi := Real.pi_ne_zero
        ext i
        fin_cases i <;> simp
      right_inv := fun p => by
        have hpi := Real.pi_ne_zero
        ext <;> simp
        field_simp }

/-- The coordinate map turns the first coordinate into an angle and the others into a point of the
plane. -/
@[simp]
theorem coordMap_apply (q : EuclideanSpace ℝ (Fin 3)) :
    coordMap q = (2 * Real.pi * q 0, ⟨q 2, -q 1⟩) := rfl

/-- The coordinates preserve orientation. -/
theorem preserves_coordMap :
    (Manifold.Orientation.euclidean 3).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) coordMap := by
  intro x
  refine ⟨coordMap.toLinearEquiv, fun v => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv, coordMap.fderiv]
    rfl
  · change _root_.Orientation.reindex ℝ (ℝ × ℂ) (finCongr coordMap.toLinearEquiv.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) coordMap.toLinearEquiv
          (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
            (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation)) =
      Manifold3.stdOrientationRealComplex
    rw [← Basis.orientation_reindex, ← Basis.orientation_map, ← Basis.orientation_reindex,
      Manifold3.stdOrientationRealComplex_eq]
    refine Eq.symm ((Basis.orientation_eq_iff_det_pos _ _).2 ?_)
    rw [Basis.det_reindex]
    have e : (⇑((((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).map
            coordMap.toLinearEquiv).reindex (finCongr coordMap.toLinearEquiv.finrank_eq)) ∘
        finCongr Manifold3.finrank_real_prod_complex.symm) =
        fun j : Fin 3 => coordMap (EuclideanSpace.single j (1 : ℝ)) := by
      funext j
      simp [Basis.reindex_apply, Fin.cast]
    rw [e, Basis.det_apply, Matrix.det_fin_three]
    simp [Basis.toMatrix_apply, Manifold3.realComplexBasis_repr_zero,
      Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two]
    positivity

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- **The solid torus chart of a tube.** -/
theorem exists_solidChart (A : Tube K)
    (hA : A.PreservesOrientation (Manifold.Orientation.euclidean 3)) :
    ∃ T : (Circle × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3),
      ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ T ∧ Injective T ∧
        (Skein.thickenedOrientation Skein.annulusOrientation).Preserves
          (Manifold.Orientation.euclidean 3) T ∧
        ∀ θ u v : ℝ, T ((Circle.exp θ, u), v) = A 0 (θ, ⟨v, -u⟩) := by
  set π : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := A 0 ∘ coordMap with hπdef
  have hco : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ coordMap := coordMap.contDiff.contMDiff
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ π := (A.contMDiff_self 0).comp hco
  have hpres : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) π :=
    fun x => Manifold.Orientation.PreservesAt.comp (hA 0 _) (preserves_coordMap x)
      ((A.contMDiff_self 0).mdifferentiableAt (by simp)) (hco.mdifferentiableAt (by simp))
  have hπ : Skein.IsLatticeCover (𝓡 3) π Skein.KCF.axisLattice := by
    refine ⟨hsm, fun q => Skein.injective_mfderiv_of_preserves hpres q,
      fun q => BoundarylessManifold.isInteriorPoint, fun x y => ?_⟩
    have hpi := Real.pi_pos
    rw [Skein.KCF.mem_axisLattice_iff]
    constructor
    · intro h
      simp only [hπdef, comp_apply, coordMap_apply] at h
      obtain ⟨-, hw, k, hk⟩ := A.injective h
      have h2 : x 2 = y 2 := congrArg Complex.re hw
      have h1 : -x 1 = -y 1 := congrArg Complex.im hw
      refine ⟨k, ?_, by simp [neg_inj.1 h1], by simp [h2]⟩
      rw [PiLp.sub_apply]
      exact mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) (by linarith)
    · rintro ⟨k, h0, h1, h2⟩
      rw [PiLp.sub_apply] at h0 h1 h2
      simp only [hπdef, comp_apply, coordMap_apply]
      have hp : Periodic (fun t => A 0 (t, (⟨y 2, -y 1⟩ : ℂ))) (2 * Real.pi) :=
        fun t => A.periodic 0 t _
      rw [sub_eq_zero.1 h1, sub_eq_zero.1 h2,
        show 2 * Real.pi * x 0 = 2 * Real.pi * y 0 + k * (2 * Real.pi) by
          rw [show x 0 = y 0 + k by linarith]; ring]
      exact hp.int_mul k _
  obtain ⟨T, hT, hTinj, hTo, hTπ⟩ := Skein.Lens.exists_tubeCover_eq hπ hpres
  refine ⟨T, hT, hTinj, hTo, fun θ u v => ?_⟩
  have h := congrFun hTπ !₂[θ / (2 * Real.pi), u, v]
  rw [Skein.Lens.tubeCover, Skein.Lens.solidCover_apply] at h
  have e : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
  simpa [hπdef, e] using h

end Knot.Tube
