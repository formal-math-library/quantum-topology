import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.BlockClass
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Map
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.ClassTransport

/-!
# The picture sees each tetrahedron with its sign

The inner simplex of a tetrahedron goes by the model of its block and then by a turn and a shear
keeping the sense of space, so it is carried to the class of its sign.

## Main results

* `Canon.ChainMail.pictureMap_tetSimplex`, `Canon.ChainMail.pictureMap_oriented`.
-/

open Set Real
open scoped Manifold ContDiff

noncomputable section

namespace Canon.ChainMail

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The turn by an eighth followed by the shear keeps the sense of space at the centre. -/
theorem det_fderiv_upturn_zero : 0 < LinearMap.det (fderiv ℝ upturn 0).toLinearMap := by
  set a := deriv smoothAbs 0
  let pr := fun i : Fin 3 => EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i
  have hs : HasDerivAt smoothAbs a ((pr 0 + pr 1) 0) := by
    rw [map_zero]
    exact (contDiff_smoothAbs.differentiable (by simp) 0).hasDerivAt
  have hd : HasFDerivAt upturn
      (((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm :
        (Fin 3 → ℝ) →L[ℝ] E3).comp (ContinuousLinearMap.pi
          ![pr 0 + pr 1, pr 1 - pr 0 + (3 * a) • (pr 0 + pr 1), pr 2])) 0 := by
    refine HasFDerivAt.comp (g := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm)
      (f := fun q : E3 => ![q 0 + q 1, q 1 - q 0 + 3 * smoothAbs (q 0 + q 1), q 2]) 0
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt)
      (hasFDerivAt_pi.2 fun i => ?_)
    fin_cases i
    · exact (pr 0 + pr 1).hasFDerivAt
    · refine ((pr 1 - pr 0).hasFDerivAt.add
        ((hs.comp_hasFDerivAt 0 (pr 0 + pr 1).hasFDerivAt).const_mul 3)).congr_fderiv ?_
      simp [smul_smul]
    · exact (pr 2).hasFDerivAt
  rw [hd.fderiv, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [pr, LinearMap.toMatrix_apply]

attribute [local instance high] instBEqOfDecidableEq

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

/-- The inner simplex lies in its tetrahedron. -/
theorem tetSimplex_mem_tetPart (t : T.Simplex 3)
    (u : stdSimplex ℝ (Fin 4)) : tetSimplex t u ∈ tetPart T t := fun v hv => by
  show stdSimplex.map t.1 (shrinkPoint u) v = 0
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun i hi =>
    absurd ((Finset.mem_filter.1 hi).2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)) hv

variable [Nontrivial V]

/-- The inner simplex of a tetrahedron in the picture is that of the model, turned and moved. -/
theorem pictureMap_tetSimplex (t : T.Simplex 3) (u : stdSimplex ℝ (Fin 4)) :
    pictureMap T ⟨tetSimplex t u, tetSimplex_mem_lowSet t u⟩ =
      !₂[16 * (4 * (tetPlace T t : ℝ) + 3 / 2), 0,
        0] + upturn (blockSimplex (isPositive T t) u) := by
  rw [pictureMap_eq (tetSimplex_mem_tetPart t u), tetPicture]
  have hw : tetWeights T t (tetSimplex t u) = (shrinkPoint u).1 := funext fun i =>
    tetSimplex_apply t u i
  rw [hw, ← blockSimplex_apply]
  have hn := norm_blockSimplex_lt_one (isPositive T t) u
  rw [placeBlock, dif_neg]
  rintro ⟨k, hk⟩
  have h0 := PiLp.norm_apply_le (blockSimplex (isPositive T t) u) (0 : Fin 3)
  have h1 := PiLp.norm_apply_le (blockSimplex (isPositive T t) u) (1 : Fin 3)
  rw [Real.norm_eq_abs, abs_le] at h0 h1
  have := hk.1
  fin_cases k <;> simp [axisCoord, axisDirection] at this <;> linarith

/-- The picture carries each inner simplex to the class of its sign in space. -/
theorem pictureMap_oriented (t : T.Simplex 3) :
    HasLocalOrientationClass (n := 3) (standardOrientation 3)
      (pictureMap T ⟨tetSimplex t SimplexSphere.barycentre, tetSimplex_mem_lowSet t _⟩)
      ((T.sign t : ℤ) • SingularSimplex.toChain
        ((⟨pictureMap T, continuous_pictureMap⟩ : C(lowSet T (2 / 3), E3)).comp
          ⟨fun u => ⟨tetSimplex t u, tetSimplex_mem_lowSet t u⟩,
            (tetSimplex t).continuous.subtype_mk _⟩)) := by
  set b := isPositive T t
  set c : E3 := !₂[16 * (4 * (tetPlace T t : ℝ) + 3 / 2), 0, 0]
  let G : C(E3, E3) := ⟨fun q => c + upturn q, continuous_const.add contDiff_upturn.continuous⟩
  have hd : DifferentiableAt ℝ G 0 :=
    (contDiff_upturn.differentiable (by simp) 0).const_add c
  have key := (hasLocalOrientationClass_blockSimplex b).pushChain (o' := standardOrientation 3)
    (m := 2) finrank_euclideanSpace_fin (f := G) BoundarylessManifold.isInteriorPoint
    BoundarylessManifold.isInteriorPoint hd.mdifferentiableAt (by
      rw [show differential (𝓡 3) (𝓡 3) (G : E3 → E3) 0 = fderiv ℝ (fun q => c + upturn q) 0 from
        mfderiv_eq_fderiv]
      refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
      rw [fderiv_const_add]
      exact det_fderiv_upturn_zero)
    fun y h => upturn_injective (add_left_cancel h)
  rw [map_zsmul, pushChain_toChain] at key
  have hc : (shrinkPoint (SimplexSphere.barycentre (n := 3))).1 = fun _ => 1 / 4 := by
    funext k
    show 1 / 6 + SimplexSphere.barycentre k / 3 = 1 / 4
    rw [SimplexSphere.barycentre_apply]
    norm_num
  convert key using 2
  · rw [pictureMap_tetSimplex, blockSimplex_apply, hc, blockMap_centre]
    rfl
  · rcases Int.units_eq_one_or (T.sign t) with h | h <;> simp [b, isPositive, h]
  · exact congrArg SingularSimplex.toChain (ContinuousMap.ext fun u => pictureMap_tetSimplex t u)

end Canon.ChainMail

end
