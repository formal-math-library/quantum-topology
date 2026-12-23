/-
The orientations of the two tetrahedra of the double in the oriented 3-sphere.
-/
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.TuraevViro.DoubleSphere

/-!
# The two tetrahedra of the double in the oriented sphere

The tangent map of the chart at a pole reads the linear part of a numbering as the displacement
in the hyperplane of the tetrahedron. So the natural numbering of the first tetrahedron and its
mirror image on the second carry the standard orientation of the sphere.

## Main results

* `TuraevViro.DoubleSphere.sphereOrientation_pole`: the standard orientation at the poles.
-/

noncomputable section

open Module Topology
open scoped Manifold

namespace TuraevViro.DoubleSphere

/-- In the ambient space the linear part of a numbering is the displacement in the hyperplane. -/
theorem mvfderiv_coe_linearPart (t : Bool) (π : Equiv.Perm (Fin 4))
    (z : EuclideanSpace ℝ (Fin 3)) :
    mvfderiv (𝓡 3) (Subtype.val : Carrier → EuclideanSpace ℝ (Fin 4)) (pole t)
        (linearPart t π z) = hyperplaneVector π z := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3
    (ne_zero_of_mem_unit_sphere (-pole t))).repr
  let T := (ℝ ∙ ((-pole t : Carrier) : EuclideanSpace ℝ (Fin 4)))ᗮ.subtypeL.comp
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hι : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : Carrier → EuclideanSpace ℝ (Fin 4)) (pole t) :=
    ((contMDiff_coe_sphere (m := 1)) (pole t)).mdifferentiableAt one_ne_zero
  have hd : HasFDerivAt
      (stereoInvFunAux ((-pole t : Carrier) : EuclideanSpace ℝ (Fin 4)) ∘ T) T 0 :=
    (ContinuousLinearMap.id_comp T) ▸ HasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 3))
      (by rw [map_zero]; exact hasFDerivAt_stereoInvFunAux _) T.hasFDerivAt
  have h0 : extChartAt (𝓡 3) (pole t) (pole t) = 0 := by
    change U (stereographic (norm_eq_of_mem_sphere (-pole t)) (pole t)) = 0
    exact (congrArg U (stereographic_neg_apply (pole t))).trans (map_zero U)
  have hw : writtenInExtChartAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (pole t)
      (Subtype.val : Carrier → EuclideanSpace ℝ (Fin 4)) =
      stereoInvFunAux ((-pole t : Carrier) : EuclideanSpace ℝ (Fin 4)) ∘ T := rfl
  have hval : mvfderiv (𝓡 3) (Subtype.val : Carrier → EuclideanSpace ℝ (Fin 4)) (pole t)
      (linearPart t π z) = T (linearPart t π z) := by
    simp only [mvfderiv, hι.mfderiv, hw, h0, ModelWithCorners.range_eq_univ,
      fderivWithin_univ, hd.fderiv]
    rfl
  rw [hval]
  exact congrArg Subtype.val (U.symm_apply_apply (hyperplaneMap t π z))

/-- The standard orientation of the sphere at the two poles: the natural numbering of the first
tetrahedron and the one with the first two vertices exchanged on the second. -/
theorem sphereOrientation_pole (t : Bool) :
    (Manifold.sphereOrientation 3).toFun (pole t) =
      (stdBasis.map (linearPart t (bif t then Equiv.swap 0 1 else 1))).orientation := by
  have h := (Manifold.basis_orientation_eq_sphereOrientation_iff 3 (pole t)
    (stdBasis.map (linearPart t (bif t then Equiv.swap 0 1 else 1)))).2 ?_
  · exact h.symm
  have hb : ∀ (π : Equiv.Perm (Fin 4)) (j : Fin 3),
      mvfderiv (𝓡 3) (Subtype.val : Carrier → EuclideanSpace ℝ (Fin 4)) (pole t)
          (stdBasis.map (linearPart t π) (finCongr finrank_euclideanSpace_fin.symm j)) =
        hyperplaneVector π (EuclideanSpace.single j 1) := fun π j => by
    refine (mvfderiv_coe_linearPart t π _).trans ?_
    simp
  refine lt_of_lt_of_eq ?_ (congrArg (fun w : Fin 3 → EuclideanSpace ℝ (Fin 4) =>
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (Fin.cons (pole t : EuclideanSpace ℝ (Fin 4)) w))
    (funext (hb (bif t then Equiv.swap 0 1 else 1)))).symm
  rw [Basis.det_apply]
  have hv : ∀ (π : Equiv.Perm (Fin 4)) (j : Fin 3) (a : Fin 4),
      hyperplaneVector π (EuclideanSpace.single j 1) a =
        if π.symm a = j.succ then (1 : ℝ) else if π.symm a = 0 then -1 else 0 := fun π j a => by
    obtain ⟨b, rfl⟩ := π.surjective a
    refine Fin.cases ?_ (fun i => ?_) b
    · simp [hyperplaneVector, (Fin.succ_ne_zero j).symm]
    · simp [hyperplaneVector, Fin.succ_ne_zero]
  let M : Bool → Matrix (Fin 4) (Fin 4) ℝ := fun t => bif t then
      !![-1 / 2, 1, 0, 0; -1 / 2, -1, -1, -1; -1 / 2, 0, 1, 0; -1 / 2, 0, 0, 1]
    else !![1 / 2, -1, -1, -1; 1 / 2, 1, 0, 0; 1 / 2, 0, 1, 0; 1 / 2, 0, 0, 1]
  have hM : ∀ a j, (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix
      (Fin.cons (pole t : EuclideanSpace ℝ (Fin 4)) fun j =>
        hyperplaneVector (bif t then Equiv.swap 0 1 else 1) (EuclideanSpace.single j 1)) a j =
      M t a j := fun a j => by
    rw [Basis.toMatrix_apply]
    cases j using Fin.cases with
    | zero => cases t <;> fin_cases a <;> simp +decide [M, pole, sign]
    | succ j =>
      simp only [Fin.cons_succ, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr, hv]
      cases t <;> fin_cases a <;> fin_cases j <;> simp +decide [M]
  rw [show Matrix.det _ = (M t).det from congrArg _ (Matrix.ext hM)]
  cases t <;> simp [M, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  all_goals norm_num

end TuraevViro.DoubleSphere

end
