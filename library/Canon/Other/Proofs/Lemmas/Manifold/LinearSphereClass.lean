import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability

/-!
# Classes of linear maps

The classes of linear automorphisms on small spheres compose as the maps do, so they depend on the
sign of the determinant only, and a class with a left inverse may be cancelled.
-/

noncomputable section

open Filter Topology Metric

namespace Canon

variable {n : ℕ}

/-- The classes of linear automorphisms compose as the maps do. -/
theorem sphereClassComp_linearSphereClass
    (L M : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (sphereClassComp (linearSphereClass L) (linearSphereClass M)).Homotopic
      (linearSphereClass (M.trans L)) :=
  HasLocalClass.homotopic
    (HasLocalClass.comp (p := 0) (hasLocalClass_linear L _) (hasLocalClass_linear M 0)
      M.continuous.continuousAt (Eventually.of_forall fun _ => L.continuous.continuousAt)
      (eventually_nhdsWithin_of_forall fun _ hy h => hy (L.injective h)))
    (hasLocalClass_linear (M.trans L) 0)

/-- Linear automorphisms with determinants of one sign have the same class. -/
theorem linearSphereClass_homotopic_of_det_mul_pos
    {L M : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (h : 0 < (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det *
      (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det) :
    (linearSphereClass L).Homotopic (linearSphereClass M) := by
  have e : (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det =
      (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det *
        ((L.trans M.symm : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.det,
      ← LinearMap.det_comp]
    congr 1
    exact LinearMap.ext fun v => (M.apply_symm_apply (L v)).symm
  have hd : 0 < ((L.trans M.symm : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det := by
    rw [e, mul_right_comm] at h
    exact pos_of_mul_pos_right h (mul_self_nonneg _)
  have h2 := sphereClassComp_linearSphereClass M (L.trans M.symm)
  rw [show (L.trans M.symm).trans M = L from
    ContinuousLinearEquiv.ext (funext fun v => M.apply_symm_apply (L v))] at h2
  refine h2.symm.trans ((sphereClassComp_homotopic (.refl _)
    ((linearSphereClass_homotopic_iff _).2 hd)).trans ?_)
  rw [sphereClassComp_sphereToPunctured]

/-- A linear class that leaves a class with a left inverse unchanged has positive determinant. -/
theorem det_pos_of_sphereClassComp_homotopic
    {G K : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0})}
    (hK : (sphereClassComp K G).Homotopic (sphereToPunctured n))
    {L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (h : (sphereClassComp G (linearSphereClass L)).Homotopic G) :
    0 < (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det :=
  (linearSphereClass_homotopic_iff L).1 <|
    (sphereClassComp_left_homotopic _).symm.trans <|
      (sphereClassComp_homotopic hK.symm (.refl _)).trans <| by
        rw [sphereClassComp_assoc]
        exact (sphereClassComp_homotopic (.refl K) h).trans hK

end Canon
