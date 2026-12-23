import Canon.Bridge.Proofs.Slope.BoundarySlope
import Canon.Bridge.Proofs.Slope.OrientableSlope
import Canon.Lemmas.Slope.BoundarySlope
import Canon.Slope.BoundarySlopeSet

/-!
# The two sets of boundary slopes of a knot

The boundary slopes of a knot in the 3-sphere are read on the exterior of a smooth tube by
`Knot.boundarySlopes` and on that of a topological solid torus by `Canon.boundarySlopes`, where
`Canon.orientableBoundarySlopes` are the slopes of the connected, two-sided and boundary
π₁-injective surfaces.

* `SharedLemmasB.boundarySlopes_eq_orientableBoundarySlopes`: the slopes of the first set are those
  of these surfaces.
* `SharedLemmasB.boundarySlopes_subset_boundarySlopes`: they belong to the second set.
-/

open Set Topology OnePoint
open scoped Manifold

namespace SharedLemmasB

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The quotient of a coprime pair has the slope of the pair. -/
theorem ofRat_ofPair {p q : ℤ} (h : IsCoprime p q) :
    Canon.Slope.ofRat (Slope.ofPair p q) = Canon.Slope.ofCoprime p q h := by
  by_cases hq : q = 0
  · rw [Slope.ofPair, if_pos hq]
    exact ((Canon.Slope.ofCoprime_eq_meridian_iff h).2 hq).symm
  · rw [Slope.ofPair, if_neg hq]
    exact Canon.ofRat_div_eq_ofCoprime h hq

/-- A boundary slope of a knot, the meridian or another one, is the slope of a connected two-sided
surface, injective and boundary injective, in the exterior of its image. -/
theorem ofPair_mem_orientableBoundarySlopes {p q : ℤ} (hpq : IsCoprime p q)
    (h : Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K p q) :
    Slope.ofPair p q ∈ Canon.orientableBoundarySlopes K.carrier := by
  obtain ⟨T, S, hess, h0, hor, -, hcurves⟩ := (Knot.isBoundarySlope_iff_of_isCoprime hpq).1 h
  obtain ⟨ho, hF, hcore⟩ := T.isPreferred_solidTorus h0 hor
  have hτ := T.isTube_solidTorus
  have := hτ.compactSpace_knotExterior
  set b := hτ.isTubeFamily.boundaryTorus ()
  have hM := TopManifold.IsTopologicalManifold.ofOther
    (hτ.isTopologicalManifoldWithBoundary_knotExterior Canon.manifoldInterior_sphereThree)
  have hbr : range b = TopManifold.boundary 3 (Canon.knotExterior T.solidTorus) := by
    rw [hM.boundary_eq_other, hτ.manifoldBoundary_knotExterior Canon.manifoldInterior_sphereThree]
  let e : Canon.knotExterior T.solidTorus ≃ₜ ↥T.exterior :=
    Homeomorph.setCongr T.knotExterior_solidTorus
  have hval : ∀ t, ((e (b t) : ↥T.exterior) : Metric.sphere _ _) = T.boundaryParam 0 1 t := fun t =>
    (T.solidTorus_boundaryMap t).trans (by simp [Knot.Tube.boundaryParam, Knot.Tube.circleTube])
  have hpre : b ⁻¹' (e.symm '' S) = T.boundaryParam 0 1 ⁻¹' (Subtype.val '' S) := by
    rw [e.symm.image_eq_preimage_symm, e.symm_symm, ← preimage_comp]
    ext t
    rw [mem_preimage, mem_preimage, ← hval, Subtype.val_injective.mem_set_image]
    rfl
  have hne : (b ⁻¹' (e.symm '' S)).Nonempty := by
    rw [hpre]
    obtain ⟨_, hy, hyT⟩ := hcurves.1
    obtain ⟨t, rfl⟩ := (T.range_boundaryParam 0 (Or.inl rfl)).superset hyT
    exact ⟨t, hy⟩
  obtain ⟨X, hXp, hXo, hXi, hXn, hXr, hXf⟩ := (hess.image e.symm).exists_orientable_component
    (Canon.StateSurface.isEmbedding_boundaryTorus hτ) hbr hne fun t ht => by
      rw [hpre] at ht ⊢
      exact ofRat_ofPair hpq ▸ T.isRepresentedBy_preimage_torusMap hpq hcurves ht
  exact ⟨T.solidTorus, hτ, ho, hF, hcore, X, hXo,
    Canon.HasBoundarySlope.of_isPi1Injective hτ hXp hXo.1 hXi hXo.2.2 hXn hXr hXf⟩

/-- **The boundary slopes of a knot are the slopes of connected two-sided surfaces.** -/
theorem boundarySlopes_eq_orientableBoundarySlopes :
    Knot.boundarySlopes K = Canon.orientableBoundarySlopes K.carrier := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, q, hpq, rfl, h⟩
    exact ofPair_mem_orientableBoundarySlopes hpq h
  · rintro s ⟨τ, hτ, ho, hF, hK, S, hS, h⟩
    obtain ⟨p, q, hpq, rfl⟩ : ∃ p q : ℤ, IsCoprime p q ∧ Slope.ofPair p q = s := by
      induction s using OnePoint.rec with
      | infty => exact ⟨1, 0, isCoprime_one_left, if_pos rfl⟩
      | coe r =>
        refine ⟨r.num, r.den, Rat.isCoprime_num_den r, ?_⟩
        rw [Slope.ofPair, if_neg (by exact_mod_cast r.den_ne_zero), Int.cast_natCast,
          Rat.num_div_den]
    rw [ofRat_ofPair hpq] at h
    exact ⟨p, q, hpq, rfl, Knot.isBoundarySlope_of_hasBoundarySlope ho hF hK h hS.2.2 (mul_comm p q)
      hpq.ne_zero_or_ne_zero⟩

/-- The boundary slopes of a knot are slopes of essential surfaces in the exterior of its image. -/
theorem boundarySlopes_subset_boundarySlopes :
    Knot.boundarySlopes K ⊆ Canon.boundarySlopes K.carrier := by
  rw [boundarySlopes_eq_orientableBoundarySlopes]
  exact fun _ ⟨τ, hτ, ho, hF, hK, S, _, h⟩ => ⟨τ, hτ, ho, hF, hK, S, h⟩

end SharedLemmasB
