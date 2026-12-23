/-
The outward orientation of the 3-sphere, in local homology and in the tangent spaces.
-/
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.NormalSurfaces.Surface.SimplexClassChange
import Canon.Lemmas.SpineCalculus.OrientationModel
import Canon.QuantumHyperbolic.StateSum

/-!
# The orientation of the 3-sphere as the boundary of the ball

`QuantumHyperbolic.IsOutwardFirstOrientation` singles out an orientation of `S³` in local homology,
and `Manifold.sphereOrientation 3` is an orientation of the tangent spaces.  They agree: the classes
of the first are those of the affine simplices of the charts whose frames are positive for the
second.

## Main results

* `QuantumHyperbolic.isOutwardFirstOrientation_iff_sphereOrientation`
-/

open AlgebraicTopology Metric Module Set Topology
open scoped Manifold

noncomputable section

namespace QuantumHyperbolic

/-- The vertices of the affine tetrahedron of `sphereSimplex`. -/
def southVertex : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  Fin.cons !₂[-1, -1, -1] fun i => EuclideanSpace.single i 1

theorem affine_southVertex (x : stdSimplex ℝ (Fin 4)) :
    SingularSimplex.affine southVertex x = !₂[x.1 1 - x.1 0, x.1 2 - x.1 0, x.1 3 - x.1 0] := by
  rw [SingularSimplex.affine_apply]
  ext i
  fin_cases i <;> simp [southVertex, Fin.sum_univ_succ] <;> exact neg_add_eq_sub _ _

/-- The edge vectors of the tetrahedron form a positive frame. -/
theorem exists_southFrame : ∃ w : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
    (∀ i, w i = southVertex i.succ - southVertex 0) ∧
      w.orientation = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation := by
  have hdet : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (fun i => southVertex i.succ - southVertex 0) = 4 := by
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp [southVertex, Basis.toMatrix_apply]
    norm_num
  obtain ⟨hli, hsp⟩ := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det).2
    (by simp [hdet] : IsUnit ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun i => southVertex i.succ - southVertex 0))
  refine ⟨.mk hli hsp.ge, fun i => Basis.mk_apply ..,
    ((Basis.orientation_eq_iff_det_pos _ _).2 ?_).symm⟩
  rw [Basis.coe_mk, hdet]
  norm_num

/-- In the stereographic coordinates `sphereSimplex` is a simplex with a positive frame. -/
theorem hasSimplexClass_sphereSimplex :
    HasSimplexClass (g := Knot.stereoInv) (D := univ)
      Knot.contMDiff_stereoInv.continuous.continuousOn (Knot.stereoInv 0)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation
      (relativeHomology.ofSimplex ℤ univ ({Knot.stereoInv 0}ᶜ : Set _) (subset_univ _) 3
        sphereSimplex) := by
  obtain ⟨w, hw, ho⟩ := exists_southFrame
  refine ⟨southVertex, fun _ => mem_univ _, stdSimplex.barycenter, w,
    fun k => (by simp : (0 : ℝ) < (Fintype.card (Fin 4) : ℝ)⁻¹), ?_, hw, ho, ?_⟩
  · rw [affine_southVertex]
    congr 1
    ext i
    fin_cases i <;> simp
  · rw [SpineCalculus.ofSimplex_univ_eq_relChainClass]
    exact congrArg (fun s => relChainClass _ 3 (Finsupp.single (SingularSimplex.ofMap s) 1))
      (ContinuousMap.ext fun x => congrArg Knot.stereoInv (affine_southVertex x))

/-- The chart of the sphere at the south pole is defined where the stereographic coordinates are. -/
theorem stereoInv_mem_extChartAt_source (x : EuclideanSpace ℝ (Fin 3)) :
    Knot.stereoInv x ∈ (extChartAt (𝓡 3) (Knot.stereoInv 0)).source := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [extChartAt_source]
  change Knot.stereoInv x ∈ (stereographic' 3 (-Knot.stereoInv 0)).source
  rw [stereographic'_source, mem_compl_singleton_iff]
  intro h
  refine Knot.stereoInv_ne_pole x ((congrArg Subtype.val h).trans ?_)
  rw [coe_neg_sphere, Knot.stereoInv_zero]
  ext i
  fin_cases i <;> simp

theorem interior_extChartAt_target :
    interior (extChartAt (𝓡 3) (Knot.stereoInv 0)).target = univ := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [extChartAt_target]
  change interior ((𝓡 3).symm ⁻¹' (stereographic' 3 (-Knot.stereoInv 0)).target ∩ range (𝓡 3)) = _
  rw [stereographic'_target]
  simp

theorem reindex_map_reindex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n d : ℕ}
    (h : n = d) (h' : d = n) (A : E ≃ₗ[ℝ] E) (ω : Orientation ℝ E (Fin n)) :
    Orientation.reindex ℝ E (finCongr h')
      (Orientation.map (Fin d) A (Orientation.reindex ℝ E (finCongr h) ω)) =
        Orientation.map (Fin n) A ω := by
  subst h
  simp

/-- The change from the stereographic coordinates to the chart at the south pole carries the
standard orientation of `ℝ³` to that of the sphere. -/
theorem exists_hasFDerivAt_extChartAt_comp_stereoInv :
    ∃ L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (extChartAt (𝓡 3) (Knot.stereoInv 0) ∘ Knot.stereoInv)
        (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) 0 ∧
      Orientation.map (Fin 3) L.toLinearEquiv
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation =
          Orientation.reindex ℝ _ (finCongr finrank_euclideanSpace_fin)
            ((Manifold.sphereOrientation 3).toFun (Knot.stereoInv 0)) := by
  obtain ⟨A, hA, ho⟩ := Knot.preservesAt_stereoInv_zero
  let B : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A
  refine ⟨B.toContinuousLinearEquiv, ?_,
    (reindex_map_reindex finrank_euclideanSpace_fin.symm _ B _).symm.trans (congrArg _ ho)⟩
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv 0
  have h : HasFDerivWithinAt (extChartAt (𝓡 3) (Knot.stereoInv 0) ∘ Knot.stereoInv) D
      (range (𝓡 3)) 0 := (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp)).hasMFDerivAt.2
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h
  exact h.congr_fderiv (ContinuousLinearMap.ext fun v => (hA v).symm)

/-- The class of `sphereSimplex` is that of the orientation of the tangent space at the south
pole. -/
theorem hasSimplexClass_sphereOrientation_iff
    {κ : homologyAlong ℤ ({Knot.stereoInv 0} : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) 3} :
    HasSimplexClass (Manifold.continuousOn_extChartAt_symm_interior (I := 𝓡 3) (Knot.stereoInv 0))
        (Knot.stereoInv 0) (Orientation.reindex ℝ _ (finCongr finrank_euclideanSpace_fin)
          ((Manifold.sphereOrientation 3).toFun (Knot.stereoInv 0))) κ ↔
      relativeHomology.ofSimplex ℤ univ ({Knot.stereoInv 0}ᶜ : Set _) (subset_univ _) 3
        sphereSimplex = κ := by
  obtain ⟨L, hL, ho⟩ := exists_hasFDerivAt_extChartAt_comp_stereoInv
  have h := NormalSurfaces.hasSimplexClass_comp_of_hasFDerivAt finrank_euclideanSpace_fin
    three_ne_zero (hg := Manifold.continuousOn_extChartAt_symm_interior (I := 𝓡 3)
      (Knot.stereoInv 0)) isOpen_interior (Manifold.injOn_extChartAt_symm_interior _) isOpen_univ
    Knot.stereoInv_injective.injOn (hL := hL)
    ((continuousOn_extChartAt _).comp Knot.contMDiff_stereoInv.continuous.continuousOn
      fun x _ => stereoInv_mem_extChartAt_source x)
    (fun x _ => by rw [interior_extChartAt_target]; trivial)
    (fun x _ => ((extChartAt (𝓡 3) _).left_inv (stereoInv_mem_extChartAt_source x)).symm)
    (mem_univ 0) L hasSimplexClass_sphereSimplex
  rw [ho] at h
  exact ⟨fun h' => h.unique h' isOpen_interior (Manifold.injOn_extChartAt_symm_interior _),
    fun e => e ▸ h⟩

/-- The local classes of an orientation of the tangent spaces of the sphere. -/
theorem exists_isLocallyConsistent {n : ℕ} (h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = n)
    (hn : n ≠ 0) (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ κ : ∀ x, homologyAlong ℤ ({x} : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) n,
      IsLocallyConsistent ℤ n κ ∧ ∀ x,
        HasSimplexClass (Manifold.continuousOn_extChartAt_symm_interior (I := 𝓡 3) x) x
          (Orientation.reindex ℝ _ (finCongr h) (o.toFun x)) (κ x) := by
  subst h
  obtain ⟨κ, -, h, h'⟩ := o.exists_isLocallyConsistent hn
  refine ⟨κ, h, fun x => ?_⟩
  rw [finCongr_refl, Orientation.reindex_refl]
  exact h' x

/-- **The outward orientation of the 3-sphere.**  An orientation of `S³` in local homology is that
of the boundary of the ball, outward normal first, exactly when at every point its class is that of
the affine simplices of the chart whose frames are positive for `Manifold.sphereOrientation 3`. -/
theorem isOutwardFirstOrientation_iff_sphereOrientation
    (μ : TopManifold.ROrientation ℤ 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsOutwardFirstOrientation μ ↔ ∀ x,
      HasSimplexClass (Manifold.continuousOn_extChartAt_symm_interior x :
          ContinuousOn (extChartAt (𝓡 3) x).symm (interior (extChartAt (𝓡 3) x).target)) x
        (Orientation.reindex ℝ _ (finCongr finrank_euclideanSpace_fin)
          ((Manifold.sphereOrientation 3).toFun x)) (μ.toFun x).val := by
  refine ⟨fun h x => ?_, fun h => hasSimplexClass_sphereOrientation_iff.1 (h _)⟩
  obtain ⟨κ, hκ, hx⟩ := exists_isLocallyConsistent finrank_euclideanSpace_fin three_ne_zero
    (Manifold.sphereOrientation 3)
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere
      (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  rw [IsLocallyConsistent.eq_of_eq
    (fun x => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) x, mem_chart_source _ x⟩)
    μ.isLocallyConsistent hκ (h.symm.trans (hasSimplexClass_sphereOrientation_iff.1 (hx _))) x]
  exact hx x

end QuantumHyperbolic

end
