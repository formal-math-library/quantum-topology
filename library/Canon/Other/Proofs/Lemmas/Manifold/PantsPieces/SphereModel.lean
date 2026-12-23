import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.Chart
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Plane
import Canon.Other.Proofs.Lemmas.Manifold.Surface.TwoDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.Assembly

/-!
# A plane chart with a chart at infinity

A closed connected surface which is a plane off a point is a sphere, so it has a plane chart
which, read through the inversion in the unit circle, extends to a chart about the missing point.

## Main results

* `Canon.isSurfaceOfType_zero_of_planeChart`: such a surface has genus zero;
* `Canon.IsSurfaceOfType.exists_planeChart_inversion`: the chart in genus zero;
* `Canon.exists_planeChart_inversion`: the chart.
-/

noncomputable section

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

namespace Canon

namespace SpherePlane

/-- The reflection of space in the plane of the equator. -/
def equatorFlip : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if i = 2 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

/-- The reflection changes the sign of the height. -/
lemma equatorFlip_apply (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    equatorFlip y i = if i = 2 then -(y i) else y i := by
  fin_cases i <;> simp [equatorFlip]

/-- The parametrisation of the sphere from the north pole. -/
def southPoint (w : EuclideanSpace ℝ (Fin 2)) : UnitSphere 2 :=
  ⟨equatorFlip (embedding w), by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
      ← mem_sphere_zero_iff_norm]
    exact embedding_mem w⟩

/-- The two parametrisations differ by the inversion in the unit circle. -/
lemma point_inversion {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    point ((‖v‖ ^ 2)⁻¹ • v) = southPoint v := by
  have h : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    have := sq_pos_of_ne_zero (norm_ne_zero_iff.2 hv)
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at this
  have hn : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
  refine Subtype.ext (PiLp.ext fun i => ?_)
  simp only [point, southPoint, equatorFlip_apply]
  fin_cases i <;> simp [embedding, hn] <;> field_simp <;> ring

end SpherePlane

variable {W : ClosedOrientedManifold 2} [ConnectedSpace W.carrier]

/-- A closed connected surface which is a plane off a point has genus zero. -/
theorem isSurfaceOfType_zero_of_planeChart {q : W.carrier}
    {φ : EuclideanSpace ℝ (Fin 2) → W.carrier} (hφ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ)
    (hφi : Injective φ) (hφr : Set.range φ = {q}ᶜ)
    {c : EuclideanSpace ℝ (Fin 2) → W.carrier} (hc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ c)
    (hci : Injective c) (hc0 : c 0 = q) :
    IsSurfaceOfType 0 0 W.carrier := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) W.carrier
  have : PathConnectedSpace W.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨g, hg, hgi, hgb, hgs, hgo⟩ :=
    exists_planeChart_compl_ball hφ hφi hφr hc hci hc0 one_pos
  have hge : IsOpenEmbedding g :=
    .of_continuous_injective_isOpenMap hg.contMDiff.continuous hgi hg.isOpenMap
  have hce : IsOpenEmbedding c :=
    .of_continuous_injective_isOpenMap hc.contMDiff.continuous hci hc.isOpenMap
  set L := Complex.orthonormalBasisOneI.repr
  set B : Set W.carrier := g '' ball 0 3
  have hball : SimplyConnectedSpace (ball (0 : EuclideanSpace ℝ (Fin 2)) 3) :=
    have := (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 3).contractibleSpace
      ⟨0, mem_ball_self (by norm_num)⟩
    inferInstance
  have : SimplyConnectedSpace B :=
    (hge.isEmbedding.homeomorphImage (ball 0 3)).symm.toHomotopyEquiv.simplyConnectedSpace
  have he : IsOpenEmbedding (c ∘ L) := hce.comp L.toHomeomorph.isOpenEmbedding
  have hLs : ∀ r, (c ∘ L) '' sphere (0 : ℂ) r = c '' sphere 0 r := fun r => by
    rw [image_comp, LinearIsometryEquiv.image_sphere, map_zero]
  have hH : ∀ x, Subsingleton (AbelianizedFundamentalGroup W.carrier x) := fun x => by
    refine subsingleton_firstHomology_of_circle_border he one_pos
      (hg.isOpenMap _ isOpen_ball) (B := B) ?_ ?_ ?_ x
    · rw [hLs]
      exact disjoint_left.2 fun y hy hy' => hgo.le hy
        (image_mono sphere_subset_closedBall hy')
    · rw [hLs, ← hgs, ← image_union, ball_union_sphere]
      exact closure_minimal (image_mono ball_subset_closedBall)
        ((isCompact_closedBall _ _).image hg.contMDiff.continuous).isClosed
    · rw [comp_apply, map_zero]
      exact fun h => hgo.le h ⟨0, mem_closedBall_self one_pos.le, rfl⟩
  have hb : manifoldBoundary 2 W.carrier = ∅ :=
    manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace
  refine ⟨isOrientableManifold_of_manifoldOrientation W.orientation, inferInstance, inferInstance,
    ⟨?_⟩, fun x => ?_⟩
  · have : IsEmpty (manifoldBoundary 2 W.carrier) := by
      rw [hb]
      infer_instance
    have : IsEmpty (ConnectedComponents (manifoldBoundary 2 W.carrier)) :=
      ⟨fun a => by obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe a; exact isEmptyElim y⟩
    exact Equiv.equivOfIsEmpty _ _
  · have := hH x
    have : IsEmpty (Fin (2 * 0 + (0 - 1))) := inferInstanceAs (IsEmpty (Fin 0))
    exact ⟨{ toFun := fun _ => 0, invFun := fun _ => 0, left_inv := fun _ => Subsingleton.elim _ _
             right_inv := fun _ => Subsingleton.elim _ _
             map_add' := fun _ _ => Subsingleton.elim _ _ }⟩

omit [ConnectedSpace W.carrier] in
/-- A closed connected surface of genus zero has a plane chart which, read through the inversion
in the unit circle, is a chart about its missing point. -/
theorem IsSurfaceOfType.exists_planeChart_inversion (h : IsSurfaceOfType 0 0 W.carrier) :
    ∃ ψ d : EuclideanSpace ℝ (Fin 2) → W.carrier, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ ψ ∧
      Injective ψ ∧ IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d ∧ Set.range ψ = {d 0}ᶜ ∧
      ∀ v, v ≠ 0 → ψ ((‖v‖ ^ 2)⁻¹ • v) = d v := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨D⟩ := FourPuncturedSphere.exists_diffeomorph_sphere W.orientation h
  set T := SpherePlane.equatorFlip
  have hTT : ∀ y, T (T y) = y := fun y => PiLp.ext fun i => by
    fin_cases i <;> simp [T, SpherePlane.equatorFlip_apply]
  have hpb : ∀ w, Bijective (mfderiv (𝓡 2) (𝓡 2) SpherePlane.point w) := fun w => by
    have hinj : Injective (differential (𝓡 2) (𝓡 2) SpherePlane.point w) :=
      (injective_iff_map_eq_zero _).2 fun (v : EuclideanSpace ℝ (Fin 2)) hv =>
        by_contra fun h => SpherePlane.differential_point_ne_zero w v h hv
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (differential (𝓡 2) (𝓡 2) SpherePlane.point w).toLinearMap)).1 hinj⟩
  have hpl := isLocalDiffeomorph_of_bijective_mfderiv SpherePlane.contMDiff_point hpb
  have hmem : ∀ y : UnitSphere 2,
      T (y : EuclideanSpace ℝ (Fin 3)) ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun y => by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, ← mem_sphere_zero_iff_norm]
    exact y.2
  let σ : UnitSphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphere 2 :=
    { toFun := fun y => ⟨T y, hmem y⟩
      invFun := fun y => ⟨T y, hmem y⟩
      left_inv := fun y => Subtype.ext (hTT _)
      right_inv := fun y => Subtype.ext (hTT _)
      contMDiff_toFun := (T.toContinuousLinearEquiv.contDiff.contMDiff.comp
        contMDiff_coe_sphere).codRestrict_sphere hmem
      contMDiff_invFun := (T.toContinuousLinearEquiv.contDiff.contMDiff.comp
        contMDiff_coe_sphere).codRestrict_sphere hmem }
  have hσ : σ ∘ SpherePlane.point = SpherePlane.southPoint := rfl
  have hsl : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ SpherePlane.southPoint := fun w => by
    rw [← hσ]
    exact (hpl w).comp (g := σ) (hg := σ.isLocalDiffeomorph _)
  refine ⟨D.symm ∘ SpherePlane.point, D.symm ∘ SpherePlane.southPoint,
    fun w => (hpl w).comp (g := D.symm) (hg := D.symm.isLocalDiffeomorph _),
    D.symm.injective.comp fun a b h => ?_,
    fun w => (hsl w).comp (g := D.symm) (hg := D.symm.isLocalDiffeomorph _), ?_,
    fun v hv => congrArg D.symm (SpherePlane.point_inversion hv)⟩
  · rw [← SpherePlane.projection_embedding a, ← SpherePlane.projection_embedding b]
    exact congrArg (fun y : UnitSphere 2 => SpherePlane.projection y) h
  · rw [range_comp, comp_apply, ← image_singleton, ← image_compl_eq (f := ⇑D.symm) D.symm.bijective]
    refine congrArg _ (Subset.antisymm ?_ fun y hy => ?_)
    · rintro _ ⟨w, rfl⟩ h
      have h2 := congrArg (fun y : UnitSphere 2 => (y : EuclideanSpace ℝ (Fin 3)) 2)
        (mem_singleton_iff.1 h)
      have h1 := SpherePlane.one_add_embedding w
      simp only [SpherePlane.point, SpherePlane.southPoint,
        SpherePlane.equatorFlip_apply] at h2
      simp [SpherePlane.embedding] at h2 h1
      have := SpherePlane.denominator_pos w
      field_simp at h2
      linarith
    · refine ⟨SpherePlane.projection y, Subtype.ext (SpherePlane.embedding_projection
        (mem_sphere_zero_iff_norm.1 y.2) fun h => hy (Subtype.ext ?_))⟩
      have hsq : ‖(y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
        rw [mem_sphere_zero_iff_norm.1 y.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
      simp only [Real.norm_eq_abs, sq_abs, h] at hsq
      have h0 : (y : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by nlinarith
      have h1 : (y : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by nlinarith
      refine PiLp.ext fun i => ?_
      simp only [SpherePlane.southPoint, SpherePlane.equatorFlip_apply]
      fin_cases i <;> simp [SpherePlane.embedding, h, h0, h1]

/-- A closed connected surface which is a plane off a point has a plane chart which, read through
the inversion in the unit circle, is a chart about its missing point. -/
theorem exists_planeChart_inversion {q : W.carrier}
    {φ : EuclideanSpace ℝ (Fin 2) → W.carrier} (hφ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ)
    (hφi : Injective φ) (hφr : Set.range φ = {q}ᶜ)
    {c : EuclideanSpace ℝ (Fin 2) → W.carrier} (hc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ c)
    (hci : Injective c) (hc0 : c 0 = q) :
    ∃ ψ d : EuclideanSpace ℝ (Fin 2) → W.carrier, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ ψ ∧
      Injective ψ ∧ IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d ∧ Set.range ψ = {d 0}ᶜ ∧
      ∀ v, v ≠ 0 → ψ ((‖v‖ ^ 2)⁻¹ • v) = d v :=
  (isSurfaceOfType_zero_of_planeChart hφ hφi hφr hc hci hc0).exists_planeChart_inversion

end Canon

end
