/-
The cusp part of a level on a ball consists of discs.
-/
import Canon.Bridge.Proofs.Manifold3.SaturatedPart
import Canon.Bridge.Proofs.Waldhausen.SphereDiscs
import Canon.Lemmas.Manifold3.DiscNhds
import Canon.Lemmas.Topology.NotHomeomorph
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerInvariant

/-!
# Levels on balls

On a ball an injective cusp part has simply connected components, so these are discs whose rims
lie on the outer boundary.  There are finitely many of them, and finitely many discs do not
separate the sphere.

## Main results

* `Manifold3.Hyperbolisation.isBallProperty_of_isTowerShape`: a property with the tower shape
  leaves a connected part of the boundary of a ball outside the cusps.
* `Manifold3.Hyperbolisation.isBallProperty_towerInvariant`: in particular the invariant does.

This file contains auxiliary lemmas only.
-/

open Set Metric Function Geometry Geometry.SimplicialComplex TopManifold

noncomputable section

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- The components of an injective part of a simply connected space are simply connected. -/
theorem simplyConnectedSpace_cusp {A C : Set E} [SimplyConnectedSpace A]
    (hC : IsPi1Injective (Subtype.val ⁻¹' C : Set A)) (hCA : C ⊆ A) {x : E}
    [PathConnectedSpace (connectedComponentIn C x)] :
    SimplyConnectedSpace (connectedComponentIn C x) := by
  have hsub : (Subtype.val ⁻¹' connectedComponentIn C x : Set A) ⊆ Subtype.val ⁻¹' C :=
    preimage_mono (connectedComponentIn_subset C x)
  have hQ : IsPi1Injective (Subtype.val ⁻¹' connectedComponentIn C x : Set A) := by
    refine Manifold3.isPi1Injective_of_saturated hC hsub fun T hT hTC hTQ => ?_
    obtain ⟨t, htT, htQ⟩ := hTQ
    rw [← image_subset_iff, connectedComponentIn_eq htQ]
    exact (hT.image _ continuous_subtype_val.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ htT) (image_subset_iff.2 hTC)
  have hQA : connectedComponentIn C x ⊆ A := (connectedComponentIn_subset C x).trans hCA
  let φ : connectedComponentIn C x ≃ₜ
      (Subtype.val ⁻¹' connectedComponentIn C x : Set A) :=
    { toFun := fun z => ⟨⟨z.1, hQA z.2⟩, z.2⟩
      invFun := fun z => ⟨z.1.1, z.2⟩
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun y γ => ?_⟩
  have h := (Canon.fundamentalGroup_map_injective_iff _ _).1 (hQ (φ y))
    (Path.Homotopic.Quotient.mk (γ.map φ.continuous)) (by
      rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.eq]
      exact SimplyConnectedSpace.paths_homotopic _ _)
  rw [← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq] at h
  exact h.map ⟨φ.symm, φ.symm.continuous⟩

/-- A compact polyhedron has finitely many components. -/
theorem finite_cuspComponents {C : Set E} (hC : IsCompactPolyhedron C) :
    {K | ∃ y ∈ C, K = connectedComponentIn C y}.Finite := by
  obtain ⟨T, hT, rfl⟩ := hC
  refine (hT.biUnion fun s _ => s.finite_toSet.image (connectedComponentIn T.space)).subset ?_
  rintro K ⟨y, hy, rfl⟩
  obtain ⟨s, hs, hys⟩ := T.mem_space_iff.1 hy
  obtain ⟨v, hv⟩ := T.nonempty_of_mem_faces hs
  refine mem_biUnion hs ⟨v, hv, connectedComponentIn_eq ?_⟩
  exact (convex_convexHull ℝ (s : Set E)).isPreconnected.subset_connectedComponentIn
    (subset_convexHull ℝ _ hv) (T.convexHull_subset_space hs) hys

omit [NormedSpace ℝ E] in
/-- The boundary of a ball is a sphere. -/
theorem nonempty_setBoundary_homeomorph_twoSphere {A : Set E}
    (e : A ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Nonempty (setBoundary A ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hb : boundary 3 A = {a | ‖(e a : EuclideanSpace ℝ (Fin 3))‖ = 1} := by
    rw [← preimage_boundary e, boundary_closedBall]
    rfl
  exact ⟨(Topology.IsEmbedding.subtypeVal.homeomorphImage (boundary 3 A)).symm.trans <|
    { toFun := fun a => ⟨e a.1, mem_sphere_zero_iff_norm.2 (hb.le a.2 :)⟩
      invFun := fun z => ⟨e.symm ⟨z, sphere_subset_closedBall z.2⟩, by
        rw [hb, mem_ofPred_eq, e.apply_symm_apply]
        exact mem_sphere_zero_iff_norm.1 z.2⟩
      left_inv := fun a => Subtype.ext (e.symm_apply_apply a.1)
      right_inv := fun z => Subtype.ext (congrArg Subtype.val (e.apply_symm_apply _) :)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }⟩

/-- On a ball the tower shape leaves a connected part of the boundary outside the cusps. -/
theorem isBallProperty_of_isTowerShape {Inv : LevelProperty}
    (hInv : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (A C L : Set E),
      Inv E A C L → IsTowerShape A C L) : IsBallProperty Inv := by
  intro E _ _ _ A C L P hl hI ⟨e⟩
  have hs := hInv E A C L hI
  have : ContractibleSpace A :=
    have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace
      ⟨0, mem_closedBall_self zero_le_one⟩
    e.contractibleSpace
  have hCA : C ⊆ A := hl.cusp_subset.trans (setBoundary_subset A)
  have hdisc : ∀ x ∈ C, ∃ e : Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1 ≃ₜ connectedComponentIn C x,
      ∀ z, ((e z : E) ∈ L ↔ |(z.1 : ℝ)| = 1) ∧
        ((e z : E) ∈ outerBoundary A C ↔ |(z.1 : ℝ)| = 1 ∨ |(z.2 : ℝ)| = 1) := fun x hx => by
    rcases hs.cusp_cases x hx with ⟨-, ⟨f⟩⟩ | ⟨f, -⟩ | h
    · have : PathConnectedSpace Circle := inferInstance
      have := f.surjective.pathConnectedSpace f.continuous
      have := simplyConnectedSpace_cusp hs.injective hCA (x := x)
      exact absurd f.toHomotopyEquiv.simplyConnectedSpace
        (Circle.not_simplyConnectedSpace_prod Circle)
    · have : PathConnectedSpace (Icc (-1 : ℝ) 1) :=
        isPathConnected_iff_pathConnectedSpace.1
          ((convex_Icc (-1 : ℝ) 1).isPathConnected (nonempty_Icc.2 (by norm_num)))
      have : Nonempty (Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
      have := f.surjective.pathConnectedSpace f.continuous
      have := simplyConnectedSpace_cusp hs.injective hCA (x := x)
      exact absurd ((Homeomorph.prodComm _ _).trans f).toHomotopyEquiv.simplyConnectedSpace
        (Circle.not_simplyConnectedSpace_prod (Icc (-1 : ℝ) 1))
    · exact h
  obtain ⟨φ⟩ := nonempty_setBoundary_homeomorph_twoSphere e
  have hne : (setBoundary A).Nonempty :=
    ⟨(φ.symm ⟨EuclideanSpace.single 0 1, by simp⟩).1, Subtype.coe_prop _⟩
  have hnot : ¬ setBoundary A ⊆ C := fun h => by
    obtain ⟨b, hb⟩ := hne
    obtain ⟨f, hf⟩ := hdisc b (h hb)
    have := ((hf (⟨1, by simp⟩, ⟨1, by simp⟩)).2).2 (by simp)
    rw [outerBoundary, sdiff_eq_empty.2 h, closure_empty] at this
    exact this
  refine ⟨?_, hnot⟩
  set 𝒦 := {K | ∃ y ∈ C, K = connectedComponentIn C y}
  have : Finite 𝒦 := finite_cuspComponents hl.cusp
  have hdisc' : ∀ K : 𝒦, Nonempty (closedBall (0 : ℂ) 1 ≃ₜ (K : Set E)) := by
    rintro ⟨_, x, hx, rfl⟩
    obtain ⟨f, -⟩ := hdisc x hx
    obtain ⟨q⟩ := Manifold3.nonempty_homeomorph_Icc_prod_Icc_closedBall
    let a : Icc (-1 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 := iccHomeoI (-1) 1 (by norm_num)
    exact ⟨q.symm.trans ((a.prodCongr a).symm.trans f)⟩
  let f : ∀ K : 𝒦, closedBall (0 : ℂ) 1 ≃ₜ (K : Set E) := fun K => (hdisc' K).some
  classical
  let g : 𝒦 → ℂ → E := fun K z =>
    if h : z ∈ closedBall (0 : ℂ) 1 then f K ⟨z, h⟩ else f K ⟨0, mem_closedBall_self zero_le_one⟩
  have hg : ∀ K z (h : z ∈ closedBall (0 : ℂ) 1), g K z = f K ⟨z, h⟩ := fun K z h => by
    simp only [g, dif_pos h]
  have himage : ∀ K : 𝒦, g K '' closedBall 0 1 = K.1 := fun K => by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hg K z hz]
      exact (f K _).2
    · intro hy
      refine ⟨(f K).symm ⟨y, hy⟩, ((f K).symm ⟨y, hy⟩).2, ?_⟩
      rw [hg K _ ((f K).symm ⟨y, hy⟩).2, Subtype.coe_eta, (f K).apply_symm_apply]
  have hgd : ∀ K, Canon.IsDiscMap (g K) := fun K => by
    refine ⟨?_, fun a ha b hb h => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp (f K).continuous).congr fun z => (hg K z z.2).symm
    · rw [hg K a ha, hg K b hb] at h
      exact congrArg Subtype.val ((f K).injective (Subtype.ext h))
  have hmem : ∀ K : 𝒦, K.1 ⊆ C := by
    rintro ⟨_, x, -, rfl⟩
    exact connectedComponentIn_subset C x
  have hunion : setBoundary A \ C = setBoundary A \ ⋃ K, g K '' closedBall 0 1 := by
    simp only [himage]
    congr 1
    exact Subset.antisymm
      (fun y hy => mem_iUnion.2 ⟨⟨_, y, hy, rfl⟩, mem_connectedComponentIn hy⟩)
      (iUnion_subset hmem)
  rw [outerBoundary, hunion]
  refine (WaldhausenSphere.isPreconnected_diff_discs φ hgd
    (fun K z hz => hl.cusp_subset (hmem K ((himage K).le ⟨z, hz, rfl⟩))) fun K K' hne' => ?_).closure
  simp only [himage, disjoint_left]
  intro y hy hy'
  refine hne' (Subtype.ext ?_)
  obtain ⟨x, -, hx⟩ := K.2
  obtain ⟨x', -, hx'⟩ := K'.2
  rw [hx] at hy ⊢
  rw [hx'] at hy' ⊢
  exact (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy').symm

/-- The invariant of tower levels leaves a connected part of the boundary of a ball outside the
cusps. -/
theorem isBallProperty_towerInvariant : IsBallProperty towerInvariant :=
  isBallProperty_of_isTowerShape fun _ _ _ _ _ _ h => h.1

end Manifold3.Hyperbolisation
