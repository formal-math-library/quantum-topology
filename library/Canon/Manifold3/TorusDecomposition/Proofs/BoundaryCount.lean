/-
Counting the boundary of a 3-manifold whose group is carried by one boundary torus.
-/
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Manifold3.Fibration.Proofs.BoundaryClasses
import Canon.Manifold3.Fibration.Proofs.BoundaryHalfLives
import Canon.Manifold3.Fibration.Proofs.BoundarySurface
import Canon.Manifold3.GromovNorm.Proofs.Ends.TorusRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.SphereBoundary
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Distinct
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.SmoothModel
import Canon.Bridge.Proofs.Export.Manifold.SmoothModelThree

/-!
# A boundary torus that carries the group

Let a boundary torus of a compact connected orientable 3-manifold carry its fundamental group.
Then the manifold has at most two real classes, so by half lives the boundary has at most four.
Hence each component of the boundary is a sphere or a torus, and with a second torus among them
all others are spheres.  In an irreducible manifold there are no spheres.

## Main results

* `Canon.injective_map_realFirstCohomology_of_surjective`
* `NormalSurfaces.TorusUniqueness.nonempty_sphere_of_surjective_of_two_tori`
* `NormalSurfaces.TorusUniqueness.nonempty_torus_of_surjective`
* `NormalSurfaces.TorusUniqueness.isEmpty_sphere_component`
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace Canon

/-- A map that is surjective on fundamental groups is injective on real first cohomology. -/
theorem injective_map_realFirstCohomology_of_surjective {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y] (f : C(X, Y)) (x : X)
    (hf : Surjective (FundamentalGroup.map f x)) :
    Injective (RealFirstCohomology.map f) := by
  have hab : Surjective (AbelianizedFundamentalGroup.map f x) := by
    intro a
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective a.toMul
    obtain ⟨c, rfl⟩ := hf b
    exact ⟨Additive.ofMul (Abelianization.of c), congrArg Additive.ofMul hb⟩
  let e₂ := (Hurewicz.hurewiczIso (f x)).toLinearEquiv
  have hH : Surjective (singularHomologyMap 1 f) := fun a => by
    obtain ⟨b, rfl⟩ := e₂.surjective a
    obtain ⟨c, rfl⟩ := hab b
    exact ⟨(Hurewicz.hurewiczIso x).toLinearEquiv c, Hurewicz.toHomology_naturality x f c⟩
  exact fun u v h => AddMonoidHom.ext fun a => by
    obtain ⟨b, rfl⟩ := hH a
    exact DFunLike.congr_fun h b

/-- The torus has two independent real classes. -/
theorem finrank_realFirstCohomology_torus {S : Type} [TopologicalSpace S]
    (e : S ≃ₜ Circle × Circle) :
    Module.finrank ℝ (RealFirstCohomology S) = 2 :=
  (Manifold3.GromovThurston.isSurfaceOfType_torus.of_homeomorph
    e.symm).finrank_realFirstCohomology.2

end Canon

namespace NormalSurfaces.TorusUniqueness

open Canon

/-- The component of a boundary point inside the boundary is that in the manifold. -/
private def componentHomeo {X : Type} [TopologicalSpace X] (b : manifoldBoundary 3 X) :
    connectedComponent b ≃ₜ connectedComponentIn (manifoldBoundary 3 X) (b : X) :=
  (IsEmbedding.subtypeVal.homeomorphImage _).trans
    (Homeomorph.setCongr (connectedComponentIn_eq_image b.2).symm)

/-- The count for a smooth manifold. -/
private theorem exists_genus_of_surjective_of_smooth {X : Type} [TopologicalSpace X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X] (hor : IsOrientableManifold 3 X) {a : manifoldBoundary 3 X}
    (τ : connectedComponentIn (manifoldBoundary 3 X) (a : X) ≃ₜ Circle × Circle)
    (hsurj : Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X)) a))
    {ι : Type} [Fintype ι] (b : ι → manifoldBoundary 3 X)
    (hb : Injective fun i => connectedComponent (b i)) (hne : ∀ i, b i ∉ connectedComponent a) :
    ∃ g : ι → ℕ, (∑ i, 2 * g i) ≤ 2 ∧
      ∀ i, IsSurfaceOfType (g i) 0 (connectedComponent (b i)) := by
  classical
  have := hor.1.t2Space
  obtain ⟨hfd, hlives⟩ := finrank_realFirstCohomology_boundary_le (M := X) hor
  obtain ⟨hBor, hBb⟩ := hor.manifoldBoundary_two
  let B := manifoldBoundary 3 X
  have : CompactSpace B := isCompact_iff_compactSpace.1 isClosed_manifoldBoundary.isCompact
  have := hBor.1.locallyPathConnectedSpace
  have := hor.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let K : Option ι → Set B := fun k => connectedComponent (k.elim a b)
  have hK : ∀ k, IsClopen (K k) := fun k => ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hKd : Pairwise (Disjoint on K) := by
    intro k l hkl
    refine connectedComponent_disjoint fun h => hkl ?_
    cases k <;> cases l
    · rfl
    · have h' : connectedComponent a = connectedComponent (b _) := h
      exact absurd (h'.symm.subset mem_connectedComponent) (hne _)
    · have h' : connectedComponent (b _) = connectedComponent a := h
      exact absurd (h'.subset mem_connectedComponent) (hne _)
    · exact congrArg some (hb h)
  -- the manifold has at most two classes
  have hca : IsClopen (connectedComponent a) := hK none
  have : ConnectedSpace (connectedComponent a) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have := hca.2.locallyPathConnectedSpace
  have : PathConnectedSpace (connectedComponent a) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let v : C(connectedComponent a, B) := ⟨Subtype.val, continuous_subtype_val⟩
  let j : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hinj := injective_map_realFirstCohomology_of_surjective (j.comp v)
    ⟨a, mem_connectedComponent⟩ fun q => by
      obtain ⟨p, rfl⟩ := hsurj q
      obtain ⟨p, rfl⟩ := (bijective_map_val_of_connectedComponent_subset
        (L := connectedComponent a) mem_connectedComponent subset_rfl).2 p
      exact ⟨p, fundamentalGroup_map_comp_apply j v ⟨a, mem_connectedComponent⟩ p⟩
  have hr := finrank_realFirstCohomology_torus ((componentHomeo a).trans τ)
  have : Module.Finite ℝ (RealFirstCohomology (connectedComponent a)) :=
    Module.finite_of_finrank_pos (by omega)
  have hX := LinearMap.finrank_le_finrank_of_injective hinj
  have hsum := RealFirstCohomology.sum_finrank_le_of_isClopen K hK
    (fun k => ⟨_, mem_connectedComponent⟩) hKd
  rw [Fintype.sum_option] at hsum
  change Module.finrank ℝ (RealFirstCohomology (connectedComponent a)) + _ ≤ _ at hsum
  have htype : ∀ i, ∃ g, IsSurfaceOfType g 0 (connectedComponent (b i)) := fun i => by
    have hc := hK (some i)
    have : ConnectedSpace (connectedComponent (b i)) :=
      isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    have : CompactSpace (connectedComponent (b i)) :=
      isCompact_iff_compactSpace.1 hc.1.isCompact
    have hor' : IsOrientableManifold 2 (connectedComponent (b i)) :=
      hBor.of_isOpenEmbedding hc.2.isOpenEmbedding_subtypeVal
    obtain ⟨g, n, ht, -, -, hn⟩ := hor'.exists_type_eulerChar
    obtain rfl : n = 0 := hn.2 (eq_empty_of_forall_notMem fun y hy => hBb.le
      ((mem_manifoldBoundary_iff_of_isOpenEmbedding hc.2.isOpenEmbedding_subtypeVal y).2 hy))
    exact ⟨g, ht⟩
  choose g hg using htype
  refine ⟨g, ?_, hg⟩
  have hgi : ∀ i, Module.finrank ℝ (RealFirstCohomology (K (some i))) = 2 * g i := fun i => by
    show Module.finrank ℝ (RealFirstCohomology (connectedComponent (b i))) = _
    simpa using (hg i).finrank_realFirstCohomology.2
  rw [Finset.sum_congr rfl fun i _ => hgi i] at hsum
  change _ ≤ Module.finrank ℝ (RealFirstCohomology (manifoldBoundary 3 X)) at hsum
  omega

/-- If the group of a boundary torus is that of the manifold, the other components of the
boundary have at most two real classes together, and each is a surface of some genus. -/
theorem exists_genus_of_surjective {X : Type} [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] (hor : IsOrientableManifold 3 X) {a : manifoldBoundary 3 X}
    (τ : connectedComponentIn (manifoldBoundary 3 X) (a : X) ≃ₜ Circle × Circle)
    (hsurj : Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X)) a))
    {ι : Type} [Fintype ι] (b : ι → manifoldBoundary 3 X)
    (hb : Injective fun i => connectedComponent (b i)) (hne : ∀ i, b i ∉ connectedComponent a) :
    ∃ g : ι → ℕ, (∑ i, 2 * g i) ≤ 2 ∧
      ∀ i, IsSurfaceOfType (g i) 0 (connectedComponent (b i)) := by
  obtain ⟨Y, _, _, _, ⟨e⟩⟩ :=
    Export.exists_halfSpaceModel_of_isTopologicalManifold
      (TopManifold.IsTopologicalManifold.ofOther hor.1)
  have := e.compactSpace
  have : ConnectedSpace Y := e.surjective.connectedSpace e.continuous
  have himg := image_manifoldBoundary (n := 3) e
  let eB : manifoldBoundary 3 X ≃ₜ manifoldBoundary 3 Y :=
    (e.image _).trans (Homeomorph.setCongr himg)
  have hcc : ∀ x, eB '' connectedComponent x = connectedComponent (eB x) := fun x => by
    simpa [connectedComponentIn_univ] using eB.image_connectedComponentIn (s := univ) (mem_univ x)
  let comp : ∀ x : manifoldBoundary 3 X, connectedComponent x ≃ₜ connectedComponent (eB x) :=
    fun x => (eB.image _).trans (Homeomorph.setCongr (hcc x))
  obtain ⟨g, hsum, hg⟩ := exists_genus_of_surjective_of_smooth (hor.of_homeomorph e) (a := eB a)
    ((componentHomeo (eB a)).symm.trans ((comp a).symm.trans ((componentHomeo a).trans τ)))
    (fun q => by
      obtain ⟨r, rfl⟩ := (bijective_fundamentalGroup_map_homeomorph e (a : X)).2 q
      obtain ⟨p, rfl⟩ := hsurj r
      let eB' : C(manifoldBoundary 3 X, manifoldBoundary 3 Y) := eB
      exact ⟨FundamentalGroup.map eB' a p,
        (fundamentalGroup_map_comp_apply
          (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 Y, Y)) eB' a p).symm.trans
        (fundamentalGroup_map_comp_apply (e : C(X, Y))
          (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X)) a p)⟩)
    (fun i => eB (b i))
    (fun i j h => hb (eB.injective.image_injective (by simpa only [hcc] using h)))
    fun i h => hne i (eB.injective.mem_set_image.1 ((hcc a).symm ▸ h))
  exact ⟨g, hsum, fun i => (hg i).of_homeomorph (comp (b i)).symm⟩

/-- If the group of a boundary torus is that of the manifold and a second component of the
boundary is a torus, every further component is a sphere. -/
theorem nonempty_sphere_of_surjective_of_two_tori {X : Type} [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X]
    (hor : IsOrientableManifold 3 X) {a c b : manifoldBoundary 3 X}
    (τ : connectedComponentIn (manifoldBoundary 3 X) (a : X) ≃ₜ Circle × Circle)
    (hsurj : Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X)) a))
    (τ' : connectedComponentIn (manifoldBoundary 3 X) (c : X) ≃ₜ Circle × Circle)
    (hca : c ∉ connectedComponent a) (hba : b ∉ connectedComponent a)
    (hbc : b ∉ connectedComponent c) :
    Nonempty (connectedComponentIn (manifoldBoundary 3 X) (b : X) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hcb : connectedComponent c ≠ connectedComponent b := fun h =>
    hbc (h.symm ▸ mem_connectedComponent)
  obtain ⟨g, hsum, hg⟩ := exists_genus_of_surjective hor τ hsurj
    (fun i : Bool => bif i then b else c) (by
      intro i j h
      cases i <;> cases j
      exacts [rfl, absurd h hcb, absurd h.symm hcb, rfl])
    (fun i => by cases i; exacts [hca, hba])
  have hc := (hg false).finrank_realFirstCohomology.2
  rw [show Module.finrank ℝ (RealFirstCohomology (connectedComponent
    (bif false then b else c))) = 2 from
      finrank_realFirstCohomology_torus ((componentHomeo c).trans τ')] at hc
  rw [Fintype.sum_bool] at hsum
  have hb : IsSurfaceOfType 0 0 (connectedComponent b) := by
    have h : g true = 0 := by omega
    exact h ▸ hg true
  obtain ⟨φ⟩ := Manifold3.GromovThurston.nonempty_homeomorph_of_isSurfaceOfType hb
    isSurfaceOfType_sphere
  exact ⟨(componentHomeo b).symm.trans φ⟩

/-- The boundary component of a ball is a sphere. -/
private theorem nonempty_sphere_of_ball {Y : Type} [TopologicalSpace Y]
    (f : Y ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (y : manifoldBoundary 3 Y) :
    Nonempty (connectedComponentIn (manifoldBoundary 3 Y) (y : Y) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let S : Set (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := Subtype.val ⁻¹' sphere 0 1
  let κ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ S :=
    { toFun := fun p => ⟨⟨p.1, sphere_subset_closedBall p.2⟩, p.2⟩
      invFun := fun p => ⟨p.1.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1
      (isConnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one)
  have hS : IsConnected S :=
    isConnected_iff_connectedSpace.2 (κ.surjective.connectedSpace κ.continuous)
  have hbd : f '' manifoldBoundary 3 Y = S := (image_manifoldBoundary f).trans
    (ext fun p => mem_manifoldBoundary_closedBall_iff.trans mem_sphere_zero_iff_norm.symm)
  refine ⟨(f.image _).trans ((Homeomorph.setCongr ?_).trans κ.symm)⟩
  rw [f.image_connectedComponentIn y.2, hbd]
  exact hS.isPreconnected.connectedComponentIn (hbd ▸ mem_image_of_mem f y.2)

/-- An irreducible manifold with a boundary torus has no boundary sphere. -/
theorem isEmpty_sphere_component {X : Type} [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] (hirr : Canon.IsIrreducible X) (hor : IsOrientableManifold 3 X)
    {a : manifoldBoundary 3 X}
    (τ : connectedComponentIn (manifoldBoundary 3 X) (a : X) ≃ₜ Circle × Circle)
    (b : manifoldBoundary 3 X) :
    IsEmpty (connectedComponentIn (manifoldBoundary 3 X) (b : X) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨Y, _, _, _, ⟨e⟩⟩ := hirr.exists_halfSpaceModel hor
  have := e.compactSpace
  have : ConnectedSpace Y := e.surjective.connectedSpace e.continuous
  have himg := image_manifoldBoundary (n := 3) e
  have hball : IsEmpty (Y ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨fun f => by
    obtain ⟨h⟩ := nonempty_sphere_of_ball (e.trans f) a
    exact isEmpty_sphere_homeomorph_torus.false (τ.symm.trans h)⟩
  let c : connectedComponentIn (manifoldBoundary 3 X) (b : X) ≃ₜ
      connectedComponentIn (manifoldBoundary 3 Y) (e b) :=
    (e.image _).trans (Homeomorph.setCongr (by rw [e.image_connectedComponentIn b.2, himg]))
  exact (((hirr.of_homeomorph e).isEmpty_boundaryComponent_homeomorph_sphere hball) _
    (himg.subset (mem_image_of_mem e b.2))).false (c.symm.trans φ)

/-- A compact connected orientable irreducible 3-manifold with a boundary torus that carries its
fundamental group has only tori in its boundary. -/
theorem nonempty_torus_of_surjective {X : Type} [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] (hor : IsOrientableManifold 3 X) (hirr : Canon.IsIrreducible X)
    {a : manifoldBoundary 3 X}
    (τ : connectedComponentIn (manifoldBoundary 3 X) (a : X) ≃ₜ Circle × Circle)
    (hsurj : Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X)) a))
    (b : manifoldBoundary 3 X) :
    Nonempty (connectedComponentIn (manifoldBoundary 3 X) (b : X) ≃ₜ Circle × Circle) := by
  by_cases hba : b ∈ connectedComponent a
  · refine ⟨(Homeomorph.setCongr (connectedComponentIn_eq ?_).symm).trans τ⟩
    rw [connectedComponentIn_eq_image a.2]
    exact ⟨b, hba, rfl⟩
  obtain ⟨g, hsum, hg⟩ := exists_genus_of_surjective hor τ hsurj (fun _ : Unit => b)
    (fun _ _ _ => rfl) fun _ => hba
  rw [Fintype.sum_unique] at hsum
  obtain h0 | h1 : g () = 0 ∨ g () = 1 := by
    have : g default ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h
    exacts [.inl h, .inr h]
  · obtain ⟨φ⟩ := Manifold3.GromovThurston.nonempty_homeomorph_of_isSurfaceOfType (h0 ▸ hg ())
      isSurfaceOfType_sphere
    exact ((isEmpty_sphere_component hirr hor τ b).false
      ((componentHomeo b).symm.trans φ)).elim
  · obtain ⟨φ⟩ := Manifold3.GromovThurston.nonempty_homeomorph_of_isSurfaceOfType (h1 ▸ hg ())
      Manifold3.GromovThurston.isSurfaceOfType_torus
    exact ⟨(componentHomeo b).symm.trans φ⟩

end NormalSurfaces.TorusUniqueness

end
