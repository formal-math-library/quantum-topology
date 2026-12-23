/-
The cone of a point over the boundary of a tetrahedron, and the boundary of a 4-simplex.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Connected
import Canon.Lemmas.SimplicialComplex.FacetUnion
import Canon.Lemmas.SimplicialComplex.LinearBijOn
import Canon.Lemmas.SimplicialComplex.TriangleDisc
import Canon.Lemmas.Topology.SpineModels.ToggleCollapse
import Canon.Topology.PiecewiseLinear.SpecialPolyhedron

/-!
# A coned tetrahedral sphere

On five labels: the cone with apex `4` over the boundary of the tetrahedron on `0, 1, 2, 3`, the
sphere of all proper sets, and the facet opposite to the apex.  The cone is a manifold that
collapses onto its apex, and it is the sphere with the open facet removed.

This file contains lemmas and auxiliary definitions.
-/

noncomputable section

open Set Geometry

namespace SpineModels

/-- The nonempty sets of five labels that satisfy a condition inherited by smaller sets. -/
def fiveComplex (p : Finset (Fin 5) → Prop) (hp : ∀ a b, b ⊆ a → p a → p b) :
    PreAbstractSimplicialComplex (Fin 5) where
  faces := {a | a.Nonempty ∧ p a}
  isRelLowerSet_faces := fun _ ha => ⟨ha.1, fun _ hba hb => ⟨hb, hp _ _ hba ha.2⟩⟩

/-- The four labels other than the apex. -/
def rimLabels : Finset (Fin 5) := {0, 1, 2, 3}

/-- The cone with apex `4`. -/
def cone : PreAbstractSimplicialComplex (Fin 5) :=
  fiveComplex (fun a => ¬rimLabels ⊆ a) fun _ _ h ha hb => ha (Finset.Subset.trans hb h)

/-- The sphere of all proper sets. -/
def sphere : PreAbstractSimplicialComplex (Fin 5) :=
  fiveComplex (fun a => a ≠ Finset.univ) fun _ _ h ha hb =>
    ha (Finset.univ_subset_iff.1 (hb ▸ h))

/-- The facet opposite to the apex. -/
def facet : PreAbstractSimplicialComplex (Fin 5) :=
  fiveComplex (fun a => a ⊆ rimLabels) fun _ _ h ha => Finset.Subset.trans h ha

/-- The boundary of the facet. -/
def rim : PreAbstractSimplicialComplex (Fin 5) :=
  fiveComplex (fun a => a ⊆ rimLabels ∧ ¬rimLabels ⊆ a) fun _ _ h ha =>
    ⟨Finset.Subset.trans h ha.1, fun hb => ha.2 (Finset.Subset.trans hb h)⟩

/-- The apex alone. -/
def apex : PreAbstractSimplicialComplex (Fin 5) :=
  fiveComplex (fun a => a ⊆ {4}) fun _ _ h ha => Finset.Subset.trans h ha

/-- The free part of the cone is the boundary of the facet. -/
theorem freePart_cone : freePart cone 3 = rim := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun a => ?_)
  simp only [freePart, cone, rim, fiveComplex, mem_ofPred_eq, ExistsUnique]
  revert a
  decide +kernel

/-- The free part of the facet is its boundary. -/
theorem freePart_facet : freePart facet 3 = rim := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun a => ?_)
  simp only [freePart, facet, rim, fiveComplex, mem_ofPred_eq, ExistsUnique]
  revert a
  decide +kernel

/-- The free part of the sphere is empty. -/
theorem space_boundary_sphere : ((realise sphere).boundary 3).space = ∅ := by
  rw [boundary_realise]
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have h := (mem_space_realise_iff.1 hx).2.2
  revert h
  generalize (Finset.univ.filter fun i => x i ≠ 0) = a
  simp only [freePart, sphere, fiveComplex, mem_ofPred_eq, ExistsUnique]
  revert a
  decide +kernel

/-- The boundary of the cone is the rim. -/
theorem boundary_cone : (realise cone).boundary 3 = realise rim := by
  rw [boundary_realise, freePart_cone]

/-- The boundary of the facet is the rim. -/
theorem boundary_facet : (realise facet).boundary 3 = realise rim := by
  rw [boundary_realise, freePart_facet]

/-- The rim has the middle of a triangle on it. -/
theorem nonempty_space_rim : (realise rim).space.Nonempty :=
  ⟨_, (realise rim).convexHull_subset_space (image_corner_mem_faces_iff.2
    (show ({0} : Finset (Fin 5)) ∈ rim.faces by
      simp only [rim, fiveComplex, mem_ofPred_eq]; decide))
    (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _
      (Finset.mem_singleton_self _))))⟩

/-- The sphere without the open facet is the cone. -/
theorem space_sphere_diff :
    (realise sphere).space \ ((realise facet).space \ (realise rim).space) =
      (realise cone).space := by
  ext x
  simp only [mem_sdiff, mem_space_realise_iff]
  have key : ∀ a : Finset (Fin 5), (a ∈ sphere.faces ∧ ¬(a ∈ facet.faces ∧ a ∉ rim.faces)) ↔
      a ∈ cone.faces := by
    simp only [sphere, facet, rim, cone, fiveComplex, mem_ofPred_eq]
    decide +kernel
  have := key (Finset.univ.filter fun i => x i ≠ 0)
  tauto

/-- The facet lies in the sphere. -/
theorem space_facet_subset : (realise facet).space ⊆ (realise sphere).space := fun x hx => by
  rw [mem_space_realise_iff] at hx ⊢
  refine ⟨hx.1, hx.2.1, ?_⟩
  have key : ∀ a : Finset (Fin 5), a ∈ facet.faces → a ∈ sphere.faces := by
    simp only [sphere, facet, fiveComplex, mem_ofPred_eq]
    decide +kernel
  exact key _ hx.2.2

/-- The apex as a point. -/
theorem space_apex : (realise apex).space = {corner 4} := by
  ext x
  rw [mem_space_realise_iff, mem_singleton_iff]
  constructor
  · rintro ⟨-, h1, hs⟩
    have hoff : ∀ i, i ≠ 4 → x i = 0 := fun i hi => by
      by_contra hx
      exact hi (Finset.mem_singleton.1 (hs.2 (Finset.mem_filter.2 ⟨Finset.mem_univ i, hx⟩)))
    funext i
    by_cases hi : i = 4
    · subst hi
      rw [Fintype.sum_eq_single 4 hoff] at h1
      simpa [corner] using h1
    · simp [corner, hi, hoff i hi]
  · rintro rfl
    refine ⟨fun i => ?_, by simp [corner], ?_⟩
    · by_cases hi : i = 4 <;> simp [corner, hi]
    · refine ⟨⟨4, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [corner]⟩⟩, fun i hi => ?_⟩
      rw [Finset.mem_filter] at hi
      by_contra h
      exact hi.2 (by simp [corner, Finset.mem_singleton.not.1 h])

/-- Membership in the cone. -/
theorem mem_space_cone_iff {x : Fin 5 → ℝ} :
    x ∈ (realise cone).space ↔
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∃ j, j ≠ 4 ∧ x j = 0 := by
  rw [mem_space_realise_iff]
  refine and_congr_right fun _ => and_congr_right fun h1 => ?_
  constructor
  · intro h
    obtain ⟨j, hj, hx⟩ := Finset.not_subset.1 h.2
    refine ⟨j, ?_, by_contra fun hne => hx (Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩)⟩
    rintro rfl
    simp [rimLabels] at hj
  · rintro ⟨j, hj, hx⟩
    refine ⟨?_, fun hsub => (Finset.mem_filter.1 (hsub (?_ : j ∈ rimLabels))).2 hx⟩
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
      have : ∀ i, x i = 0 := fun i => not_not.1 (hne (Finset.mem_univ i))
      simp [this] at h1
    · exact (by decide : ∀ j : Fin 5, j ≠ 4 → j ∈ rimLabels) j hj

/-- Membership in the rim. -/
theorem mem_space_rim_iff {x : Fin 5 → ℝ} :
    x ∈ (realise rim).space ↔ x ∈ (realise cone).space ∧ x 4 = 0 := by
  rw [mem_space_realise_iff, mem_space_realise_iff]
  have key : ∀ a : Finset (Fin 5), a ∈ rim.faces ↔ a ∈ cone.faces ∧ 4 ∉ a := by
    simp only [rim, cone, fiveComplex, mem_ofPred_eq]
    decide +kernel
  rw [key, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, not_not]
  tauto

/-- The apex lies in the cone off the rim. -/
theorem space_apex_subset : (realise apex).space ⊆ (realise cone).space \ (realise rim).space := by
  rw [space_apex]
  rintro _ rfl
  refine ⟨mem_space_cone_iff.2 ⟨fun i => ?_, by simp [corner], 0, by decide, by simp [corner]⟩,
    fun h => ?_⟩
  · by_cases hi : i = 4 <;> simp [corner, hi]
  · simpa [corner] using (mem_space_rim_iff.1 h).2

/-- The rim lies in the cone. -/
theorem space_rim_subset : (realise rim).space ⊆ (realise cone).space :=
  fun _ hx => (mem_space_rim_iff.1 hx).1

/-- The facet is a combinatorial ball. -/
theorem isCombinatorialBall_facet : (realise facet).IsCombinatorialBall 3 := by
  refine ⟨SimplicialComplex.PLEquiv.ofLinearBijOn (finite_faces_realise _) ?_
    ((Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 4)).symm.toLinearMap ∘ₗ
      LinearMap.funLeft ℝ ℝ Fin.castSucc)
    ⟨fun x hx => ?_, fun x hx x' hx' he => ?_, fun y hy => ?_⟩⟩
  · exact (finite_univ (α := Finset (Fin 4))).image _ |>.subset fun t ht => by
      obtain ⟨a, -, rfl⟩ :=
        SimplicialComplex.exists_image_single_eq_of_mem_faces_onFinsupp ht
      exact ⟨a, mem_univ a, rfl⟩
  all_goals simp only [SimplicialComplex.stdSimplex,
    SimplicialComplex.mem_space_onFinsupp_iff_sum, mem_space_realise_iff] at *
  · have h4 : x 4 = 0 := by
      by_contra h
      have := hx.2.2.2 (Finset.mem_filter.2 ⟨Finset.mem_univ 4, h⟩)
      simp [rimLabels] at this
    refine ⟨fun i => hx.1 i.castSucc, ?_, ?_⟩
    · have := hx.2.1
      rw [Fin.sum_univ_castSucc, show Fin.last 4 = (4 : Fin 5) from rfl, h4, add_zero] at this
      exact this
    · refine Finset.nonempty_iff_ne_empty.2 fun he => ?_
      have h := hx.2.1
      rw [Fin.sum_univ_castSucc, show Fin.last 4 = (4 : Fin 5) from rfl, h4, add_zero,
        Finset.sum_eq_zero fun i _ => ?_] at h
      · exact zero_ne_one h
      · exact Finsupp.notMem_support_iff.1 (he ▸ Finset.notMem_empty i)
  · have h4 : ∀ z : Fin 5 → ℝ, (Finset.univ.filter fun i => z i ≠ 0) ∈ facet.faces → z 4 = 0 :=
      fun z hz => by
        by_contra h
        have := hz.2 (Finset.mem_filter.2 ⟨Finset.mem_univ 4, h⟩)
        simp [rimLabels] at this
    funext i
    refine Fin.lastCases ?_ (fun j => DFunLike.congr_fun he j) i
    exact (h4 x hx.2.2).trans (h4 x' hx'.2.2).symm
  · refine ⟨Fin.snoc (fun i => y i) 0, ?_, Finsupp.ext fun i => by simp [LinearMap.funLeft_apply]⟩
    refine mem_space_realise_iff.2 ⟨fun i => ?_, ?_, ?_, fun i hi => ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
      · simp [hy.1]
    · rw [Fin.sum_univ_castSucc, Fin.snoc_last]
      simp [hy.2.1]
    · obtain ⟨i, hi⟩ := SimplicialComplex.support_nonempty_of_sum_eq_one hy.2.1
      exact ⟨i.castSucc, by simpa using Finsupp.mem_support_iff.1 hi⟩
    · rw [Finset.mem_filter] at hi
      revert hi
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
        simp
      · exact fun _ => (by decide : ∀ j : Fin 4, j.castSucc ∈ rimLabels) j

/-- The cone and the sphere are combinatorial manifolds. -/
theorem isCombinatorialManifoldWithBoundary_cone_sphere :
    (realise cone).IsCombinatorialManifoldWithBoundary 3 ∧
      (realise sphere).IsCombinatorialManifoldWithBoundary 3 := by
  have key : ∀ (P : PreAbstractSimplicialComplex (Fin 5)) (A : Finset (Fin 5)),
      SimplicialComplex.omittingFaces Finset.univ A = P →
        (realise P).IsCombinatorialManifoldWithBoundary 3 := by
    rintro _ A rfl
    exact (SimplicialComplex.isCombinatorialManifoldWithBoundary_onFinsupp_omittingFaces
      (m := 2) A).imageOfInjOn Finsupp.lcoeFun DFunLike.coe_injective
  refine ⟨key _ rimLabels ?_, key _ Finset.univ ?_⟩ <;>
    refine PreAbstractSimplicialComplex.ext (Set.ext fun a => ?_) <;>
    simp only [SimplicialComplex.omittingFaces, cone, sphere, fiveComplex, mem_ofPred_eq] <;>
    revert a <;> decide +kernel

/-- The cone collapses onto its apex. -/
theorem polyhedronCollapses_cone :
    SimplicialComplex.PolyhedronCollapses (realise cone).space (realise apex).space := by
  refine ⟨realise cone, realise apex, finite_faces_realise _, rfl, rfl,
    reflTransGen_collapse_realise ?_ (fun _ => 4) (fun _ => 0) ?_ ?_ fun _ _ _ _ _ _ _ =>
      ⟨le_rfl, fun _ => rfl⟩⟩ <;>
    simp only [cone, apex, fiveComplex, mem_ofPred_eq, Set.subset_def] <;> decide +kernel

/-- The cone and the sphere are connected. -/
theorem isConnected_cone_sphere :
    IsConnected (realise cone).space ∧ IsConnected (realise sphere).space := by
  have hcone := (HandleCalculus.isConnected_iff_of_polyhedronCollapses polyhedronCollapses_cone).2
    (space_apex ▸ isConnected_singleton)
  refine ⟨hcone, ?_⟩
  have htop : rimLabels.image corner ∈ (realise facet).faces := image_corner_mem_faces_iff.2
    (show rimLabels ∈ facet.faces from ⟨by decide, Finset.Subset.refl _⟩)
  have hfacet : (realise facet).space =
      convexHull ℝ (↑(rimLabels.image corner) : Set (Fin 5 → ℝ)) := by
    refine Subset.antisymm (fun x hx => ?_) ((realise facet).convexHull_subset_space htop)
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨a, ha, rfl⟩ := mem_faces_realise_iff.1 hs
    exact convexHull_mono (Finset.coe_subset.2 (Finset.image_subset_image ha.2)) hxs
  have hunion : (realise sphere).space = (realise cone).space ∪ (realise facet).space := by
    refine Subset.antisymm (fun x hx => ?_)
      (union_subset (space_sphere_diff ▸ sdiff_subset) space_facet_subset)
    by_cases h : x ∈ (realise facet).space
    · exact .inr h
    · exact .inl (space_sphere_diff ▸ ⟨hx, fun h' => h h'.1⟩)
  obtain ⟨x, hx⟩ := nonempty_space_rim
  have hxf : x ∈ (realise facet).space := by
    rw [mem_space_realise_iff] at hx ⊢
    exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
  rw [hunion]
  exact hcone.union ⟨x, space_rim_subset hx, hxf⟩
    (hfacet ▸ ⟨⟨x, hfacet ▸ hxf⟩, (convex_convexHull ℝ _).isPreconnected⟩)

/-- One point is not a special polyhedron. -/
theorem not_isSpecialPolyhedron_singleton {X : Type*} [TopologicalSpace X] (p : X) :
    ¬IsSpecialPolyhedron ↥({p} : Set X) := by
  rintro ⟨⟨-, -, -, hk⟩, -⟩
  have key : ∀ {m : Set (Fin 3 → ℝ)} (y : Fin 3 → ℝ), y ∈ m → y ≠ 0 →
      ¬IsSpinePointOfKind ↥({p} : Set X) m ⟨p, rfl⟩ := by
    rintro m y hy hy0 ⟨N, -, -, e, hx, h0⟩
    refine hy0 ?_
    have := congrArg (fun z => (e z : Fin 3 → ℝ))
      (Subsingleton.elim (e.symm ⟨y, hy⟩) ⟨⟨p, rfl⟩, hx⟩)
    simpa [h0] using this
  rcases hk ⟨p, rfl⟩ with h | h | h
  · exact key ![1, 0, 0] (by simp [SpineModel.disc]) (by simp) h
  · exact key (m := SpineModel.tripleLine) ![1, 0, 0] ⟨1, 0, 0, by simp⟩ (by simp) h
  · refine key (SpineModel.tetrahedronCorner 0) ?_ (fun h0 => ?_) h
    · simp only [SpineModel.vertexCone, mem_iUnion]
      exact ⟨0, 1, by decide, subset_convexHull ℝ _ (by simp)⟩
    · simpa [SpineModel.tetrahedronCorner] using congrFun h0 0

/-- Complexes related by the identity. -/
theorem nonempty_plEquiv_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : PreAbstractSimplicialComplex ι) :
    Nonempty (SimplicialComplex.PLEquiv (realise P) (realise P)) :=
  ⟨SimplicialComplex.PLEquiv.ofLinearBijOn (finite_faces_realise _) (finite_faces_realise _)
    LinearMap.id (bijOn_id _)⟩

end SpineModels

end
