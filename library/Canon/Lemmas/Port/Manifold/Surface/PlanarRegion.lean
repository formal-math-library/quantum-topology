import Canon.Lemmas.Port.Manifold.TopologicalManifold
import Canon.Lemmas.Port.Topology.Plane.DiscExtension
import Canon.Lemmas.Port.Topology.Plane.Separation
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Planar regions in a surface

A planar region is a compact subset of a surface with an embedding in the 2-sphere whose image is
the complement of the interiors of finitely many disjoint closed discs. By invariance of domain
its frontier in the surface is the union of the circles over the boundaries of the discs, and it
and its interior are connected.
-/

noncomputable section

open Set Metric Function Bornology
open scoped Topology

namespace Port

/-- The unit sphere of space. -/
abbrev TwoSphere : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- A space each point of which has a chart to the plane. -/
def HasPlaneCharts (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source

/-- A space all of whose points are interior to the plane model has plane charts. -/
lemma hasPlaneCharts_of_manifoldInterior_eq_univ {X : Type*} [TopologicalSpace X]
    (h : manifoldInterior 2 X = univ) : HasPlaneCharts X := fun x ↦ by
  obtain ⟨e, he⟩ : x ∈ manifoldInterior 2 X := h ▸ mem_univ x
  exact ⟨e.trans Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph,
    by simpa using he⟩

/-- The plane has plane charts. -/
lemma hasPlaneCharts_plane : HasPlaneCharts ℂ := fun x ↦
  ⟨OpenPartialHomeomorph.refl ℂ, mem_univ x⟩

/-- The sphere has plane charts. -/
lemma hasPlaneCharts_sphere : HasPlaneCharts TwoSphere := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact hasPlaneCharts_of_manifoldInterior_eq_univ manifoldInterior_eq_univ_of_chartedSpace

/-- **Invariance of domain** between spaces with plane charts. -/
theorem isOpen_image_of_planeCharts {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : HasPlaneCharts X) (hY : HasPlaneCharts Y) {U : Set X} (hU : IsOpen U) {f : X → Y}
    (hf : ContinuousOn f U) (hi : InjOn f U) : IsOpen (f '' U) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨e, he⟩ := hX x
  obtain ⟨d, hd⟩ := hY (f x)
  set O := e.target ∩ e.symm ⁻¹' (U ∩ f ⁻¹' d.source)
  have hO : IsOpen O :=
    e.isOpen_inter_preimage_symm (hf.isOpen_inter_preimage hU d.open_source)
  have hmem : ∀ w ∈ O, e.symm w ∈ U ∧ f (e.symm w) ∈ d.source := fun w hw ↦ hw.2
  set h : ℂ → ℂ := fun w ↦ d (f (e.symm w))
  have hc : ContinuousOn h O := d.continuousOn.comp
    (hf.comp (e.continuousOn_symm.mono inter_subset_left) fun w hw ↦ (hmem w hw).1)
    fun w hw ↦ (hmem w hw).2
  have hinj : InjOn h O := fun v hv w hw hvw ↦ e.symm.injOn hv.1 hw.1
    (hi (hmem v hv).1 (hmem w hw).1 (d.injOn (hmem v hv).2 (hmem w hw).2 hvw))
  have hopen := isOpen_image_of_continuousOn_injOn hO hc hinj
  refine ⟨d.symm '' (h '' O), ?_,
    d.isOpen_image_symm_of_subset_target hopen ?_, h (e x), ⟨e x, ?_, rfl⟩, ?_⟩
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨e.symm w, (hmem w hw).1, (d.left_inv (hmem w hw).2).symm⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact d.map_source (hmem w hw).2
  · exact ⟨e.map_source he, by simp [he, hx, hd]⟩
  · simp only [h, e.left_inv he, d.left_inv hd]

/-- A continuous injection of the closed unit disc. -/
structure IsDiscMap {X : Type*} [TopologicalSpace X] (g : ℂ → X) : Prop where
  continuousOn : ContinuousOn g (closedBall 0 1)
  injOn : InjOn g (closedBall 0 1)

namespace IsDiscMap

variable {X : Type*} [TopologicalSpace X] {g : ℂ → X}

/-- A disc map into a surface takes the open disc to an open set. -/
lemma isOpen_image_ball (hg : IsDiscMap g) (hX : HasPlaneCharts X) : IsOpen (g '' ball 0 1) :=
  isOpen_image_of_planeCharts hasPlaneCharts_plane hX isOpen_ball
    (hg.continuousOn.mono ball_subset_closedBall) (hg.injOn.mono ball_subset_closedBall)

/-- The image of a disc map is compact. -/
lemma isCompact_image (hg : IsDiscMap g) : IsCompact (g '' closedBall 0 1) :=
  (isCompact_closedBall _ _).image_of_continuousOn hg.continuousOn

/-- The image of a disc map is preconnected. -/
lemma isPreconnected_image (hg : IsDiscMap g) : IsPreconnected (g '' closedBall 0 1) :=
  (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ hg.continuousOn

/-- The image of the closed disc lies in the closure of the image of the open disc. -/
lemma mem_closure_image_ball (hg : IsDiscMap g) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    g z ∈ closure (g '' ball 0 1) := by
  refine ContinuousWithinAt.mem_closure_image
    ((hg.continuousOn z (mem_closedBall_zero_iff.2 hz)).mono ball_subset_closedBall) ?_
  rw [closure_ball _ one_ne_zero]
  exact mem_closedBall_zero_iff.2 hz

/-- The boundary of an embedded disc is not in its interior. -/
lemma notMem_interior (hg : IsDiscMap g) [T2Space X] (hX : HasPlaneCharts X) {z : ℂ}
    (hz : ‖z‖ = 1) : g z ∉ interior (g '' closedBall 0 1) := fun h ↦ by
  set O := interior (g '' closedBall 0 1)
  have hO : O ⊆ g '' closedBall 0 1 := interior_subset
  have hopen : IsOpen (invFunOn g (closedBall 0 1) '' O) :=
    isOpen_image_of_planeCharts hX hasPlaneCharts_plane isOpen_interior
      ((continuousOn_invFunOn (isCompact_closedBall _ _) hg.continuousOn hg.injOn).mono hO)
      fun a ha b hb hab ↦ by rw [← invFunOn_eq (hO ha), hab, invFunOn_eq (hO hb)]
  have hsub : invFunOn g (closedBall 0 1) '' O ⊆ closedBall 0 1 := by
    rintro _ ⟨y, hy, rfl⟩
    exact invFunOn_mem (hO hy)
  have hmem := interior_maximal hsub hopen ⟨g z, h, rfl⟩
  rw [interior_closedBall _ one_ne_zero,
    hg.injOn.leftInvOn_invFunOn (mem_closedBall_zero_iff.2 hz.le), mem_ball_zero_iff] at hmem
  exact hmem.ne hz

/-- Precomposition with an embedding of the closed disc into itself. -/
lemma comp (hg : IsDiscMap g) {ψ : ℂ → ℂ} (hψ : IsDiscMap ψ)
    (hm : MapsTo ψ (closedBall 0 1) (closedBall 0 1)) : IsDiscMap (g ∘ ψ) :=
  ⟨hg.continuousOn.comp hψ.continuousOn hm, hg.injOn.comp hψ.injOn hm⟩

end IsDiscMap

/-- Disjoint closed discs do not separate the plane. -/
lemma mem_connectedComponentIn_compl_discs {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℂ}
    (hg : ∀ i ∈ s, IsDiscMap (g i))
    (hd : (s : Set ι).PairwiseDisjoint fun i ↦ g i '' closedBall 0 1) {a b : ℂ}
    (ha : a ∉ ⋃ i ∈ s, g i '' closedBall 0 1) (hb : b ∉ ⋃ i ∈ s, g i '' closedBall 0 1) :
    a ∈ connectedComponentIn (⋃ i ∈ s, g i '' closedBall 0 1)ᶜ b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : (⋃ i ∈ (∅ : Finset ι), g i '' closedBall 0 1)ᶜ = (univ : Set ℂ) := by simp
    rw [this, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert] at ha hb ⊢
    have hgi := hg i (by simp)
    have hinter : g i '' closedBall 0 1 ∩ ⋃ j ∈ s, g j '' closedBall 0 1 = ∅ := by
      refine disjoint_iff_inter_eq_empty.1 ?_
      simp only [disjoint_iUnion_right]
      exact fun j hj ↦ hd (by simp) (by simp [hj]) (fun h ↦ hi (h ▸ hj))
    refine mem_connectedComponentIn_compl_union hgi.isCompact_image
      (s.finite_toSet.isCompact_biUnion fun j hj ↦ (hg j (by simp [Finset.mem_coe.1 hj])).isCompact_image)
      (hinter ▸ isPreconnected_empty) ?_
      (ih (fun j hj ↦ hg j (by simp [hj])) (hd.subset (by simp))
        (fun h ↦ ha (Or.inr h)) fun h ↦ hb (Or.inr h))
    have hne : ∀ c ∉ g i '' closedBall 0 1, ∀ z ∈ closedBall (0 : ℂ) 1, g i z - c ≠ 0 :=
      fun c hc z hz h ↦ hc ⟨z, hz, sub_eq_zero.1 h⟩
    have ha' : a ∉ g i '' closedBall 0 1 := fun h ↦ ha (Or.inl h)
    have hb' : b ∉ g i '' closedBall 0 1 := fun h ↦ hb (Or.inl h)
    obtain ⟨θ, hθ, hθe⟩ := hasLogOn_of_convex (f := fun z ↦ (g i z - a) / (g i z - b))
      (convex_closedBall (0 : ℂ) 1) ((hgi.continuousOn.sub continuousOn_const).div
        (hgi.continuousOn.sub continuousOn_const) (hne b hb'))
      fun z hz ↦ div_ne_zero (hne a ha' z hz) (hne b hb' z hz)
    have hlog : HasLogOn (fun y ↦ (y - a) / (y - b)) (g i '' closedBall 0 1) :=
      ⟨fun y ↦ θ (invFunOn (g i) (closedBall 0 1) y), hθ.comp
        (continuousOn_invFunOn (isCompact_closedBall _ _) hgi.continuousOn hgi.injOn)
        fun y hy ↦ invFunOn_mem hy,
        fun y hy ↦ by
          simp only [hθe _ (invFunOn_mem hy), invFunOn_eq hy]⟩
    rw [← connectedComponentIn_eq_of_hasLogOn hgi.isCompact_image ha' hb' hlog]
    exact mem_connectedComponentIn ha'

/-- Finitely many disjoint closed discs do not separate the sphere. -/
theorem isPreconnected_compl_discs {ι : Type} [Finite ι] {g : ι → ℂ → TwoSphere}
    (hg : ∀ i, IsDiscMap (g i))
    (hd : Pairwise fun i j ↦ Disjoint (g i '' closedBall 0 1) (g j '' closedBall 0 1)) :
    IsPreconnected (⋃ i, g i '' closedBall 0 1)ᶜ := by
  have := Fintype.ofFinite ι
  set T := (⋃ i, g i '' closedBall 0 1)ᶜ with hT
  have hTo : IsOpen T :=
    (isClosed_iUnion_of_finite fun i ↦ (hg i).isCompact_image.isClosed).isOpen_compl
  rcases T.eq_empty_or_nonempty with h | ⟨v, hv⟩
  · rw [h]
    exact isPreconnected_empty
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set L := Complex.orthonormalBasisOneI.repr.symm.toHomeomorph with hL
  set σ := (stereographic' 2 v).trans L.toOpenPartialHomeomorph
  have hsource : σ.source = {v}ᶜ := by simp [σ]
  have htarget : σ.target = univ := by simp [σ]
  have hvi : ∀ i, g i '' closedBall 0 1 ⊆ σ.source := fun i y hy ↦ by
    rw [hsource]
    rintro rfl
    exact hv (mem_iUnion.2 ⟨i, hy⟩)
  have hgc : ∀ i ∈ (Finset.univ : Finset ι), IsDiscMap (σ ∘ g i) := fun i _ ↦
    ⟨σ.continuousOn.comp (hg i).continuousOn (mapsTo_iff_image_subset.2 (hvi i)),
      σ.injOn.comp (hg i).injOn (mapsTo_iff_image_subset.2 (hvi i))⟩
  have hdc : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
      fun i ↦ (σ ∘ g i) '' closedBall 0 1 := fun i _ j _ hij ↦ by
    simp only [Function.onFun, image_comp]
    exact (hd hij).image σ.injOn (hvi i) (hvi j)
  set U := (⋃ i ∈ (Finset.univ : Finset ι), (σ ∘ g i) '' closedBall 0 1)ᶜ with hU
  have hUc : IsPreconnected U := by
    refine isPreconnected_of_forall_pair fun a ha b hb ↦
      ⟨connectedComponentIn U b, connectedComponentIn_subset _ _,
        mem_connectedComponentIn_compl_discs _ hgc hdc ha hb, mem_connectedComponentIn hb,
        isPreconnected_connectedComponentIn⟩
  have himage : σ.symm '' U = T \ {v} := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hwt : w ∈ σ.target := htarget ▸ mem_univ w
      refine ⟨?_, by simpa [hsource] using σ.map_target hwt⟩
      simp only [hT, mem_compl_iff, mem_iUnion, not_exists]
      rintro i ⟨z, hz, hzy⟩
      refine hw (mem_biUnion (Finset.mem_univ i) ⟨z, hz, ?_⟩)
      rw [comp_apply, hzy, σ.right_inv hwt]
    · rintro ⟨hyT, hyv⟩
      have hys : y ∈ σ.source := hsource.symm ▸ hyv
      refine ⟨σ y, ?_, σ.left_inv hys⟩
      simp only [hU, mem_compl_iff, mem_iUnion, not_exists, comp_apply]
      rintro i - ⟨z, hz, hzy⟩
      have hgz : g i z ∈ σ.source := hvi i (mem_image_of_mem _ hz)
      exact hyT (mem_iUnion.2 ⟨i, z, hz, σ.injOn hgz hys hzy⟩)
  have hTv : IsPreconnected (T \ {v}) :=
    himage ▸ hUc.image _ (σ.continuousOn_symm.mono (htarget ▸ subset_univ U))
  refine hTv.subset_closure sdiff_subset fun y hy ↦ ?_
  by_cases hyv : y = v
  · subst hyv
    rw [_root_.mem_closure_iff]
    intro O hO hyO
    by_contra hne
    obtain ⟨e, he⟩ := hasPlaneCharts_sphere y
    have hsingle : O ∩ T ∩ e.source = {y} := by
      refine Subset.antisymm (fun w hw ↦ ?_) (singleton_subset_iff.2 ⟨⟨hyO, hy⟩, he⟩)
      by_contra hwy
      exact hne ⟨w, hw.1.1, hw.1.2, hwy⟩
    have : IsOpen (e '' {y}) := hsingle ▸ e.isOpen_image_of_subset_source
      ((hO.inter hTo).inter e.open_source) inter_subset_right
    rw [image_singleton] at this
    exact not_isOpen_singleton (e y) this
  · exact subset_closure ⟨hy, hyv⟩

variable {S : Type*} [TopologicalSpace S]

/-- A compact set `K` of a surface embedded by `f` in the sphere with image the complement of the
interiors of the disjoint discs `g i`. -/
structure IsPlanarRegion (K : Set S) (f : S → TwoSphere) {ι : Type}
    (g : ι → ℂ → TwoSphere) : Prop where
  isCompact : IsCompact K
  continuousOn : ContinuousOn f K
  injOn : InjOn f K
  isDiscMap : ∀ i, IsDiscMap (g i)
  disjoint : Pairwise fun i j ↦ Disjoint (g i '' closedBall 0 1) (g j '' closedBall 0 1)
  image_eq : f '' K = (⋃ i, g i '' ball 0 1)ᶜ

/-- A set that is a planar region with finitely many holes. -/
def IsPlanar (K : Set S) : Prop :=
  ∃ (f : S → TwoSphere) (ι : Type) (_ : Finite ι) (g : ι → ℂ → TwoSphere), IsPlanarRegion K f g

namespace IsPlanarRegion

variable {K : Set S} {f : S → TwoSphere} {ι : Type} {g : ι → ℂ → TwoSphere}

/-- The boundary of each disc lies in the planar region. -/
lemma mem_image_of_mem_sphere (h : IsPlanarRegion K f g) (i : ι) {z : ℂ} (hz : ‖z‖ = 1) :
    g i z ∈ f '' K := by
  rw [h.image_eq, mem_compl_iff, mem_iUnion]
  rintro ⟨j, w, hw, hwz⟩
  rw [mem_ball_zero_iff] at hw
  have hzc : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  have hwc : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw.le
  by_cases hij : j = i
  · subst hij
    rw [(h.isDiscMap j).injOn hwc hzc hwz] at hw
    exact hw.ne hz
  · exact disjoint_left.1 (h.disjoint hij) (mem_image_of_mem _ hwc)
      (hwz ▸ mem_image_of_mem _ hzc)

/-- The open discs miss the planar region. -/
lemma notMem_image_of_mem_ball (h : IsPlanarRegion K f g) (i : ι) {z : ℂ} (hz : ‖z‖ < 1) :
    g i z ∉ f '' K := by
  rw [h.image_eq, notMem_compl_iff, mem_iUnion]
  exact ⟨i, mem_image_of_mem _ (mem_ball_zero_iff.2 hz)⟩

/-- The circle in the surface over the boundary of a disc. -/
def circle (K : Set S) (f : S → TwoSphere) (g : ι → ℂ → TwoSphere) (i : ι) : Set S :=
  K ∩ f ⁻¹' (g i '' sphere 0 1)

/-- A boundary circle maps onto the boundary of its disc. -/
lemma image_circle (h : IsPlanarRegion K f g) (i : ι) :
    f '' circle K f g i = g i '' sphere 0 1 := by
  refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx.2) ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨x, hx, hxz⟩ := h.mem_image_of_mem_sphere i (mem_sphere_zero_iff_norm.1 hz)
  exact ⟨x, ⟨hx, z, hz, hxz.symm⟩, hxz⟩

/-- The boundary circles are disjoint. -/
lemma eq_of_mem_circle (h : IsPlanarRegion K f g) {x : S} {i j : ι}
    (hi : x ∈ circle K f g i) (hj : x ∈ circle K f g j) : i = j := by
  by_contra hij
  exact disjoint_left.1 (h.disjoint hij) (image_mono sphere_subset_closedBall hi.2)
    (image_mono sphere_subset_closedBall hj.2)

variable [Nonempty S]

/-- The inverse of the map of a planar region is continuous on the image. -/
lemma continuousOn_inv (h : IsPlanarRegion K f g) :
    ContinuousOn (invFunOn f K) (f '' K) :=
  continuousOn_invFunOn h.isCompact h.continuousOn h.injOn

/-- A boundary circle is compact. -/
lemma isCompact_circle (h : IsPlanarRegion K f g) (i : ι) : IsCompact (circle K f g i) := by
  have hsub : g i '' sphere 0 1 ⊆ f '' K := by
    rw [← h.image_circle i]
    exact image_mono inter_subset_left
  have heq : invFunOn f K '' (g i '' sphere 0 1) = circle K f g i := by
    rw [← h.image_circle i]
    exact h.injOn.invFunOn_image inter_subset_left
  rw [← heq]
  exact ((isCompact_sphere _ _).image_of_continuousOn ((h.isDiscMap i).continuousOn.mono
    sphere_subset_closedBall)).image_of_continuousOn (h.continuousOn_inv.mono hsub)

variable [Finite ι] [T2Space S]

omit [Nonempty S] [Finite ι] [T2Space S] in
/-- The planar region contains the complement of the discs. -/
lemma compl_discs_subset (h : IsPlanarRegion K f g) :
    (⋃ i, g i '' closedBall 0 1)ᶜ ⊆ f '' K := by
  rw [h.image_eq]
  exact compl_subset_compl.2 (iUnion_mono fun i ↦ image_mono ball_subset_closedBall)

omit [T2Space S] in
/-- A point of a planar region is interior iff it is on no boundary circle. -/
lemma mem_interior_iff (h : IsPlanarRegion K f g) (hS : HasPlaneCharts S) {x : S} (hx : x ∈ K) :
    x ∈ interior K ↔ ∀ i, x ∉ circle K f g i := by
  constructor
  · intro hxi i hc
    obtain ⟨-, z, hz, hzx⟩ := hc
    have hopen : IsOpen (f '' interior K) := isOpen_image_of_planeCharts hS hasPlaneCharts_sphere
      isOpen_interior (h.continuousOn.mono interior_subset) (h.injOn.mono interior_subset)
    obtain ⟨y, hyO, hyB⟩ := _root_.mem_closure_iff.1
      (((h.isDiscMap i).mem_closure_image_ball (mem_sphere_zero_iff_norm.1 hz).le)) _ hopen
      (hzx ▸ mem_image_of_mem f hxi)
    obtain ⟨w, hw, rfl⟩ := hyB
    exact h.notMem_image_of_mem_ball i (mem_ball_zero_iff.1 hw) (image_mono interior_subset hyO)
  · intro hc
    set O := (⋃ i, g i '' closedBall 0 1)ᶜ
    have hOo : IsOpen O :=
      (isClosed_iUnion_of_finite fun i ↦ (h.isDiscMap i).isCompact_image.isClosed).isOpen_compl
    have hfx : f x ∈ O := by
      simp only [O, mem_compl_iff, mem_iUnion, not_exists]
      rintro i ⟨z, hz, hzx⟩
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hz) with hlt | heq
      · exact h.notMem_image_of_mem_ball i hlt (hzx ▸ mem_image_of_mem f hx)
      · exact hc i ⟨hx, z, mem_sphere_zero_iff_norm.2 heq, hzx⟩
    refine mem_interior.2 ⟨invFunOn f K '' O, ?_, isOpen_image_of_planeCharts hasPlaneCharts_sphere
      hS hOo (h.continuousOn_inv.mono h.compl_discs_subset) ?_, f x, hfx,
      h.injOn.leftInvOn_invFunOn hx⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact invFunOn_mem (h.compl_discs_subset hy)
    · intro a ha b hb hab
      rw [← invFunOn_eq (h.compl_discs_subset ha), hab, invFunOn_eq (h.compl_discs_subset hb)]

/-- The frontier of a planar region is the union of its boundary circles. -/
lemma frontier_eq (h : IsPlanarRegion K f g) (hS : HasPlaneCharts S) :
    frontier K = ⋃ i, circle K f g i := by
  rw [h.isCompact.isClosed.frontier_eq]
  ext x
  simp only [Set.mem_sdiff, mem_iUnion]
  exact ⟨fun hx ↦ by simpa [h.mem_interior_iff hS hx.1] using hx.2,
    fun ⟨i, hi⟩ ↦ ⟨hi.1, fun hx ↦ (h.mem_interior_iff hS hi.1).1 hx i hi⟩⟩

/-- The interior of a planar region corresponds to the complement of the discs. -/
lemma image_interior (h : IsPlanarRegion K f g) (hS : HasPlaneCharts S) :
    interior K = invFunOn f K '' (⋃ i, g i '' closedBall 0 1)ᶜ := by
  ext x
  constructor
  · intro hx
    refine ⟨f x, ?_, h.injOn.leftInvOn_invFunOn (interior_subset hx)⟩
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    rintro i ⟨z, hz, hzx⟩
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hz) with hlt | heq
    · exact h.notMem_image_of_mem_ball i hlt (hzx ▸ mem_image_of_mem f (interior_subset hx))
    · exact (h.mem_interior_iff hS (interior_subset hx)).1 hx i
        ⟨interior_subset hx, z, mem_sphere_zero_iff_norm.2 heq, hzx⟩
  · rintro ⟨y, hy, rfl⟩
    have hyK := h.compl_discs_subset hy
    refine (h.mem_interior_iff hS (invFunOn_mem hyK)).2 fun i hi ↦ ?_
    have h2 := hi.2
    rw [mem_preimage, invFunOn_eq hyK] at h2
    exact hy (mem_iUnion.2 ⟨i, image_mono sphere_subset_closedBall h2⟩)

/-- The interior of a planar region is preconnected. -/
lemma isPreconnected_interior (h : IsPlanarRegion K f g) (hS : HasPlaneCharts S) :
    IsPreconnected (interior K) := by
  rw [h.image_interior hS]
  exact (isPreconnected_compl_discs h.isDiscMap h.disjoint).image _
    (h.continuousOn_inv.mono h.compl_discs_subset)

/-- A planar region is the closure of its interior. -/
lemma closure_interior (h : IsPlanarRegion K f g) (hS : HasPlaneCharts S) :
    closure (interior K) = K := by
  refine Subset.antisymm (closure_minimal interior_subset h.isCompact.isClosed) fun x hx ↦ ?_
  by_cases hint : x ∈ interior K
  · exact subset_closure hint
  obtain ⟨i, -, z, hz, hzx⟩ : ∃ i, x ∈ circle K f g i := by
    simpa [h.mem_interior_iff hS hx] using hint
  set T := (⋃ j, g j '' closedBall 0 1)ᶜ
  have hzT : g i z ∈ closure T := by
    rw [_root_.mem_closure_iff]
    intro O hO hzO
    by_contra hne
    have hothers : IsClosed (⋃ j ∈ ({i}ᶜ : Set ι), g j '' closedBall 0 1) :=
      (toFinite _).isClosed_biUnion fun j _ ↦ (h.isDiscMap j).isCompact_image.isClosed
    have hzi : g i z ∈ g i '' closedBall 0 1 :=
      mem_image_of_mem _ (sphere_subset_closedBall hz)
    refine (h.isDiscMap i).notMem_interior hasPlaneCharts_sphere (mem_sphere_zero_iff_norm.1 hz)
      (mem_interior.2 ⟨O ∩ (⋃ j ∈ ({i}ᶜ : Set ι), g j '' closedBall 0 1)ᶜ, fun y hy ↦ ?_,
        hO.inter hothers.isOpen_compl, hzO, ?_⟩)
    · by_contra hyi
      refine hne ⟨y, hy.1, fun hyU ↦ ?_⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hyU
      by_cases hji : j = i
      · exact hyi (hji ▸ hj)
      · exact hy.2 (mem_biUnion hji hj)
    · simp only [mem_compl_iff, mem_iUnion, not_exists]
      intro j hj hjz
      exact disjoint_left.1 (h.disjoint hj) hjz hzi
  have hxeq : x = invFunOn f K (g i z) := by rw [hzx, h.injOn.leftInvOn_invFunOn hx]
  rw [hxeq, h.image_interior hS]
  exact ContinuousWithinAt.mem_closure_image
    ((h.continuousOn_inv _ (hzx ▸ mem_image_of_mem f hx)).mono h.compl_discs_subset) hzT

/-- A planar region is preconnected. -/
lemma isPreconnected (h : IsPlanarRegion K f g) (hS : HasPlaneCharts S) : IsPreconnected K := by
  rw [← h.closure_interior hS]
  exact (h.isPreconnected_interior hS).closure

end IsPlanarRegion

end Port

end
