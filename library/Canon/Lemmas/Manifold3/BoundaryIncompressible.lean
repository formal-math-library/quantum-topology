/-
Elementary facts about boundary-incompressible subsets.
-/
import Canon.Manifold3.BoundaryIncompressible
import Canon.Lemmas.Manifold3.BoundaryArcs
import Canon.Lemmas.Manifold3.DiscHomotopy
import Canon.Lemmas.Surface.BoundaryModels
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.TopManifold.SubmanifoldBoundary

/-!
# Boundary-incompressible subsets: first properties

`Manifold3.IsBoundaryIncompressibleRel B S` asks that every path of `S` with end points in `B`
that is homotopic in the ambient space, with fixed end points, to a path of `B` is homotopic in
`S` to a path of `S ∩ B`.  The notion `Manifold3.IsBoundaryIncompressible S` speaks instead of the
boundary of `S` and of the boundary of the ambient space `M`, only of the simple arcs of `S`, the
topological embeddings of the interval, and of homotopies during which the end points move in the
boundary.  Such a homotopy exists exactly when the arc is homotopic, with fixed end points, to a
path of the boundary (`Path.exists_pairHomotopy_iff`), so the notion has a form with paths
(`Manifold3.isBoundaryIncompressible_iff_forall_path`), on which everything below rests.  For a
properly embedded surface the boundary of `S` is the part of `S` on the boundary of `M`, and the
relative form, for any description `B` of the boundary of `M`, implies the notion.

## Main statements

* `Manifold3.isBoundaryIncompressibleRel_of_disjoint`,
  `Manifold3.isBoundaryIncompressibleRel_of_subset`: subsets that miss `B` or lie in `B`.
* `Manifold3.isBoundaryIncompressibleRel_of_retraction`: retracts of the ambient space under a
  retraction that maps `B` into itself.
* `Manifold3.isBoundaryIncompressibleRel_of_simplyConnectedSpace`: simply connected subsets that
  meet `B` in a path-connected set.
* `Manifold3.isBoundaryIncompressibleRel_iff_forall_disc`: the form with singular
  boundary-compressing discs.
* `Manifold3.isBoundaryIncompressible_iff_forall_path`: the form of the notion with paths and
  homotopies that fix the end points.
* `Manifold3.isBoundaryIncompressible_of_forall_path`: the condition for all paths between
  boundary points of `S` gives the notion.
* `Manifold3.IsBoundaryIncompressibleRel.isBoundaryIncompressible`,
  `Manifold3.IsBoundaryIncompressibleRel.isBoundaryIncompressible_of_isProperSubmanifold`: the
  relative form gives the notion.
* `Manifold3.isBoundaryIncompressible_iff_forall_arc`,
  `Manifold3.isBoundaryIncompressible_iff_forall_arc_disc`: the notion for a subset whose
  boundary is its part on the boundary `B` of the ambient space, read with `B` alone, and its
  form with singular boundary-compressing discs.
* `Manifold3.IsBoundaryIncompressible.exists_homotopic_of_injective`: the notion applied to an
  injective path of a Hausdorff space between two boundary points.
* `Manifold3.isBoundaryIncompressible_of_disjoint`,
  `Manifold3.isBoundaryIncompressible_of_boundary_eq_empty`,
  `Manifold3.isBoundaryIncompressible_of_boundary_subtype_eq_empty`: the cases in which the
  condition is empty.
* `Manifold3.IsBoundaryIncompressible.image`, `Manifold3.isBoundaryIncompressible_image_iff`:
  invariance under homeomorphisms of the ambient space.
* `Manifold3.boundary_verticalAnnulus`: the boundary of the vertical annulus of the thickened
  torus.
* `Manifold3.BoundaryArcs.not_isBoundaryIncompressibleRel_diameterAnnulus`: the annulus
  `{(z, w) | re z = 0}` of the solid torus `D² × S¹`, parallel to the boundary, is not
  incompressible relative to the boundary torus.
* `Manifold3.BoundaryArcs.isBoundaryIncompressible_tangentTorus`,
  `Manifold3.BoundaryArcs.not_isBoundaryIncompressibleRel_tangentTorus`: the torus
  `{(z, w) | ‖z - 1 / 2‖ = 1 / 2}` of the solid torus, a closed surface touching the boundary
  torus along a longitude, is boundary-incompressible but not incompressible relative to the
  boundary torus.
-/

open Set Topology unitInterval

namespace Manifold3

section Rel

variable {M : Type*} [TopologicalSpace M] {B S : Set M}

/-- A subset that does not meet `B` is incompressible relative to `B`: the condition only
concerns paths with end points in `B`. -/
theorem isBoundaryIncompressibleRel_of_disjoint (h : Disjoint S B) :
    IsBoundaryIncompressibleRel B S := by
  intro x y α hx hy _
  exact absurd hx (Set.disjoint_left.1 h x.2)

/-- A subset of `B` is incompressible relative to `B`: its paths already lie in `B`. -/
theorem isBoundaryIncompressibleRel_of_subset (h : S ⊆ B) : IsBoundaryIncompressibleRel B S :=
  fun _ _ α _ _ _ => ⟨α, fun t => h (α t).2, Path.Homotopic.refl α⟩

/-- A retract of the ambient space is incompressible relative to `B` if the retraction maps `B`
into itself: the retraction pushes a homotopy into the subset. -/
theorem isBoundaryIncompressibleRel_of_retraction (r : M → M) (hr : Continuous r)
    (hrS : ∀ x, r x ∈ S) (hfix : ∀ x ∈ S, r x = x) (hrB : ∀ x ∈ B, r x ∈ B) :
    IsBoundaryIncompressibleRel B S := by
  rintro x y α - - ⟨β, hβ, h⟩
  let i : C(S, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let r' : C(M, S) := ⟨fun z => ⟨r z, hrS z⟩, hr.subtype_mk _⟩
  have hr' : ∀ s, r' (i s) = s := fun s => Subtype.ext (hfix _ s.2)
  exact ⟨(β.map r'.continuous).cast (hr' x).symm (hr' y).symm,
    fun t => hrB _ (hβ (Set.mem_range_self t)), Path.Homotopic.cast_map_of_leftInverse i r' hr' h⟩

/-- A simply connected subset that meets `B` in a path-connected set is incompressible relative
to `B`. -/
theorem isBoundaryIncompressibleRel_of_simplyConnectedSpace [SimplyConnectedSpace S]
    (h : IsPathConnected {p : S | (p : M) ∈ B}) : IsBoundaryIncompressibleRel B S := by
  intro x y α hx hy _
  have hj := h.joinedIn x hx y hy
  exact ⟨hj.somePath, hj.somePath_mem, SimplyConnectedSpace.paths_homotopic _ _⟩

/-- The form with discs: `S` is incompressible relative to `B` exactly when, for every continuous
map `g` of the closed disc that restricts on the upper half of the unit circle to a path `α` of
`S` and maps the lower half into `B`, the path `α` is homotopic in `S`, with fixed end points, to
a path of `S ∩ B`. -/
theorem isBoundaryIncompressibleRel_iff_forall_disc :
    IsBoundaryIncompressibleRel B S ↔
      ∀ (x y : S) (α : Path x y) (g : C(Metric.closedBall (0 : ℂ) 1, M)),
        (∀ t : I, g ⟨(Circle.exp (Real.pi * t) : ℂ),
          mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ = α t) →
        (∀ t : I, g ⟨(Circle.exp (-(Real.pi * t)) : ℂ),
          mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ ∈ B) →
        ∃ β' : Path x y, (∀ t, (β' t : M) ∈ B) ∧ α.Homotopic β' := by
  constructor
  · intro h x y α g hα hB
    have hx : g (DiscHomotopy.lowerArc 0) = x := by
      rw [Path.source, ← DiscHomotopy.upperArc.source]
      exact (hα 0).trans (congrArg Subtype.val α.source)
    have hy : g (DiscHomotopy.lowerArc 1) = y := by
      rw [Path.target, ← DiscHomotopy.upperArc.target]
      exact (hα 1).trans (congrArg Subtype.val α.target)
    let β : Path (x : M) (y : M) :=
      { toFun := fun t => g (DiscHomotopy.lowerArc t)
        continuous_toFun := by fun_prop
        source' := hx
        target' := hy }
    exact h x y α (hx ▸ hB 0) (hy ▸ hB 1) ⟨β, by rintro _ ⟨t, rfl⟩; exact hB t,
      Path.homotopic_of_closedBall_bigon (α.map continuous_subtype_val) β g hα fun _ => rfl⟩
  · rintro h x y α - - ⟨β, hβ, hαβ⟩
    obtain ⟨g, hg1, hg2⟩ := hαβ.exists_closedBall_bigon
    exact h x y α g hg1 fun t => (hg2 t).symm ▸ hβ (Set.mem_range_self t)

end Rel

section Boundary

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {B S : Set M}

/-- The form with paths: a subset `S` is boundary-incompressible exactly when every path `α` of
`S` that is a topological embedding of the interval, joins two boundary points of `S`, and is
homotopic in the ambient space, with fixed end points, to a path of the boundary of that space, is
homotopic in `S`, with fixed end points, to a path of the boundary of `S`. -/
theorem isBoundaryIncompressible_iff_forall_path :
    IsBoundaryIncompressible S ↔
      ∀ (x y : S) (α : Path x y), IsEmbedding α → x ∈ TopManifold.boundary 2 S →
        y ∈ TopManifold.boundary 2 S →
        (∃ β : Path (x : M) (y : M), Set.range β ⊆ TopManifold.boundary 3 M ∧
          (α.map continuous_subtype_val).Homotopic β) →
        ∃ β' : Path x y, (∀ t, β' t ∈ TopManifold.boundary 2 S) ∧ α.Homotopic β' := by
  constructor
  · intro h x y α hemb hx hy hβ
    have hH := ((α.map continuous_subtype_val).exists_pairHomotopy_iff
      (TopManifold.boundary 3 M)).2 hβ
    obtain ⟨H', h0, h1, hs⟩ := h α.toContinuousMap hemb
      ((congrArg (· ∈ TopManifold.boundary 2 S) α.source).mpr hx)
      ((congrArg (· ∈ TopManifold.boundary 2 S) α.target).mpr hy) hH
    obtain ⟨β', hβ', hαβ'⟩ := (α.exists_pairHomotopy_iff (TopManifold.boundary 2 S)).1
      ⟨H', h0, h1, hs⟩
    exact ⟨β', fun t => hβ' ⟨t, rfl⟩, hαβ'⟩
  · intro h α hemb h0 h1 hH
    let α' : Path (α 0) (α 1) := ⟨α, rfl, rfl⟩
    obtain ⟨β', hβ', hαβ'⟩ := h (α 0) (α 1) α' hemb h0 h1
      (((α'.map continuous_subtype_val).exists_pairHomotopy_iff (TopManifold.boundary 3 M)).1 hH)
    exact (α'.exists_pairHomotopy_iff (TopManifold.boundary 2 S)).2
      ⟨β', by rintro _ ⟨t, rfl⟩; exact hβ' t, hαβ'⟩

/-- A subset is boundary-incompressible as soon as the condition holds for all its paths between
boundary points, embedded or not: an arc is such a path. -/
theorem isBoundaryIncompressible_of_forall_path
    (h : ∀ (x y : S) (α : Path x y), x ∈ TopManifold.boundary 2 S →
      y ∈ TopManifold.boundary 2 S →
      (∃ β : Path (x : M) (y : M), Set.range β ⊆ TopManifold.boundary 3 M ∧
        (α.map continuous_subtype_val).Homotopic β) →
      ∃ β' : Path x y, (∀ t, β' t ∈ TopManifold.boundary 2 S) ∧ α.Homotopic β') :
    IsBoundaryIncompressible S :=
  isBoundaryIncompressible_iff_forall_path.2 fun x y α _ => h x y α

/-- A subset whose boundary is its part on the boundary of the ambient space is
boundary-incompressible if it is incompressible relative to that boundary, however the boundary
is described: the relative form speaks of all paths, the notion of the simple arcs. -/
theorem IsBoundaryIncompressibleRel.isBoundaryIncompressible
    (h : IsBoundaryIncompressibleRel B S) (hB : TopManifold.boundary 3 M = B)
    (hS : TopManifold.boundary 2 S = Subtype.val ⁻¹' B) : IsBoundaryIncompressible S := by
  subst hB
  refine isBoundaryIncompressible_of_forall_path fun x y α hx hy hβ => ?_
  rw [hS] at hx hy ⊢
  exact h x y α hx hy hβ

/-- A properly embedded surface is boundary-incompressible if it is incompressible relative to
the boundary of the ambient space, however that boundary is described. -/
theorem IsBoundaryIncompressibleRel.isBoundaryIncompressible_of_isProperSubmanifold
    (h : IsBoundaryIncompressibleRel B S) (hS : TopManifold.IsProperSubmanifold 3 2 S)
    (hB : TopManifold.boundary 3 M = B) : IsBoundaryIncompressible S :=
  h.isBoundaryIncompressible hB (hB ▸ hS.boundary_subtype)

/-- For a subset whose boundary is its part on the boundary of the ambient space, the notion
reads with any description `B` of that boundary alone: every arc, a topological embedding of the
interval in `S` with end points in `B`, which is homotopic in the ambient space, with fixed end
points, to a path of `B` is homotopic in `S` to a path of `S ∩ B`. -/
theorem isBoundaryIncompressible_iff_forall_arc (hB : TopManifold.boundary 3 M = B)
    (hS : TopManifold.boundary 2 S = Subtype.val ⁻¹' B) :
    IsBoundaryIncompressible S ↔
      ∀ (x y : S) (α : Path x y), IsEmbedding α → (x : M) ∈ B → (y : M) ∈ B →
        (∃ β : Path (x : M) (y : M), Set.range β ⊆ B ∧
          (α.map continuous_subtype_val).Homotopic β) →
        ∃ β' : Path x y, (∀ t, (β' t : M) ∈ B) ∧ α.Homotopic β' := by
  subst hB
  rw [isBoundaryIncompressible_iff_forall_path, hS]
  rfl

/-- The form with discs, for a subset whose boundary is its part on the boundary `B` of the
ambient space: it is boundary-incompressible exactly when, for every arc `α` of it with end
points in `B` and every continuous map `g` of the closed disc that restricts on the upper half of
the unit circle to `α` and maps the lower half into `B`, the arc `α` is homotopic in the subset,
with fixed end points, to a path of its part on `B`. -/
theorem isBoundaryIncompressible_iff_forall_arc_disc (hB : TopManifold.boundary 3 M = B)
    (hS : TopManifold.boundary 2 S = Subtype.val ⁻¹' B) :
    IsBoundaryIncompressible S ↔
      ∀ (x y : S) (α : Path x y), IsEmbedding α →
        ∀ g : C(Metric.closedBall (0 : ℂ) 1, M),
        (∀ t : I, g ⟨(Circle.exp (Real.pi * t) : ℂ),
          mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ = α t) →
        (∀ t : I, g ⟨(Circle.exp (-(Real.pi * t)) : ℂ),
          mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ ∈ B) →
        ∃ β' : Path x y, (∀ t, (β' t : M) ∈ B) ∧ α.Homotopic β' := by
  rw [isBoundaryIncompressible_iff_forall_arc hB hS]
  constructor
  · intro h x y α hemb g hgα hgB
    have hx : g (DiscHomotopy.lowerArc 0) = x := by
      rw [Path.source, ← DiscHomotopy.upperArc.source]
      exact (hgα 0).trans (congrArg Subtype.val α.source)
    have hy : g (DiscHomotopy.lowerArc 1) = y := by
      rw [Path.target, ← DiscHomotopy.upperArc.target]
      exact (hgα 1).trans (congrArg Subtype.val α.target)
    let β : Path (x : M) (y : M) :=
      { toFun := fun t => g (DiscHomotopy.lowerArc t)
        continuous_toFun := by fun_prop
        source' := hx
        target' := hy }
    exact h x y α hemb (hx ▸ hgB 0) (hy ▸ hgB 1) ⟨β, by rintro _ ⟨t, rfl⟩; exact hgB t,
      Path.homotopic_of_closedBall_bigon (α.map continuous_subtype_val) β g hgα fun _ => rfl⟩
  · rintro h x y α hemb - - ⟨β, hβ, hαβ⟩
    obtain ⟨g, hg1, hg2⟩ := hαβ.exists_closedBall_bigon
    exact h x y α hemb g hg1 fun t => (hg2 t).symm ▸ hβ (Set.mem_range_self t)

/-- The condition of a boundary-incompressible subset of a Hausdorff space, for an injective
path between two boundary points of the subset: such a path is an arc, the interval being
compact. -/
theorem IsBoundaryIncompressible.exists_homotopic_of_injective [T2Space M]
    (h : IsBoundaryIncompressible S) {x y : S} (α : Path x y) (hinj : Function.Injective α)
    (hx : x ∈ TopManifold.boundary 2 S) (hy : y ∈ TopManifold.boundary 2 S)
    (hβ : ∃ β : Path (x : M) (y : M), Set.range β ⊆ TopManifold.boundary 3 M ∧
      (α.map continuous_subtype_val).Homotopic β) :
    ∃ β' : Path x y, (∀ t, β' t ∈ TopManifold.boundary 2 S) ∧ α.Homotopic β' :=
  isBoundaryIncompressible_iff_forall_path.1 h x y α
    (α.continuous.isClosedEmbedding hinj).isEmbedding hx hy hβ

/-- A subset that misses the boundary of the ambient space is boundary-incompressible: none of
its arcs can be pushed into that boundary with fixed end points. -/
theorem isBoundaryIncompressible_of_disjoint (h : Disjoint S (TopManifold.boundary 3 M)) :
    IsBoundaryIncompressible S := by
  refine isBoundaryIncompressible_of_forall_path ?_
  rintro x y α - - ⟨β, hβ, -⟩
  have hx : (x : M) ∈ TopManifold.boundary 3 M := by
    have h0 := hβ ⟨0, rfl⟩
    rwa [β.source] at h0
  exact absurd hx (disjoint_left.1 h x.2)

/-- In a space with empty boundary, such as a closed 3-manifold, every subset is
boundary-incompressible. -/
theorem isBoundaryIncompressible_of_boundary_eq_empty (h : TopManifold.boundary 3 M = ∅)
    (S : Set M) : IsBoundaryIncompressible S :=
  isBoundaryIncompressible_of_disjoint (by rw [h]; exact disjoint_empty S)

/-- A subset without boundary points of its own, such as a closed surface, is
boundary-incompressible. -/
theorem isBoundaryIncompressible_of_boundary_subtype_eq_empty
    (h : TopManifold.boundary 2 S = ∅) : IsBoundaryIncompressible S := by
  refine isBoundaryIncompressible_of_forall_path fun x y α hx => ?_
  rw [h] at hx
  exact absurd hx (notMem_empty _)

/-- A subset whose preimage under a homeomorphism is boundary-incompressible is
boundary-incompressible. -/
theorem isBoundaryIncompressible_of_preimage (e : M ≃ₜ N) {S : Set N}
    (h : IsBoundaryIncompressible (e ⁻¹' S)) : IsBoundaryIncompressible S := by
  rw [isBoundaryIncompressible_iff_forall_path] at h ⊢
  rintro x y α hemb hx hy ⟨β, hβ, hαβ⟩
  let θ : ↥(e ⁻¹' S) ≃ₜ ↥S := e.subtype fun _ => Iff.rfl
  have hθ : ∀ z : ↥(e ⁻¹' S), ((θ z : ↥S) : N) = e z := fun _ => rfl
  have hθs : ∀ s : ↥S, ((θ.symm s : ↥(e ⁻¹' S)) : M) = e.symm s := fun s => by
    have h1 : e ((θ.symm s : ↥(e ⁻¹' S)) : M) = s := congrArg Subtype.val (θ.apply_symm_apply s)
    rw [← h1, e.symm_apply_apply]
  have hmem : ∀ s : ↥S, θ.symm s ∈ TopManifold.boundary 2 ↥(e ⁻¹' S) ↔
      s ∈ TopManifold.boundary 2 ↥S :=
    fun s => TopManifold.mem_boundary_iff_of_isOpenEmbedding θ.symm.isOpenEmbedding s
  obtain ⟨β', hβ', hαβ'⟩ := h (θ.symm x) (θ.symm y) (α.map θ.symm.continuous)
    (θ.symm.isEmbedding.comp hemb) ((hmem x).2 hx) ((hmem y).2 hy)
    ⟨(β.map e.symm.continuous).cast (hθs x) (hθs y), by
      rintro _ ⟨t, rfl⟩
      exact (TopManifold.mem_boundary_iff_of_isOpenEmbedding e.symm.isOpenEmbedding (β t)).2
        (hβ ⟨t, rfl⟩), by
      have h1 := (hαβ.map ⟨e.symm, e.symm.continuous⟩).pathCast (hθs x) (hθs y)
      have h2 : (((α.map continuous_subtype_val).map
          (ContinuousMap.mk e.symm e.symm.continuous).continuous).cast (hθs x) (hθs y)) =
          (α.map θ.symm.continuous).map continuous_subtype_val := by
        ext t
        exact (hθs (α t)).symm
      rwa [h2] at h1⟩
  refine ⟨(β'.map θ.continuous).cast (θ.apply_symm_apply x).symm (θ.apply_symm_apply y).symm,
    fun t => ?_, ?_⟩
  · have h1 := (hmem (θ (β' t))).1 (by rw [θ.symm_apply_apply]; exact hβ' t)
    exact h1
  · have h1 : ((α.map θ.symm.continuous).map θ.continuous).Homotopic (β'.map θ.continuous) :=
      hαβ'.map ⟨θ, θ.continuous⟩
    have h2 := h1.pathCast (θ.apply_symm_apply x).symm (θ.apply_symm_apply y).symm
    have h3 : ((α.map θ.symm.continuous).map θ.continuous).cast (θ.apply_symm_apply x).symm
        (θ.apply_symm_apply y).symm = α := by
      ext t
      exact congrArg Subtype.val (θ.apply_symm_apply (α t))
    rwa [h3] at h2

/-- The image of a boundary-incompressible subset under a homeomorphism is
boundary-incompressible. -/
theorem IsBoundaryIncompressible.image (φ : M ≃ₜ N) (h : IsBoundaryIncompressible S) :
    IsBoundaryIncompressible (φ '' S) := by
  apply isBoundaryIncompressible_of_preimage φ
  rwa [φ.preimage_image]

/-- Boundary-incompressibility is invariant under homeomorphisms of the ambient space. -/
theorem isBoundaryIncompressible_image_iff (φ : M ≃ₜ N) :
    IsBoundaryIncompressible (φ '' S) ↔ IsBoundaryIncompressible S := by
  refine ⟨fun h => ?_, IsBoundaryIncompressible.image φ⟩
  have h' := h.image φ.symm
  rwa [← image_comp, φ.symm_comp_self, image_id] at h'

/-! ### A boundary value -/

/-- The boundary of the vertical annulus `{1} × S¹ × [0,1]` of the thickened torus
`T² × [0,1]`, as a surface of its own, is its part on the two ends. -/
theorem boundary_verticalAnnulus :
    TopManifold.boundary 2 ↥({p | p.1.1 = 1} : Set ((Circle × Circle) × unitInterval)) =
      Subtype.val ⁻¹' {p | p.2 = 0 ∨ p.2 = 1} := by
  let e : ↥({p | p.1.1 = 1} : Set ((Circle × Circle) × unitInterval)) ≃ₜ Circle × unitInterval :=
    { toFun := fun p => (p.1.1.2, p.1.2)
      invFun := fun q => ⟨((1, q.1), q.2), rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext (Prod.ext p.2.symm rfl) rfl)
      right_inv := fun q => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  rw [← TopManifold.preimage_boundary e, TopManifold.boundary_circle_prod_unitInterval]
  rfl

end Boundary

namespace BoundaryArcs

/-- The annulus `{(z, w) | re z = 0}` of the solid torus `D² × S¹` is not incompressible relative
to the torus `{(z, w) | ‖z‖ = 1}`: the arc `t ↦ (i (1 - 2 t), 1)` across it is homotopic in the
solid torus to an arc of that torus, but its end points lie on different boundary circles of the
annulus. -/
theorem not_isBoundaryIncompressibleRel_diameterAnnulus :
    ¬ IsBoundaryIncompressibleRel {p : Metric.closedBall (0 : ℂ) 1 × Circle | ‖(p.1 : ℂ)‖ = 1}
      diameterAnnulus := by
  intro h
  obtain ⟨β', hβ', -⟩ := h diameterTop diameterBottom diameterArc
    (by simp [diameterTop, discI]) (by simp [diameterBottom, discNegI])
    ⟨boundaryArc, by rintro _ ⟨t, rfl⟩; exact norm_boundaryArc t,
      homotopic_map_diameterArc_boundaryArc⟩
  exact not_forall_norm_eq_one (β'.map continuous_subtype_val) rfl rfl (fun t => (β' t).2) hβ'

/-- The torus `{(z, w) | ‖z - 1 / 2‖ = 1 / 2}` of the solid torus is homeomorphic to `S¹ × S¹`,
by the angle `2 z - 1` around its meridian and the coordinate `w`. -/
noncomputable def tangentTorusHomeomorph : tangentTorus ≃ₜ Circle × Circle where
  toFun p := (tangentAngle p, (p : Metric.closedBall (0 : ℂ) 1 × Circle).2)
  invFun q :=
    ⟨(⟨(1 + (q.1 : ℂ)) / 2, by
        rw [mem_closedBall_zero_iff, norm_div, Complex.norm_ofNat]
        have h := norm_add_le (1 : ℂ) (q.1 : ℂ)
        rw [norm_one, Circle.norm_coe] at h
        linarith⟩, q.2), by
      change ‖(1 + (q.1 : ℂ)) / 2 - 1 / 2‖ = 1 / 2
      have e : (1 + (q.1 : ℂ)) / 2 - 1 / 2 = (q.1 : ℂ) / 2 := by ring
      rw [e, norm_div, Circle.norm_coe, Complex.norm_ofNat]⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change (1 + (2 * ((p : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ) - 1)) / 2 = _
      ring
    · rfl
  right_inv q := by
    apply Prod.ext
    · apply Subtype.ext
      change 2 * ((1 + (q.1 : ℂ)) / 2) - 1 = _
      ring
    · rfl
  continuous_toFun := tangentAngle.continuous.prodMk
    (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_snd) _
    fun_prop

/-- The torus `{(z, w) | ‖z - 1 / 2‖ = 1 / 2}` of the solid torus is a closed surface: it has no
boundary points, although it touches the boundary torus along the longitude `{1} × S¹`. -/
theorem boundary_tangentTorus : TopManifold.boundary 2 tangentTorus = ∅ := by
  rw [← TopManifold.preimage_boundary tangentTorusHomeomorph, TopManifold.boundary_torus,
    Set.preimage_empty]

/-- The torus `{(z, w) | ‖z - 1 / 2‖ = 1 / 2}` of the solid torus is boundary-incompressible,
being a closed surface. -/
theorem isBoundaryIncompressible_tangentTorus : IsBoundaryIncompressible tangentTorus :=
  isBoundaryIncompressible_of_boundary_subtype_eq_empty boundary_tangentTorus

/-- The torus `{(z, w) | ‖z - 1 / 2‖ = 1 / 2}` of the solid torus `D² × S¹`, which touches the
boundary torus along the longitude `{1} × S¹`, is not incompressible relative to the boundary
torus: its meridian through `(1, 1)` bounds a disc in the solid torus, but in the torus it is not
homotopic to a path of the longitude. -/
theorem not_isBoundaryIncompressibleRel_tangentTorus :
    ¬ IsBoundaryIncompressibleRel {p : Metric.closedBall (0 : ℂ) 1 × Circle | ‖(p.1 : ℂ)‖ = 1}
      tangentTorus := by
  intro h
  have hp : ‖((tangentPoint : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ = 1 := by
    simp [tangentPoint]
  obtain ⟨β', hβ', hαβ'⟩ := h tangentPoint tangentPoint tangentMeridian hp hp
    ⟨Path.refl _, by rintro _ ⟨t, rfl⟩; exact hp, homotopic_map_tangentMeridian_refl⟩
  exact not_homotopic_tangentMeridian β'
    (fun t => eq_one_of_mem_tangentTorus (β' t).2 (hβ' t)) hαβ'

end BoundaryArcs

end Manifold3
