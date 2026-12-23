/-
Basic lemmas on two-sided subsets.
-/
import Canon.Manifold3.TwoSided
import Canon.Lemmas.Manifold3.BicollarNhd
import Canon.Lemmas.Manifold3.BicollarNhdExamples
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.FullDimensionClopen
import Canon.Lemmas.Topology.BicollarSlice

/-!
# Basic lemmas on two-sided subsets

* `Manifold3.isTwoSidedRel_iff`: the boundary clause says that `h (x, t) ∈ B` exactly when `x ∈ B`.
* `Manifold3.isTwoSidedRel_of_isEmbedding`: a bicollar neighbourhood, given clause by clause.
* `Manifold3.isTwoSidedRel_of_isOpenEmbedding_real`: the zero level of an open embedding of `X × ℝ`.
* `Manifold3.IsTwoSidedRel.image_homeomorph`, `Manifold3.isTwoSidedRel_image_homeomorph_iff`:
  invariance under homeomorphisms of the ambient space.
* `Manifold3.IsTwoSidedRel.isBicollared`: a two-sided subset is bicollared.
* `Manifold3.IsTwoSidedRel.exists_subset_of_isOpen`: thin bicollar neighbourhoods of compact sets.
* `Manifold3.isTwoSided_iff_of_boundary_eq`: `IsTwoSided S ↔ IsTwoSidedRel B S` once the boundary
  of the ambient space is known to be `B`; the statements above for `Manifold3.IsTwoSided`.
* `Manifold3.isTwoSided_empty`: the empty subset is two-sided.
* `Manifold3.isTwoSided_range_of_isOpenEmbedding_real`: the zero level of an open embedding of
  `X × ℝ` is two-sided; `Manifold3.isTwoSided_slice_circle`,
  `Manifold3.isTwoSided_univ_prod_singleton`, `Manifold3.isTwoSided_singleton_prod_univ`: the
  slices of a product with the circle are two-sided.
* `Manifold3.isTwoSided_iff_of_isCompact`: for a compact subset the boundary clause need not be
  checked.
* `Manifold3.IsTwoSided.ne_univ`: a two-sided subset of a nonempty space is not the whole space.
* `Manifold3.IsTwoSided.of_subset`: a relatively open part of a two-sided subset is two-sided;
  `Manifold3.IsTwoSided.connectedComponentIn`: so are the components of a two-sided properly
  embedded surface.
-/

open Set Topology

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {B S : Set M}

/-- The boundary clause of a bicollar neighbourhood says that `h (x, t)` lies in `B` exactly when
`x` does. -/
theorem isTwoSidedRel_iff :
    IsTwoSidedRel B S ↔ ∃ h : S × Icc (-1 : ℝ) 1 → M, IsEmbedding h ∧
      (∀ (x : S) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x) ∧ range h ∈ 𝓝ˢ S ∧
      ∀ (x : S) (t : Icc (-1 : ℝ) 1), h (x, t) ∈ B ↔ (x : M) ∈ B := by
  constructor
  · rintro ⟨h, hh, h0, hn, hB⟩
    exact ⟨h, hh, h0, hn, (image_fst_mem_eq_range_inter_iff hh.injective).1 hB⟩
  · rintro ⟨h, hh, h0, hn, hB⟩
    exact ⟨h, hh, h0, hn, (image_fst_mem_eq_range_inter_iff hh.injective).2 hB⟩

/-- A bicollar neighbourhood of `S` compatible with `B`, given clause by clause. -/
theorem isTwoSidedRel_of_isEmbedding {h : S × Icc (-1 : ℝ) 1 → M} (hh : IsEmbedding h)
    (h0 : ∀ (x : S) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x) (hn : range h ∈ 𝓝ˢ S)
    (hB : ∀ (x : S) (t : Icc (-1 : ℝ) 1), h (x, t) ∈ B ↔ (x : M) ∈ B) : IsTwoSidedRel B S :=
  isTwoSidedRel_iff.2 ⟨h, hh, h0, hn, hB⟩

/-- With empty boundary the boundary clause is void. -/
theorem isTwoSidedRel_empty_iff :
    IsTwoSidedRel (∅ : Set M) S ↔ ∃ h : S × Icc (-1 : ℝ) 1 → M, IsEmbedding h ∧
      (∀ (x : S) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x) ∧ range h ∈ 𝓝ˢ S := by
  rw [isTwoSidedRel_iff]
  constructor
  · rintro ⟨h, hh, h0, hn, -⟩
    exact ⟨h, hh, h0, hn⟩
  · rintro ⟨h, hh, h0, hn⟩
    exact ⟨h, hh, h0, hn, fun x t => by simp⟩

/-- The zero level of an open embedding `c` of `X × ℝ` is two-sided relative to any `B` that
contains `c (x, t)` exactly when it contains `c (x, 0)`. -/
theorem isTwoSidedRel_of_isOpenEmbedding_real {X : Type*} [TopologicalSpace X] {c : X × ℝ → M}
    (hc : IsOpenEmbedding c) (hB : ∀ x t, c (x, t) ∈ B ↔ c (x, 0) ∈ B) :
    IsTwoSidedRel B (range fun x => c (x, 0)) :=
  exists_bicollarNhd_of_isOpenEmbedding_real hc hB

/-- The zero level of an open embedding of `X × ℝ` whose image misses `B` is two-sided. -/
theorem isTwoSidedRel_of_isOpenEmbedding_real_of_disjoint {X : Type*} [TopologicalSpace X]
    {c : X × ℝ → M} (hc : IsOpenEmbedding c) (hB : Disjoint (range c) B) :
    IsTwoSidedRel B (range fun x => c (x, 0)) := by
  refine isTwoSidedRel_of_isOpenEmbedding_real hc fun x t => ?_
  have h1 : c (x, t) ∉ B := fun h => hB.le_bot ⟨mem_range_self _, h⟩
  have h2 : c (x, 0) ∉ B := fun h => hB.le_bot ⟨mem_range_self _, h⟩
  exact iff_of_false h1 h2

/-- Homeomorphisms of the ambient space carry two-sided subsets to two-sided subsets. -/
theorem IsTwoSidedRel.image_homeomorph {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N)
    (h : IsTwoSidedRel B S) : IsTwoSidedRel (e '' B) (e '' S) :=
  exists_bicollarNhd_image_homeomorph e h

/-- Two-sidedness is invariant under homeomorphisms of the ambient space. -/
theorem isTwoSidedRel_image_homeomorph_iff {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N) :
    IsTwoSidedRel (e '' B) (e '' S) ↔ IsTwoSidedRel B S := by
  refine ⟨fun h => ?_, fun h => h.image_homeomorph e⟩
  have h' := h.image_homeomorph e.symm
  have key : ∀ B' S' : Set M, B' = B → S' = S → IsTwoSidedRel B' S' → IsTwoSidedRel B S := by
    rintro _ _ rfl rfl h
    exact h
  exact key _ _ (e.symm_image_image B) (e.symm_image_image S) h'

/-- A two-sided subset is bicollared: forget that the bicollar is a neighbourhood and that it is
compatible with the boundary. -/
theorem IsTwoSidedRel.isBicollared (h : IsTwoSidedRel B S) :
    Topology.IsBicollared (Subtype.val : S → M) := by
  obtain ⟨b, hb, h0, -, -⟩ := h
  exact ⟨b, hb, h0⟩

/-- A compact two-sided subset has a bicollar neighbourhood inside any open set containing it. -/
theorem IsTwoSidedRel.exists_subset_of_isOpen (hS : IsCompact S) (h : IsTwoSidedRel B S)
    {U : Set M} (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ h : S × Icc (-1 : ℝ) 1 → M, IsEmbedding h ∧
      (∀ (x : S) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x) ∧
      range h ∈ 𝓝ˢ S ∧ h '' {p | (p.1 : M) ∈ B} = range h ∩ B ∧ range h ⊆ U :=
  exists_bicollarNhd_subset_of_isOpen hS h hU hSU

/-! ### Two-sided subsets: the boundary of the ambient space as `B` -/

/-- A subset is two-sided when it is two-sided relative to the boundary of the ambient space. -/
theorem isTwoSided_iff_isTwoSidedRel : IsTwoSided S ↔ IsTwoSidedRel (TopManifold.boundary 3 M) S :=
  Iff.rfl

/-- Once the boundary of the ambient space is known to be `B`, two-sided means two-sided relative
to `B`. -/
theorem isTwoSided_iff_of_boundary_eq (hB : TopManifold.boundary 3 M = B) :
    IsTwoSided S ↔ IsTwoSidedRel B S := by
  subst hB
  exact Iff.rfl

/-- A subset that is two-sided relative to the boundary of the ambient space is two-sided. -/
theorem IsTwoSidedRel.isTwoSided (hB : TopManifold.boundary 3 M = B) (h : IsTwoSidedRel B S) :
    IsTwoSided S :=
  (isTwoSided_iff_of_boundary_eq hB).2 h

/-- The boundary clause of a two-sided subset, point by point. -/
theorem isTwoSided_iff :
    IsTwoSided S ↔ ∃ h : S × Icc (-1 : ℝ) 1 → M, IsEmbedding h ∧
      (∀ (x : S) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x) ∧ range h ∈ 𝓝ˢ S ∧
      ∀ (x : S) (t : Icc (-1 : ℝ) 1),
        h (x, t) ∈ TopManifold.boundary 3 M ↔ (x : M) ∈ TopManifold.boundary 3 M :=
  isTwoSidedRel_iff

/-- In a space without boundary points the boundary clause is void. -/
theorem isTwoSided_iff_of_boundary_eq_empty (hM : TopManifold.boundary 3 M = ∅) :
    IsTwoSided S ↔ ∃ h : S × Icc (-1 : ℝ) 1 → M, IsEmbedding h ∧
      (∀ (x : S) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x) ∧ range h ∈ 𝓝ˢ S :=
  (isTwoSided_iff_of_boundary_eq hM).trans isTwoSidedRel_empty_iff

/-- The zero level of an open embedding of `X × ℝ` whose image misses the boundary is
two-sided. -/
theorem isTwoSided_of_isOpenEmbedding_real_of_disjoint {X : Type*} [TopologicalSpace X]
    {c : X × ℝ → M} (hc : IsOpenEmbedding c) (hB : Disjoint (range c) (TopManifold.boundary 3 M)) :
    IsTwoSided (range fun x => c (x, 0)) :=
  isTwoSidedRel_of_isOpenEmbedding_real_of_disjoint hc hB

/-- Homeomorphisms of the ambient space carry two-sided subsets to two-sided subsets. -/
theorem IsTwoSided.image_homeomorph {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N)
    (h : IsTwoSided S) : IsTwoSided (e '' S) :=
  (IsTwoSidedRel.image_homeomorph e h).isTwoSided (TopManifold.image_boundary e).symm

/-- Two-sidedness is invariant under homeomorphisms of the ambient space. -/
theorem isTwoSided_image_homeomorph_iff {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N) :
    IsTwoSided (e '' S) ↔ IsTwoSided S := by
  rw [isTwoSided_iff_of_boundary_eq (TopManifold.image_boundary (n := 3) e).symm,
    isTwoSidedRel_image_homeomorph_iff]
  exact Iff.rfl

/-- A two-sided subset is bicollared. -/
theorem IsTwoSided.isBicollared (h : IsTwoSided S) : Topology.IsBicollared (Subtype.val : S → M) :=
  IsTwoSidedRel.isBicollared h

/-- The part of a two-sided surface in the boundary of the ambient space is the boundary of the
surface: a point of `S` with a neighbourhood in `S` homeomorphic to an open subset of the closed
half-plane is a boundary point of `M` exactly when it is a boundary point of `S`. -/
theorem IsTwoSided.mem_boundary_iff (h : IsTwoSided S) (x : S)
    (hx : ∃ ψ : OpenPartialHomeomorph S (EuclideanHalfSpace 2), x ∈ ψ.source) :
    (x : M) ∈ TopManifold.boundary 3 M ↔ x ∈ TopManifold.boundary 2 S := by
  obtain ⟨b, hb, h0, hn, -⟩ := h
  exact mem_boundary_three_iff_of_bicollarNhd hb h0 hn x hx

/-! ### Witnesses: zero levels of product neighbourhoods and slices of products with the circle -/

/-- The empty subset is two-sided, by the empty bicollar neighbourhood. -/
theorem isTwoSided_empty : IsTwoSided (∅ : Set M) := by
  refine ⟨fun p => p.1.2.elim, IsEmbedding.of_subsingleton _, fun x => x.2.elim, ?_, ?_⟩
  · rw [nhdsSet_empty]
    exact Filter.mem_bot
  · ext y
    constructor
    · rintro ⟨p, -, -⟩
      exact p.1.2.elim
    · rintro ⟨⟨p, -⟩, -⟩
      exact p.1.2.elim

/-- The zero level of an open embedding of `X × ℝ` is two-sided: the translations of the factor
`ℝ` show that `c (x, t)` is a boundary point exactly when `c (x, 0)` is. -/
theorem isTwoSided_range_of_isOpenEmbedding_real {X : Type*} [TopologicalSpace X] {c : X × ℝ → M}
    (hc : IsOpenEmbedding c) : IsTwoSided (range fun x => c (x, 0)) := by
  refine isTwoSidedRel_of_isOpenEmbedding_real hc fun x t => ?_
  rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding hc,
    TopManifold.mem_boundary_iff_of_isOpenEmbedding hc]
  have h := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3)
    ((Homeomorph.refl X).prodCongr (Homeomorph.addRight t)).isOpenEmbedding (x, 0)
  simpa using h

/-- A compact subset is two-sided as soon as it has a bicollar neighbourhood: a thinner bicollar
neighbourhood is compatible with the boundary.  So for compact subsets the clause on the boundary
in the definition need not be checked. -/
theorem isTwoSided_iff_of_isCompact (hS : IsCompact S) :
    IsTwoSided S ↔ ∃ h : S × Icc (-1 : ℝ) 1 → M, IsEmbedding h ∧
      (∀ (x : S) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x) ∧ range h ∈ 𝓝ˢ S := by
  constructor
  · rintro ⟨h, hh, h0, hn, -⟩
    exact ⟨h, hh, h0, hn⟩
  · rintro ⟨h, hh, h0, hn⟩
    obtain ⟨c, hc, hc0⟩ := exists_isOpenEmbedding_real_of_bicollarNhd hS hh h0 hn
    have h2 := isTwoSided_range_of_isOpenEmbedding_real hc
    have hr : (range fun x : S => c (x, 0)) = S := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        show c (x, 0) ∈ S
        rw [hc0]
        exact x.2
      · intro hy
        exact ⟨⟨y, hy⟩, hc0 ⟨y, hy⟩⟩
    rwa [hr] at h2

/-- The boundary of a product with the circle is a union of circles `{x} × S¹`: the rotations of
the circle factor are homeomorphisms of the product. -/
theorem mem_boundary_prod_circle_iff (X : Type*) [TopologicalSpace X] (n : ℕ) [NeZero n]
    (p : X × Circle) :
    p ∈ TopManifold.boundary n (X × Circle) ↔
      (p.1, (1 : Circle)) ∈ TopManifold.boundary n (X × Circle) := by
  have h := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := n)
    ((Homeomorph.refl X).prodCongr (Homeomorph.mulLeft p.2)).isOpenEmbedding (p.1, 1)
  simpa using h

/-- The slice `X × {u}` of a product `X × S¹` is two-sided, whatever the space `X`. -/
theorem isTwoSided_slice_circle (X : Type*) [TopologicalSpace X] (u : Circle) :
    IsTwoSided {p : X × Circle | p.2 = u} := by
  refine (isTwoSidedRel_slice_circle X
    {x | (x, (1 : Circle)) ∈ TopManifold.boundary 3 (X × Circle)} u).isTwoSided ?_
  exact Set.ext fun p => mem_boundary_prod_circle_iff X 3 p

/-- The slice `X × {u}` of `X × S¹`, written as a product of sets, is two-sided. -/
theorem isTwoSided_univ_prod_singleton (X : Type*) [TopologicalSpace X] (u : Circle) :
    IsTwoSided ((univ : Set X) ×ˢ ({u} : Set Circle)) := by
  have h : ((univ : Set X) ×ˢ ({u} : Set Circle)) = {p : X × Circle | p.2 = u} := by
    ext p
    simp
  rw [h]
  exact isTwoSided_slice_circle X u

/-- The slice `{u} × X` of `S¹ × X` is two-sided. -/
theorem isTwoSided_singleton_prod_univ (X : Type*) [TopologicalSpace X] (u : Circle) :
    IsTwoSided (({u} : Set Circle) ×ˢ (univ : Set X)) := by
  have h : (({u} : Set Circle) ×ˢ (univ : Set X)) =
      Homeomorph.prodComm X Circle '' ((univ : Set X) ×ˢ ({u} : Set Circle)) := by
    ext p
    simp [and_comm]
  rw [h]
  exact (isTwoSided_univ_prod_singleton X u).image_homeomorph _

/-- A two-sided subset of a nonempty space is not the whole space: the end of a fibre of the
bicollar would have to lie on the middle level. -/
theorem IsTwoSided.ne_univ [Nonempty M] (h : IsTwoSided S) : S ≠ univ := by
  rintro rfl
  obtain ⟨b, hb, h0, -, -⟩ := h
  exact not_exists_bicollar_univ ⟨b, hb.injective, h0⟩

/-! ### Relatively open parts and components -/

/-- A relatively open part of a two-sided subset is two-sided: restrict the bicollar
neighbourhood to it. -/
theorem IsTwoSidedRel.of_subset {T : Set M} (h : IsTwoSidedRel B S) (hTS : T ⊆ S)
    (hT : ∀ y ∈ T, ∃ W, IsOpen W ∧ y ∈ W ∧ S ∩ W ⊆ T) : IsTwoSidedRel B T := by
  obtain ⟨b, hb, h0, hn, hB⟩ := isTwoSidedRel_iff.1 h
  refine isTwoSidedRel_iff.2
    ⟨fun p => b (inclusion hTS p.1, p.2),
      hb.comp ((IsEmbedding.inclusion hTS).prodMap IsEmbedding.id), fun x t ht => h0 _ t ht,
      ?_, fun x t => hB _ t⟩
  rw [mem_nhdsSet_iff_forall]
  intro y hy
  obtain ⟨W, hW, hyW, hSW⟩ := hT y hy
  have hU : IsOpen {p : S × Icc (-1 : ℝ) 1 | (p.1 : M) ∈ W} :=
    hW.preimage (continuous_subtype_val.comp continuous_fst)
  obtain ⟨O, hO, hOU⟩ := hb.isInducing.isOpen_iff.1 hU
  have hy0 : b (⟨y, hTS hy⟩, ⟨0, by norm_num, by norm_num⟩) = y := h0 _ _ rfl
  have hyO : y ∈ O := by
    have : (⟨y, hTS hy⟩, (⟨0, by norm_num, by norm_num⟩ : Icc (-1 : ℝ) 1)) ∈ b ⁻¹' O := by
      rw [hOU]
      exact hyW
    rw [← hy0]
    exact this
  refine Filter.mem_of_superset
    (Filter.inter_mem (mem_nhdsSet_iff_forall.1 hn y (hTS hy)) (hO.mem_nhds hyO)) ?_
  rintro _ ⟨⟨p, rfl⟩, hpO⟩
  have hp : p ∈ b ⁻¹' O := hpO
  rw [hOU] at hp
  exact ⟨(⟨p.1, hSW ⟨p.1.2, hp⟩⟩, p.2), rfl⟩

/-- A relatively open part of a two-sided subset is two-sided. -/
theorem IsTwoSided.of_subset {T : Set M} (h : IsTwoSided S) (hTS : T ⊆ S)
    (hT : ∀ y ∈ T, ∃ W, IsOpen W ∧ y ∈ W ∧ S ∩ W ⊆ T) : IsTwoSided T :=
  IsTwoSidedRel.of_subset h hTS hT

/-- The components of a two-sided properly embedded surface are two-sided. -/
theorem IsTwoSided.connectedComponentIn {n k : ℕ} [NeZero n]
    (h : IsTwoSided S) (hS : TopManifold.IsProperSubmanifold n k S) (x : M) :
    IsTwoSided (connectedComponentIn S x) := by
  refine h.of_subset (connectedComponentIn_subset S x) fun y hy => ?_
  have hyS : y ∈ S := connectedComponentIn_subset S x hy
  obtain ⟨W, hW, hyW, hc⟩ := hS.exists_isOpen_isPreconnected_inter hyS
  refine ⟨W, hW, hyW, ?_⟩
  rw [connectedComponentIn_eq hy]
  exact hc.subset_connectedComponentIn ⟨hyS, hyW⟩ inter_subset_left

end Manifold3
