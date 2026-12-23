/-
Gluing two manifolds along a diffeomorphism between an open subset of the first and an open
subset of the second.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Gluing two manifolds along open subsets

Let `U` be an open subset of a space `M`, let `V` be an open subset of a space `N`, and let `σ`
be a homeomorphism of `U` onto `V`.  The glued space is obtained from the disjoint union of `M`
and `N` by identifying every point `x` of `U` with the point `σ x` of `V`.  Its points are the
points of `M` and the points of `N` outside `V`.

Both `M` and `N` are open subsets of the glued space.  If `M` and `N` are manifolds and `σ` is
smooth in both directions, the glued space is a manifold in which `M` and `N` are open
submanifolds; it is Hausdorff, compact or oriented under the natural conditions.  Regluing
(`Manifold.Regluing`) is the case of two open subsets of one space; here the two pieces are
arbitrary.

## Main definitions

* `Manifold.OpenGluing M N`: the data `U`, `V`, `σ` and its inverse `τ`.
* `Manifold.OpenGluing.Space`: the glued space.
* `Manifold.OpenGluing.inl`, `Manifold.OpenGluing.inr`: the inclusions of `M` and of `N`.
* `Manifold.OpenGluing.ofInjOn`: the gluing data of a map that is injective on an open subset.

## Main results

* `Manifold.OpenGluing.inl_eq_inr_iff`: which points are glued.
* `Manifold.OpenGluing.isOpenEmbedding_inl`, `Manifold.OpenGluing.isOpenEmbedding_inr`.
* `Manifold.OpenGluing.t2Space`, `Manifold.OpenGluing.compactSpace`.
* `Manifold.OpenGluing.isManifold`: the glued space is a manifold.
* `Manifold.OpenGluing.contMDiff_inl`, `Manifold.OpenGluing.contMDiff_inr`,
  `Manifold.OpenGluing.isLocalDiffeomorphAt_inl`, `Manifold.OpenGluing.isLocalDiffeomorphAt_inr`.
* `Manifold.OpenGluing.exists_orientation`: orientations of `M` and `N` which `σ` preserves
  give an orientation of the glued space.
* `Manifold.OpenGluing.boundary_eq`: the boundary of the glued space.
* `Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt`: a map that is injective on an open
  subset and a local diffeomorphism at its points gives smooth gluing data.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Manifold

/-- Data for gluing a space `M` to a space `N`: open subsets `U` of `M` and `V` of `N` and maps
`σ : M → N`, `τ : N → M` which restrict to mutually inverse bijections between `U` and `V` and
are continuous there.  Outside `U` and `V` the values of `σ` and `τ` play no role. -/
structure OpenGluing (M N : Type*) [TopologicalSpace M] [TopologicalSpace N] where
  /-- The open subset of the first space. -/
  U : TopologicalSpace.Opens M
  /-- The open subset of the second space. -/
  V : TopologicalSpace.Opens N
  /-- The gluing map: the point `x` of `U` is glued to the point `σ x` of `V`. -/
  σ : M → N
  /-- The inverse of the gluing map. -/
  τ : N → M
  σ_mem : ∀ x ∈ U, σ x ∈ V
  τ_mem : ∀ y ∈ V, τ y ∈ U
  τ_σ : ∀ x ∈ U, τ (σ x) = x
  σ_τ : ∀ y ∈ V, σ (τ y) = y
  continuousOn_σ : ContinuousOn σ U
  continuousOn_τ : ContinuousOn τ V

namespace OpenGluing

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] (D : OpenGluing M N)

/-- The glued space.  Its points are the points of `M` and the points of `N` outside `V`; the
points of `V` are the points of `U`. -/
structure Space (D : OpenGluing M N) where
  /-- The underlying point of `M`, or of `N` outside `V`. -/
  val : M ⊕ {y : N // y ∉ D.V}

/-- The inclusion of `M` into the glued space. -/
def inl (x : M) : D.Space := ⟨Sum.inl x⟩

open Classical in
/-- The inclusion of `N` into the glued space: a point `y` of `V` becomes the point `τ y` of
`U`. -/
noncomputable def inr (y : N) : D.Space :=
  if h : y ∈ D.V then ⟨Sum.inl (D.τ y)⟩ else ⟨Sum.inr ⟨y, h⟩⟩

/-- The map from the disjoint union of `M` and `N` onto the glued space. -/
noncomputable def proj : M ⊕ N → D.Space := Sum.elim D.inl D.inr

/-- A point of `V` is glued to its image under the inverse gluing map. -/
theorem inr_of_mem {y : N} (h : y ∈ D.V) : D.inr y = D.inl (D.τ y) := by
  rw [inr, dif_pos h]
  rfl

/-- A point of `N` outside `V` is a point of the glued space. -/
theorem inr_of_notMem {y : N} (h : y ∉ D.V) : D.inr y = ⟨Sum.inr ⟨y, h⟩⟩ := by
  rw [inr, dif_neg h]

/-- The inclusion of `M` into the glued space is injective. -/
theorem inl_injective : Injective D.inl := fun _ _ h =>
  Sum.inl_injective (congrArg Space.val h)

/-- The inclusion of `N` into the glued space is injective. -/
theorem inr_injective : Injective D.inr := by
  intro y y' h
  by_cases hy : y ∈ D.V <;> by_cases hy' : y' ∈ D.V
  · rw [D.inr_of_mem hy, D.inr_of_mem hy'] at h
    rw [← D.σ_τ y hy, D.inl_injective h, D.σ_τ y' hy']
  · rw [D.inr_of_mem hy, D.inr_of_notMem hy'] at h
    exact absurd (congrArg Space.val h) Sum.inl_ne_inr
  · rw [D.inr_of_notMem hy, D.inr_of_mem hy'] at h
    exact absurd (congrArg Space.val h) Sum.inr_ne_inl
  · rw [D.inr_of_notMem hy, D.inr_of_notMem hy'] at h
    exact congrArg Subtype.val (Sum.inr_injective (congrArg Space.val h))

/-- A point of `M` and a point of `N` are glued exactly when the first lies in `U` and the
gluing map sends it to the second. -/
theorem inl_eq_inr_iff {x : M} {y : N} : D.inl x = D.inr y ↔ x ∈ D.U ∧ D.σ x = y := by
  constructor
  · intro h
    by_cases hy : y ∈ D.V
    · rw [D.inr_of_mem hy] at h
      rw [D.inl_injective h]
      exact ⟨D.τ_mem y hy, D.σ_τ y hy⟩
    · rw [D.inr_of_notMem hy] at h
      exact absurd (congrArg Space.val h) Sum.inl_ne_inr
  · rintro ⟨hx, rfl⟩
    rw [D.inr_of_mem (D.σ_mem x hx), D.τ_σ x hx]

/-- A point of `U` is glued to its image under the gluing map. -/
theorem inr_σ {x : M} (hx : x ∈ D.U) : D.inr (D.σ x) = D.inl x :=
  (D.inl_eq_inr_iff.2 ⟨hx, rfl⟩).symm

/-- Every point of the glued space comes from `M` or from `N`. -/
theorem surjective_proj : Surjective D.proj := by
  rintro ⟨x | ⟨y, hy⟩⟩
  · exact ⟨Sum.inl x, rfl⟩
  · exact ⟨Sum.inr y, D.inr_of_notMem hy⟩

/-- The topology of the glued space: a subset is open when its traces on `M` and on `N` are
open. -/
noncomputable instance : TopologicalSpace D.Space :=
  TopologicalSpace.coinduced D.proj inferInstance

/-- The map from the disjoint union onto the glued space is continuous. -/
theorem continuous_proj : Continuous D.proj := continuous_coinduced_rng

/-- The inclusion of `M` into the glued space is continuous. -/
theorem continuous_inl : Continuous D.inl := D.continuous_proj.comp _root_.continuous_inl

/-- The inclusion of `N` into the glued space is continuous. -/
theorem continuous_inr : Continuous D.inr := D.continuous_proj.comp _root_.continuous_inr

/-- A subset of the glued space is open exactly when its traces on `M` and on `N` are. -/
theorem isOpen_iff {s : Set D.Space} :
    IsOpen s ↔ IsOpen (D.inl ⁻¹' s) ∧ IsOpen (D.inr ⁻¹' s) := by
  rw [isOpen_coinduced, isOpen_sum_iff]
  rfl

/-- The inclusion of `M` into the glued space is an open embedding. -/
theorem isOpenEmbedding_inl : IsOpenEmbedding D.inl := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap D.continuous_inl D.inl_injective ?_
  intro W hW
  rw [D.isOpen_iff]
  constructor
  · rwa [preimage_image_eq _ D.inl_injective]
  · have h1 : IsOpen ((D.V : Set N) ∩ D.τ ⁻¹' W) :=
      D.continuousOn_τ.isOpen_inter_preimage D.V.isOpen hW
    convert h1 using 1
    ext y
    simp only [mem_preimage, mem_image, mem_inter_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨hxU, rfl⟩ := D.inl_eq_inr_iff.1 hxy
      exact ⟨D.σ_mem x hxU, by rwa [D.τ_σ x hxU]⟩
    · rintro ⟨hy, hyW⟩
      exact ⟨D.τ y, hyW, (D.inr_of_mem hy).symm⟩

/-- The inclusion of `N` into the glued space is an open embedding. -/
theorem isOpenEmbedding_inr : IsOpenEmbedding D.inr := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap D.continuous_inr D.inr_injective ?_
  intro W hW
  rw [D.isOpen_iff]
  constructor
  · have h1 : IsOpen ((D.U : Set M) ∩ D.σ ⁻¹' W) :=
      D.continuousOn_σ.isOpen_inter_preimage D.U.isOpen hW
    convert h1 using 1
    ext x
    simp only [mem_preimage, mem_image, mem_inter_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨y, hy, hxy⟩
      obtain ⟨hxU, rfl⟩ := D.inl_eq_inr_iff.1 hxy.symm
      exact ⟨hxU, hy⟩
    · rintro ⟨hx, hxW⟩
      exact ⟨D.σ x, hxW, D.inr_σ hx⟩
  · rwa [preimage_image_eq _ D.inr_injective]

/-- The map from the disjoint union onto the glued space is a local homeomorphism. -/
theorem isLocalHomeomorph_proj : IsLocalHomeomorph D.proj :=
  isLocalHomeomorph_sumElim D.isOpenEmbedding_inl.isLocalHomeomorph
    D.isOpenEmbedding_inr.isLocalHomeomorph

/-- Two points of a Hausdorff space with distinct images under an open embedding have images
with disjoint open neighbourhoods. -/
private theorem exists_disjoint_of_isOpenEmbedding {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] {f : X → Y} (hf : IsOpenEmbedding f) (x x' : X)
    (hne : f x ≠ f x') :
    ∃ u v : Set Y, IsOpen u ∧ IsOpen v ∧ f x ∈ u ∧ f x' ∈ v ∧ Disjoint u v := by
  obtain ⟨u, v, hu, hv, hxu, hxv, huv⟩ := t2_separation (fun h => hne (congrArg f h))
  exact ⟨f '' u, f '' v, hf.isOpenMap u hu, hf.isOpenMap v hv, mem_image_of_mem f hxu,
    mem_image_of_mem f hxv, (disjoint_image_iff hf.injective).2 huv⟩

/-- The glued space is Hausdorff if `M` and `N` are and if every point of `M` outside `U` can be
separated from every point of `N` outside `V` by open subsets which the gluing map does not
join. -/
theorem t2Space [T2Space M] [T2Space N]
    (hsep : ∀ x y, x ∉ D.U → y ∉ D.V → ∃ (A : Set M) (B : Set N), IsOpen A ∧ IsOpen B ∧
      x ∈ A ∧ y ∈ B ∧ ∀ x' ∈ A, x' ∈ D.U → D.σ x' ∉ B) : T2Space D.Space := by
  have mixed : ∀ (a : M) (b : N), D.inl a ≠ D.inr b →
      ∃ u v : Set D.Space, IsOpen u ∧ IsOpen v ∧ D.inl a ∈ u ∧ D.inr b ∈ v ∧ Disjoint u v := by
    intro a b hne
    by_cases ha : a ∈ D.U
    · rw [← D.inr_σ ha] at hne ⊢
      exact exists_disjoint_of_isOpenEmbedding D.isOpenEmbedding_inr _ _ hne
    by_cases hb : b ∈ D.V
    · rw [D.inr_of_mem hb] at hne ⊢
      exact exists_disjoint_of_isOpenEmbedding D.isOpenEmbedding_inl _ _ hne
    obtain ⟨A, B, hA, hB, haA, hbB, hAB⟩ := hsep a b ha hb
    refine ⟨D.inl '' A, D.inr '' B, D.isOpenEmbedding_inl.isOpenMap _ hA,
      D.isOpenEmbedding_inr.isOpenMap _ hB, mem_image_of_mem _ haA, mem_image_of_mem _ hbB, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨a', ha', rfl⟩ ⟨b', hb', hab⟩
    obtain ⟨h1, rfl⟩ := D.inl_eq_inr_iff.1 hab.symm
    exact hAB a' ha' h1 hb'
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨x, rfl⟩ := D.surjective_proj x
  obtain ⟨y, rfl⟩ := D.surjective_proj y
  rcases x with a | b <;> rcases y with a' | b'
  · exact exists_disjoint_of_isOpenEmbedding D.isOpenEmbedding_inl a a' hxy
  · exact mixed a b' hxy
  · obtain ⟨u, v, hu, hv, hxu, hxv, huv⟩ := mixed a' b (Ne.symm hxy)
    exact ⟨v, u, hv, hu, hxv, hxu, huv.symm⟩
  · exact exists_disjoint_of_isOpenEmbedding D.isOpenEmbedding_inr b b' hxy

/-- The glued space is compact if it is covered by a compact subset of `M` and a compact subset
of `N`. -/
theorem compactSpace {K₁ : Set M} {K₂ : Set N} (h₁ : IsCompact K₁) (h₂ : IsCompact K₂)
    (hM : ∀ x, x ∈ K₁ ∨ (x ∈ D.U ∧ D.σ x ∈ K₂)) (hN : ∀ y, y ∈ K₂ ∨ (y ∈ D.V ∧ D.τ y ∈ K₁)) :
    CompactSpace D.Space := by
  refine ⟨?_⟩
  convert (h₁.image D.continuous_inl).union (h₂.image D.continuous_inr) using 1
  refine (eq_univ_of_forall fun p => ?_).symm
  obtain ⟨x | y, rfl⟩ := D.surjective_proj p
  · rcases hM x with h | ⟨hx, h⟩
    · exact Or.inl (mem_image_of_mem _ h)
    · exact Or.inr ⟨D.σ x, h, D.inr_σ hx⟩
  · rcases hN y with h | ⟨hy, h⟩
    · exact Or.inr (mem_image_of_mem _ h)
    · exact Or.inl ⟨D.τ y, h, (D.inr_of_mem hy).symm⟩

/-- The points of `M` near a point of `U` are glued to their images under the gluing map. -/
theorem inr_σ_eventuallyEq {x : M} (hx : x ∈ D.U) : ∀ᶠ z in 𝓝 x, D.inr (D.σ z) = D.inl z := by
  filter_upwards [D.U.isOpen.mem_nhds hx] with z hz
  exact D.inr_σ hz

/-- The points of `N` near a point of `V` are glued to their images under the inverse gluing
map. -/
theorem inl_τ_eventuallyEq {y : N} (hy : y ∈ D.V) : ∀ᶠ z in 𝓝 y, D.inl (D.τ z) = D.inr z := by
  filter_upwards [D.V.isOpen.mem_nhds hy] with z hz
  exact (D.inr_of_mem hz).symm

section Smooth

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞} [ChartedSpace H M] [ChartedSpace H N]

/-- The charts of the glued space are the charts of `M` and of `N`. -/
noncomputable instance : ChartedSpace H D.Space :=
  D.isLocalHomeomorph_proj.chartedSpace D.surjective_proj

variable (I n) in
/-- The gluing map is `C^n` at the points of `U` and its inverse is `C^n` at the points of
`V`. -/
def IsSmooth : Prop :=
  (∀ x ∈ D.U, ContMDiffAt I I n D.σ x) ∧ ∀ y ∈ D.V, ContMDiffAt I I n D.τ y

variable {D}

/-- The identifications made by the map onto the glued space are `C^n`. -/
theorem hasContMDiffTransitions_proj (hD : D.IsSmooth I n) :
    HasContMDiffTransitions I n D.proj := by
  refine hasContMDiffTransitions_sumElim
    (hasContMDiffTransitions_of_injective D.inl_injective)
    (hasContMDiffTransitions_of_injective D.inr_injective) ?_ ?_
  · intro a b hab
    obtain ⟨ha, rfl⟩ := D.inl_eq_inr_iff.1 hab
    exact ⟨D.σ, hD.1 a ha, rfl, D.inr_σ_eventuallyEq ha⟩
  · intro b a hab
    obtain ⟨ha, rfl⟩ := D.inl_eq_inr_iff.1 hab.symm
    exact ⟨D.τ, hD.2 _ (D.σ_mem a ha), D.τ_σ a ha, D.inl_τ_eventuallyEq (D.σ_mem a ha)⟩

section Manifold

variable [IsManifold I n M] [IsManifold I n N]

/-- The glued space is a `C^n` manifold. -/
theorem isManifold (hD : D.IsSmooth I n) : IsManifold I n D.Space :=
  isManifold_chartedSpace D.isLocalHomeomorph_proj D.surjective_proj
    (hasContMDiffTransitions_proj hD)

/-- The map from the disjoint union onto the glued space is a local diffeomorphism. -/
theorem isLocalDiffeomorph_proj (hD : D.IsSmooth I n) : IsLocalDiffeomorph I I n D.proj :=
  isLocalDiffeomorph_chartedSpace D.isLocalHomeomorph_proj D.surjective_proj
    (hasContMDiffTransitions_proj hD)

/-- The inclusion of `M` into the glued space is `C^n`. -/
theorem contMDiff_inl (hD : D.IsSmooth I n) : ContMDiff I I n D.inl :=
  (isLocalDiffeomorph_proj hD).contMDiff.comp ContMDiff.inl

/-- The inclusion of `N` into the glued space is `C^n`. -/
theorem contMDiff_inr (hD : D.IsSmooth I n) : ContMDiff I I n D.inr :=
  (isLocalDiffeomorph_proj hD).contMDiff.comp ContMDiff.inr

/-- The inclusion of `M` into the glued space is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_inl (hD : D.IsSmooth I n) (x : M) :
    IsLocalDiffeomorphAt I I n D.inl x :=
  (isLocalDiffeomorphAt_comp_inl_iff (f := D.proj)).2 (isLocalDiffeomorph_proj hD (Sum.inl x))

/-- The inclusion of `N` into the glued space is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_inr (hD : D.IsSmooth I n) (y : N) :
    IsLocalDiffeomorphAt I I n D.inr y :=
  (isLocalDiffeomorphAt_comp_inr_iff (f := D.proj)).2 (isLocalDiffeomorph_proj hD (Sum.inr y))

/-- The boundary of the glued space is the union of the boundaries of `M` and of `N`. -/
theorem boundary_eq (hD : D.IsSmooth I n) (hn : n ≠ 0) :
    I.boundary D.Space = D.inl '' I.boundary M ∪ D.inr '' I.boundary N := by
  rw [← (isLocalDiffeomorph_proj hD).image_boundary hn D.surjective_proj,
    ModelWithCorners.boundary_disjointUnion, image_union, image_image, image_image]
  rfl

end Manifold

section Orientation

variable [IsManifold I 1 M] [IsManifold I 1 N]

/-- The inverse gluing map preserves orientations which the gluing map preserves. -/
theorem preservesAt_τ (hD : D.IsSmooth I 1) {o : Orientation I M} {o' : Orientation I N}
    (hσ : ∀ x ∈ D.U, o.PreservesAt o' D.σ x) (y : N) (hy : y ∈ D.V) :
    o'.PreservesAt o D.τ y := by
  have h1 := D.τ_mem y hy
  refine Orientation.PreservesAt.of_comp_left (g := D.σ) (hσ _ h1) ?_
    ((hD.1 _ h1).mdifferentiableAt one_ne_zero) ((hD.2 y hy).mdifferentiableAt one_ne_zero)
  refine (Orientation.preservesAt_id o' y).congr_of_eventuallyEq ?_
  filter_upwards [D.V.isOpen.mem_nhds hy] with z hz
  exact (D.σ_τ z hz).symm

variable [FiniteDimensional ℝ E] [IsManifold I 1 D.Space]

/-- If the gluing map carries an orientation of `M` to an orientation of `N` on `U`, the glued
space has exactly one orientation which agrees with them on `M` and on `N`. -/
theorem existsUnique_orientation (hD : D.IsSmooth I 1) (o : Orientation I M)
    (o' : Orientation I N) (hσ : ∀ x ∈ D.U, o.PreservesAt o' D.σ x) :
    ∃! oS : Orientation I D.Space, (o.sum o').Preserves oS D.proj := by
  refine Orientation.existsUnique_preserves_of_isLocalDiffeomorph le_rfl _
    (isLocalDiffeomorph_proj hD) D.surjective_proj ?_
  rintro (a | b) (a' | b') hxy
  · have h : a = a' := D.inl_injective hxy
    subst h
    exact ⟨id, rfl, Eventually.of_forall fun _ => rfl, mdifferentiableAt_id,
      Orientation.preservesAt_id _ _⟩
  · have h1 : D.inl a = D.inr b' := hxy
    obtain ⟨ha, rfl⟩ := D.inl_eq_inr_iff.1 h1
    refine ⟨Sum.elim (Sum.inr ∘ D.σ) Sum.inr, rfl, ?_, ?_, ?_⟩
    · rw [nhds_inl, eventually_map]
      exact D.inr_σ_eventuallyEq ha
    · refine (mdifferentiableAt_comp_inl _ a).1 ?_
      exact ((ContMDiff.inr (n := 1)).contMDiffAt.comp a
        (hD.1 a ha)).mdifferentiableAt one_ne_zero
    · refine (Orientation.preservesAt_comp_inl_iff _ _ _ _ a).1 ?_
      exact (Orientation.preservesAt_inr_comp_iff _ _ _ D.σ a).2 (hσ a ha)
  · have h1 : D.inl a' = D.inr b := hxy.symm
    obtain ⟨ha, rfl⟩ := D.inl_eq_inr_iff.1 h1
    have hb := D.σ_mem a' ha
    refine ⟨Sum.elim Sum.inl (Sum.inl ∘ D.τ), congrArg Sum.inl (D.τ_σ a' ha), ?_, ?_, ?_⟩
    · rw [nhds_inr, eventually_map]
      exact D.inl_τ_eventuallyEq hb
    · refine (mdifferentiableAt_comp_inr _ (D.σ a')).1 ?_
      exact ((ContMDiff.inl (n := 1)).contMDiffAt.comp (D.σ a')
        (hD.2 _ hb)).mdifferentiableAt one_ne_zero
    · refine (Orientation.preservesAt_comp_inr_iff _ _ _ _ (D.σ a')).1 ?_
      exact (Orientation.preservesAt_inl_comp_iff _ _ _ D.τ (D.σ a')).2
        (preservesAt_τ hD hσ _ hb)
  · have h : b = b' := D.inr_injective hxy
    subst h
    exact ⟨id, rfl, Eventually.of_forall fun _ => rfl, mdifferentiableAt_id,
      Orientation.preservesAt_id _ _⟩

/-- If the gluing map carries an orientation of `M` to an orientation of `N` on `U`, the glued
space has an orientation for which the inclusions of `M` and of `N` preserve orientation. -/
theorem exists_orientation (hD : D.IsSmooth I 1) (o : Orientation I M) (o' : Orientation I N)
    (hσ : ∀ x ∈ D.U, o.PreservesAt o' D.σ x) :
    ∃ oS : Orientation I D.Space, o.Preserves oS D.inl ∧ o'.Preserves oS D.inr := by
  obtain ⟨oS, h, -⟩ := existsUnique_orientation hD o o' hσ
  exact ⟨oS, (Orientation.preserves_sum_iff _ _ _ _).1 h⟩

end Orientation

end Smooth

section OfInjOn

variable [Nonempty M]

/-- The gluing data of a map `σ` that is injective and continuous on an open subset `U`, with
open image and continuous inverse: the point `x` of `U` is glued to `σ x`. -/
noncomputable def ofInjOn (U : TopologicalSpace.Opens M) (σ : M → N) (hinj : InjOn σ U)
    (hc : ContinuousOn σ U) (hopen : IsOpen (σ '' U))
    (hτ : ContinuousOn (invFunOn σ U) (σ '' U)) : OpenGluing M N where
  U := U
  V := ⟨σ '' U, hopen⟩
  σ := σ
  τ := invFunOn σ U
  σ_mem _ hx := mem_image_of_mem σ hx
  τ_mem _ hy := invFunOn_mem hy
  τ_σ _ hx := hinj.leftInvOn_invFunOn hx
  σ_τ _ hy := invFunOn_eq hy
  continuousOn_σ := hc
  continuousOn_τ := hτ

/-- The open subset of `M` of the gluing data of `σ` is `U`. -/
@[simp]
theorem ofInjOn_U (U : TopologicalSpace.Opens M) (σ : M → N) (hinj : InjOn σ U)
    (hc : ContinuousOn σ U) (hopen : IsOpen (σ '' U))
    (hτ : ContinuousOn (invFunOn σ U) (σ '' U)) : (ofInjOn U σ hinj hc hopen hτ).U = U :=
  rfl

/-- The open subset of `N` of the gluing data of `σ` is the image `σ '' U`. -/
@[simp]
theorem coe_ofInjOn_V (U : TopologicalSpace.Opens M) (σ : M → N) (hinj : InjOn σ U)
    (hc : ContinuousOn σ U) (hopen : IsOpen (σ '' U))
    (hτ : ContinuousOn (invFunOn σ U) (σ '' U)) :
    ((ofInjOn U σ hinj hc hopen hτ).V : Set N) = σ '' U :=
  rfl

/-- The gluing map of the gluing data of `σ` is `σ`. -/
@[simp]
theorem ofInjOn_σ (U : TopologicalSpace.Opens M) (σ : M → N) (hinj : InjOn σ U)
    (hc : ContinuousOn σ U) (hopen : IsOpen (σ '' U))
    (hτ : ContinuousOn (invFunOn σ U) (σ '' U)) : (ofInjOn U σ hinj hc hopen hτ).σ = σ :=
  rfl

/-- The inverse gluing map of the gluing data of `σ` is the inverse of `σ` on `U`. -/
@[simp]
theorem ofInjOn_τ (U : TopologicalSpace.Opens M) (σ : M → N) (hinj : InjOn σ U)
    (hc : ContinuousOn σ U) (hopen : IsOpen (σ '' U))
    (hτ : ContinuousOn (invFunOn σ U) (σ '' U)) :
    (ofInjOn U σ hinj hc hopen hτ).τ = invFunOn σ U :=
  rfl

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞} [ChartedSpace H M] [ChartedSpace H N]

/-- Near the image of a point of `U` at which `σ` is a local diffeomorphism, the inverse of `σ`
on `U` is the local inverse of `σ`, and all points are values of `σ` on `U`. -/
theorem eventually_invFunOn_eq_localInverse {U : TopologicalSpace.Opens M} {σ : M → N}
    (hinj : InjOn σ U) {x : M} (hx : x ∈ U) (h : IsLocalDiffeomorphAt I I n σ x) :
    ∀ᶠ y in 𝓝 (σ x), y ∈ σ '' U ∧ invFunOn σ U y = h.localInverse y := by
  have h1 : h.localInverse (σ x) = x := h.localInverse_left_inv h.localInverse_mem_target
  have h2 : ∀ᶠ y in 𝓝 (σ x), h.localInverse y ∈ U :=
    h.localInverse_contMDiffAt.continuousAt.eventually (by rw [h1]; exact U.isOpen.mem_nhds hx)
  filter_upwards [h2, h.localInverse.open_source.mem_nhds h.localInverse_mem_source] with y hy hy'
  have h3 : σ (h.localInverse y) = y := h.localInverse_right_inv hy'
  have h4 : y ∈ σ '' U := ⟨_, hy, h3⟩
  exact ⟨h4, hinj (invFunOn_mem h4) hy ((invFunOn_eq h4).trans h3.symm)⟩

/-- A map that is injective on an open subset `U` and a local diffeomorphism at the points of
`U` gives smooth gluing data, with `V` the image of `U`. -/
theorem exists_of_isLocalDiffeomorphAt (U : TopologicalSpace.Opens M) (σ : M → N)
    (hinj : InjOn σ U) (hσ : ∀ x ∈ U, IsLocalDiffeomorphAt I I n σ x) :
    ∃ D : OpenGluing M N, D.U = U ∧ (D.V : Set N) = σ '' U ∧ D.σ = σ ∧ D.IsSmooth I n := by
  have hc : ContinuousOn σ U := fun x hx =>
    (hσ x hx).contMDiffAt.continuousAt.continuousWithinAt
  have hopen : IsOpen (σ '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    filter_upwards [eventually_invFunOn_eq_localInverse hinj hx (hσ x hx)] with y hy
    exact hy.1
  have hsm : ∀ y ∈ σ '' U, ContMDiffAt I I n (invFunOn σ U) y := by
    rintro _ ⟨x, hx, rfl⟩
    refine (hσ x hx).localInverse_contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [eventually_invFunOn_eq_localInverse hinj hx (hσ x hx)] with y hy
    exact hy.2
  have hτ : ContinuousOn (invFunOn σ U) (σ '' U) := fun y hy =>
    (hsm y hy).continuousAt.continuousWithinAt
  exact ⟨ofInjOn U σ hinj hc hopen hτ, rfl, rfl, rfl, fun x hx => (hσ x hx).contMDiffAt, hsm⟩

end OfInjOn

end OpenGluing

end Manifold
