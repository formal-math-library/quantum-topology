/-
Regluing a manifold: two open subsets that cover it are glued again along their intersection
by a self-diffeomorphism of the intersection.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Regluing a manifold along an open subset

Let `U` and `Z` be open subsets covering a space `Y` and let `σ` be a bijection of `Y` which
preserves `U ∩ Z`, is a homeomorphism of `U ∩ Z` onto itself and is the identity elsewhere.  The
reglued space is obtained from the disjoint union of `U` and `Z` by identifying the point `σ z`
of `U` with the point `z` of `Z`, for `z` in `U ∩ Z`.  Its points are again the points of `Y`:
a point `y` of `U` is itself, and a point `z` of `Z` is `σ z`.  What changes is the topology near
the points of `Z` outside `U`.

If `Y` is a manifold and `σ` is smooth on `U ∩ Z` in both directions, the reglued space is a
manifold in which `U` and `Z` are open submanifolds; it is Hausdorff, compact or oriented under
the natural conditions.  Dehn surgery is the case where `U` is the complement of a link, `Z` is a
tubular neighbourhood and `σ` changes the angular coordinates of the punctured solid tori.

## Main definitions

* `Manifold.Regluing Y`: the data `U`, `Z`, `σ` and its inverse `τ`.
* `Manifold.Regluing.Space`: the reglued space.
* `Manifold.Regluing.inU`, `Manifold.Regluing.inZ`: the inclusions of `U` and of `Z`.

## Main results

* `Manifold.Regluing.isOpenEmbedding_inU`, `Manifold.Regluing.isOpenEmbedding_inZ`.
* `Manifold.Regluing.isManifold`: the reglued space is a manifold.
* `Manifold.Regluing.contMDiff_inU`, `Manifold.Regluing.contMDiff_inZ`.
* `Manifold.Regluing.t2Space`, `Manifold.Regluing.compactSpace`.
* `Manifold.Regluing.exists_orientation`: an orientation of `Y` preserved by `σ` gives an
  orientation of the reglued space.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Manifold

/-- Data for regluing a space `Y`: open subsets `U` and `Z` covering `Y` and mutually inverse
bijections `σ`, `τ` of `Y` which preserve `U ∩ Z`, are continuous on it and are the identity
outside it. -/
structure Regluing (Y : Type*) [TopologicalSpace Y] where
  /-- The first open subset. -/
  U : TopologicalSpace.Opens Y
  /-- The second open subset. -/
  Z : TopologicalSpace.Opens Y
  /-- The gluing map: the point `z` of `Z` is glued to the point `σ z` of `U`. -/
  σ : Y → Y
  /-- The inverse of the gluing map. -/
  τ : Y → Y
  cover : ∀ y, y ∈ U ∨ y ∈ Z
  τ_σ : ∀ y, τ (σ y) = y
  σ_τ : ∀ y, σ (τ y) = y
  σ_mem : ∀ y, y ∈ U → y ∈ Z → σ y ∈ U ∧ σ y ∈ Z
  σ_of_notMem : ∀ y, ¬ (y ∈ U ∧ y ∈ Z) → σ y = y
  continuousOn_σ : ContinuousOn σ {y | y ∈ U ∧ y ∈ Z}
  continuousOn_τ : ContinuousOn τ {y | y ∈ U ∧ y ∈ Z}

namespace Regluing

variable {Y : Type*} [TopologicalSpace Y] (D : Regluing Y)

/-- The overlap `U ∩ Z` is open. -/
theorem isOpen_overlap : IsOpen {y | y ∈ D.U ∧ y ∈ D.Z} :=
  D.U.isOpen.inter D.Z.isOpen

/-- The inverse gluing map is the identity outside the overlap. -/
theorem τ_of_notMem (y : Y) (h : ¬ (y ∈ D.U ∧ y ∈ D.Z)) : D.τ y = y := by
  have h1 := D.τ_σ y
  rwa [D.σ_of_notMem y h] at h1

/-- The inverse gluing map preserves the overlap. -/
theorem τ_mem (y : Y) (hU : y ∈ D.U) (hZ : y ∈ D.Z) : D.τ y ∈ D.U ∧ D.τ y ∈ D.Z := by
  by_contra h
  have h1 := D.σ_of_notMem _ h
  rw [D.σ_τ] at h1
  rw [← h1] at h
  exact h ⟨hU, hZ⟩

/-- The gluing map is injective. -/
theorem σ_injective : Injective D.σ := LeftInverse.injective D.τ_σ

/-- If `σ z` lies in `U` for a point `z` of `Z`, then `z` lies in `U`. -/
theorem mem_U_of_σ_mem {z : Y} (h : D.σ z ∈ D.U) : z ∈ D.U := by
  by_contra hU
  rw [D.σ_of_notMem z fun h' => hU h'.1] at h
  exact hU h

/-- If `τ y` lies in `Z` for a point `y` of `U`, then `y` lies in `Z`. -/
theorem mem_Z_of_τ_mem {y : Y} (h : D.τ y ∈ D.Z) : y ∈ D.Z := by
  by_contra hZ
  rw [D.τ_of_notMem y fun h' => hZ h'.2] at h
  exact hZ h

/-- The reglued space.  Its points are the points of `Y`; it carries another topology. -/
structure Space (D : Regluing Y) where
  /-- The underlying point of `Y`. -/
  val : Y

/-- The inclusion of `U` into the reglued space. -/
def inU (a : D.U) : D.Space := ⟨a.1⟩

/-- The inclusion of `Z` into the reglued space: the point `z` becomes the point `σ z`. -/
def inZ (b : D.Z) : D.Space := ⟨D.σ b.1⟩

/-- The map from the disjoint union of `U` and `Z` onto the reglued space. -/
def proj : D.U ⊕ D.Z → D.Space := Sum.elim D.inU D.inZ

/-- The topology of the reglued space: a subset is open when its traces on `U` and on `Z` are
open. -/
instance : TopologicalSpace D.Space := TopologicalSpace.coinduced D.proj inferInstance

/-- The map from the disjoint union onto the reglued space is continuous. -/
theorem continuous_proj : Continuous D.proj := continuous_coinduced_rng

/-- The inclusion of `U` into the reglued space is continuous. -/
theorem continuous_inU : Continuous D.inU := D.continuous_proj.comp continuous_inl

/-- The inclusion of `Z` into the reglued space is continuous. -/
theorem continuous_inZ : Continuous D.inZ := D.continuous_proj.comp continuous_inr

/-- The inclusion of `U` into the reglued space is injective. -/
theorem inU_injective : Injective D.inU := fun _ _ h =>
  Subtype.ext (congrArg Space.val h)

/-- The inclusion of `Z` into the reglued space is injective. -/
theorem inZ_injective : Injective D.inZ := fun _ _ h =>
  Subtype.ext (D.σ_injective (congrArg Space.val h))

/-- A point of `U` and a point of `Z` are glued exactly when the first is the image of the
second under the gluing map. -/
theorem inU_eq_inZ_iff {a : D.U} {b : D.Z} : D.inU a = D.inZ b ↔ (a : Y) = D.σ b :=
  ⟨fun h => congrArg Space.val h, fun h => congrArg Space.mk h⟩

/-- If a point of `U` and a point of `Z` are glued, both lie in the overlap. -/
theorem mem_of_inU_eq_inZ {a : D.U} {b : D.Z} (h : D.inU a = D.inZ b) :
    (a : Y) ∈ D.Z ∧ (b : Y) ∈ D.U := by
  have h1 : (a : Y) = D.σ b := D.inU_eq_inZ_iff.1 h
  have h2 : (b : Y) ∈ D.U := D.mem_U_of_σ_mem (h1 ▸ a.2)
  exact ⟨h1 ▸ (D.σ_mem b h2 b.2).2, h2⟩

/-- Every point of the reglued space comes from `U` or from `Z`. -/
theorem surjective_proj : Surjective D.proj := by
  rintro ⟨y⟩
  rcases D.cover y with h | h
  · exact ⟨Sum.inl ⟨y, h⟩, rfl⟩
  · by_cases hU : y ∈ D.U
    · exact ⟨Sum.inl ⟨y, hU⟩, rfl⟩
    · exact ⟨Sum.inr ⟨y, h⟩, congrArg Space.mk (D.σ_of_notMem y fun h' => hU h'.1)⟩

/-- A subset of the reglued space is open exactly when its traces on `U` and on `Z` are. -/
theorem isOpen_iff {s : Set D.Space} :
    IsOpen s ↔ IsOpen (D.inU ⁻¹' s) ∧ IsOpen (D.inZ ⁻¹' s) := by
  rw [isOpen_coinduced, isOpen_sum_iff]
  rfl

/-- The inclusion of `U` into the reglued space is an open embedding. -/
theorem isOpenEmbedding_inU : IsOpenEmbedding D.inU := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap D.continuous_inU D.inU_injective ?_
  intro V hV
  rw [D.isOpen_iff]
  constructor
  · rwa [preimage_image_eq _ D.inU_injective]
  · obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.1 hV
    have h1 : IsOpen ({y | y ∈ D.U ∧ y ∈ D.Z} ∩ D.σ ⁻¹' (V' ∩ D.U)) :=
      D.continuousOn_σ.isOpen_inter_preimage D.isOpen_overlap (hV'.inter D.U.isOpen)
    convert h1.preimage continuous_subtype_val using 1
    ext b
    simp only [mem_preimage, mem_image, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha, hab⟩
      have h2 : (a : Y) = D.σ b := D.inU_eq_inZ_iff.1 hab
      have h3 : D.σ b ∈ D.U := h2 ▸ a.2
      exact ⟨⟨D.mem_U_of_σ_mem h3, b.2⟩, h2 ▸ ha, h3⟩
    · rintro ⟨-, h2, h3⟩
      exact ⟨⟨D.σ b, h3⟩, h2, rfl⟩

/-- The inclusion of `Z` into the reglued space is an open embedding. -/
theorem isOpenEmbedding_inZ : IsOpenEmbedding D.inZ := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap D.continuous_inZ D.inZ_injective ?_
  intro W hW
  rw [D.isOpen_iff]
  constructor
  · obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.1 hW
    have h1 : IsOpen ({y | y ∈ D.U ∧ y ∈ D.Z} ∩ D.τ ⁻¹' (W' ∩ D.Z)) :=
      D.continuousOn_τ.isOpen_inter_preimage D.isOpen_overlap (hW'.inter D.Z.isOpen)
    convert h1.preimage continuous_subtype_val using 1
    ext a
    simp only [mem_preimage, mem_image, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨b, hb, hab⟩
      have h2 : (a : Y) = D.σ b := (D.inU_eq_inZ_iff.1 hab.symm)
      have h3 : D.τ a = b := by rw [h2, D.τ_σ]
      have h4 : D.τ a ∈ D.Z := h3 ▸ b.2
      exact ⟨⟨a.2, D.mem_Z_of_τ_mem h4⟩, h3 ▸ hb, h4⟩
    · rintro ⟨-, h2, h3⟩
      exact ⟨⟨D.τ a, h3⟩, h2, congrArg Space.mk (D.σ_τ a)⟩
  · rwa [preimage_image_eq _ D.inZ_injective]

/-- The map from the disjoint union onto the reglued space is a local homeomorphism. -/
theorem isLocalHomeomorph_proj : IsLocalHomeomorph D.proj :=
  isLocalHomeomorph_sumElim D.isOpenEmbedding_inU.isLocalHomeomorph
    D.isOpenEmbedding_inZ.isLocalHomeomorph

/-- Every point of `U` is a point of the reglued space coming from `U`. -/
theorem mk_eq_inU {y : Y} (h : y ∈ D.U) : (⟨y⟩ : D.Space) = D.inU ⟨y, h⟩ := rfl

/-- A point whose image under the inverse gluing map lies in `Z` comes from `Z`. -/
theorem mk_eq_inZ {y : Y} (h : D.τ y ∈ D.Z) : (⟨y⟩ : D.Space) = D.inZ ⟨D.τ y, h⟩ :=
  congrArg Space.mk (D.σ_τ y).symm

/-- A point of the overlap, seen in `Z`, is the image of a point of `U`. -/
theorem inZ_eq_inU {b : D.Z} (hb : (b : Y) ∈ D.U) :
    D.inZ b = D.inU ⟨D.σ b, (D.σ_mem b hb b.2).1⟩ := rfl

/-- A point of the overlap, seen in `U`, is the image of a point of `Z`. -/
theorem inU_eq_inZ {a : D.U} (ha : (a : Y) ∈ D.Z) :
    D.inU a = D.inZ ⟨D.τ a, (D.τ_mem a a.2 ha).2⟩ :=
  D.mk_eq_inZ _

/-- The reglued space is Hausdorff if `Y` is and if every point of `U` outside `Z` can be
separated from every point of `Z` outside `U` by open subsets of `Y` which the gluing map does
not join. -/
theorem t2Space [T2Space Y]
    (hsep : ∀ a b, a ∈ D.U → a ∉ D.Z → b ∈ D.Z → b ∉ D.U → ∃ A B : Set Y, IsOpen A ∧ IsOpen B ∧
      a ∈ A ∧ b ∈ B ∧ ∀ b' ∈ B, b' ∈ D.U → b' ∈ D.Z → D.σ b' ∉ A) : T2Space D.Space := by
  have key : ∀ {X : Type _} [TopologicalSpace X] [T2Space X] {f : X → D.Space},
      IsOpenEmbedding f → ∀ x x' : X, f x ≠ f x' →
        ∃ u v : Set D.Space, IsOpen u ∧ IsOpen v ∧ f x ∈ u ∧ f x' ∈ v ∧ Disjoint u v := by
    intro X _ _ f hf x x' hne
    obtain ⟨u, v, hu, hv, hxu, hxv, huv⟩ := t2_separation (fun h => hne (congrArg f h))
    exact ⟨f '' u, f '' v, hf.isOpenMap u hu, hf.isOpenMap v hv, mem_image_of_mem f hxu,
      mem_image_of_mem f hxv, (disjoint_image_iff hf.injective).2 huv⟩
  have mixed : ∀ (a : D.U) (b : D.Z), D.inU a ≠ D.inZ b →
      ∃ u v : Set D.Space, IsOpen u ∧ IsOpen v ∧ D.inU a ∈ u ∧ D.inZ b ∈ v ∧ Disjoint u v := by
    intro a b hne
    by_cases ha : (a : Y) ∈ D.Z
    · rw [D.inU_eq_inZ ha] at hne ⊢
      exact key D.isOpenEmbedding_inZ _ _ hne
    by_cases hb : (b : Y) ∈ D.U
    · rw [D.inZ_eq_inU hb] at hne ⊢
      exact key D.isOpenEmbedding_inU _ _ hne
    obtain ⟨A, B, hA, hB, haA, hbB, hAB⟩ := hsep a b a.2 ha b.2 hb
    refine ⟨D.inU '' (Subtype.val ⁻¹' A), D.inZ '' (Subtype.val ⁻¹' B),
      D.isOpenEmbedding_inU.isOpenMap _ (hA.preimage continuous_subtype_val),
      D.isOpenEmbedding_inZ.isOpenMap _ (hB.preimage continuous_subtype_val),
      mem_image_of_mem _ haA, mem_image_of_mem _ hbB, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨a', ha', rfl⟩ ⟨b', hb', hab⟩
    have h1 := D.mem_of_inU_eq_inZ hab.symm
    have h2 : (a' : Y) = D.σ b' := D.inU_eq_inZ_iff.1 hab.symm
    exact hAB b' hb' h1.2 b'.2 (h2 ▸ ha')
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨x, rfl⟩ := D.surjective_proj x
  obtain ⟨y, rfl⟩ := D.surjective_proj y
  rcases x with a | b <;> rcases y with a' | b'
  · exact key D.isOpenEmbedding_inU a a' hxy
  · exact mixed a b' hxy
  · obtain ⟨u, v, hu, hv, hxu, hxv, huv⟩ := mixed a' b (Ne.symm hxy)
    exact ⟨v, u, hv, hu, hxv, hxu, huv.symm⟩
  · exact key D.isOpenEmbedding_inZ b b' hxy

/-- The reglued space is compact if it is covered by a compact subset of `U` and a compact
subset of `Z`. -/
theorem compactSpace {K₁ K₂ : Set Y} (h₁ : IsCompact K₁) (h₂ : IsCompact K₂)
    (hK₁ : K₁ ⊆ D.U) (hK₂ : K₂ ⊆ D.Z) (hcover : ∀ y, y ∈ K₁ ∨ D.τ y ∈ K₂) :
    CompactSpace D.Space := by
  have c₁ : IsCompact (Subtype.val ⁻¹' K₁ : Set D.U) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      (by rw [Subtype.range_coe]; exact hK₁)).2 h₁
  have c₂ : IsCompact (Subtype.val ⁻¹' K₂ : Set D.Z) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      (by rw [Subtype.range_coe]; exact hK₂)).2 h₂
  refine ⟨?_⟩
  convert (c₁.image D.continuous_inU).union (c₂.image D.continuous_inZ) using 1
  refine (eq_univ_of_forall ?_).symm
  rintro ⟨y⟩
  rcases hcover y with h | h
  · exact Or.inl ⟨⟨y, hK₁ h⟩, h, rfl⟩
  · exact Or.inr ⟨⟨D.τ y, hK₂ h⟩, h, (D.mk_eq_inZ (hK₂ h)).symm⟩

section Smooth

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞} [ChartedSpace H Y]

/-- The charts of the reglued space are the charts of `U` and of `Z`. -/
noncomputable instance : ChartedSpace H D.Space :=
  D.isLocalHomeomorph_proj.chartedSpace D.surjective_proj

variable (I n) in
/-- The gluing map and its inverse are `C^n` at the points of the overlap. -/
def IsSmooth : Prop :=
  (∀ y, y ∈ D.U → y ∈ D.Z → ContMDiffAt I I n D.σ y) ∧
    ∀ y, y ∈ D.U → y ∈ D.Z → ContMDiffAt I I n D.τ y

open Classical in
/-- The transition from `U` to `Z`: the inverse gluing map, where its value lies in `Z`. -/
noncomputable def toZ (b₀ : D.Z) (a : D.U) : D.Z := if h : D.τ a ∈ D.Z then ⟨D.τ a, h⟩ else b₀

open Classical in
/-- The transition from `Z` to `U`: the gluing map, where its value lies in `U`. -/
noncomputable def toU (a₀ : D.U) (b : D.Z) : D.U := if h : D.σ b ∈ D.U then ⟨D.σ b, h⟩ else a₀

/-- On the overlap the transition from `U` to `Z` is the inverse gluing map. -/
theorem coe_toZ (b₀ : D.Z) {a : D.U} (ha : (a : Y) ∈ D.Z) : (D.toZ b₀ a : Y) = D.τ a := by
  rw [toZ, dif_pos (D.τ_mem a a.2 ha).2]

/-- On the overlap the transition from `Z` to `U` is the gluing map. -/
theorem coe_toU (a₀ : D.U) {b : D.Z} (hb : (b : Y) ∈ D.U) : (D.toU a₀ b : Y) = D.σ b := by
  rw [toU, dif_pos (D.σ_mem b hb b.2).1]

/-- The points of `U` near a point of the overlap lie in the overlap. -/
theorem eventually_mem_Z (a : D.U) (ha : (a : Y) ∈ D.Z) : ∀ᶠ a' : D.U in 𝓝 a, (a' : Y) ∈ D.Z :=
  continuous_subtype_val.continuousAt.eventually (D.Z.isOpen.mem_nhds ha)

/-- The points of `Z` near a point of the overlap lie in the overlap. -/
theorem eventually_mem_U (b : D.Z) (hb : (b : Y) ∈ D.U) : ∀ᶠ b' : D.Z in 𝓝 b, (b' : Y) ∈ D.U :=
  continuous_subtype_val.continuousAt.eventually (D.U.isOpen.mem_nhds hb)

/-- Near a point of the overlap the transition from `U` to `Z` is the inverse gluing map. -/
theorem coe_toZ_eventuallyEq (b₀ : D.Z) (a : D.U) (ha : (a : Y) ∈ D.Z) :
    (fun a' : D.U => (D.toZ b₀ a' : Y)) =ᶠ[𝓝 a] D.τ ∘ Subtype.val := by
  filter_upwards [D.eventually_mem_Z a ha] with a' ha'
  exact D.coe_toZ b₀ ha'

/-- Near a point of the overlap the transition from `Z` to `U` is the gluing map. -/
theorem coe_toU_eventuallyEq (a₀ : D.U) (b : D.Z) (hb : (b : Y) ∈ D.U) :
    (fun b' : D.Z => (D.toU a₀ b' : Y)) =ᶠ[𝓝 b] D.σ ∘ Subtype.val := by
  filter_upwards [D.eventually_mem_U b hb] with b' hb'
  exact D.coe_toU a₀ hb'

/-- Near a point of the overlap, a point of `U` and its image under the transition to `Z` are
glued. -/
theorem inZ_toZ_eventuallyEq (b₀ : D.Z) (a : D.U) (ha : (a : Y) ∈ D.Z) :
    ∀ᶠ a' in 𝓝 a, D.inZ (D.toZ b₀ a') = D.inU a' := by
  filter_upwards [D.eventually_mem_Z a ha] with a' ha'
  refine congrArg Space.mk ?_
  rw [D.coe_toZ b₀ ha', D.σ_τ]

/-- Near a point of the overlap, a point of `Z` and its image under the transition to `U` are
glued. -/
theorem inU_toU_eventuallyEq (a₀ : D.U) (b : D.Z) (hb : (b : Y) ∈ D.U) :
    ∀ᶠ b' in 𝓝 b, D.inU (D.toU a₀ b') = D.inZ b' := by
  filter_upwards [D.eventually_mem_U b hb] with b' hb'
  exact congrArg Space.mk (D.coe_toU a₀ hb')

/-- The transition from `U` to `Z` sends a point to the point of `Z` glued to it. -/
theorem toZ_eq {a : D.U} {b : D.Z} (b₀ : D.Z) (h : D.inU a = D.inZ b) : D.toZ b₀ a = b := by
  refine Subtype.ext ?_
  rw [D.coe_toZ b₀ (D.mem_of_inU_eq_inZ h).1, D.inU_eq_inZ_iff.1 h, D.τ_σ]

/-- The transition from `Z` to `U` sends a point to the point of `U` glued to it. -/
theorem toU_eq {a : D.U} {b : D.Z} (a₀ : D.U) (h : D.inU a = D.inZ b) : D.toU a₀ b = a := by
  refine Subtype.ext ?_
  rw [D.coe_toU a₀ (D.mem_of_inU_eq_inZ h).2, D.inU_eq_inZ_iff.1 h]

variable {D}

/-- The transition from `U` to `Z` is `C^n` at the points of the overlap. -/
theorem contMDiffAt_toZ (hD : D.IsSmooth I n) (b₀ : D.Z) (a : D.U) (ha : (a : Y) ∈ D.Z) :
    ContMDiffAt I I n (D.toZ b₀) a := by
  have h1 : ContMDiffAt I I n (D.τ ∘ Subtype.val) a :=
    ContMDiffAt.comp a (hD.2 a a.2 ha) contMDiff_subtype_val.contMDiffAt
  have h2 : ContMDiffAt I I n (Subtype.val ∘ D.toZ b₀) a :=
    h1.congr_of_eventuallyEq (D.coe_toZ_eventuallyEq b₀ a ha)
  have h3 : ContinuousAt (D.toZ b₀) a :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.2 h2.continuousAt
  exact ((isLocalDiffeomorph_subtype_val (I := I) (n := n) D.Z
    (D.toZ b₀ a)).contMDiffAt_comp_iff_left h3).1 h2

/-- The transition from `Z` to `U` is `C^n` at the points of the overlap. -/
theorem contMDiffAt_toU (hD : D.IsSmooth I n) (a₀ : D.U) (b : D.Z) (hb : (b : Y) ∈ D.U) :
    ContMDiffAt I I n (D.toU a₀) b := by
  have h1 : ContMDiffAt I I n (D.σ ∘ Subtype.val) b :=
    ContMDiffAt.comp b (hD.1 b hb b.2) contMDiff_subtype_val.contMDiffAt
  have h2 : ContMDiffAt I I n (Subtype.val ∘ D.toU a₀) b :=
    h1.congr_of_eventuallyEq (D.coe_toU_eventuallyEq a₀ b hb)
  have h3 : ContinuousAt (D.toU a₀) b :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.2 h2.continuousAt
  exact ((isLocalDiffeomorph_subtype_val (I := I) (n := n) D.U
    (D.toU a₀ b)).contMDiffAt_comp_iff_left h3).1 h2

/-- The identifications made by the map onto the reglued space are `C^n`. -/
theorem hasContMDiffTransitions_proj (hD : D.IsSmooth I n) :
    HasContMDiffTransitions I n D.proj := by
  refine hasContMDiffTransitions_sumElim
    (hasContMDiffTransitions_of_injective D.inU_injective)
    (hasContMDiffTransitions_of_injective D.inZ_injective) ?_ ?_
  · intro a b hab
    exact ⟨D.toZ b, contMDiffAt_toZ hD b a (D.mem_of_inU_eq_inZ hab).1, D.toZ_eq b hab,
      D.inZ_toZ_eventuallyEq b a (D.mem_of_inU_eq_inZ hab).1⟩
  · intro b a hab
    exact ⟨D.toU a, contMDiffAt_toU hD a b (D.mem_of_inU_eq_inZ hab.symm).2,
      D.toU_eq a hab.symm, D.inU_toU_eventuallyEq a b (D.mem_of_inU_eq_inZ hab.symm).2⟩

variable [IsManifold I n Y]

/-- The reglued space is a `C^n` manifold. -/
theorem isManifold (hD : D.IsSmooth I n) : IsManifold I n D.Space :=
  isManifold_chartedSpace D.isLocalHomeomorph_proj D.surjective_proj
    (hasContMDiffTransitions_proj hD)

/-- The map from the disjoint union onto the reglued space is a local diffeomorphism. -/
theorem isLocalDiffeomorph_proj (hD : D.IsSmooth I n) : IsLocalDiffeomorph I I n D.proj :=
  isLocalDiffeomorph_chartedSpace D.isLocalHomeomorph_proj D.surjective_proj
    (hasContMDiffTransitions_proj hD)

/-- The inclusion of `U` into the reglued space is `C^n`. -/
theorem contMDiff_inU (hD : D.IsSmooth I n) : ContMDiff I I n D.inU :=
  (isLocalDiffeomorph_proj hD).contMDiff.comp ContMDiff.inl

/-- The inclusion of `Z` into the reglued space is `C^n`. -/
theorem contMDiff_inZ (hD : D.IsSmooth I n) : ContMDiff I I n D.inZ :=
  (isLocalDiffeomorph_proj hD).contMDiff.comp ContMDiff.inr

section Orientation

variable [IsManifold I 1 Y]

/-- The inverse gluing map preserves an orientation which the gluing map preserves. -/
theorem preservesAt_τ (hD : D.IsSmooth I 1) {o : Orientation I Y}
    (hσ : ∀ y, y ∈ D.U → y ∈ D.Z → o.PreservesAt o D.σ y) (y : Y) (hU : y ∈ D.U)
    (hZ : y ∈ D.Z) : o.PreservesAt o D.τ y := by
  have h1 := D.τ_mem y hU hZ
  refine Orientation.PreservesAt.of_comp_left (g := D.σ) (hσ _ h1.1 h1.2) ?_
    ((hD.1 _ h1.1 h1.2).mdifferentiableAt one_ne_zero)
    ((hD.2 y hU hZ).mdifferentiableAt one_ne_zero)
  have h2 : D.σ ∘ D.τ = id := funext D.σ_τ
  rw [h2]
  exact Orientation.preservesAt_id o y

/-- The transition from `U` to `Z` preserves the restricted orientations. -/
theorem preservesAt_toZ (hD : D.IsSmooth I 1) {o : Orientation I Y}
    (hσ : ∀ y, y ∈ D.U → y ∈ D.Z → o.PreservesAt o D.σ y) (b₀ : D.Z) (a : D.U)
    (ha : (a : Y) ∈ D.Z) :
    (o.restrictOpens D.U).PreservesAt (o.restrictOpens D.Z) (D.toZ b₀) a := by
  refine Orientation.PreservesAt.of_comp_left (g := Subtype.val) (o'' := o)
    (o.restrictOpens_preserves D.Z _) ?_
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    ((contMDiffAt_toZ hD b₀ a ha).mdifferentiableAt one_ne_zero)
  have h1 : (o.restrictOpens D.U).PreservesAt o (D.τ ∘ Subtype.val) a :=
    Orientation.PreservesAt.comp (preservesAt_τ hD hσ a a.2 ha) (o.restrictOpens_preserves D.U a)
      ((hD.2 a a.2 ha).mdifferentiableAt one_ne_zero)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  exact h1.congr_of_eventuallyEq (D.coe_toZ_eventuallyEq b₀ a ha).symm

/-- The transition from `Z` to `U` preserves the restricted orientations. -/
theorem preservesAt_toU (hD : D.IsSmooth I 1) {o : Orientation I Y}
    (hσ : ∀ y, y ∈ D.U → y ∈ D.Z → o.PreservesAt o D.σ y) (a₀ : D.U) (b : D.Z)
    (hb : (b : Y) ∈ D.U) :
    (o.restrictOpens D.Z).PreservesAt (o.restrictOpens D.U) (D.toU a₀) b := by
  refine Orientation.PreservesAt.of_comp_left (g := Subtype.val) (o'' := o)
    (o.restrictOpens_preserves D.U _) ?_
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    ((contMDiffAt_toU hD a₀ b hb).mdifferentiableAt one_ne_zero)
  have h1 : (o.restrictOpens D.Z).PreservesAt o (D.σ ∘ Subtype.val) b :=
    Orientation.PreservesAt.comp (hσ b hb b.2) (o.restrictOpens_preserves D.Z b)
      ((hD.1 b hb b.2).mdifferentiableAt one_ne_zero)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  exact h1.congr_of_eventuallyEq (D.coe_toU_eventuallyEq a₀ b hb).symm

variable [FiniteDimensional ℝ E] [IsManifold I 1 D.Space]

/-- If the gluing map preserves an orientation of `Y` on the overlap, the reglued space has
exactly one orientation which agrees with it on `U` and on `Z`. -/
theorem existsUnique_orientation (hD : D.IsSmooth I 1) (o : Orientation I Y)
    (hσ : ∀ y, y ∈ D.U → y ∈ D.Z → o.PreservesAt o D.σ y) :
    ∃! oS : Orientation I D.Space,
      ((o.restrictOpens D.U).sum (o.restrictOpens D.Z)).Preserves oS D.proj := by
  refine Orientation.existsUnique_preserves_of_isLocalDiffeomorph le_rfl _
    (isLocalDiffeomorph_proj hD) D.surjective_proj ?_
  rintro (a | b) (a' | b') hxy
  · have h : a = a' := D.inU_injective hxy
    subst h
    exact ⟨id, rfl, Eventually.of_forall fun _ => rfl, mdifferentiableAt_id,
      Orientation.preservesAt_id _ _⟩
  · have h1 : D.inU a = D.inZ b' := hxy
    have h2 := (D.mem_of_inU_eq_inZ h1).1
    refine ⟨Sum.elim (Sum.inr ∘ D.toZ b') Sum.inr, congrArg Sum.inr (D.toZ_eq b' h1), ?_, ?_, ?_⟩
    · rw [nhds_inl, eventually_map]
      exact D.inZ_toZ_eventuallyEq b' a h2
    · refine (mdifferentiableAt_comp_inl _ a).1 ?_
      exact ((ContMDiff.inr (n := 1)).contMDiffAt.comp a
        (contMDiffAt_toZ hD b' a h2)).mdifferentiableAt one_ne_zero
    · refine (Orientation.preservesAt_comp_inl_iff _ _ _ _ a).1 ?_
      exact (Orientation.preservesAt_inr_comp_iff _ _ _ (D.toZ b') a).2
        (preservesAt_toZ hD hσ b' a h2)
  · have h1 : D.inU a' = D.inZ b := hxy.symm
    have h2 := (D.mem_of_inU_eq_inZ h1).2
    refine ⟨Sum.elim Sum.inl (Sum.inl ∘ D.toU a'), congrArg Sum.inl (D.toU_eq a' h1), ?_, ?_, ?_⟩
    · rw [nhds_inr, eventually_map]
      exact D.inU_toU_eventuallyEq a' b h2
    · refine (mdifferentiableAt_comp_inr _ b).1 ?_
      exact ((ContMDiff.inl (n := 1)).contMDiffAt.comp b
        (contMDiffAt_toU hD a' b h2)).mdifferentiableAt one_ne_zero
    · refine (Orientation.preservesAt_comp_inr_iff _ _ _ _ b).1 ?_
      exact (Orientation.preservesAt_inl_comp_iff _ _ _ (D.toU a') b).2
        (preservesAt_toU hD hσ a' b h2)
  · have h : b = b' := D.inZ_injective hxy
    subst h
    exact ⟨id, rfl, Eventually.of_forall fun _ => rfl, mdifferentiableAt_id,
      Orientation.preservesAt_id _ _⟩

/-- If the gluing map preserves an orientation of `Y` on the overlap, the reglued space has an
orientation for which the inclusions of `U` and of `Z` preserve orientation. -/
theorem exists_orientation (hD : D.IsSmooth I 1) (o : Orientation I Y)
    (hσ : ∀ y, y ∈ D.U → y ∈ D.Z → o.PreservesAt o D.σ y) :
    ∃ oS : Orientation I D.Space, (o.restrictOpens D.U).Preserves oS D.inU ∧
      (o.restrictOpens D.Z).Preserves oS D.inZ := by
  obtain ⟨oS, h, -⟩ := existsUnique_orientation hD o hσ
  exact ⟨oS, (Orientation.preserves_sum_iff _ _ _ _).1 h⟩

end Orientation

end Smooth

end Regluing

end Manifold
