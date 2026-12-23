import Canon.Other.Proofs.Lemmas.Manifold.Descent
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.Oriented

/-!
# Gluing two manifolds along open subsets

A diffeomorphism `Φ` from an open subset of a manifold `B` onto an open subset of a manifold `A`
glues the two to a manifold in which both are open. It is Hausdorff when the graph of `Φ` is
closed, and it is oriented when `Φ` preserves orientations.

## Main definitions

* `Canon.OpenGluing Φ`: the glued manifold, with the inclusions `left` and `right`;
* `Canon.OpenGluing.orientation`: its orientation.
-/

noncomputable section

open Function Set Topology Module
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  (Φ : PartialDiffeomorph I I B A ∞)

/-- The manifold glued from `A` and `B` along `Φ`: the points of `A` and those points of `B`
outside the source of `Φ`. -/
def OpenGluing : Type _ := A ⊕ ↥(Φ.sourceᶜ : Set B)

namespace OpenGluing

open Classical in
/-- The identification map from the disjoint union of the two pieces. -/
def proj : A ⊕ B → OpenGluing Φ
  | .inl a => .inl a
  | .inr b => if h : b ∈ Φ.source then .inl (Φ b) else .inr ⟨b, h⟩

instance : TopologicalSpace (OpenGluing Φ) := .coinduced (proj Φ) inferInstance

/-- The inclusion of the first piece. -/
def left (a : A) : OpenGluing Φ := proj Φ (.inl a)

/-- The inclusion of the second piece. -/
def right (b : B) : OpenGluing Φ := proj Φ (.inr b)

variable {Φ}

/-- The identification map is made of the two inclusions. -/
theorem sumElim_left_right : Sum.elim (left Φ) (right Φ) = proj Φ :=
  funext fun x => by cases x <;> rfl

/-- On the source of the gluing map the second inclusion is the first after that map. -/
theorem right_of_mem {b : B} (hb : b ∈ Φ.source) : right Φ b = left Φ (Φ b) :=
  dif_pos (c := b ∈ Φ.source) hb

/-- Outside the source of the gluing map the second piece is kept. -/
theorem right_of_notMem {b : B} (hb : b ∉ Φ.source) : right Φ b = Sum.inr ⟨b, hb⟩ :=
  dif_neg (c := b ∈ Φ.source) hb

/-- A point of each piece have the same image just when the gluing map relates them. -/
theorem left_eq_right_iff {a : A} {b : B} :
    left Φ a = right Φ b ↔ b ∈ Φ.source ∧ Φ b = a := by
  refine ⟨fun h => ?_, fun ⟨hb, he⟩ => by rw [right_of_mem hb, he]⟩
  by_cases hb : b ∈ Φ.source
  · rw [right_of_mem hb] at h
    exact ⟨hb, (Sum.inl_injective h).symm⟩
  · exact absurd (h.trans (right_of_notMem hb)) Sum.inl_ne_inr

/-- The first inclusion is injective. -/
theorem left_injective : Injective (left Φ) := fun _ _ h => Sum.inl_injective h

/-- The second inclusion is injective. -/
theorem right_injective : Injective (right Φ) := fun b b' h => by
  by_cases hb : b ∈ Φ.source <;> by_cases hb' : b' ∈ Φ.source
  · rw [right_of_mem hb, right_of_mem hb'] at h
    exact Φ.injOn hb hb' (left_injective h)
  · rw [right_of_mem hb] at h
    exact absurd (left_eq_right_iff.1 h).1 hb'
  · rw [right_of_mem hb'] at h
    exact absurd (left_eq_right_iff.1 h.symm).1 hb
  · rw [right_of_notMem hb, right_of_notMem hb'] at h
    exact congrArg Subtype.val (Sum.inr_injective h)

/-- The two pieces cover the glued space. -/
theorem exists_left_or_right (x : OpenGluing Φ) :
    (∃ a, left Φ a = x) ∨ ∃ b ∉ Φ.source, right Φ b = x := by
  obtain a | ⟨b, hb⟩ := x
  · exact .inl ⟨a, rfl⟩
  · exact .inr ⟨b, hb, right_of_notMem hb⟩

/-- The identification map is onto. -/
theorem surjective_proj : Surjective (proj Φ) := fun x => by
  obtain ⟨a, rfl⟩ | ⟨b, -, rfl⟩ := exists_left_or_right x
  exacts [⟨_, rfl⟩, ⟨_, rfl⟩]

/-- The identification map is open. -/
theorem isOpenMap_proj : IsOpenMap (proj Φ) := by
  intro W hW
  have hA : IsOpen (Sum.inl ⁻¹' W) := hW.preimage continuous_inl
  have hB : IsOpen (Sum.inr ⁻¹' W) := hW.preimage continuous_inr
  refine isOpen_coinduced.2 (isOpen_sum_iff.2 ⟨?_, ?_⟩)
  · convert hA.union (Φ.toOpenPartialHomeomorph.symm.isOpen_inter_preimage hB) using 1
    ext a
    constructor
    · rintro ⟨a' | b, hw, h⟩
      · exact .inl ((left_injective h : a' = a) ▸ hw)
      · obtain ⟨hb, rfl⟩ := left_eq_right_iff.1 (h.symm : left Φ a = right Φ b)
        exact .inr ⟨Φ.map_source hb, by
          show Sum.inr (Φ.toPartialEquiv.symm (Φ b)) ∈ W
          rw [Φ.left_inv hb]; exact hw⟩
    · rintro (ha | ⟨ha, hw⟩)
      · exact ⟨_, ha, rfl⟩
      · exact ⟨_, hw, (left_eq_right_iff.2 ⟨Φ.map_target ha, Φ.right_inv ha⟩).symm⟩
  · convert hB.union (Φ.toOpenPartialHomeomorph.isOpen_inter_preimage hA) using 1
    ext b
    constructor
    · rintro ⟨a | b', hw, h⟩
      · obtain ⟨hb, rfl⟩ := left_eq_right_iff.1 (h : left Φ a = right Φ b)
        exact .inr ⟨hb, hw⟩
      · exact .inl ((right_injective h : b' = b) ▸ hw)
    · rintro (hb | ⟨hb, hw⟩)
      · exact ⟨_, hb, rfl⟩
      · exact ⟨_, hw, (right_of_mem hb).symm⟩

/-- The first inclusion is an open embedding. -/
theorem isOpenEmbedding_left : IsOpenEmbedding (left Φ) :=
  .of_continuous_injective_isOpenMap (continuous_coinduced_rng.comp continuous_inl) left_injective
    (isOpenMap_proj.comp isOpenMap_inl)

/-- The second inclusion is an open embedding. -/
theorem isOpenEmbedding_right : IsOpenEmbedding (right Φ) :=
  .of_continuous_injective_isOpenMap (continuous_coinduced_rng.comp continuous_inr)
    right_injective (isOpenMap_proj.comp isOpenMap_inr)

/-- The identification map is a local homeomorphism. -/
theorem isLocalHomeomorph_proj : IsLocalHomeomorph (proj Φ) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  rintro (x | x)
  · refine ⟨range Sum.inl, isOpen_range_inl.mem_nhds ⟨x, rfl⟩,
      .of_continuous_injective_isOpenMap (continuous_coinduced_rng.comp continuous_subtype_val) ?_
        (isOpenMap_proj.comp isOpen_range_inl.isOpenEmbedding_subtypeVal.isOpenMap)⟩
    rintro ⟨_, y, rfl⟩ ⟨_, z, rfl⟩ h
    exact Subtype.ext (congrArg Sum.inl (left_injective h))
  · refine ⟨range Sum.inr, isOpen_range_inr.mem_nhds ⟨x, rfl⟩,
      .of_continuous_injective_isOpenMap (continuous_coinduced_rng.comp continuous_subtype_val) ?_
        (isOpenMap_proj.comp isOpen_range_inr.isOpenEmbedding_subtypeVal.isOpenMap)⟩
    rintro ⟨_, y, rfl⟩ ⟨_, z, rfl⟩ h
    exact Subtype.ext (congrArg Sum.inr (right_injective h))

/-- Two points with the same image differ by a smooth local lift. -/
theorem hasSmoothLifts_proj : HasSmoothLifts I ∞ (proj Φ) := by
  rw [← sumElim_left_right]
  refine left_injective.hasSmoothLifts.sumElim right_injective.hasSmoothLifts fun b a h => ?_
  obtain ⟨hb, he⟩ := left_eq_right_iff.1 h.symm
  refine ⟨Φ, ⟨Φ, hb, fun _ _ => rfl⟩, he, ?_⟩
  filter_upwards [Φ.open_source.mem_nhds hb] with y hy
  exact (right_of_mem hy).symm

variable [IsManifold I ∞ A] [IsManifold I ∞ B]

instance : ChartedSpace H (OpenGluing Φ) :=
  isLocalHomeomorph_proj.chartedSpace surjective_proj

instance : IsManifold I ∞ (OpenGluing Φ) :=
  hasSmoothLifts_proj.isManifold isLocalHomeomorph_proj surjective_proj

/-- The identification map is a local diffeomorphism. -/
theorem isLocalDiffeomorph_proj : IsLocalDiffeomorph I I ∞ (proj Φ) :=
  hasSmoothLifts_proj.isLocalDiffeomorph isLocalHomeomorph_proj surjective_proj

/-- The first inclusion is a local diffeomorphism. -/
theorem isLocalDiffeomorph_left : IsLocalDiffeomorph I I ∞ (left Φ) := fun a =>
  (isLocalDiffeomorph_inl a).comp (K := I) (P := OpenGluing Φ) (isLocalDiffeomorph_proj _)

/-- The second inclusion is a local diffeomorphism. -/
theorem isLocalDiffeomorph_right : IsLocalDiffeomorph I I ∞ (right Φ) := fun b =>
  (isLocalDiffeomorph_inr b).comp (K := I) (P := OpenGluing Φ) (isLocalDiffeomorph_proj _)

omit [IsManifold I ∞ A] [IsManifold I ∞ B] in
/-- The glued space is Hausdorff if the two pieces are and points outside the glued parts have
neighbourhoods which `Φ` does not relate. -/
theorem t2Space [T2Space A] [T2Space B]
    (h : ∀ a ∉ Φ.target, ∀ b ∉ Φ.source, ∃ U ∈ 𝓝 a, ∃ V ∈ 𝓝 b,
      ∀ x ∈ V, x ∈ Φ.source → Φ x ∉ U) : T2Space (OpenGluing Φ) := by
  refine ⟨fun x y hne => ?_⟩
  have mixed : ∀ a b, b ∉ Φ.source → SeparatedNhds {left Φ a} {right Φ b} := by
    intro a b hb
    by_cases ha : a ∈ Φ.target
    · have he : left Φ a = right Φ (Φ.invFun a) :=
        left_eq_right_iff.2 ⟨Φ.map_target ha, Φ.right_inv ha⟩
      rw [he]
      obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ :=
        t2_separation (x := Φ.invFun a) (y := b) fun e => hb (e ▸ Φ.map_target ha)
      exact ⟨right Φ '' U, right Φ '' V, isOpenEmbedding_right.isOpenMap U hU,
        isOpenEmbedding_right.isOpenMap V hV, singleton_subset_iff.2 ⟨_, haU, rfl⟩,
        singleton_subset_iff.2 ⟨_, hbV, rfl⟩, disjoint_image_of_injective right_injective hUV⟩
    · obtain ⟨U, hU, V, hV, hUV⟩ := h a ha b hb
      refine ⟨left Φ '' interior U, right Φ '' interior V,
        isOpenEmbedding_left.isOpenMap _ isOpen_interior,
        isOpenEmbedding_right.isOpenMap _ isOpen_interior,
        singleton_subset_iff.2 ⟨a, mem_interior_iff_mem_nhds.2 hU, rfl⟩,
        singleton_subset_iff.2 ⟨b, mem_interior_iff_mem_nhds.2 hV, rfl⟩, ?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨a', ha', rfl⟩ ⟨b', hb', e⟩
      obtain ⟨hs, rfl⟩ := left_eq_right_iff.1 e.symm
      exact hUV b' (interior_subset hb') hs (interior_subset ha')
  suffices SeparatedNhds {x} {y} by
    obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := this
    exact ⟨U, V, hU, hV, hx rfl, hy rfl, hd⟩
  obtain ⟨a, rfl⟩ | ⟨b, hb, rfl⟩ := exists_left_or_right x <;>
    obtain ⟨a', rfl⟩ | ⟨b', hb', rfl⟩ := exists_left_or_right y
  · obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation (ne_of_apply_ne (left Φ) hne)
    exact ⟨left Φ '' U, left Φ '' V, isOpenEmbedding_left.isOpenMap U hU,
      isOpenEmbedding_left.isOpenMap V hV, singleton_subset_iff.2 ⟨_, hxU, rfl⟩,
      singleton_subset_iff.2 ⟨_, hyV, rfl⟩, disjoint_image_of_injective left_injective hUV⟩
  · exact mixed a b' hb'
  · exact (mixed a' b hb).symm
  · obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation (ne_of_apply_ne (right Φ) hne)
    exact ⟨right Φ '' U, right Φ '' V, isOpenEmbedding_right.isOpenMap U hU,
      isOpenEmbedding_right.isOpenMap V hV, singleton_subset_iff.2 ⟨_, hxU, rfl⟩,
      singleton_subset_iff.2 ⟨_, hyV, rfl⟩, disjoint_image_of_injective right_injective hUV⟩

omit [IsManifold I ∞ A] [IsManifold I ∞ B] in
/-- The glued space is compact if compact subsets of the two pieces cover it. -/
theorem compactSpace {K : Set A} {K' : Set B} (hK : IsCompact K) (hK' : IsCompact K')
    (h : ∀ x, x ∈ left Φ '' K ∪ right Φ '' K') : CompactSpace (OpenGluing Φ) :=
  ⟨eq_univ_of_forall h ▸ (hK.image isOpenEmbedding_left.continuous).union
    (hK'.image isOpenEmbedding_right.continuous)⟩

section Orientation

variable [FiniteDimensional ℝ E] (oA : ManifoldOrientation I A) (oB : ManifoldOrientation I B)

/-- The orientation carried from the first piece and from the rest of the second. -/
def orientAt : OpenGluing Φ → Orientation ℝ E (Fin (finrank ℝ E))
  | .inl a => pushOrientation (LinearEquiv.ofBijective (differential I I (left Φ) a).toLinearMap
      (bijective_differential (isLocalDiffeomorph_left a) (by simp))) (oA.orient a)
  | .inr b => pushOrientation (LinearEquiv.ofBijective (differential I I (right Φ) b).toLinearMap
      (bijective_differential (isLocalDiffeomorph_right b.1) (by simp))) (oB.orient b)

variable {oA oB} (hΦ : ∀ b ∈ Φ.source, PreservesOrientationAt oB oA Φ b)

omit hΦ in
/-- Along the first inclusion the chosen orientations are those of the first piece. -/
theorem preservesOrientation_left (a : A) :
    PreservesOrientation (differential I I (left Φ) a).toLinearMap (oA.orient a)
      (orientAt oA oB (left Φ a)) :=
  preservesOrientation_push (LinearEquiv.ofBijective (differential I I (left Φ) a).toLinearMap
    (bijective_differential (isLocalDiffeomorph_left a) (by simp))) _

include hΦ in
/-- Along the second inclusion the chosen orientations are those of the second piece. -/
theorem preservesOrientation_right (b : B) :
    PreservesOrientation (differential I I (right Φ) b).toLinearMap (oB.orient b)
      (orientAt oA oB (right Φ b)) := by
  by_cases hb : b ∈ Φ.source
  · have he : right Φ =ᶠ[𝓝 b] left Φ ∘ Φ := by
      filter_upwards [Φ.open_source.mem_nhds hb] with y hy using right_of_mem hy
    have hd : differential I I (right Φ) b =
        (differential I I (left Φ) (Φ b)).comp (differential I I Φ b) := by
      unfold differential
      rw [he.mfderiv_eq]
      exact mfderiv_comp b (isLocalDiffeomorph_left.contMDiff.mdifferentiable (by simp) _)
        (Φ.mdifferentiableAt (by simp) hb)
    rw [hd, right_of_mem hb]
    exact PreservesOrientation.comp (hΦ b hb) (preservesOrientation_left (Φ b))
  · have key : ∀ x : OpenGluing Φ, x = Sum.inr ⟨b, hb⟩ → PreservesOrientation
        (differential I I (right Φ) b).toLinearMap (oB.orient b) (orientAt oA oB x) := by
      rintro _ rfl
      exact preservesOrientation_push (LinearEquiv.ofBijective
        (differential I I (right Φ) b).toLinearMap
        (bijective_differential (isLocalDiffeomorph_right b) (by simp))) _
    exact key _ (right_of_notMem hb)

/-- The orientation of the glued manifold given by orientations of the pieces which `Φ`
respects. -/
def orientation : ManifoldOrientation I (OpenGluing Φ) :=
  ManifoldOrientation.ofMap (orientAt oA oB) fun z => by
    obtain ⟨w, rfl⟩ := surjective_proj z
    refine ⟨oA.sum oB, proj Φ, w, rfl,
      (isLocalDiffeomorph_proj.contMDiff.of_le (by simp)) w,
      (isLocalHomeomorph_proj.map_nhds_eq w).ge, .of_forall fun y => ?_⟩
    have hp := isLocalDiffeomorph_proj (Φ := Φ).contMDiff.mdifferentiable (by simp)
    obtain a | b := y
    · have h := preservesOrientation_left (Φ := Φ) (oA := oA) (oB := oB) a
      rw [show left Φ = proj Φ ∘ Sum.inl from rfl,
        differential_comp (hp _) (ContMDiff.inl.mdifferentiableAt (n := ∞) (by simp)),
        differential_inl] at h
      exact h
    · have h := preservesOrientation_right hΦ b
      rw [show right Φ = proj Φ ∘ Sum.inr from rfl,
        differential_comp (hp _) (ContMDiff.inr.mdifferentiableAt (n := ∞) (by simp)),
        differential_inr] at h
      exact h

/-- The first inclusion preserves orientations. -/
theorem isOrientationPreserving_left : IsOrientationPreserving oA (orientation hΦ) (left Φ) :=
  fun a => preservesOrientation_left (oB := oB) a

/-- The second inclusion preserves orientations. -/
theorem isOrientationPreserving_right : IsOrientationPreserving oB (orientation hΦ) (right Φ) :=
  fun b => preservesOrientation_right hΦ b

end Orientation

end OpenGluing

end Canon
