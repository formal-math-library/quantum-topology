/-
Tests for double branched covers.
-/
import Canon.Manifold3.BranchedCover
import Canon.Lemmas.BranchedCover.Models
import Canon.Lemmas.BranchedCover.Sphere
import Canon.Lemmas.BranchedCover.Involution
import Canon.Lemmas.Manifold3.LensSpace.TrefoilCover
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Geometry.Manifold.Instances.Sphere
import Canon.Lemmas.Knot.OpenBookUnknot

/-!
# Tests for `Manifold3.IsDoubleBranchedCover`

* Properties: the squaring map `(z, t) ↦ (z², t)` may replace the angle-doubling map as the local
  model; a point of the branch set has one preimage and every other point has two; a double
  branched covering is continuous, surjective and open, hence a quotient map, and is a covering
  map over the complement of the branch set, which is closed; it has a covering involution, whose
  orbits are the fibres and whose fixed points are the points over the branch set; the covering
  space is Hausdorff, respectively compact, respectively locally Euclidean, when the base is, so
  that a double branched covering space of the 3-sphere is a closed 3-manifold; invariance under
  homeomorphisms of the covering space and of the base; restriction over a neighbourhood of the
  branch set; the property is local over the base; and the quotient of a Hausdorff space by an
  involution that is a half turn in a tubular neighbourhood of its fixed circles is a double
  covering branched along the image of the fixed points.
* Examples: the model map, which is the angle-doubling map `(r, θ) ↦ (r, 2θ)` of the plane times
  a line, and its restriction to the unit disc times a line; the squaring map `(z, t) ↦ (z², t)`;
  the 3-sphere over itself, branched along the unknot; the lens space `L(3, 1)` over the
  3-sphere, branched along a trefoil; the angle-doubling map of the open and of
  the closed solid torus, branched along the core circle; the construction of the cyclic branched
  covering for two sheets, a two-sheeted covering of the complement of a set extended over a
  tubular neighbourhood of it by the angle-doubling map of the solid torus; two copies of a
  space, with empty branch set.
* Maps that fail the definition: the model map with empty branch set, the identity, and the map
  `(z, t) ↦ (z⁴, t)`, which winds four times around the axis.
-/

namespace Manifold3

open Set Topology

section Properties

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {B : Set X}

/-- The squaring map `(z, t) ↦ (z², t)` may replace the angle-doubling map as the local model of
a double branched covering: the two models differ by the homeomorphism `(z, t) ↦ (z / √|z|, t)`
of `ℂ × ℝ`. -/
theorem isDoubleBranchedCover_iff_sq : IsDoubleBranchedCover p B ↔
    (∀ x ∉ B, IsEvenlyCovered p x (Fin 2)) ∧
      ∀ b ∈ B, ∃ (e : OpenPartialHomeomorph M (ℂ × ℝ)) (e' : OpenPartialHomeomorph X (ℂ × ℝ)),
        b ∈ e'.source ∧ e.source = p ⁻¹' e'.source ∧
          e.target = (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) ⁻¹' e'.target ∧
            (∀ y ∈ e.source, e' (p y) = ((e y).1 ^ 2, (e y).2)) ∧
              ∀ x ∈ e'.source, x ∈ B ↔ (e' x).1 = 0 :=
  and_congr Iff.rfl (forall₂_congr fun b _ =>
    (BranchedCover.exists_charts_sq_iff_polarDouble p B b).symm)

/-- A point of the branch set has exactly one preimage. -/
theorem IsDoubleBranchedCover.existsUnique_of_mem (h : IsDoubleBranchedCover p B) {b : X}
    (hb : b ∈ B) : ∃! x, p x = b := by
  obtain ⟨e, e', hbs, hs, ht, hcomm, hB⟩ := (isDoubleBranchedCover_iff_sq.1 h).2 b hb
  have h0 : (e' b).1 = 0 := (hB b hbs).1 hb
  have hsq : ((e' b).1 ^ 2, (e' b).2) = e' b := by
    ext
    · simp [h0]
    · rfl
  have hmem : e' b ∈ e.target := by
    rw [ht, mem_preimage, hsq]
    exact e'.map_source hbs
  refine ⟨e.symm (e' b), ?_, ?_⟩
  · have h1 : e.symm (e' b) ∈ e.source := e.map_target hmem
    have h2 : p (e.symm (e' b)) ∈ e'.source := by
      rw [hs] at h1
      exact h1
    apply e'.injOn h2 hbs
    rw [hcomm _ h1, e.right_inv hmem, hsq]
  · intro y hy
    have h1 : y ∈ e.source := by
      rw [hs, mem_preimage, hy]
      exact hbs
    have h2 : ((e y).1 ^ 2, (e y).2) = e' b := by rw [← hcomm y h1, hy]
    have h3 : e y = e' b := by
      have h4 : (e y).1 ^ 2 = 0 := by
        have := congrArg Prod.fst h2
        simpa [h0] using this
      have h5 : (e y).2 = (e' b).2 := by
        have := congrArg Prod.snd h2
        simpa using this
      ext
      · rw [h0]
        exact pow_eq_zero_iff (two_ne_zero) |>.1 h4
      · exact h5
    rw [← h3, e.left_inv h1]

/-- A point of the branch set has one preimage. -/
theorem IsDoubleBranchedCover.natCard_fiber_of_mem (h : IsDoubleBranchedCover p B) {b : X}
    (hb : b ∈ B) : Nat.card (p ⁻¹' {b}) = 1 := by
  obtain ⟨x, hx, hu⟩ := h.existsUnique_of_mem hb
  have : Unique (p ⁻¹' {b}) :=
    { default := ⟨x, hx⟩
      uniq := fun y => Subtype.ext (hu y y.2) }
  exact Nat.card_unique

/-- A point off the branch set has two preimages. -/
theorem IsDoubleBranchedCover.natCard_fiber_of_notMem (h : IsDoubleBranchedCover p B) {x : X}
    (hx : x ∉ B) : Nat.card (p ⁻¹' {x}) = 2 := by
  simpa using (h.1 x hx).natCard_fiber

/-- A double branched covering is surjective. -/
theorem IsDoubleBranchedCover.surjective (h : IsDoubleBranchedCover p B) :
    Function.Surjective p := by
  intro x
  by_cases hx : x ∈ B
  · exact (h.existsUnique_of_mem hx).exists
  · have h2 := h.natCard_fiber_of_notMem hx
    have : Nonempty (p ⁻¹' {x}) := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      simp [Nat.card_of_isEmpty] at h2
    obtain ⟨y, hy⟩ := this
    exact ⟨y, hy⟩

/-- A double branched covering is continuous. -/
theorem IsDoubleBranchedCover.continuous (h : IsDoubleBranchedCover p B) : Continuous p := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : p y ∈ B
  · obtain ⟨e, e', hbs, hs, ht, hcomm, hB⟩ := (isDoubleBranchedCover_iff_sq.1 h).2 (p y) hy
    have hys : y ∈ e.source := by
      rw [hs]
      exact hbs
    have hcont : ContinuousOn (fun z => e'.symm ((e z).1 ^ 2, (e z).2)) e.source := by
      have h1 : ContinuousOn (fun z => ((e z).1 ^ 2, (e z).2)) e.source :=
        BranchedCover.continuous_sqModel.comp_continuousOn e.continuousOn
      refine e'.continuousOn_symm.comp h1 fun z hz => ?_
      rw [← hcomm z hz]
      refine e'.map_source ?_
      rw [hs] at hz
      exact hz
    have hcont' : ContinuousOn p e.source := by
      refine hcont.congr fun z hz => ?_
      have hz' : p z ∈ e'.source := by
        rw [hs] at hz
        exact hz
      simp only
      rw [← hcomm z hz, e'.left_inv hz']
    exact hcont'.continuousAt (e.open_source.mem_nhds hys)
  · exact (h.1 (p y) hy).continuousAt

/-- Over the complement of the branch set, a double branched covering is a covering map. -/
theorem IsDoubleBranchedCover.isCoveringMapOn (h : IsDoubleBranchedCover p B) :
    IsCoveringMapOn p Bᶜ := fun x hx => (h.1 x hx).to_isEvenlyCovered_preimage

/-- The branch set of a double branched covering is closed. -/
theorem IsDoubleBranchedCover.isClosed (h : IsDoubleBranchedCover p B) : IsClosed B := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  filter_upwards [(h.1 x hx).eventually] with y hy hyB
  have h1 := h.natCard_fiber_of_mem hyB
  have h2 : Nat.card (p ⁻¹' {y}) = 2 := by simpa using hy.natCard_fiber
  omega

/-- Composing with a homeomorphism of the covering space gives a double branched covering. -/
theorem IsDoubleBranchedCover.comp_homeomorph {M' : Type*} [TopologicalSpace M']
    (h : IsDoubleBranchedCover p B) (g : M' ≃ₜ M) : IsDoubleBranchedCover (p ∘ g) B := by
  refine ⟨fun x hx => (h.1 x hx).comp_homeomorph g, fun b hb => ?_⟩
  obtain ⟨e, e', hbs, hs, ht, hcomm, hB⟩ := h.2 b hb
  refine ⟨g.toOpenPartialHomeomorph.trans e, e', hbs, ?_, ?_, ?_, hB⟩
  · rw [OpenPartialHomeomorph.trans_source, hs]
    ext y
    simp
  · rw [OpenPartialHomeomorph.trans_target, ht]
    ext y
    simp
  · intro y hy
    have hy' : g y ∈ e.source := by
      rw [OpenPartialHomeomorph.trans_source] at hy
      exact hy.2
    simpa using hcomm (g y) hy'

/-- Composing with a homeomorphism of the base gives a double covering branched along the image
of the branch set. -/
theorem IsDoubleBranchedCover.homeomorph_comp {Y : Type*} [TopologicalSpace Y]
    (h : IsDoubleBranchedCover p B) (g : X ≃ₜ Y) : IsDoubleBranchedCover (g ∘ p) (g '' B) := by
  refine ⟨fun y hy => ?_, ?_⟩
  · have hx : g.symm y ∉ B := fun hx => hy ⟨g.symm y, hx, by simp⟩
    have := (h.1 _ hx).homeomorph_comp g
    simpa using this
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨e, e', hbs, hs, ht, hcomm, hB⟩ := h.2 b hb
    refine ⟨e, g.symm.toOpenPartialHomeomorph.trans e', ?_, ?_, ?_, ?_, ?_⟩
    · simp [hbs]
    · rw [OpenPartialHomeomorph.trans_source, hs]
      ext y
      simp
    · rw [OpenPartialHomeomorph.trans_target, ht]
      ext y
      simp
    · intro y hy
      simpa using hcomm y hy
    · intro x hx
      have hx' : g.symm x ∈ e'.source := by
        simpa [OpenPartialHomeomorph.trans_source] using hx
      have := hB (g.symm x) hx'
      rw [show (x ∈ g '' B) ↔ g.symm x ∈ B from by
        constructor
        · rintro ⟨b', hb', rfl⟩
          simpa using hb'
        · intro h'
          exact ⟨g.symm x, h', by simp⟩]
      simpa using this

/-- The covering space of a double branched covering of a Hausdorff space is Hausdorff. -/
theorem IsDoubleBranchedCover.t2Space [T2Space X] (h : IsDoubleBranchedCover p B) :
    T2Space M := by
  refine ⟨fun y₁ y₂ hne => ?_⟩
  by_cases hp : p y₁ = p y₂
  · have hx : p y₁ ∉ B := fun hb => hne ((h.existsUnique_of_mem hb).unique rfl hp.symm)
    obtain ⟨_, U, hxU, hU, hfU, H, hH⟩ := h.1 (p y₁) hx
    have hy₁ : y₁ ∈ p ⁻¹' U := hxU
    have hy₂ : y₂ ∈ p ⁻¹' U := by
      rw [mem_preimage, ← hp]
      exact hxU
    have hsnd : (H ⟨y₁, hy₁⟩).2 ≠ (H ⟨y₂, hy₂⟩).2 := by
      intro h2
      apply hne
      have h3 : H ⟨y₁, hy₁⟩ = H ⟨y₂, hy₂⟩ :=
        Prod.ext (Subtype.ext (by rw [hH, hH]; exact hp)) h2
      exact congrArg Subtype.val (H.injective h3)
    have hopen : ∀ i : Fin 2, IsOpen (Subtype.val '' (H ⁻¹' (univ ×ˢ {i})) : Set M) := fun i =>
      hfU.isOpenMap_subtype_val _
        ((isOpen_univ.prod (isOpen_discrete _)).preimage H.continuous)
    refine ⟨_, _, hopen (H ⟨y₁, hy₁⟩).2, hopen (H ⟨y₂, hy₂⟩).2, ⟨⟨y₁, hy₁⟩, by simp, rfl⟩,
      ⟨⟨y₂, hy₂⟩, by simp, rfl⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have hab' : b = a := Subtype.ext hab
    subst hab'
    simp only [mem_preimage, mem_prod, mem_univ, mem_singleton_iff, true_and] at ha hb
    exact hsnd (ha.symm.trans hb)
  · obtain ⟨U₁, U₂, hU₁, hU₂, h1, h2, hd⟩ := t2_separation hp
    exact ⟨p ⁻¹' U₁, p ⁻¹' U₂, hU₁.preimage h.continuous, hU₂.preimage h.continuous, h1, h2,
      hd.preimage p⟩

/-- The covering space of a double branched covering of a compact Hausdorff space is compact. -/
theorem IsDoubleBranchedCover.compactSpace [T2Space X] [CompactSpace X]
    (h : IsDoubleBranchedCover p B) : CompactSpace M := by
  have key : ∀ x : X, ∃ K : Set X, K ∈ 𝓝 x ∧ IsCompact (p ⁻¹' K) := by
    intro x
    by_cases hx : x ∈ B
    · obtain ⟨e, e', hbs, hs, ht, hcomm, -⟩ := (isDoubleBranchedCover_iff_sq.1 h).2 x hx
      obtain ⟨K, hK, hxK, hKs⟩ := exists_compact_subset e'.open_source hbs
      refine ⟨K, mem_interior_iff_mem_nhds.1 hxK, ?_⟩
      have hK' : IsCompact (e' '' K) := hK.image_of_continuousOn (e'.continuousOn.mono hKs)
      have hK'' : IsCompact ((fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) ⁻¹' (e' '' K)) :=
        BranchedCover.isProperMap_sqModel.isCompact_preimage hK'
      have hsub : (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) ⁻¹' (e' '' K) ⊆ e.target := by
        rw [ht]
        exact preimage_mono ((image_mono hKs).trans e'.image_source_eq_target.subset)
      have himg : p ⁻¹' K = e.symm '' ((fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) ⁻¹' (e' '' K)) := by
        ext y
        constructor
        · intro hy
          have hy' : y ∈ e.source := by
            rw [hs]
            exact hKs hy
          refine ⟨e y, ?_, e.left_inv hy'⟩
          rw [mem_preimage, ← hcomm y hy']
          exact ⟨p y, hy, rfl⟩
        · rintro ⟨q, hq, rfl⟩
          have hqt : q ∈ e.target := hsub hq
          have h3 : e.symm q ∈ e.source := e.map_target hqt
          have h4 := hcomm _ h3
          rw [e.right_inv hqt] at h4
          obtain ⟨k, hk, hkq⟩ := hq
          have h5 : p (e.symm q) ∈ e'.source := by
            rw [hs] at h3
            exact h3
          have h6 : p (e.symm q) = k := e'.injOn h5 (hKs hk) (h4.trans hkq.symm)
          rw [mem_preimage, h6]
          exact hk
      rw [himg]
      exact hK''.image_of_continuousOn (e.continuousOn_symm.mono hsub)
    · obtain ⟨_, U, hxU, hU, hfU, H, hH⟩ := h.1 x hx
      obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU hxU
      refine ⟨K, mem_interior_iff_mem_nhds.1 hxK, ?_⟩
      have hK1 : IsCompact (Subtype.val ⁻¹' K : Set U) := by
        rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hKU]
        exact hK
      have hK2 : IsCompact (H.symm '' ((Subtype.val ⁻¹' K : Set U) ×ˢ (univ : Set (Fin 2)))) :=
        (hK1.prod isCompact_univ).image H.symm.continuous
      have himg : p ⁻¹' K = Subtype.val ''
          (H.symm '' ((Subtype.val ⁻¹' K : Set U) ×ˢ (univ : Set (Fin 2)))) := by
        ext y
        constructor
        · intro hy
          have hyU : y ∈ p ⁻¹' U := hKU hy
          refine ⟨⟨y, hyU⟩, ⟨H ⟨y, hyU⟩, ⟨?_, mem_univ _⟩, H.symm_apply_apply _⟩, rfl⟩
          rw [mem_preimage, hH]
          exact hy
        · rintro ⟨_, ⟨q, ⟨hq, -⟩, rfl⟩, rfl⟩
          have h7 := hH (H.symm q)
          rw [H.apply_symm_apply] at h7
          rw [mem_preimage, ← h7]
          exact hq
      rw [himg]
      exact hK2.image continuous_subtype_val
  choose K hK hKc using key
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover K hK
  refine ⟨?_⟩
  have hcov : (univ : Set M) = ⋃ x ∈ t, p ⁻¹' K x := by
    rw [← preimage_iUnion₂, ht]
    rfl
  rw [hcov]
  exact t.isCompact_biUnion fun x _ => hKc x

/-- A double branched covering restricts, over any part `S` of the base that contains the branch
set in its interior, to a double covering of `S` branched along the same set. -/
theorem IsDoubleBranchedCover.restrictPreimage (h : IsDoubleBranchedCover p B) (S : Set X)
    (hS : B ⊆ interior S) :
    IsDoubleBranchedCover (S.restrictPreimage p) (Subtype.val ⁻¹' B) := by
  refine ⟨fun x hx => (h.1 x.1 hx).restrictPreimage S x.2, fun b hb => ?_⟩
  obtain ⟨e, e', hbs, hs, ht, hcomm, hB⟩ := h.2 b.1 hb
  have hW : IsOpen (interior S) := isOpen_interior
  have hW' : IsOpen (p ⁻¹' interior S) := hW.preimage h.continuous
  obtain ⟨y₀, hy₀⟩ := h.surjective b.1
  have hy₀S : y₀ ∈ p ⁻¹' S := by
    rw [mem_preimage, hy₀]
    exact b.2
  have hsymm : ∀ q ∈ e.target, e'.symm (angleDoubling q) = p (e.symm q) := by
    intro q hq
    have h3 : e.symm q ∈ e.source := e.map_target hq
    have h4 := hcomm _ h3
    rw [e.right_inv hq] at h4
    rw [← h4, e'.left_inv (by rw [hs] at h3; exact h3)]
  refine ⟨BranchedCover.chartOnSubtype e hW' (preimage_mono interior_subset) ⟨y₀, hy₀S⟩,
    BranchedCover.chartOnSubtype e' hW interior_subset b, ⟨hbs, hS hb⟩, ?_, ?_, ?_, ?_⟩
  · ext y
    simp only [BranchedCover.chartOnSubtype_source, mem_preimage, mem_inter_iff]
    rw [hs]
    rfl
  · ext q
    simp only [BranchedCover.chartOnSubtype_target, mem_preimage, mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : angleDoubling q ∈ e'.target := by
        rw [ht] at h1
        exact h1
      exact ⟨h1', by rw [hsymm q h1]; exact h2⟩
    · rintro ⟨h1, h2⟩
      have h1' : q ∈ e.target := by
        rw [ht]
        exact h1
      exact ⟨h1', by rw [← hsymm q h1']; exact h2⟩
  · intro y hy
    exact hcomm y.1 hy.1
  · intro x hx
    exact hB x.1 hx.1

/-- A continuous map that is a two-sheeted covering away from `B` and that restricts, over an
open neighbourhood of each point of `B`, to a double covering branched along `B`, is a double
covering branched along `B`. -/
theorem isDoubleBranchedCover_of_exists_restrictPreimage (hp : Continuous p)
    (h₁ : ∀ x ∉ B, IsEvenlyCovered p x (Fin 2))
    (h₂ : ∀ b ∈ B, ∃ U : Set X, IsOpen U ∧ b ∈ U ∧
      IsDoubleBranchedCover (U.restrictPreimage p) (Subtype.val ⁻¹' B)) :
    IsDoubleBranchedCover p B := by
  refine ⟨h₁, fun b hb => ?_⟩
  obtain ⟨U, hU, hbU, hUp⟩ := h₂ b hb
  obtain ⟨e, e', hbs, hs, ht, hcomm, hB⟩ := hUp.2 ⟨b, hbU⟩ hb
  refine ⟨BranchedCover.chartOfSubtype e (hU.preimage hp) 0,
    BranchedCover.chartOfSubtype e' hU 0, ⟨⟨b, hbU⟩, hbs, rfl⟩, ?_, ?_, ?_, ?_⟩
  · ext y
    simp only [BranchedCover.chartOfSubtype_source, mem_image, mem_preimage]
    constructor
    · rintro ⟨y', hy', rfl⟩
      rw [hs] at hy'
      exact ⟨U.restrictPreimage p y', hy', rfl⟩
    · rintro ⟨x', hx', hx'y⟩
      have hyU : y ∈ p ⁻¹' U := by
        rw [mem_preimage, ← hx'y]
        exact x'.2
      refine ⟨⟨y, hyU⟩, ?_, rfl⟩
      rw [hs, mem_preimage]
      have hx'' : U.restrictPreimage p ⟨y, hyU⟩ = x' := Subtype.ext hx'y.symm
      rw [hx'']
      exact hx'
  · rw [BranchedCover.chartOfSubtype_target, BranchedCover.chartOfSubtype_target, ht]
  · rintro _ ⟨y', hy', rfl⟩
    rw [BranchedCover.chartOfSubtype_apply_coe]
    have h5 : BranchedCover.chartOfSubtype e' hU 0 (p y') = e' (U.restrictPreimage p y') :=
      BranchedCover.chartOfSubtype_apply_coe e' hU 0 (U.restrictPreimage p y')
    rw [h5, hcomm y' hy']
  · rintro _ ⟨x', hx', rfl⟩
    rw [BranchedCover.chartOfSubtype_apply_coe]
    exact hB x' hx'

/-- Being a double branched covering is a local property over the base: a continuous map that
restricts to a double branched covering over each member of a family of open sets covering the
base is a double branched covering. -/
theorem isDoubleBranchedCover_of_forall_exists_restrictPreimage (hp : Continuous p)
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      IsDoubleBranchedCover (U.restrictPreimage p) (Subtype.val ⁻¹' B)) :
    IsDoubleBranchedCover p B := by
  refine isDoubleBranchedCover_of_exists_restrictPreimage hp (fun x hx => ?_) fun b _ => h b
  obtain ⟨U, hU, hxU, hUp⟩ := h x
  have h1 : IsEvenlyCovered (U.restrictPreimage p) ⟨x, hxU⟩ (Fin 2) := hUp.1 ⟨x, hxU⟩ hx
  exact IsEvenlyCovered.comp_subtypeVal U hU (hU.preimage hp) hxU (h1.subtypeVal_comp U hU)

/-- A double branched covering is an open map. -/
theorem IsDoubleBranchedCover.isOpenMap (h : IsDoubleBranchedCover p B) : IsOpenMap p := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨y, hyU, rfl⟩
  by_cases hy : p y ∈ B
  · obtain ⟨e, e', hbs, hs, ht, hcomm, hB⟩ := (isDoubleBranchedCover_iff_sq.1 h).2 (p y) hy
    have hys : y ∈ e.source := by
      rw [hs]
      exact hbs
    have h1 : IsOpen (e '' (U ∩ e.source)) :=
      e.isOpen_image_of_subset_source (hU.inter e.open_source) inter_subset_right
    have h2 : IsOpen ((fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) '' (e '' (U ∩ e.source))) :=
      BranchedCover.isOpenMap_sqModel _ h1
    have h3 : (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) '' (e '' (U ∩ e.source)) ⊆ e'.symm.source := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hz' : p z ∈ e'.source := by
        have := hz.2
        rw [hs] at this
        exact this
      show ((e z).1 ^ 2, (e z).2) ∈ e'.target
      rw [← hcomm z hz.2]
      exact e'.map_source hz'
    have h4 := e'.symm.isOpen_image_of_subset_source h2 h3
    have h5 : e'.symm '' ((fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) '' (e '' (U ∩ e.source))) =
        p '' (U ∩ e.source) := by
      rw [image_image, image_image]
      refine image_congr fun z hz => ?_
      have hz' : p z ∈ e'.source := by
        have := hz.2
        rw [hs] at this
        exact this
      rw [← hcomm z hz.2, e'.left_inv hz']
    rw [h5] at h4
    exact Filter.mem_of_superset (h4.mem_nhds ⟨y, ⟨hyU, hys⟩, rfl⟩)
      (image_mono inter_subset_left)
  · have h1 := h.isCoveringMapOn.isLocalHomeomorphOn.map_nhds_eq (x := y) hy
    rw [← h1]
    exact Filter.image_mem_map (hU.mem_nhds hyU)

/-- A double branched covering is a quotient map: the base carries the quotient topology of the
covering space. -/
theorem IsDoubleBranchedCover.isQuotientMap (h : IsDoubleBranchedCover p B) :
    IsQuotientMap p :=
  h.isOpenMap.isQuotientMap h.continuous h.surjective

/-- Every point of the covering space has exactly one partner in its fibre: itself over the
branch set, and the other point of the fibre elsewhere. -/
theorem IsDoubleBranchedCover.existsUnique_partner (h : IsDoubleBranchedCover p B) (y : M) :
    ∃! y', p y' = p y ∧ (y' = y ↔ p y ∈ B) := by
  by_cases hy : p y ∈ B
  · obtain ⟨x, hx, hu⟩ := h.existsUnique_of_mem hy
    refine ⟨y, ⟨rfl, iff_of_true rfl hy⟩, fun y' hy' => ?_⟩
    rw [hu y' hy'.1, hu y rfl]
  · have h2 := h.natCard_fiber_of_notMem hy
    obtain ⟨z, hz, hu⟩ := (Nat.card_eq_two_iff' (⟨y, rfl⟩ : p ⁻¹' {p y})).1 h2
    refine ⟨z.1, ⟨z.2, iff_of_false (fun hzy => hz (Subtype.ext hzy)) hy⟩, fun y' hy' => ?_⟩
    have h3 := hu ⟨y', hy'.1⟩ (fun heq => hy (hy'.2.1 (congrArg Subtype.val heq)))
    exact congrArg Subtype.val h3

/-- A double branched covering has a covering involution: a homeomorphism `τ` of the covering
space onto itself with `τ ∘ τ = id` and `p ∘ τ = p`, whose fixed points are the points over the
branch set, and such that two points have the same image exactly when they are equal or
exchanged by `τ`.  So the base is the quotient of the covering space by an involution whose fixed
point set is the preimage of the branch set. -/
theorem IsDoubleBranchedCover.exists_involution (h : IsDoubleBranchedCover p B) :
    ∃ τ : M ≃ₜ M, (∀ y, τ (τ y) = y) ∧ (∀ y, p (τ y) = p y) ∧ (∀ y, τ y = y ↔ p y ∈ B) ∧
      ∀ y y', p y' = p y ↔ y' = y ∨ y' = τ y := by
  choose τ hτ huniq using h.existsUnique_partner
  have hinv : ∀ y, τ (τ y) = y := by
    intro y
    refine (huniq (τ y) y ⟨(hτ y).1.symm, ?_⟩).symm
    rw [(hτ y).1, eq_comm]
    exact (hτ y).2
  have hfib : ∀ y y', p y' = p y → y' = y ∨ y' = τ y := by
    intro y y' hyy'
    by_cases hB : p y ∈ B
    · exact Or.inl ((h.existsUnique_of_mem hB).unique hyy' rfl)
    · by_cases hne : y' = y
      · exact Or.inl hne
      · exact Or.inr (huniq y y' ⟨hyy', iff_of_false hne hB⟩)
  have hcont : Continuous τ := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : p y ∈ B
    · obtain ⟨e, e', hbs, hs, ht, hcomm, hB⟩ := (isDoubleBranchedCover_iff_sq.1 h).2 (p y) hy
      have hys : y ∈ e.source := by
        rw [hs]
        exact hbs
      have hsrc : ∀ z ∈ e.source, τ z ∈ e.source := by
        intro z hz
        rw [hs] at hz ⊢
        show p (τ z) ∈ e'.source
        rw [(hτ z).1]
        exact hz
      have hneg : ∀ z ∈ e.source, e (τ z) = (-(e z).1, (e z).2) := by
        intro z hz
        have h1 : ((e (τ z)).1 ^ 2, (e (τ z)).2) = ((e z).1 ^ 2, (e z).2) := by
          rw [← hcomm _ (hsrc z hz), ← hcomm z hz, (hτ z).1]
        have h2 : (e (τ z)).1 ^ 2 = (e z).1 ^ 2 := (Prod.mk.inj h1).1
        have h3 : (e (τ z)).2 = (e z).2 := (Prod.mk.inj h1).2
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h4 | h4
        · have h5 : τ z = z := e.injOn (hsrc z hz) hz (Prod.ext h4 h3)
          have h6 : p z ∈ B := (hτ z).2.1 h5
          have hz' : p z ∈ e'.source := by
            rw [hs] at hz
            exact hz
          have h7 : (e' (p z)).1 = 0 := (hB _ hz').1 h6
          rw [hcomm z hz] at h7
          have h8 : (e z).1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h7
          rw [h5]
          exact Prod.ext (by rw [h8, neg_zero]) rfl
        · exact Prod.ext h4 h3
      have hcont1 : ContinuousOn (fun z => e.symm (-(e z).1, (e z).2)) e.source := by
        have h1 : ContinuousOn (fun z => (-(e z).1, (e z).2)) e.source :=
          (continuous_fst.neg.prodMk continuous_snd).comp_continuousOn e.continuousOn
        refine e.continuousOn_symm.comp h1 fun z hz => ?_
        rw [← hneg z hz]
        exact e.map_source (hsrc z hz)
      have hcont2 : ContinuousOn τ e.source := by
        refine hcont1.congr fun z hz => ?_
        simp only
        rw [← hneg z hz, e.left_inv (hsrc z hz)]
      exact hcont2.continuousAt (e.open_source.mem_nhds hys)
    · obtain ⟨-, V, hxV, -, hpV, φ, hφ⟩ := h.1 (p y) hy
      have hswap : ∀ z : p ⁻¹' V,
          τ z.1 = (φ.symm ((φ z).1, Equiv.swap (0 : Fin 2) 1 (φ z).2)).1 := by
        intro z
        set z' := φ.symm ((φ z).1, Equiv.swap (0 : Fin 2) 1 (φ z).2) with hz'
        have h1 : p z'.1 = p z.1 := by
          rw [← hφ z', ← hφ z, hz', φ.apply_symm_apply]
        have h2 : z'.1 ≠ z.1 := by
          intro heq
          have h3 : z' = z := Subtype.ext heq
          have h4 := congrArg (fun w => (φ w).2) h3
          simp only [hz', φ.apply_symm_apply] at h4
          have h5 : ∀ i : Fin 2, Equiv.swap (0 : Fin 2) 1 i ≠ i := by decide
          exact h5 _ h4
        rcases hfib z.1 z'.1 h1 with h3 | h3
        · exact absurd h3 h2
        · exact h3.symm
      have hcont1 : ContinuousOn τ (p ⁻¹' V) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have h1 : (p ⁻¹' V).domRestrict τ = fun z : p ⁻¹' V =>
            (φ.symm ((φ z).1, Equiv.swap (0 : Fin 2) 1 (φ z).2)).1 := funext hswap
        rw [h1]
        have h2 : Continuous fun z : p ⁻¹' V => ((φ z).1, Equiv.swap (0 : Fin 2) 1 (φ z).2) :=
          (continuous_fst.comp φ.continuous).prodMk
            ((continuous_of_discreteTopology (f := Equiv.swap (0 : Fin 2) 1)).comp
              (continuous_snd.comp φ.continuous))
        exact continuous_subtype_val.comp (φ.symm.continuous.comp h2)
      exact hcont1.continuousAt (hpV.mem_nhds hxV)
  have hτinv : Function.Involutive τ := hinv
  refine ⟨{ toEquiv := hτinv.toPerm τ, continuous_toFun := hcont, continuous_invFun := hcont },
    hinv, fun y => (hτ y).1, fun y => (hτ y).2, fun y y' => ⟨hfib y y', ?_⟩⟩
  rintro (rfl | rfl)
  · rfl
  · exact (hτ y).1

/-- The covering space of a manifold is a manifold of the same kind: if every point of the base
has a neighbourhood homeomorphic to an open subset of a model space `H`, then so has every point
of the covering space.  With `IsDoubleBranchedCover.t2Space` and
`IsDoubleBranchedCover.compactSpace`, a double branched covering space of the 3-sphere is a
closed 3-manifold. -/
theorem IsDoubleBranchedCover.exists_chart {H : Type*} [TopologicalSpace H] [ChartedSpace H X]
    (h : IsDoubleBranchedCover p B) (y : M) : ∃ e : OpenPartialHomeomorph M H, y ∈ e.source := by
  by_cases hy : p y ∈ B
  · obtain ⟨e, e', hbs, hs, ht, hcomm, hB⟩ := (isDoubleBranchedCover_iff_sq.1 h).2 (p y) hy
    have hys : y ∈ e.source := by
      rw [hs]
      exact hbs
    have h0 : (e' (p y)).1 = 0 := (hB _ hbs).1 hy
    have h1 : ((e y).1 ^ 2, (e y).2) = e' (p y) := (hcomm y hys).symm
    have h2 : e y = e' (p y) := by
      have h3 : (e y).1 ^ 2 = 0 := by rw [← h0, ← h1]
      have h4 : (e y).1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h3
      rw [← h1]
      exact Prod.ext (by rw [h4]; norm_num) rfl
    refine ⟨e.trans (e'.symm.trans (chartAt H (p y))), ?_⟩
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
    refine ⟨hys, ?_, ?_⟩
    · show e y ∈ e'.symm.source
      rw [h2]
      exact e'.map_source hbs
    · show e'.symm (e y) ∈ (chartAt H (p y)).source
      rw [h2, e'.left_inv hbs]
      exact mem_chart_source H (p y)
  · obtain ⟨f, hyf, hpf⟩ := h.isCoveringMapOn.isLocalHomeomorphOn y hy
    refine ⟨f.trans (chartAt H (p y)), ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hyf, ?_⟩
    show f y ∈ (chartAt H (p y)).source
    rw [← hpf]
    exact mem_chart_source H (p y)

/-- A double branched covering space of the 3-sphere is a closed 3-manifold: it is compact,
Hausdorff, and every point of it has a neighbourhood homeomorphic to an open subset of `ℝ³`. -/
theorem IsDoubleBranchedCover.closedManifold_sphere {M : Type*} [TopologicalSpace M]
    {p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {B : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsDoubleBranchedCover p B) :
    CompactSpace M ∧ T2Space M ∧
      ∀ y : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), y ∈ e.source :=
  ⟨h.compactSpace, h.t2Space, h.exists_chart⟩

/-- The quotient by an involution is a double branched covering.  Let `τ` be a continuous
involution of a Hausdorff space `E` and `p : E → X` a quotient map whose fibres are the orbits
`{x, τ x}`.  If the fixed points of `τ` lie in the image of an open embedding `Φ : S¹ × ℂ → E`
that carries the half turn `(φ, z) ↦ (φ, -z)` to `τ`, then `p` is a double covering branched along
the image of the fixed points of `τ`. -/
theorem isDoubleBranchedCover_of_involution {E : Type*} [TopologicalSpace E] [T2Space E]
    {p : E → X} {τ : E → E} {Φ : Circle × ℂ → E} (hp : IsQuotientMap p) (hτ : Continuous τ)
    (hττ : ∀ x, τ (τ x) = x) (hfib : ∀ x y, p x = p y ↔ y = x ∨ y = τ x)
    (hΦ : IsOpenEmbedding Φ) (hΦτ : ∀ q : Circle × ℂ, τ (Φ q) = Φ (q.1, -q.2))
    (hfix : ∀ x, τ x = x → x ∈ range Φ) : IsDoubleBranchedCover p (p '' {x | τ x = x}) :=
  isDoubleBranchedCover_iff_sq.2
    ⟨fun _ hx => BranchedCover.isEvenlyCovered_of_involution hp hτ hττ hfib hx,
      fun _ hb => BranchedCover.exists_charts_sq_of_involution hp hτ hττ hfib hΦ hΦτ hfix hb⟩

end Properties

section Examples

/-- The model itself, which is the plane prototype times a line: with the plane in polar
coordinates, the map `((r, θ), t) ↦ ((r, 2θ), t)` of `ℂ × ℝ` is a double covering branched along
the axis. -/
theorem isDoubleBranchedCover_angleDoubling_axis :
    IsDoubleBranchedCover angleDoubling {q | q.1 = 0} := by
  refine ⟨fun x hx => BranchedCover.isEvenlyCovered_polarModel hx, fun b _ => ?_⟩
  refine ⟨OpenPartialHomeomorph.refl _, OpenPartialHomeomorph.refl _, by simp, by simp, by simp,
    fun y _ => rfl, fun x _ => Iff.rfl⟩

/-- The model map is the angle-doubling map `(r, θ) ↦ (r, 2θ)` of the plane, for every
determination `θ` of the angle, times the identity of the line. -/
theorem angleDoubling_polar {r : ℝ} (hr : 0 ≤ r) (θ t : ℝ) :
    angleDoubling (r * Complex.exp (θ * Complex.I), t) =
      (r * Complex.exp ((2 * θ : ℝ) * Complex.I), t) :=
  Prod.ext (BranchedCover.polarDouble_polar hr θ) rfl

/-- The squaring map `(z, t) ↦ (z², t)` is a double covering of `ℂ × ℝ` branched along the
axis. -/
theorem isDoubleBranchedCover_sq_axis :
    IsDoubleBranchedCover (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) {q | q.1 = 0} := by
  refine isDoubleBranchedCover_iff_sq.2
    ⟨fun x hx => BranchedCover.isEvenlyCovered_sqModel hx, fun b _ => ?_⟩
  refine ⟨OpenPartialHomeomorph.refl _, OpenPartialHomeomorph.refl _, by simp, by simp, by simp,
    fun y _ => rfl, fun x _ => Iff.rfl⟩

/-- The 3-sphere is a double covering of itself branched along the unknot: on the unit sphere of
`ℂ² = ℝ⁴` the map `(z₁, z₂) ↦ (z₁ √(1 + |z₂|²), z₂²)` is a double covering branched along the
unknot of the sphere, which is the great circle `z₂ = 0`. -/
theorem isDoubleBranchedCover_sphereSq_unknot :
    IsDoubleBranchedCover BranchedCover.sphereSq Knot.unknot.toSphere.carrier := by
  rw [Knot.OpenBook.carrier_unknot_toSphere]
  exact isDoubleBranchedCover_iff_sq.2 ⟨fun x hx => BranchedCover.isEvenlyCovered_sphereSq hx,
    fun b hb => BranchedCover.exists_charts_sphereSq hb⟩

/-- The lens space `L(3, 1)` is a double covering of the 3-sphere branched along a trefoil: there
is a map of `L(3, 1)` to the unit sphere of `ℝ⁴ = ℂ²`, with complex coordinates `x₀ + i x₁` and
`x₂ + i x₃`, that is a double covering branched along the torus knot
`t ↦ (e^{2it}, e^{-3it}) / √2` on the Clifford torus.  With `P = z conj w` and
`Q = z³ + conj w³` on the unit sphere of `ℂ²`, the map is induced by
`(z, w) ↦ (2 √|P| P, conj Q) / √(4 |P|³ + |Q|²)`. -/
theorem exists_isDoubleBranchedCover_lensSpace_trefoil :
    ∃ p : LensSpace 3 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsDoubleBranchedCover p
        {y | ∃ t : ℝ,
          ((y : EuclideanSpace ℝ (Fin 4)) 0 : ℂ) +
              ((y : EuclideanSpace ℝ (Fin 4)) 1 : ℂ) * Complex.I =
            Complex.exp (2 * t * Complex.I) / (Real.sqrt 2 : ℂ) ∧
          ((y : EuclideanSpace ℝ (Fin 4)) 2 : ℂ) +
              ((y : EuclideanSpace ℝ (Fin 4)) 3 : ℂ) * Complex.I =
            Complex.exp (-3 * t * Complex.I) / (Real.sqrt 2 : ℂ)} := by
  refine ⟨TrefoilCover.lensTrefoilMap, ?_⟩
  have hset : {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ t : ℝ,
      ((y : EuclideanSpace ℝ (Fin 4)) 0 : ℂ) +
          ((y : EuclideanSpace ℝ (Fin 4)) 1 : ℂ) * Complex.I =
        Complex.exp (2 * t * Complex.I) / (Real.sqrt 2 : ℂ) ∧
      ((y : EuclideanSpace ℝ (Fin 4)) 2 : ℂ) +
          ((y : EuclideanSpace ℝ (Fin 4)) 3 : ℂ) * Complex.I =
        Complex.exp (-3 * t * Complex.I) / (Real.sqrt 2 : ℂ)} =
      TrefoilCover.lensTrefoilMap '' {e | TrefoilCover.lensInvolution e = e} := by
    rw [TrefoilCover.image_lensTrefoilMap_fixed]
    ext y
    exact (BranchedCover.exists_sqrt_two_mul_sq_iff _ _).symm
  rw [hset]
  exact isDoubleBranchedCover_iff_sq.2
    ⟨fun _ hx => TrefoilCover.isEvenlyCovered_lensTrefoilMap hx,
      fun _ hb => TrefoilCover.exists_charts_sq_lensTrefoilMap hb⟩

/-- The solid torus `S¹ × ℂ` is a double covering of itself branched along its core circle
`S¹ × {0}`, by `(φ, z) ↦ (φ, z²)`. -/
theorem isDoubleBranchedCover_circle_prod_sq :
    IsDoubleBranchedCover (fun q : Circle × ℂ => (q.1, q.2 ^ 2)) {q | q.2 = 0} := by
  refine isDoubleBranchedCover_iff_sq.2
    ⟨fun x hx => BranchedCover.isEvenlyCovered_prod_sq hx, fun b _ => ?_⟩
  obtain ⟨a, ha⟩ := BranchedCover.exists_chart_circle b.1
  exact BranchedCover.exists_charts_prod_sq a ha

/-- The map of the solid torus that doubles the angle in the disc factor, in polar coordinates
`(φ, (r, θ)) ↦ (φ, (r, 2θ))`, that is `(φ, z) ↦ (φ, z² / |z|)` on `S¹ × ℂ`, is a double covering
branched along the core circle `S¹ × {0}`. -/
theorem isDoubleBranchedCover_circle_prod_polarDouble :
    IsDoubleBranchedCover (fun q : Circle × ℂ => (q.1, BranchedCover.polarDouble q.2))
      {q | q.2 = 0} := by
  have h := isDoubleBranchedCover_circle_prod_sq.comp_homeomorph
    ((Homeomorph.refl Circle).prodCongr BranchedCover.sqrtScale)
  have hfun : (fun q : Circle × ℂ => (q.1, BranchedCover.polarDouble q.2)) =
      (fun q : Circle × ℂ => (q.1, q.2 ^ 2)) ∘
        ((Homeomorph.refl Circle).prodCongr BranchedCover.sqrtScale) := by
    funext q
    simp [BranchedCover.polarDouble_eq_sq]
  rw [hfun]
  exact h

/-- The closed solid torus `S¹ × D²`, the part `|z| ≤ 1` of `S¹ × ℂ`, is a double covering of
itself branched along its core circle, by the map that doubles the angle in the disc factor,
`(φ, (r, θ)) ↦ (φ, (r, 2θ))`. -/
theorem isDoubleBranchedCover_closedSolidTorus :
    IsDoubleBranchedCover
      ({q : Circle × ℂ | ‖q.2‖ ≤ 1}.restrictPreimage
        (fun q : Circle × ℂ => (q.1, BranchedCover.polarDouble q.2)))
      (Subtype.val ⁻¹' {q : Circle × ℂ | q.2 = 0}) := by
  refine isDoubleBranchedCover_circle_prod_polarDouble.restrictPreimage _ fun q hq => ?_
  have hopen : IsOpen {q : Circle × ℂ | ‖q.2‖ < 1} := isOpen_lt (by fun_prop) continuous_const
  have hq' : q.2 = 0 := hq
  have hlt : q ∈ {q : Circle × ℂ | ‖q.2‖ < 1} := by
    change ‖q.2‖ < 1
    rw [hq']
    simp
  have hsub : {q : Circle × ℂ | ‖q.2‖ < 1} ⊆ {q : Circle × ℂ | ‖q.2‖ ≤ 1} :=
    fun q' (hq' : ‖q'.2‖ < 1) => le_of_lt hq'
  exact interior_maximal hsub hopen hlt

/-- The construction of the cyclic branched covering, for two sheets.  Let `N` be an open
neighbourhood of a set `K` in `X`.  A continuous map `p : M → X` that is a two-sheeted covering
away from `K` and that, over `N`, is the map `(φ, (r, θ)) ↦ (φ, (r, 2θ))` of the open solid torus
`S¹ × D²`, in coordinates `N ≅ S¹ × D²` and `p ⁻¹ N ≅ S¹ × D²` in which `K` is the core circle
`S¹ × {0}`, is a double covering branched along `K`. -/
theorem isDoubleBranchedCover_of_solidTorus {M X : Type*} [TopologicalSpace M]
    [TopologicalSpace X] {p : M → X} (hp : Continuous p) {K N : Set X} (hN : IsOpen N)
    (hcov : ∀ x ∉ K, IsEvenlyCovered p x (Fin 2))
    (g : N ≃ₜ {q : Circle × ℂ | ‖q.2‖ < 1}) (g' : p ⁻¹' N ≃ₜ {q : Circle × ℂ | ‖q.2‖ < 1})
    (hcomm : ∀ y : p ⁻¹' N, (g (N.restrictPreimage p y)).1 =
      ((g' y).1.1, BranchedCover.polarDouble (g' y).1.2))
    (hK : ∀ x : X, x ∈ K ↔ ∃ hx : x ∈ N, (g ⟨x, hx⟩).1.2 = 0) :
    IsDoubleBranchedCover p K := by
  refine isDoubleBranchedCover_of_exists_restrictPreimage hp hcov fun b hb => ?_
  obtain ⟨hbN, -⟩ := (hK b).1 hb
  refine ⟨N, hN, hbN, ?_⟩
  have hopen : IsOpen {q : Circle × ℂ | ‖q.2‖ < 1} := isOpen_lt (by fun_prop) continuous_const
  have hS : {q : Circle × ℂ | q.2 = 0} ⊆ interior {q : Circle × ℂ | ‖q.2‖ < 1} := by
    intro q hq
    rw [hopen.interior_eq]
    have hq' : q.2 = 0 := hq
    show ‖q.2‖ < 1
    rw [hq']
    simp
  have base := isDoubleBranchedCover_circle_prod_polarDouble.restrictPreimage _ hS
  have hpre : {q : Circle × ℂ | ‖q.2‖ < 1} =
      (fun q : Circle × ℂ => (q.1, BranchedCover.polarDouble q.2)) ⁻¹'
        {q : Circle × ℂ | ‖q.2‖ < 1} := by
    ext q
    simp [BranchedCover.norm_polarDouble]
  have h3 := (base.comp_homeomorph (g'.trans (Homeomorph.setCongr hpre))).homeomorph_comp g.symm
  have hfun : (g.symm ∘ ({q : Circle × ℂ | ‖q.2‖ < 1}.restrictPreimage
      (fun q : Circle × ℂ => (q.1, BranchedCover.polarDouble q.2))) ∘
        (g'.trans (Homeomorph.setCongr hpre))) = N.restrictPreimage p := by
    funext y
    apply g.injective
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
    exact Subtype.ext (hcomm y).symm
  have hset : g.symm '' (Subtype.val ⁻¹' {q : Circle × ℂ | q.2 = 0}) = Subtype.val ⁻¹' K := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine (hK _).2 ⟨(g.symm q).2, ?_⟩
      rw [Subtype.coe_eta, g.apply_symm_apply]
      exact hq
    · intro hx
      obtain ⟨hxN, hx0⟩ := (hK x.1).1 hx
      exact ⟨g x, hx0, g.symm_apply_apply x⟩
  rw [hfun, hset] at h3
  exact h3

/-- The closed unit disc, times a line: the part `|z| ≤ 1` of `ℂ × ℝ` is a double covering of
itself branched along the axis, by the map that doubles the angle in the disc,
`((r, θ), t) ↦ ((r, 2θ), t)`. -/
theorem isDoubleBranchedCover_closedDisc_prod :
    IsDoubleBranchedCover
      ({q : ℂ × ℝ | ‖q.1‖ ≤ 1}.restrictPreimage angleDoubling)
      (Subtype.val ⁻¹' {q : ℂ × ℝ | q.1 = 0}) := by
  refine isDoubleBranchedCover_angleDoubling_axis.restrictPreimage _ fun q hq => ?_
  have hopen : IsOpen {q : ℂ × ℝ | ‖q.1‖ < 1} := isOpen_lt (by fun_prop) continuous_const
  have hq' : q.1 = 0 := hq
  have hlt : q ∈ {q : ℂ × ℝ | ‖q.1‖ < 1} := by
    change ‖q.1‖ < 1
    rw [hq']
    simp
  have hsub : {q : ℂ × ℝ | ‖q.1‖ < 1} ⊆ {q : ℂ × ℝ | ‖q.1‖ ≤ 1} :=
    fun q' (hq' : ‖q'.1‖ < 1) => le_of_lt hq'
  exact interior_maximal hsub hopen hlt

/-- The preimage of the closed solid torus `|z| ≤ 1` under the angle-doubling map of `S¹ × ℂ` is
the closed solid torus itself. -/
theorem preimage_polarDouble_closedSolidTorus :
    (fun q : Circle × ℂ => (q.1, BranchedCover.polarDouble q.2)) ⁻¹' {q | ‖q.2‖ ≤ 1} =
      {q | ‖q.2‖ ≤ 1} := by
  ext q
  simp [BranchedCover.norm_polarDouble]

/-- Two copies of a space form a double covering of it with empty branch set. -/
theorem isDoubleBranchedCover_fst_empty (X : Type*) [TopologicalSpace X] :
    IsDoubleBranchedCover (Prod.fst : X × Fin 2 → X) ∅ := by
  refine ⟨fun x _ => ?_, fun b hb => absurd hb (notMem_empty b)⟩
  refine ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ.preimage continuous_fst,
    (Homeomorph.Set.univ (X × Fin 2)).trans
      ((Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl (Fin 2))), fun y => rfl⟩

/-- A map is a double covering with empty branch set exactly when it evenly covers every point
with two sheets. -/
theorem isDoubleBranchedCover_empty_iff {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    (p : M → X) : IsDoubleBranchedCover p ∅ ↔ ∀ x, IsEvenlyCovered p x (Fin 2) :=
  ⟨fun h x => h.1 x (notMem_empty x), fun h => ⟨fun x _ => h x, fun b hb =>
    absurd hb (notMem_empty b)⟩⟩

/-- The model map is not a double covering with empty branch set. -/
theorem not_isDoubleBranchedCover_angleDoubling_empty :
    ¬ IsDoubleBranchedCover angleDoubling ∅ := by
  intro h
  have h2 := h.natCard_fiber_of_notMem (x := ((0 : ℂ), (0 : ℝ))) (by simp)
  have : Unique (angleDoubling ⁻¹' {((0 : ℂ), (0 : ℝ))}) :=
    { default := ⟨(0, 0), (BranchedCover.polarModel_eq_axis_iff _ _).2 rfl⟩
      uniq := fun y => Subtype.ext ((BranchedCover.polarModel_eq_axis_iff y.1 0).1 y.2) }
  rw [Nat.card_unique] at h2
  omega

/-- The map `(z, t) ↦ (z⁴, t)`, which winds four times around the axis, is not a double covering
branched along the axis: the point `(1, 0)` has more than two preimages. -/
theorem not_isDoubleBranchedCover_pow_four_axis :
    ¬ IsDoubleBranchedCover (fun q : ℂ × ℝ => (q.1 ^ 4, q.2)) {q | q.1 = 0} := by
  intro h
  have h2 := h.natCard_fiber_of_notMem (x := ((1 : ℂ), (0 : ℝ))) (by simp)
  have hfin : Finite ((fun q : ℂ × ℝ => (q.1 ^ 4, q.2)) ⁻¹' {((1 : ℂ), (0 : ℝ))}) :=
    Nat.finite_of_card_ne_zero (by omega)
  have h3 : ({((1 : ℂ), (0 : ℝ)), (-1, 0), (Complex.I, 0)} : Set (ℂ × ℝ)) ⊆
      (fun q : ℂ × ℝ => (q.1 ^ 4, q.2)) ⁻¹' {((1 : ℂ), (0 : ℝ))} := by
    intro q hq
    rcases hq with rfl | rfl | rfl
    · simp
    · norm_num
    · simp [Complex.I_pow_four]
  have h4 : ({((1 : ℂ), (0 : ℝ)), (-1, 0), (Complex.I, 0)} : Set (ℂ × ℝ)).ncard = 3 := by
    refine Set.ncard_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩
    · intro h5
      have h6 := congrArg (fun q : ℂ × ℝ => q.1.re) h5
      norm_num at h6
    · intro h5
      have h6 := congrArg (fun q : ℂ × ℝ => q.1.re) h5
      norm_num at h6
    · intro h5
      have h6 := congrArg (fun q : ℂ × ℝ => q.1.re) h5
      norm_num at h6
  have h5 := Set.ncard_le_ncard h3 (Set.toFinite _)
  rw [h4, ← Nat.card_coe_set_eq, h2] at h5
  omega

/-- The identity map is not a double covering branched along the axis. -/
theorem not_isDoubleBranchedCover_id_axis :
    ¬ IsDoubleBranchedCover (id : ℂ × ℝ → ℂ × ℝ) {q | q.1 = 0} := by
  intro h
  have h2 := h.natCard_fiber_of_notMem (x := ((1 : ℂ), (0 : ℝ))) (by simp)
  have : Unique ((id : ℂ × ℝ → ℂ × ℝ) ⁻¹' {((1 : ℂ), (0 : ℝ))}) :=
    { default := ⟨(1, 0), rfl⟩
      uniq := fun y => Subtype.ext y.2 }
  rw [Nat.card_unique] at h2
  omega

/-- The identity map is not a double covering with empty branch set. -/
theorem not_isDoubleBranchedCover_id_empty :
    ¬ IsDoubleBranchedCover (id : ℂ × ℝ → ℂ × ℝ) ∅ := by
  intro h
  have h2 := h.natCard_fiber_of_notMem (x := ((1 : ℂ), (0 : ℝ))) (by simp)
  have : Unique ((id : ℂ × ℝ → ℂ × ℝ) ⁻¹' {((1 : ℂ), (0 : ℝ))}) :=
    { default := ⟨(1, 0), rfl⟩
      uniq := fun y => Subtype.ext y.2 }
  rw [Nat.card_unique] at h2
  omega

end Examples

end Manifold3
