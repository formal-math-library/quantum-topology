/-
Surfaces in an open and closed piece of a space.
-/
import Canon.Manifold3.Haken
import Canon.Lemmas.Manifold3.BoundaryIncompressible
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.Transport
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.FlatChart

/-!
# Surfaces in an open and closed piece

Let `f : M → N` be an open embedding with closed range, for instance the inclusion of a connected
component of a manifold `N` or of a piece of a disjoint union, and let `S` be a subset of `M`.
A connected set that meets the range of `f` lies in it, so discs, balls, bicollars, paths and
homotopies that start on `f '' S` stay in the piece.  Hence `S` is a surface of `M` of one of the
kinds below exactly when `f '' S` is such a surface of `N`.

## Main statements

* `Manifold3.exists_continuous_lift_of_isOpenEmbedding`,
  `Manifold3.exists_continuous_lift_prod_of_isOpenEmbedding`,
  `Manifold3.exists_continuous_leftInverse_of_isOpenEmbedding`: maps into the piece.
* `TopManifold.IsProperSubmanifold.image_of_isOpenEmbedding`,
  `TopManifold.IsProperSubmanifold.of_image_of_isOpenEmbedding`: proper submanifolds.
* `Manifold3.IsTwoSided.image_of_isOpenEmbedding`,
  `Manifold3.IsTwoSided.of_image_of_isOpenEmbedding`: bicollars.
* `Manifold3.IsBoundaryParallel.image_of_isOpenEmbedding`,
  `Manifold3.IsBoundaryParallel.of_image_of_isOpenEmbedding`: product regions leading into the
  boundary.
* `Manifold3.IsIsotopicIntoBoundary.image_of_isOpenEmbedding`,
  `Manifold3.IsIsotopicIntoBoundary.of_image_of_isOpenEmbedding`: isotopies into the boundary.
* `Manifold3.IsLoopIncompressible.image_of_isOpenEmbedding`,
  `Manifold3.IsLoopIncompressible.of_image_of_isEmbedding`,
  `Manifold3.IsIncompressible.image_of_isOpenEmbedding`,
  `Manifold3.IsIncompressible.of_image_of_isOpenEmbedding`: incompressibility.
* `Manifold3.IsBoundaryIncompressible.image_of_isOpenEmbedding`,
  `Manifold3.IsBoundaryIncompressible.of_image_of_isOpenEmbedding`: boundary-incompressibility.
* `Manifold3.IsSufficientlyLarge.IsWitness.image_of_isOpenEmbedding`,
  `Manifold3.IsSufficientlyLarge.IsWitness.of_image_of_isOpenEmbedding`: the surfaces that make
  a space sufficiently large.
* `Manifold3.IsIrreducible.of_isOpenEmbedding_of_isClosed_range`: an open and closed piece of an
  irreducible space is irreducible.
* `TopManifold.boundary_sum_eq_empty`: a disjoint union of spaces without boundary points has
  none.
-/

open Set Topology

namespace TopManifold

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {f : M → N}

/-- A chart of `N` at `f x` that flattens `f '' S` onto a slice `P` of its target restricts along
the open embedding `f` to a chart of `M` at `x` that flattens `S` onto the slice `P` of its
target. -/
theorem exists_chart_of_image_of_isOpenEmbedding (hf : IsOpenEmbedding f) {H : Type*}
    [TopologicalSpace H] (Φ : OpenPartialHomeomorph N H) {S : Set M} {x : M}
    (hx : f x ∈ Φ.source) {P : Set H} (hΦ : Φ '' (Φ.source ∩ f '' S) = Φ.target ∩ P) :
    ∃ Φ' : OpenPartialHomeomorph M H, x ∈ Φ'.source ∧ Φ' x = Φ (f x) ∧
      Φ' '' (Φ'.source ∩ S) = Φ'.target ∩ P := by
  have : Nonempty M := ⟨x⟩
  have hsource : ∀ z, z ∈ ((hf.toOpenPartialHomeomorph f).trans Φ).source ↔ f z ∈ Φ.source :=
    fun z => by simp
  refine ⟨(hf.toOpenPartialHomeomorph f).trans Φ, (hsource x).2 hx, rfl, ?_⟩
  ext y
  constructor
  · rintro ⟨z, ⟨hz, hzS⟩, rfl⟩
    refine ⟨((hf.toOpenPartialHomeomorph f).trans Φ).map_source hz, ?_⟩
    have hmem : Φ (f z) ∈ Φ.target ∩ P :=
      hΦ ▸ mem_image_of_mem Φ ⟨(hsource z).1 hz, mem_image_of_mem f hzS⟩
    exact hmem.2
  · rintro ⟨hy, hyP⟩
    set w := ((hf.toOpenPartialHomeomorph f).trans Φ).symm y with hw
    have hws : w ∈ ((hf.toOpenPartialHomeomorph f).trans Φ).source :=
      ((hf.toOpenPartialHomeomorph f).trans Φ).map_target hy
    have hwy : Φ (f w) = y := ((hf.toOpenPartialHomeomorph f).trans Φ).right_inv hy
    have hfw : f w ∈ Φ.source := (hsource w).1 hws
    have hmem : y ∈ Φ '' (Φ.source ∩ f '' S) := by
      rw [hΦ, ← hwy]
      exact ⟨Φ.map_source hfw, hwy ▸ hyP⟩
    obtain ⟨q, ⟨hq, hqS⟩, hqy⟩ := hmem
    have hqw : q = f w := Φ.injOn hq hfw (hqy.trans hwy.symm)
    exact ⟨w, ⟨hws, (hf.injective.mem_set_image).1 (hqw ▸ hqS)⟩, hwy⟩

/-- A flat chart of the image of a set under an open embedding, at an image point, gives a flat
chart of the set. -/
theorem HasFlatChartAt.of_image_of_isOpenEmbedding {n k : ℕ} (hf : IsOpenEmbedding f)
    {S : Set M} {x : M} (h : HasFlatChartAt n k (f '' S) (f x)) : HasFlatChartAt n k S x := by
  obtain ⟨Φ, hx, hΦ⟩ := h
  obtain ⟨Φ', hx', -, hΦ'⟩ := exists_chart_of_image_of_isOpenEmbedding hf Φ hx hΦ
  exact ⟨Φ', hx', hΦ'⟩

/-- A boundary chart of the image of a set under an open embedding, at an image point, gives a
boundary chart of the set. -/
theorem HasBoundaryChartAt.of_image_of_isOpenEmbedding {n k : ℕ} [NeZero n]
    (hf : IsOpenEmbedding f) {S : Set M} {x : M} (h : HasBoundaryChartAt n k (f '' S) (f x)) :
    HasBoundaryChartAt n k S x := by
  obtain ⟨hk, Φ, hx, h0, hΦ⟩ := h
  obtain ⟨Φ', hx', hval, hΦ'⟩ := exists_chart_of_image_of_isOpenEmbedding hf Φ hx hΦ
  exact ⟨hk, Φ', hx', by rw [hval]; exact h0, hΦ'⟩

/-- A subset whose image under an open embedding is a proper submanifold is a proper
submanifold. -/
theorem IsProperSubmanifold.of_image_of_isOpenEmbedding {n k : ℕ} [NeZero n] {S : Set M}
    (h : IsProperSubmanifold n k (f '' S)) (hf : IsOpenEmbedding f) :
    IsProperSubmanifold n k S := by
  refine ⟨h.1, ?_, fun x hx => ?_⟩
  · have hpre : f ⁻¹' (f '' S) = S := hf.injective.preimage_image S
    exact hpre ▸ h.2.1.preimage hf.continuous
  · exact (h.2.2 (f x) (mem_image_of_mem f hx)).imp
      (HasFlatChartAt.of_image_of_isOpenEmbedding hf)
      (HasBoundaryChartAt.of_image_of_isOpenEmbedding hf)

end TopManifold

namespace Manifold3

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {f : M → N}

/-! ### Maps into the piece -/

/-- A continuous map from a preconnected space which meets the range of an open embedding `f`
with closed range factors through `f`. -/
theorem exists_continuous_lift_of_isOpenEmbedding {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (hf : IsOpenEmbedding f) (hc : IsClosed (range f)) {b : X → N}
    (hb : Continuous b) {x₀ : X} (hx₀ : b x₀ ∈ range f) :
    ∃ b' : X → M, Continuous b' ∧ ∀ x, f (b' x) = b x := by
  have hclopen : IsClopen (b ⁻¹' range f) := ⟨hc.preimage hb, hf.isOpen_range.preimage hb⟩
  have huniv : b ⁻¹' range f = univ := hclopen.eq_univ ⟨x₀, hx₀⟩
  have hmem : ∀ x, b x ∈ range f := fun x => by
    have hx : x ∈ b ⁻¹' range f := huniv ▸ mem_univ x
    exact hx
  refine ⟨fun x => hf.isEmbedding.toHomeomorph.symm ⟨b x, hmem x⟩,
    hf.isEmbedding.toHomeomorph.symm.continuous.comp (hb.subtype_mk hmem), fun x => ?_⟩
  exact congrArg Subtype.val (hf.isEmbedding.toHomeomorph.apply_symm_apply ⟨b x, hmem x⟩)

/-- A continuous map `b` from a product `X × T` with `T` preconnected, which maps one level
`X × {t₀}` into the range of an open embedding `f` with closed range, factors through `f`: each
fibre `{x} × T` is connected and meets the range. -/
theorem exists_continuous_lift_prod_of_isOpenEmbedding {X T : Type*} [TopologicalSpace X]
    [TopologicalSpace T] [PreconnectedSpace T] (hf : IsOpenEmbedding f) (hc : IsClosed (range f))
    {b : X × T → N} (hb : Continuous b) {t₀ : T} (h₀ : ∀ x, b (x, t₀) ∈ range f) :
    ∃ b' : X × T → M, Continuous b' ∧ ∀ p, f (b' p) = b p := by
  have hclopen : IsClopen (b ⁻¹' range f) := ⟨hc.preimage hb, hf.isOpen_range.preimage hb⟩
  have hmem : ∀ p, b p ∈ range f := by
    intro p
    have hconn : IsPreconnected (range fun t : T => (p.1, t)) :=
      isPreconnected_range (by fun_prop)
    exact hconn.subset_isClopen hclopen ⟨(p.1, t₀), mem_range_self _, h₀ p.1⟩
      (mem_range_self p.2)
  exact ⟨fun p => hf.isEmbedding.toHomeomorph.symm ⟨b p, hmem p⟩,
    hf.isEmbedding.toHomeomorph.symm.continuous.comp (hb.subtype_mk hmem), fun p =>
    congrArg Subtype.val (hf.isEmbedding.toHomeomorph.apply_symm_apply ⟨b p, hmem p⟩)⟩

/-- An open embedding with closed range of a nonempty space has a continuous left inverse: the
inverse of `f` on its range and a constant elsewhere. -/
theorem exists_continuous_leftInverse_of_isOpenEmbedding [Nonempty M] (hf : IsOpenEmbedding f)
    (hc : IsClosed (range f)) : ∃ r : N → M, Continuous r ∧ ∀ x, r (f x) = x := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have htarget : (hf.toOpenPartialHomeomorph f).target = range f := by simp
  refine ⟨fun n => if n ∈ range f then (hf.toOpenPartialHomeomorph f).symm n else x₀,
    continuous_iff_continuousAt.2 fun n => ?_, fun x => ?_⟩
  · by_cases hn : n ∈ range f
    · refine ((hf.toOpenPartialHomeomorph f).continuousAt_symm (htarget ▸ hn)).congr ?_
      filter_upwards [hf.isOpen_range.mem_nhds hn] with y hy
      exact (if_pos hy).symm
    · refine (continuousAt_const (y := x₀)).congr ?_
      filter_upwards [hc.isOpen_compl.mem_nhds hn] with y hy
      exact (if_neg hy).symm
  · show (if f x ∈ range f then (hf.toOpenPartialHomeomorph f).symm (f x) else x₀) = x
    rw [if_pos (mem_range_self x), hf.toOpenPartialHomeomorph_left_inv]

/-- The point of `S` that an embedding `f` sends to a given point of `f '' S`. -/
theorem apply_homeomorphImage_symm (hf : IsEmbedding f) (S : Set M) (s : ↥(f '' S)) :
    f ((hf.homeomorphImage S).symm s : M) = s :=
  congrArg Subtype.val ((hf.homeomorphImage S).apply_symm_apply s)

/-! ### Proper submanifolds and bicollars -/

/-- The image of a proper submanifold under an open embedding with closed range is a proper
submanifold. -/
theorem _root_.TopManifold.IsProperSubmanifold.image_of_isOpenEmbedding {n k : ℕ} [NeZero n]
    {S : Set M} (h : TopManifold.IsProperSubmanifold n k S) (hf : IsOpenEmbedding f)
    (hc : IsClosed (range f)) : TopManifold.IsProperSubmanifold n k (f '' S) := by
  refine ⟨h.1, (IsClosedEmbedding.mk hf.isEmbedding hc).isClosedMap _ h.2.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hpre : f ⁻¹' (f '' S) = S := hf.injective.preimage_image S
  rcases h.2.2 x hx with h1 | h1
  · exact Or.inl (TopManifold.HasFlatChartAt.of_isOpenEmbedding hf (by rwa [hpre]))
  · exact Or.inr (TopManifold.HasBoundaryChartAt.of_isOpenEmbedding hf (by rwa [hpre]))

/-- The image under an open embedding `f` of a subset with a bicollar neighbourhood relative to
`B` has a bicollar neighbourhood relative to every subset whose preimage under `f` is `B`. -/
theorem IsTwoSidedRel.image_of_isOpenEmbedding {B S : Set M} (h : IsTwoSidedRel B S)
    (hf : IsOpenEmbedding f) {B' : Set N} (hB' : f ⁻¹' B' = B) : IsTwoSidedRel B' (f '' S) := by
  obtain ⟨b, hb, hb0, hnhds, hB⟩ := h
  have hφ : ∀ s : ↥(f '' S), f ((hf.isEmbedding.homeomorphImage S).symm s : M) = s := fun s =>
    congrArg Subtype.val ((hf.isEmbedding.homeomorphImage S).apply_symm_apply s)
  have hrange : range (fun p : ↥(f '' S) × Icc (-1 : ℝ) 1 =>
      f (b ((hf.isEmbedding.homeomorphImage S).symm p.1, p.2))) = f '' range b := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, mem_range_self _, rfl⟩
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      refine ⟨(hf.isEmbedding.homeomorphImage S q.1, q.2), ?_⟩
      show f (b ((hf.isEmbedding.homeomorphImage S).symm (hf.isEmbedding.homeomorphImage S q.1),
        q.2)) = f (b q)
      rw [Homeomorph.symm_apply_apply]
  refine ⟨fun p => f (b ((hf.isEmbedding.homeomorphImage S).symm p.1, p.2)),
    hf.isEmbedding.comp
      (hb.comp ((hf.isEmbedding.homeomorphImage S).symm.isEmbedding.prodMap IsEmbedding.id)),
    fun s t ht => ?_, ?_, ?_⟩
  · change f (b ((hf.isEmbedding.homeomorphImage S).symm s, t)) = s
    rw [hb0 _ t ht]
    exact hφ s
  · rw [hrange]
    obtain ⟨U, hU, hSU, hUb⟩ := mem_nhdsSet_iff_exists.1 hnhds
    exact mem_nhdsSet_iff_exists.2 ⟨f '' U, hf.isOpenMap U hU, image_mono hSU, image_mono hUb⟩
  · rw [hrange]
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hpB : (((hf.isEmbedding.homeomorphImage S).symm p.1 : S) : M) ∈ B := by
        rw [← hB']
        show f ((hf.isEmbedding.homeomorphImage S).symm p.1 : M) ∈ B'
        rw [hφ]
        exact hp
      have hmem : b ((hf.isEmbedding.homeomorphImage S).symm p.1, p.2) ∈ range b ∩ B := by
        rw [← hB]
        exact ⟨_, hpB, rfl⟩
      have hmem' : b ((hf.isEmbedding.homeomorphImage S).symm p.1, p.2) ∈ f ⁻¹' B' :=
        hB' ▸ hmem.2
      exact ⟨⟨_, hmem.1, rfl⟩, hmem'⟩
    · rintro ⟨⟨x, hx, rfl⟩, hxB'⟩
      have hxB : x ∈ B := by
        rw [← hB']
        exact hxB'
      have hmem : x ∈ b '' {q | (q.1 : M) ∈ B} := by
        rw [hB]
        exact ⟨hx, hxB⟩
      obtain ⟨q, hq, rfl⟩ := hmem
      have hq' : (q.1 : M) ∈ f ⁻¹' B' := hB' ▸ hq
      refine ⟨(hf.isEmbedding.homeomorphImage S q.1, q.2), hq', ?_⟩
      show f (b ((hf.isEmbedding.homeomorphImage S).symm (hf.isEmbedding.homeomorphImage S q.1),
        q.2)) = f (b q)
      rw [Homeomorph.symm_apply_apply]

/-- The image of a two-sided subset under an open embedding is two-sided: an open embedding
preserves and reflects boundary points. -/
theorem IsTwoSided.image_of_isOpenEmbedding {S : Set M} (h : IsTwoSided S)
    (hf : IsOpenEmbedding f) : IsTwoSided (f '' S) :=
  IsTwoSidedRel.image_of_isOpenEmbedding h hf
    (Set.ext fun x => TopManifold.mem_boundary_iff_of_isOpenEmbedding hf x)

/-- A subset whose image under an open embedding `f` with closed range has a bicollar
neighbourhood relative to `B'` has a bicollar neighbourhood relative to the preimage of `B'`:
each fibre of the bicollar is connected and meets the range of `f`, so the bicollar lies in the
range. -/
theorem IsTwoSidedRel.of_image_of_isOpenEmbedding {B S : Set M} {B' : Set N}
    (h : IsTwoSidedRel B' (f '' S)) (hf : IsOpenEmbedding f) (hc : IsClosed (range f))
    (hB' : f ⁻¹' B' = B) : IsTwoSidedRel B S := by
  obtain ⟨b, hb, hb0, hnhds, hB⟩ := h
  have hIcc : PreconnectedSpace (Icc (-1 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  obtain ⟨g, hg, hlift⟩ := exists_continuous_lift_prod_of_isOpenEmbedding hf hc hb.continuous
    (t₀ := ⟨0, by norm_num⟩) fun s => by
      rw [hb0 s ⟨0, by norm_num⟩ rfl]
      exact image_subset_range f S s.2
  have hφ : ∀ s : S, ((hf.isEmbedding.homeomorphImage S s : ↥(f '' S)) : N) = f s := fun _ => rfl
  have hcomp : (f ∘ fun p : S × Icc (-1 : ℝ) 1 => g (hf.isEmbedding.homeomorphImage S p.1, p.2)) =
      b ∘ Prod.map (hf.isEmbedding.homeomorphImage S) id := funext fun p => hlift _
  refine ⟨fun p => g (hf.isEmbedding.homeomorphImage S p.1, p.2),
    IsEmbedding.of_comp (hg.comp (by fun_prop)) hf.continuous ?_, fun x t ht => ?_, ?_, ?_⟩
  · rw [hcomp]
    exact hb.comp ((hf.isEmbedding.homeomorphImage S).isEmbedding.prodMap IsEmbedding.id)
  · apply hf.injective
    rw [hlift, hb0 _ t ht]
    exact hφ x
  · obtain ⟨U, hU, hSU, hUb⟩ := mem_nhdsSet_iff_exists.1 hnhds
    refine mem_nhdsSet_iff_exists.2 ⟨f ⁻¹' U, hU.preimage hf.continuous,
      fun s hs => hSU (mem_image_of_mem f hs), fun x hx => ?_⟩
    obtain ⟨q, hq⟩ := hUb hx
    refine ⟨((hf.isEmbedding.homeomorphImage S).symm q.1, q.2), hf.injective ?_⟩
    show f (g (hf.isEmbedding.homeomorphImage S ((hf.isEmbedding.homeomorphImage S).symm q.1),
      q.2)) = f x
    rw [hlift, Homeomorph.apply_symm_apply]
    exact hq
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨mem_range_self p, ?_⟩
      rw [← hB']
      show f (g (hf.isEmbedding.homeomorphImage S p.1, p.2)) ∈ B'
      rw [hlift]
      have hp' : ((hf.isEmbedding.homeomorphImage S p.1 : ↥(f '' S)) : N) ∈ B' := by
        rw [hφ]
        have hp1 : (p.1 : M) ∈ f ⁻¹' B' := hB' ▸ hp
        exact hp1
      have hmem' : b (hf.isEmbedding.homeomorphImage S p.1, p.2) ∈ range b ∩ B' :=
        hB ▸ mem_image_of_mem b hp'
      exact hmem'.2
    · rintro ⟨⟨p, rfl⟩, hxB⟩
      refine ⟨p, ?_, rfl⟩
      have hxB' : f (g (hf.isEmbedding.homeomorphImage S p.1, p.2)) ∈ B' := by
        have hx1 := hB' ▸ hxB
        exact hx1
      rw [hlift] at hxB'
      have hmem' : b (hf.isEmbedding.homeomorphImage S p.1, p.2) ∈
          b '' {q | (q.1 : N) ∈ B'} := by
        rw [hB]
        exact ⟨mem_range_self _, hxB'⟩
      obtain ⟨q, hq, hqb⟩ := hmem'
      have hqp := hb.injective hqb
      have hq1 : ((hf.isEmbedding.homeomorphImage S p.1 : ↥(f '' S)) : N) ∈ B' := by
        have hq' : (q.1 : N) ∈ B' := hq
        rw [hqp] at hq'
        exact hq'
      rw [hφ] at hq1
      show (p.1 : M) ∈ B
      rw [← hB']
      exact hq1

/-- A subset whose image under an open embedding with closed range is two-sided is two-sided:
an open embedding preserves and reflects boundary points. -/
theorem IsTwoSided.of_image_of_isOpenEmbedding {S : Set M} (h : IsTwoSided (f '' S))
    (hf : IsOpenEmbedding f) (hc : IsClosed (range f)) : IsTwoSided S :=
  IsTwoSidedRel.of_image_of_isOpenEmbedding h hf hc
    (Set.ext fun x => TopManifold.mem_boundary_iff_of_isOpenEmbedding hf x)

/-! ### Product regions leading into the boundary -/

/-- The image under an open embedding `f` of a subset parallel into `B` is parallel into every
subset whose preimage under `f` is `B`. -/
theorem IsBoundaryParallelRel.image_of_isOpenEmbedding {B S : Set M} {B' : Set N}
    (h : IsBoundaryParallelRel B S) (hf : IsOpenEmbedding f) (hB' : f ⁻¹' B' = B) :
    IsBoundaryParallelRel B' (f '' S) := by
  obtain ⟨b, hb, hb0, hb1, hside⟩ := h
  have hB : ∀ x, x ∈ B ↔ f x ∈ B' := fun x => by rw [← hB']; rfl
  refine ⟨fun p => f (b ((hf.isEmbedding.homeomorphImage S).symm p.1, p.2)),
    hf.isEmbedding.comp
      (hb.comp ((hf.isEmbedding.homeomorphImage S).symm.isEmbedding.prodMap IsEmbedding.id)),
    fun s => ?_, fun s => (hB _).1 (hb1 _), fun s hs t => (hB _).1 (hside _ ((hB _).2 ?_) t)⟩
  · show f (b ((hf.isEmbedding.homeomorphImage S).symm s, 0)) = s
    rw [hb0]
    exact apply_homeomorphImage_symm hf.isEmbedding S s
  · rw [apply_homeomorphImage_symm hf.isEmbedding S s]
    exact hs

/-- The image of a boundary-parallel subset under an open embedding is boundary-parallel. -/
theorem IsBoundaryParallel.image_of_isOpenEmbedding {S : Set M} (h : IsBoundaryParallel S)
    (hf : IsOpenEmbedding f) : IsBoundaryParallel (f '' S) :=
  IsBoundaryParallelRel.image_of_isOpenEmbedding h hf
    (Set.ext fun x => TopManifold.mem_boundary_iff_of_isOpenEmbedding hf x)

/-- A subset whose image under an open embedding `f` with closed range is parallel into `B'` is
parallel into the preimage of `B'`: each fibre of the product region is connected and meets the
range of `f`. -/
theorem IsBoundaryParallelRel.of_image_of_isOpenEmbedding {B S : Set M} {B' : Set N}
    (h : IsBoundaryParallelRel B' (f '' S)) (hf : IsOpenEmbedding f) (hc : IsClosed (range f))
    (hB' : f ⁻¹' B' = B) : IsBoundaryParallelRel B S := by
  obtain ⟨b, hb, hb0, hb1, hside⟩ := h
  have hB : ∀ x, x ∈ B ↔ f x ∈ B' := fun x => by rw [← hB']; rfl
  obtain ⟨g, hg, hlift⟩ := exists_continuous_lift_prod_of_isOpenEmbedding hf hc hb.continuous
    (t₀ := (0 : unitInterval)) fun s => by
      rw [hb0 s]
      exact image_subset_range f S s.2
  have hcomp : (f ∘ fun p : S × unitInterval => g (hf.isEmbedding.homeomorphImage S p.1, p.2)) =
      b ∘ Prod.map (hf.isEmbedding.homeomorphImage S) id := funext fun p => hlift _
  refine ⟨fun p => g (hf.isEmbedding.homeomorphImage S p.1, p.2),
    IsEmbedding.of_comp (hg.comp (by fun_prop)) hf.continuous ?_, fun s => hf.injective ?_,
    fun s => (hB _).2 ?_, fun s hs t => (hB _).2 ?_⟩
  · rw [hcomp]
    exact hb.comp ((hf.isEmbedding.homeomorphImage S).isEmbedding.prodMap IsEmbedding.id)
  · rw [hlift, hb0]
    rfl
  · rw [hlift]
    exact hb1 _
  · rw [hlift]
    exact hside _ ((hB _).1 hs) t

/-- A subset whose image under an open embedding with closed range is boundary-parallel is
boundary-parallel. -/
theorem IsBoundaryParallel.of_image_of_isOpenEmbedding {S : Set M}
    (h : IsBoundaryParallel (f '' S)) (hf : IsOpenEmbedding f) (hc : IsClosed (range f)) :
    IsBoundaryParallel S :=
  IsBoundaryParallelRel.of_image_of_isOpenEmbedding h hf hc
    (Set.ext fun x => TopManifold.mem_boundary_iff_of_isOpenEmbedding hf x)

/-! ### Isotopies into the boundary -/

/-- The image under an open embedding of a subset that is isotopic into the boundary is isotopic
into the boundary: an open embedding preserves boundary points. -/
theorem IsIsotopicIntoBoundary.image_of_isOpenEmbedding {S : Set M}
    (h : IsIsotopicIntoBoundary S) (hf : IsOpenEmbedding f) : IsIsotopicIntoBoundary (f '' S) := by
  obtain ⟨b, hb, hemb, hb0, hb1, hside⟩ := h
  refine ⟨fun p => f (b ((hf.isEmbedding.homeomorphImage S).symm p.1, p.2)),
    hf.continuous.comp (hb.comp (by fun_prop)),
    fun t => hf.isEmbedding.comp
      ((hemb t).comp (hf.isEmbedding.homeomorphImage S).symm.isEmbedding),
    fun s => ?_, fun s => (TopManifold.mem_boundary_iff_of_isOpenEmbedding hf _).2 (hb1 _),
    fun s hs t => (TopManifold.mem_boundary_iff_of_isOpenEmbedding hf _).2 (hside _ ?_ t)⟩
  · show f (b ((hf.isEmbedding.homeomorphImage S).symm s, 0)) = s
    rw [hb0]
    exact apply_homeomorphImage_symm hf.isEmbedding S s
  · exact (TopManifold.mem_boundary_iff_of_isOpenEmbedding
      (hf.isEmbedding.homeomorphImage S).symm.isOpenEmbedding s).2 hs

/-- A subset whose image under an open embedding `f` with closed range is isotopic into the
boundary is isotopic into the boundary: each track of the isotopy is connected and starts in the
range of `f`. -/
theorem IsIsotopicIntoBoundary.of_image_of_isOpenEmbedding {S : Set M}
    (h : IsIsotopicIntoBoundary (f '' S)) (hf : IsOpenEmbedding f) (hc : IsClosed (range f)) :
    IsIsotopicIntoBoundary S := by
  obtain ⟨b, hb, hemb, hb0, hb1, hside⟩ := h
  obtain ⟨g, hg, hlift⟩ := exists_continuous_lift_prod_of_isOpenEmbedding hf hc hb
    (t₀ := (0 : unitInterval)) fun s => by
      rw [hb0 s]
      exact image_subset_range f S s.2
  refine ⟨fun p => g (hf.isEmbedding.homeomorphImage S p.1, p.2), hg.comp (by fun_prop),
    fun t => IsEmbedding.of_comp
      (hg.comp ((hf.isEmbedding.homeomorphImage S).continuous.prodMk continuous_const))
      hf.continuous ?_,
    fun s => hf.injective ?_,
    fun s => (TopManifold.mem_boundary_iff_of_isOpenEmbedding hf _).1 ?_,
    fun s hs t => (TopManifold.mem_boundary_iff_of_isOpenEmbedding hf _).1 ?_⟩
  · have hcomp : (f ∘ fun s : S => g (hf.isEmbedding.homeomorphImage S s, t)) =
        (fun s' : ↥(f '' S) => b (s', t)) ∘ hf.isEmbedding.homeomorphImage S :=
      funext fun s => hlift _
    rw [hcomp]
    exact (hemb t).comp (hf.isEmbedding.homeomorphImage S).isEmbedding
  · rw [hlift, hb0]
    rfl
  · rw [hlift]
    exact hb1 _
  · rw [hlift]
    exact hside _ ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
      (hf.isEmbedding.homeomorphImage S).isOpenEmbedding s).2 hs) t

/-! ### Incompressibility -/

/-- The image under an open embedding with closed range of a subset that satisfies the loop
condition of incompressibility satisfies it: a disc with boundary on the image stays in the
range, and the disc that its boundary circle bounds in the subset is carried along. -/
theorem IsLoopIncompressible.image_of_isOpenEmbedding {S : Set M} (h : IsLoopIncompressible S)
    (hf : IsOpenEmbedding f) (hc : IsClosed (range f)) : IsLoopIncompressible (f '' S) := by
  intro d hd hdS
  have hconn : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall 0 1).isPreconnected
  have h1 : (⟨1, by simp⟩ : Metric.closedBall (0 : ℂ) 1) ∈ d ⁻¹' (f '' S) := by
    rw [hdS]
    simp
  obtain ⟨d', hd'c, hd'⟩ := exists_continuous_lift_of_isOpenEmbedding hf hc hd.continuous
    (image_subset_range f S h1)
  have hfd : f ∘ d' = d := funext hd'
  have hd'S : d' ⁻¹' S = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    rw [← hdS]
    ext z
    rw [mem_preimage, mem_preimage, ← hd' z, hf.injective.mem_set_image]
  rw [← hfd, image_comp]
  exact (Transport.boundsDisk_preimage_image_iff hf.isEmbedding S _).2
    (h d' (IsEmbedding.of_comp hd'c hf.continuous (by rwa [hfd])) hd'S)

/-- A subset whose image under an embedding satisfies the loop condition of incompressibility
satisfies it: a disc of the source is a disc of the target. -/
theorem IsLoopIncompressible.of_image_of_isEmbedding {S : Set M}
    (h : IsLoopIncompressible (f '' S)) (hf : IsEmbedding f) : IsLoopIncompressible S := by
  intro d hd hdS
  have h1 : (f ∘ d) ⁻¹' (f '' S) = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    rw [preimage_comp, hf.injective.preimage_image, hdS]
  have h2 := h (f ∘ d) (hf.comp hd) h1
  rw [image_comp] at h2
  exact (Transport.boundsDisk_preimage_image_iff hf S _).1 h2

/-- The image of a surface in a 3-manifold under an open embedding with closed range into a
3-manifold is a surface in it, with its boundary in the boundary. -/
theorem IsSurfaceIn.image_of_isOpenEmbedding {S : Set M} (h : IsSurfaceIn S)
    (hf : IsOpenEmbedding f) (hc : IsClosed (range f))
    (hN : TopManifold.IsTopologicalManifold 3 N) : IsSurfaceIn (f '' S) := by
  refine ⟨hN, h.2.1.of_homeomorph (hf.isEmbedding.homeomorphImage S), fun y hy => ?_,
    (IsClosedEmbedding.mk hf.isEmbedding hc).isClosedMap _ h.isClosed⟩
  have hx : (hf.isEmbedding.homeomorphImage S).symm y ∈ TopManifold.boundary 2 S := by
    rw [← TopManifold.preimage_boundary (hf.isEmbedding.homeomorphImage S)]
    change hf.isEmbedding.homeomorphImage S ((hf.isEmbedding.homeomorphImage S).symm y) ∈
      TopManifold.boundary 2 ↥(f '' S)
    rw [Homeomorph.apply_symm_apply]
    exact hy
  have hb := (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) hf _).2 (h.2.2.1 _ hx)
  rwa [apply_homeomorphImage_symm hf.isEmbedding S y] at hb

/-- A subset whose image under an open embedding is a surface in a 3-manifold, with its boundary
in the boundary, is such a surface in the source of the embedding. -/
theorem IsSurfaceIn.of_image_of_isOpenEmbedding {S : Set M} (h : IsSurfaceIn (f '' S))
    (hf : IsOpenEmbedding f) : IsSurfaceIn S := by
  refine ⟨h.1.of_isOpenEmbedding hf,
    h.2.1.of_homeomorph (hf.isEmbedding.homeomorphImage S).symm, fun x hx => ?_,
    hf.injective.preimage_image S ▸ h.isClosed.preimage hf.continuous⟩
  rw [← TopManifold.preimage_boundary (hf.isEmbedding.homeomorphImage S)] at hx
  exact (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) hf _).1 (h.2.2.1 _ hx)

/-- An embedding carries the component of a point in a subset onto the component of the image
point in the image of the subset. -/
theorem image_connectedComponentIn_of_isEmbedding (hf : IsEmbedding f) {S : Set M} {x : M}
    (hx : x ∈ S) : f '' connectedComponentIn S x = connectedComponentIn (f '' S) (f x) := by
  refine (hf.continuous.continuousOn.image_connectedComponentIn_subset hx).antisymm fun y hy => ?_
  have hsub : connectedComponentIn (f '' S) (f x) ⊆ range f :=
    (connectedComponentIn_subset _ _).trans (image_subset_range f S)
  have hpre : IsPreconnected (f ⁻¹' connectedComponentIn (f '' S) (f x)) := by
    rw [← hf.isInducing.isPreconnected_image, image_preimage_eq_of_subset hsub]
    exact isPreconnected_connectedComponentIn
  have hle : f ⁻¹' connectedComponentIn (f '' S) (f x) ⊆ connectedComponentIn S x :=
    hpre.subset_connectedComponentIn (mem_connectedComponentIn (mem_image_of_mem f hx))
      fun z hz => hf.injective.mem_set_image.1 (connectedComponentIn_subset _ _ hz)
  obtain ⟨z, rfl⟩ := hsub hy
  exact mem_image_of_mem f (hle hy)

/-- The image of an incompressible subset under an open embedding with closed range into a
3-manifold is incompressible. -/
theorem IsIncompressible.image_of_isOpenEmbedding {S : Set M} (h : IsIncompressible S)
    (hf : IsOpenEmbedding f) (hc : IsClosed (range f))
    (hN : TopManifold.IsTopologicalManifold 3 N) : IsIncompressible (f '' S) := by
  obtain ⟨hR, hne, hs, hp, hd, hl⟩ := isIncompressible_iff.1 h
  refine isIncompressible_iff.2 ⟨hR.image_of_isOpenEmbedding hf hc hN, hne.image f, ?_, ?_, ?_,
    hl.image_of_isOpenEmbedding hf hc⟩ <;>
    rintro _ ⟨x, hx, rfl⟩ <;>
    rw [← image_connectedComponentIn_of_isEmbedding hf.isEmbedding hx]
  · rintro ⟨e⟩
    exact hs x hx ⟨(hf.isEmbedding.homeomorphImage _).trans e⟩
  · rintro ⟨q, hq, hqq⟩
    refine hp x hx ⟨(hf.isEmbedding.homeomorphImage _).symm ∘ q,
      (hf.isEmbedding.homeomorphImage _).symm.isQuotientMap.comp hq, fun v w => ?_⟩
    rw [Function.comp_apply, Function.comp_apply,
      (hf.isEmbedding.homeomorphImage _).symm.injective.eq_iff]
    exact hqq v w
  · rintro ⟨⟨e⟩, hbp⟩
    exact hd x hx ⟨⟨(hf.isEmbedding.homeomorphImage _).trans e⟩,
      hbp.of_image_of_isOpenEmbedding hf hc⟩

/-- A subset whose image under an open embedding is incompressible is incompressible. -/
theorem IsIncompressible.of_image_of_isOpenEmbedding {S : Set M} (h : IsIncompressible (f '' S))
    (hf : IsOpenEmbedding f) : IsIncompressible S := by
  obtain ⟨hR, hne, hs, hp, hd, hl⟩ := isIncompressible_iff.1 h
  refine isIncompressible_iff.2 ⟨hR.of_image_of_isOpenEmbedding hf, hne.of_image,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, hl.of_image_of_isEmbedding hf.isEmbedding⟩
  · have hs' := hs (f x) (mem_image_of_mem f hx)
    rw [← image_connectedComponentIn_of_isEmbedding hf.isEmbedding hx] at hs'
    exact fun ⟨e⟩ => hs' ⟨(hf.isEmbedding.homeomorphImage _).symm.trans e⟩
  · have hp' := hp (f x) (mem_image_of_mem f hx)
    rw [← image_connectedComponentIn_of_isEmbedding hf.isEmbedding hx] at hp'
    rintro ⟨q, hq, hqq⟩
    refine hp' ⟨hf.isEmbedding.homeomorphImage _ ∘ q,
      (hf.isEmbedding.homeomorphImage _).isQuotientMap.comp hq, fun v w => ?_⟩
    rw [Function.comp_apply, Function.comp_apply,
      (hf.isEmbedding.homeomorphImage _).injective.eq_iff]
    exact hqq v w
  · have hd' := hd (f x) (mem_image_of_mem f hx)
    rw [← image_connectedComponentIn_of_isEmbedding hf.isEmbedding hx] at hd'
    exact fun ⟨⟨e⟩, hbp⟩ => hd' ⟨⟨(hf.isEmbedding.homeomorphImage _).symm.trans e⟩,
      hbp.image_of_isOpenEmbedding hf⟩

/-! ### Boundary-incompressibility -/

/-- The image of a boundary-incompressible subset under an open embedding with closed range is
boundary-incompressible: a path of the target that starts in the range stays in it, and a
continuous left inverse of the embedding carries paths and homotopies back. -/
theorem IsBoundaryIncompressible.image_of_isOpenEmbedding {S : Set M}
    (h : IsBoundaryIncompressible S) (hf : IsOpenEmbedding f) (hc : IsClosed (range f)) :
    IsBoundaryIncompressible (f '' S) := by
  rw [isBoundaryIncompressible_iff_forall_path] at h ⊢
  rintro x y α hemb hx hy ⟨β, hβ, hαβ⟩
  have : Nonempty M := ⟨((hf.isEmbedding.homeomorphImage S).symm x : S)⟩
  obtain ⟨r, hr, hrf⟩ := exists_continuous_leftInverse_of_isOpenEmbedding hf hc
  have hrs : ∀ s : ↥(f '' S), r (s : N) = ((hf.isEmbedding.homeomorphImage S).symm s : S) :=
    fun s => by
      have h1 := hrf ((hf.isEmbedding.homeomorphImage S).symm s : S)
      rwa [apply_homeomorphImage_symm hf.isEmbedding S s] at h1
  have hmem : ∀ s : ↥(f '' S), (hf.isEmbedding.homeomorphImage S).symm s ∈
      TopManifold.boundary 2 ↥S ↔ s ∈ TopManifold.boundary 2 ↥(f '' S) := fun s =>
    TopManifold.mem_boundary_iff_of_isOpenEmbedding
      (hf.isEmbedding.homeomorphImage S).symm.isOpenEmbedding s
  have hβr : ∀ t, β t ∈ range f := by
    have hsub := (isPreconnected_range β.continuous).subset_isClopen ⟨hc, hf.isOpen_range⟩
      ⟨β 0, mem_range_self 0, by rw [β.source]; exact image_subset_range f S x.2⟩
    exact fun t => hsub (mem_range_self t)
  obtain ⟨β', hβ', hαβ'⟩ := h ((hf.isEmbedding.homeomorphImage S).symm x)
    ((hf.isEmbedding.homeomorphImage S).symm y)
    (α.map (hf.isEmbedding.homeomorphImage S).symm.continuous)
    ((hf.isEmbedding.homeomorphImage S).symm.isEmbedding.comp hemb)
    ((hmem x).2 hx) ((hmem y).2 hy)
    ⟨(β.map hr).cast (hrs x).symm (hrs y).symm, by
      rintro _ ⟨t, rfl⟩
      obtain ⟨m, hm⟩ := hβr t
      show r (β t) ∈ TopManifold.boundary 3 M
      rw [← hm, hrf]
      exact (TopManifold.mem_boundary_iff_of_isOpenEmbedding hf m).1 (hm ▸ hβ ⟨t, rfl⟩), by
      have h1 := (hαβ.map ⟨r, hr⟩).pathCast (hrs x).symm (hrs y).symm
      have h2 : (((α.map continuous_subtype_val).map (ContinuousMap.mk r hr).continuous).cast
          (hrs x).symm (hrs y).symm) =
          (α.map (hf.isEmbedding.homeomorphImage S).symm.continuous).map
            continuous_subtype_val := by
        ext t
        exact hrs (α t)
      rwa [h2] at h1⟩
  refine ⟨(β'.map (hf.isEmbedding.homeomorphImage S).continuous).cast
    ((hf.isEmbedding.homeomorphImage S).apply_symm_apply x).symm
    ((hf.isEmbedding.homeomorphImage S).apply_symm_apply y).symm, fun t => ?_, ?_⟩
  · have h1 := (hmem (hf.isEmbedding.homeomorphImage S (β' t))).1
      (by rw [Homeomorph.symm_apply_apply]; exact hβ' t)
    exact h1
  · have h1 : ((α.map (hf.isEmbedding.homeomorphImage S).symm.continuous).map
        (hf.isEmbedding.homeomorphImage S).continuous).Homotopic
        (β'.map (hf.isEmbedding.homeomorphImage S).continuous) :=
      hαβ'.map ⟨_, (hf.isEmbedding.homeomorphImage S).continuous⟩
    have h2 := h1.pathCast ((hf.isEmbedding.homeomorphImage S).apply_symm_apply x).symm
      ((hf.isEmbedding.homeomorphImage S).apply_symm_apply y).symm
    have h3 : ((α.map (hf.isEmbedding.homeomorphImage S).symm.continuous).map
        (hf.isEmbedding.homeomorphImage S).continuous).cast
        ((hf.isEmbedding.homeomorphImage S).apply_symm_apply x).symm
        ((hf.isEmbedding.homeomorphImage S).apply_symm_apply y).symm = α := by
      ext t
      exact congrArg Subtype.val ((hf.isEmbedding.homeomorphImage S).apply_symm_apply (α t))
    rwa [h3] at h2

/-- A subset whose image under an open embedding is boundary-incompressible is
boundary-incompressible: paths and homotopies of the source are paths and homotopies of the
target, and an open embedding preserves and reflects boundary points. -/
theorem IsBoundaryIncompressible.of_image_of_isOpenEmbedding {S : Set M}
    (h : IsBoundaryIncompressible (f '' S)) (hf : IsOpenEmbedding f) :
    IsBoundaryIncompressible S := by
  rw [isBoundaryIncompressible_iff_forall_path] at h ⊢
  rintro x y α hemb hx hy ⟨β, hβ, hαβ⟩
  have hmem : ∀ s : S, hf.isEmbedding.homeomorphImage S s ∈ TopManifold.boundary 2 ↥(f '' S) ↔
      s ∈ TopManifold.boundary 2 ↥S := fun s =>
    TopManifold.mem_boundary_iff_of_isOpenEmbedding
      (hf.isEmbedding.homeomorphImage S).isOpenEmbedding s
  obtain ⟨β', hβ', hαβ'⟩ := h (hf.isEmbedding.homeomorphImage S x)
    (hf.isEmbedding.homeomorphImage S y)
    (α.map (hf.isEmbedding.homeomorphImage S).continuous)
    ((hf.isEmbedding.homeomorphImage S).isEmbedding.comp hemb)
    ((hmem x).2 hx) ((hmem y).2 hy)
    ⟨β.map hf.continuous, by
      rintro _ ⟨t, rfl⟩
      exact (TopManifold.mem_boundary_iff_of_isOpenEmbedding hf (β t)).2 (hβ ⟨t, rfl⟩),
      hαβ.map ⟨f, hf.continuous⟩⟩
  refine ⟨(β'.map (hf.isEmbedding.homeomorphImage S).symm.continuous).cast
    ((hf.isEmbedding.homeomorphImage S).symm_apply_apply x).symm
    ((hf.isEmbedding.homeomorphImage S).symm_apply_apply y).symm, fun t => ?_, ?_⟩
  · have h1 := (hmem ((hf.isEmbedding.homeomorphImage S).symm (β' t))).1
      (by rw [Homeomorph.apply_symm_apply]; exact hβ' t)
    exact h1
  · have h1 : ((α.map (hf.isEmbedding.homeomorphImage S).continuous).map
        (hf.isEmbedding.homeomorphImage S).symm.continuous).Homotopic
        (β'.map (hf.isEmbedding.homeomorphImage S).symm.continuous) :=
      hαβ'.map ⟨_, (hf.isEmbedding.homeomorphImage S).symm.continuous⟩
    have h2 := h1.pathCast ((hf.isEmbedding.homeomorphImage S).symm_apply_apply x).symm
      ((hf.isEmbedding.homeomorphImage S).symm_apply_apply y).symm
    have h3 : ((α.map (hf.isEmbedding.homeomorphImage S).continuous).map
        (hf.isEmbedding.homeomorphImage S).symm.continuous).cast
        ((hf.isEmbedding.homeomorphImage S).symm_apply_apply x).symm
        ((hf.isEmbedding.homeomorphImage S).symm_apply_apply y).symm = α := by
      ext t
      exact congrArg Subtype.val ((hf.isEmbedding.homeomorphImage S).symm_apply_apply (α t))
    rwa [h3] at h2

/-! ### The surfaces of sufficient largeness -/

/-- The image under an open embedding `f : M → N` with closed range into a 3-manifold `N` of a
surface that makes `M` sufficiently large is such a surface of `N`. -/
theorem IsSufficientlyLarge.IsWitness.image_of_isOpenEmbedding {S : Set M}
    (h : IsSufficientlyLarge.IsWitness S) (hf : IsOpenEmbedding f) (hc : IsClosed (range f))
    (hN : TopManifold.IsTopologicalManifold 3 N) :
    IsSufficientlyLarge.IsWitness (f '' S) :=
  ⟨h.1.image hf.continuous, h.2.1.image f hf.continuous.continuousOn,
    h.2.2.1.image_of_isOpenEmbedding hf hc, h.2.2.2.1.image_of_isOpenEmbedding hf,
    h.2.2.2.2.1.image_of_isOpenEmbedding hf hc hN, h.2.2.2.2.2.image_of_isOpenEmbedding hf hc⟩

/-- A subset of `M` whose image under an open embedding `f : M → N` with closed range is one of
the surfaces that make `N` sufficiently large is such a surface of `M`. -/
theorem IsSufficientlyLarge.IsWitness.of_image_of_isOpenEmbedding {S : Set M}
    (h : IsSufficientlyLarge.IsWitness (f '' S)) (hf : IsOpenEmbedding f)
    (hc : IsClosed (range f)) : IsSufficientlyLarge.IsWitness S :=
  ⟨hf.isInducing.isCompact_iff.2 h.1,
    ⟨h.2.1.nonempty.of_image, hf.isInducing.isPreconnected_image.1 h.2.1.isPreconnected⟩,
    h.2.2.1.of_image_of_isOpenEmbedding hf, h.2.2.2.1.of_image_of_isOpenEmbedding hf hc,
    h.2.2.2.2.1.of_image_of_isOpenEmbedding hf, h.2.2.2.2.2.of_image_of_isOpenEmbedding hf⟩

/-! ### Irreducibility and boundary points -/

/-- A space that embeds onto an open and closed subset of an irreducible space is irreducible:
a ball bounded by a sphere of the subset lies in the subset. -/
theorem IsIrreducible.of_isOpenEmbedding_of_isClosed_range (hN : IsIrreducible N)
    (hf : IsOpenEmbedding f) (hc : IsClosed (range f)) : IsIrreducible M := by
  intro c hc'
  obtain ⟨b, hb, hbo, hbs⟩ := hN (f ∘ c) (hf.comp hc')
  have hconn : PreconnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall 0 1).isPreconnected
  obtain ⟨v, hv⟩ : ∃ v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖(v : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp⟩
  have hv' : b v ∈ range f := by
    have hmem : b v ∈ range fun x => (f ∘ c) (x, 0) := hbs ▸ mem_image_of_mem b hv
    obtain ⟨x, hx⟩ := hmem
    exact ⟨c (x, 0), hx⟩
  obtain ⟨b', hb'c, hb'⟩ := exists_continuous_lift_of_isOpenEmbedding hf hc hb.continuous hv'
  have hfb : f ∘ b' = b := funext hb'
  refine ⟨b', IsEmbedding.of_comp hb'c hf.continuous (by rwa [hfb]), ?_, ?_⟩
  · have hpre : b' '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} =
        f ⁻¹' (b '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) := by
      rw [← hfb, image_comp, hf.injective.preimage_image]
    rw [hpre]
    exact hbo.preimage hf.continuous
  · apply hf.injective.image_injective
    rw [← image_comp, hfb, hbs]
    exact range_comp f fun x => c (x, 0)

/-- A disjoint union of two spaces without boundary points has no boundary points. -/
theorem _root_.TopManifold.boundary_sum_eq_empty {n : ℕ} [NeZero n]
    (hM : TopManifold.boundary n M = ∅) (hN : TopManifold.boundary n N = ∅) :
    TopManifold.boundary n (M ⊕ N) = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro (x | x) hx
  · rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding IsOpenEmbedding.inl, hM] at hx
    exact hx
  · rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding IsOpenEmbedding.inr, hN] at hx
    exact hx

end Manifold3
