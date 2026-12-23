/-
Surfaces with open boundaries that are alone on their boundary circles.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.SeamEnds
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Unions

/-!
# Rims

A *rim* of a surface is a boundary circle with a single open boundary, which is outgoing.  Cutting
off an annulus at a rim makes it a closed boundary.  Surfaces with given rims and a free boundary
elsewhere on each component form a union of components of the moduli space, and gluing surfaces to
their incoming boundaries keeps the rims.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.HasRims`: the outgoing boundaries in a set are rims.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite.hasRims`,
  `StatementNotions.OpenModuli.SurfaceFamily.IsUnion.hasRims`: composites and unions have rims.
-/

open ChainFactorization Set Function Topology Manifold
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- The parts of the boundary that meet an open and closed part of a surface are parts of its
boundary. -/
theorem IsEmbeddingFamily.exists_mk_of_mapParts_eq {n : ℕ} {M N : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) N] {φ : ExtendedSimplex n → M → N}
    (hφ : IsEmbeddingFamily φ) {b : ExtendedSimplex n} (hc : IsClosed (range (φ b)))
    {c : ConnectedComponents ((𝓡∂ 2).boundary M)} {y : (𝓡∂ 2).boundary N}
    (h : hφ.mapParts c = .mk y) : ∃ x : (𝓡∂ 2).boundary M, .mk x = c ∧ φ b x = y := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  let g : (𝓡∂ 2).boundary M → (𝓡∂ 2).boundary N := ((𝓡∂ 2).boundary N).restrictPreimage (φ b) ∘
    Homeomorph.setCongr (ext fun x => (hφ.mem_boundary_iff b).symm)
  have hg : IsOpenEmbedding g :=
    ((hφ.isOpenEmbedding b).restrictPreimage _).comp (Homeomorph.isOpenEmbedding _)
  have hr : range g = Subtype.val ⁻¹' range (φ b) := by
    ext z
    refine ⟨fun ⟨w, hw⟩ => ⟨w, congrArg Subtype.val hw⟩, fun ⟨w, hw⟩ => ?_⟩
    exact ⟨⟨w, (hφ.mem_boundary_iff b).1 (hw ▸ z.2)⟩, Subtype.ext hw⟩
  rw [hφ.mapParts_mk b (y := g x) rfl, eq_comm, ConnectedComponents.coe_eq_coe',
    connectedComponent_apply_of_isClosed hg (hr ▸ hc.preimage continuous_subtype_val)] at h
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨w, ConnectedComponents.coe_eq_coe'.2 hw, rfl⟩

namespace SurfaceFamily

variable {L : Type u} {α α' β β' γ : OpenClosedBoundary L} {m n : ℕ}

/-- The outgoing open boundaries in `J` are alone on their boundary circles, and each component of
the surface has a free boundary on another circle. -/
structure HasRims (X : SurfaceFamily α β n) (J : Set (Fin β.numOpen)) : Prop where
  next_eq : ∀ k ∈ J, X.next (.inr k) = .inr k
  exists_boundary : ∀ x : X.carrier, ∃ y : (𝓡∂ 2).boundary X.carrier,
    y.1 ∈ connectedComponent x ∧ ∀ k ∈ J, ConnectedComponents.mk y ≠ X.side (.inr k) false

variable {X : SurfaceFamily α β n} {J : Set (Fin β.numOpen)}

/-- Both sides of a rim are one part of the free boundary. -/
theorem HasRims.side_eq (h : X.HasRims J) {k : Fin β.numOpen} (hk : k ∈ J) :
    X.side (.inr k) true = X.side (.inr k) false :=
  next_eq_iff.1 (h.next_eq k hk)

/-- No other boundary has a side in common with a rim. -/
theorem HasRims.side_ne (h : X.HasRims J) {k : Fin β.numOpen} (hk : k ∈ J)
    {e : Fin α.numOpen ⊕ Fin β.numOpen} (he : e ≠ .inr k) (s : Bool) :
    X.side e s ≠ X.side (.inr k) false := fun h' => he <| by
  by_cases hs : s = e.isRight
  · subst hs
    exact X.next.injective ((next_eq_iff (e' := .inr k)).2 h' |>.trans (h.next_eq k hk).symm)
  · obtain rfl : s = e.isLeft := by rcases e with e | e <;> cases s <;> simp_all
    exact (next_eq_iff.2 ((h.side_eq hk).trans h'.symm)).symm.trans (h.next_eq k hk)

/-- Rims do not depend on the parameter. -/
theorem hasRims_comap_iff (θ : Fin (m + 1) → Fin (n + 1)) :
    (X.comap θ).HasRims J ↔ X.HasRims J := by
  have h : ∀ k, (X.comap θ).side (.inr k) false = X.side (.inr k) false := fun k =>
    congrFun (X.side_comap θ _) _
  refine ⟨fun H => ⟨fun k hk => X.next_comap θ ▸ H.next_eq k hk, fun x => ?_⟩,
    fun H => ⟨fun k hk => (X.next_comap θ).symm ▸ H.next_eq k hk, fun x => ?_⟩⟩
  · obtain ⟨y, hy, h'⟩ := H.exists_boundary x
    exact ⟨y, hy, fun k hk e => h' k hk (e.trans (h k).symm)⟩
  · obtain ⟨y, hy, h'⟩ := H.exists_boundary x
    exact ⟨y, hy, fun k hk e => h' k hk (e.trans (h k))⟩

/-- Isomorphic surfaces have the same rims. -/
theorem IsSmoothIso.hasRims {Y : SurfaceFamily α β n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} (h : IsSmoothIso X Y φ) (hY : Y.HasRims J) :
    X.HasRims J := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  refine ⟨fun k hk => h.next_eq ▸ hY.next_eq k hk, fun x => ?_⟩
  obtain ⟨y, hy, h'⟩ := hY.exists_boundary (φ b x)
  rw [connectedComponent_apply_of_isClosed (h.isEmbeddingFamily.isOpenEmbedding b)
    ((h.surjective b).range_eq ▸ isClosed_univ)] at hy
  obtain ⟨x', hx, hx'⟩ := hy
  refine ⟨⟨x', (h.isEmbeddingFamily.mem_boundary_iff b).1 (hx'.symm ▸ y.2)⟩, hx,
    fun k hk e => h' k hk ?_⟩
  rw [← h.mapParts_side, ← e]
  exact (h.isEmbeddingFamily.mapParts_mk b hx').symm

/-- Surfaces glued to the incoming boundaries do not affect the rims. -/
theorem IsComposite.hasRims {B : SurfaceFamily α γ n} {D : SurfaceFamily γ β n}
    {Z : SurfaceFamily α β n} {i : ExtendedSimplex n → B.carrier → Z.carrier}
    {j : ExtendedSimplex n → D.carrier → Z.carrier} (h : IsComposite B D Z i j)
    (hD : D.HasRims J) : Z.HasRims J := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  have hi := h.left.isEmbeddingFamily
  have hj := h.right.isEmbeddingFamily
  have hs : ∀ k s, hj.mapParts (D.side (.inr k) s) = Z.side (.inr k) s := fun k =>
    mapParts_side hj (h.outgoing k)
  have key : ∀ k ∈ J, ∀ c, c.elim hi.mapParts hj.mapParts = Z.side (.inr k) false →
      c ∈ Sum.inl '' ∅ ∪ Sum.inr '' {D.side (.inr k) false} := fun k hk c hc =>
    h.mem_of_mapParts_eq (c := .inr (D.side (.inr k) false))
      (fun e s => iff_of_false (notMem_empty _) (hD.side_ne hk Sum.inl_ne_inr s))
      (hc.trans (hs k false).symm) (.inr ⟨_, rfl, rfl⟩)
  refine ⟨fun k hk => next_eq_iff.2 ?_, fun z => ?_⟩
  · exact (hs k true).symm.trans ((congrArg _ (hD.side_eq hk)).trans (hs k false))
  · rcases h.mem_range b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · obtain ⟨x', hx, hx'⟩ := B.nonempty_freeBoundary x
      refine ⟨⟨i b x', (hi.mem_boundary_iff b).2 hx'⟩,
        (hi.isOpenEmbedding b).continuous.image_connectedComponent_subset x ⟨x', hx, rfl⟩,
        fun k hk e => ?_⟩
      have := key k hk (.inl (.mk ⟨x', hx'⟩)) ((hi.mapParts_mk b rfl).trans e)
      simp at this
    · obtain ⟨y', hy, h'⟩ := hD.exists_boundary y
      refine ⟨⟨j b y', (hj.mem_boundary_iff b).2 y'.2⟩,
        (hj.isOpenEmbedding b).continuous.image_connectedComponent_subset y ⟨y', hy, rfl⟩,
        fun k hk e => h' k hk ?_⟩
      have := key k hk (.inr (.mk y')) ((hj.mapParts_mk b rfl).trans e)
      simpa using this

/-- The rims of a union. -/
theorem IsUnion.hasRims {Y : SurfaceFamily α' β' n} {J' : Set (Fin β'.numOpen)}
    {Z : SurfaceFamily (α.union α') (β.union β') n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : IsUnion X Y Z i j) (hX : X.HasRims J)
    (hY : Y.HasRims J') : Z.HasRims (Fin.castAdd _ '' J ∪ Fin.natAdd _ '' J') := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  have hi := h.left.isEmbeddingFamily
  have hj := h.right.isEmbeddingFamily
  refine ⟨?_, fun z => ?_⟩
  · rintro _ (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact (h.next_left (.inr k)).trans (congrArg _ (hX.next_eq k hk))
    · exact (h.next_right (.inr k)).trans (congrArg _ (hY.next_eq k hk))
  · rcases h.mem_range b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · obtain ⟨x', hx, h'⟩ := hX.exists_boundary x
      refine ⟨⟨i b x', (hi.mem_boundary_iff b).2 x'.2⟩,
        (hi.isOpenEmbedding b).continuous.image_connectedComponent_subset x ⟨x', hx, rfl⟩, ?_⟩
      rintro _ (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) e
      · obtain ⟨w, hw, e'⟩ := hi.exists_mk_of_mapParts_eq (h.isClosed_range_left b)
          ((h.mapParts_left (.inr k) false).trans e.symm)
        exact h' k hk ((congrArg _ (Subtype.ext (h.left.injective b e'))).symm.trans hw)
      · obtain ⟨w, hw, e'⟩ := hj.exists_mk_of_mapParts_eq (h.isClosed_range_right b)
          ((h.mapParts_right (.inr k) false).trans e.symm)
        exact h.ne b _ _ e'.symm
    · obtain ⟨y', hy, h'⟩ := hY.exists_boundary y
      refine ⟨⟨j b y', (hj.mem_boundary_iff b).2 y'.2⟩,
        (hj.isOpenEmbedding b).continuous.image_connectedComponent_subset y ⟨y', hy, rfl⟩, ?_⟩
      rintro _ (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) e
      · obtain ⟨w, hw, e'⟩ := hi.exists_mk_of_mapParts_eq (h.isClosed_range_left b)
          ((h.mapParts_left (.inr k) false).trans e.symm)
        exact h.ne b _ _ e'
      · obtain ⟨w, hw, e'⟩ := hj.exists_mk_of_mapParts_eq (h.isClosed_range_right b)
          ((h.mapParts_right (.inr k) false).trans e.symm)
        exact h' k hk ((congrArg _ (Subtype.ext (h.right.injective b e'))).symm.trans hw)

end SurfaceFamily

end StatementNotions.OpenModuli
