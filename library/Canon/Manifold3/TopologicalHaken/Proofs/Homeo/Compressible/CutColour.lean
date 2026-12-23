/-
The part of the tree of a cut that a colour spans.
-/
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Map

/-!
# The part of a colour in the tree of a cut

A colour of a collared set is a path connected closed subset that is a product along the collar,
in which two points of the set joined in the set are joined along the colour.  The vertices met by
the classes of paths in the colour span a connected part of the tree, kept by the loops of the
colour.  The colour does not fold: two classes of the colour with one vertex differ by a path of
the colour off the set.  So the stabiliser of the colour at a vertex of its part is the group of
one piece of the colour.

## Main definitions

* `LowDimensionalTopology.IsCutColour`, `LowDimensionalTopology.colourPart`.
* `LowDimensionalTopology.shift`: pieces moved to another base point.

## Main results

* `LowDimensionalTopology.IsCutColour.preconnected_colourPart`, `LowDimensionalTopology.IsCutColour.smul_mem`.
* `LowDimensionalTopology.IsCutColour.exists_path_of_eq`: no folding.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut)
open Canon.CharacterVariety (pi1Image)

noncomputable section

namespace LowDimensionalTopology

variable {M : Type} [TopologicalSpace M] {x₀ y : M}

/-- The loops of a subset read along a path, as classes. -/
theorem mem_pi1Image_iff {W : Set M} (hy : y ∈ W) (β : Path x₀ y) {g : FundamentalGroup M x₀} :
    g ∈ pi1Image W ⟨y, hy⟩ β ↔
      ∃ l : Path y y, (∀ t, l t ∈ W) ∧ g⁻¹.toPath.trans (qmk β) = (qmk β).trans (qmk l) := by
  rw [← Piece.smul_mk_eq_iff, Piece.smul_of, eq_comm, Piece.of_eq_of_iff]

/-- Pieces moved to another base point along a class. -/
def shift {W : Set M} (p : Quotient x₀ y) : Piece y W → Piece x₀ W :=
  _root_.Quotient.map (fun a => ⟨a.1, p.trans a.2⟩)
    fun a b ⟨η, h⟩ => ⟨η, by rw [h, Path.Homotopic.Quotient.trans_assoc]⟩

theorem shift_of {W : Set M} (p : Quotient x₀ y) {x : M} (hx : x ∈ W) (q : Quotient y x) :
    shift p (Piece.of hx q) = Piece.of hx (p.trans q) :=
  rfl

theorem shift_injective {W : Set M} (p : Quotient x₀ y) : Injective (shift (W := W) p) := by
  intro u v h
  obtain ⟨a, ha, q, rfl⟩ := u.exists_of
  obtain ⟨b, hb, r, rfl⟩ := v.exists_of
  rw [shift_of, shift_of, Piece.of_eq_of_iff] at h
  obtain ⟨η, hη, h⟩ := h
  refine Piece.of_eq_of_iff.2 ⟨η, hη, ?_⟩
  have h' := congrArg p.symm.trans h
  simpa only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] using h'

theorem shift_side (C : TwoSidedCut M) (p : Quotient x₀ y) {a : ℝ} (ha : a ≠ 0)
    (e : Piece y C.surface) : shift p (C.side ha e) = C.side ha (shift p e) := by
  obtain ⟨x, hx, q, rfl⟩ := e.exists_of
  rw [C.side_of, shift_of, shift_of, C.side_of, Path.Homotopic.Quotient.trans_assoc]

variable (C : TwoSidedCut M)

/-- A colour of a collared set. -/
structure IsCutColour (B : Set M) : Prop where
  /-- It is closed. -/
  isClosed : IsClosed B
  /-- It is path connected. -/
  isPathConnected : IsPathConnected B
  /-- It is locally path connected. -/
  locallyPathConnected : LocallyPathConnectedSpace B
  /-- Small loops in it are null. -/
  loops_null : ∀ x : B, ∃ N ∈ 𝓝 x, ∀ (a : B) (l : Path a a), range l ⊆ N →
    l.Homotopic (Path.refl a)
  /-- It is a product along the collar. -/
  collar_mem_iff : ∀ (s : C.surface) (t : ℝ), C.collar (s, t) ∈ B ↔ (s : M) ∈ B
  /-- Points of the set joined in the set are joined along it. -/
  joinedIn : ∀ s s' : C.surface, (s : M) ∈ B → (s' : M) ∈ B → JoinedIn C.surface (s : M) s' →
    JoinedIn (B ∩ C.surface) (s : M) s'

variable {C} {B : Set M}

/-- The cut of a colour by the set. -/
def IsCutColour.cut (hB : IsCutColour C B) : TwoSidedCut B where
  surface := Subtype.val ⁻¹' C.surface
  collar z := ⟨C.collar (⟨z.1.1, z.1.2⟩, z.2),
    (hB.collar_mem_iff ⟨z.1.1, z.1.2⟩ z.2).2 z.1.1.2⟩
  isCompact := by
    refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    rw [Subtype.image_preimage_coe]
    exact C.isCompact.inter_left hB.isClosed
  isOpenEmbedding := by
    let φ : (Subtype.val ⁻¹' C.surface : Set B) × ℝ ≃ₜ C.collar ⁻¹' B :=
      { toFun := fun z => ⟨(⟨z.1.1, z.1.2⟩, z.2),
          (hB.collar_mem_iff ⟨z.1.1, z.1.2⟩ z.2).2 z.1.1.2⟩
        invFun := fun w => (⟨⟨w.1.1, (hB.collar_mem_iff w.1.1 w.1.2).1 w.2⟩, w.1.1.2⟩, w.1.2)
        left_inv := fun z => rfl
        right_inv := fun w => rfl }
    exact (C.isOpenEmbedding.restrictPreimage B).comp φ.isOpenEmbedding
  collar_zero s := Subtype.ext (C.collar_zero ⟨s.1.1, s.2⟩)

theorem IsCutColour.mapsTo_surface (hB : IsCutColour C B) :
    MapsTo ((⟨Subtype.val, continuous_subtype_val⟩ : C(B, M))) hB.cut.surface C.surface :=
  fun _ h => h

theorem IsCutColour.mapsTo_compl (hB : IsCutColour C B) :
    MapsTo ((⟨Subtype.val, continuous_subtype_val⟩ : C(B, M))) hB.cut.surfaceᶜ C.surfaceᶜ :=
  fun _ h => h

variable (C) in
/-- The vertices met by the paths of a colour after a path to it. -/
def colourPart (B : Set M) (β : Path x₀ y) : Set (Piece x₀ C.surfaceᶜ) :=
  {v | ∃ (x : M) (hx : x ∈ C.surfaceᶜ) (α : Path y x), (∀ t, α t ∈ B) ∧
    v = Piece.of hx ((qmk β).trans (qmk α))}

/-- **The loops of a colour keep its part.** -/
theorem IsCutColour.smul_mem (hy : y ∈ B) {β : Path x₀ y} {g : FundamentalGroup M x₀}
    (hg : g ∈ pi1Image B ⟨y, hy⟩ β) {v : Piece x₀ C.surfaceᶜ} (hv : v ∈ colourPart C B β) :
    g • v ∈ colourPart C B β := by
  obtain ⟨x, hx, α, hα, rfl⟩ := hv
  obtain ⟨l, hl, e⟩ := (mem_pi1Image_iff hy β).1 hg
  refine ⟨x, hx, l.trans α, fun t => ?_, ?_⟩
  · rw [Path.trans_apply]
    split_ifs <;> first | exact hl _ | exact hα _
  · rw [Piece.smul_of, ← Path.Homotopic.Quotient.trans_assoc, e,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

/-- The part holds the vertices of the classes of the colour. -/
private theorem mem_colourPart_iff (hy : y ∈ B) {β : Path x₀ y}
    {v : Piece x₀ C.surfaceᶜ} (hB : IsCutColour C B) :
    v ∈ colourPart C B β ↔ ∃ u : Piece (⟨y, hy⟩ : B) hB.cut.surfaceᶜ,
      shift (y := y) (qmk β) (Piece.map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, M))
        hB.mapsTo_compl u) = v := by
  constructor
  · rintro ⟨x, hx, α, hα, rfl⟩
    let α' : Path (⟨y, hy⟩ : B) ⟨x, α.target ▸ hα 1⟩ :=
      ⟨⟨fun t => ⟨α t, hα t⟩, α.continuous.subtype_mk _⟩, Subtype.ext α.source,
        Subtype.ext α.target⟩
    refine ⟨Piece.of (show (⟨x, α.target ▸ hα 1⟩ : B) ∈ hB.cut.surfaceᶜ from hx) (qmk α'), ?_⟩
    rw [Piece.map_of, shift_of]
    rfl
  · rintro ⟨u, rfl⟩
    obtain ⟨x, hx, q, rfl⟩ := u.exists_of
    induction q using Path.Homotopic.Quotient.ind with | mk a => ?_
    exact ⟨x, hx, a.map continuous_subtype_val, fun t => (a t).2, rfl⟩

variable [T2Space M]

/-- **The part of a colour is connected.** -/
theorem IsCutColour.preconnected_colourPart [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (hB : IsCutColour C B) (hy : y ∈ B) (β : Path x₀ y) :
    ((C.graph x₀).induce (colourPart C B β)).Preconnected := by
  have : PathConnectedSpace B := isPathConnected_iff_pathConnectedSpace.1 hB.isPathConnected
  have := hB.locallyPathConnected
  let ι : C(B, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hside : ∀ {a : ℝ} (ha : a ≠ 0) (e : Piece (⟨y, hy⟩ : B) hB.cut.surface),
      shift (y := y) (qmk β) (Piece.map ι hB.mapsTo_compl (hB.cut.side ha e)) =
        C.side ha (shift (y := y) (qmk β) (Piece.map ι hB.mapsTo_surface e)) := fun ha e => by
    rw [hB.cut.map_side C ι hB.mapsTo_surface hB.mapsTo_compl (fun s t => rfl) ha e]
    exact shift_side C _ ha _
  let f : hB.cut.graph (⟨y, hy⟩ : B) →g (C.graph x₀).induce (colourPart C B β) :=
    ⟨fun u => ⟨_, (mem_colourPart_iff hy hB).2 ⟨u, rfl⟩⟩, fun {a b} h => by
      rw [SimpleGraph.induce_adj]
      rcases (hB.cut.graph_adj_iff hB.loops_null).1 h with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ <;>
        change (C.graph x₀).Adj (shift (qmk β) (Piece.map ι hB.mapsTo_compl
            (_ : Piece (⟨y, hy⟩ : B) hB.cut.surfaceᶜ)))
          (shift (qmk β) (Piece.map ι hB.mapsTo_compl
            (_ : Piece (⟨y, hy⟩ : B) hB.cut.surfaceᶜ))) <;>
        rw [hside, hside]
      exacts [C.adj_ends hloc _, (C.adj_ends hloc _).symm]⟩
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨u', rfl⟩ := (mem_colourPart_iff hy hB).1 hu
  obtain ⟨v', rfl⟩ := (mem_colourPart_iff hy hB).1 hv
  exact ((hB.cut.isTree_graph hB.loops_null).connected.preconnected u' v').map f

/-- **A colour does not fold**: classes of paths in it with one vertex differ by a path in it off
the set. -/
theorem IsCutColour.exists_path_of_eq [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (hsc : ∀ (z w : M) (η ζ : Path z w), (∀ t, η t ∈ C.surface) → (∀ t, ζ t ∈ C.surface) →
      η.Homotopic ζ)
    (hB : IsCutColour C B) (p : Quotient x₀ y) {x x' : M} (hx : x ∈ B \ C.surface)
    (hx' : x' ∈ B \ C.surface) (α : Path y x) (α' : Path y x') (hα : ∀ t, α t ∈ B)
    (hα' : ∀ t, α' t ∈ B)
    (h : (Piece.of (W := C.surfaceᶜ) hx.2 (p.trans (qmk α))) =
      Piece.of hx'.2 (p.trans (qmk α'))) :
    ∃ η : Path x x', (∀ t, η t ∈ B \ C.surface) ∧
      p.trans (qmk α') = (p.trans (qmk α)).trans (qmk η) := by
  have : PathConnectedSpace B := isPathConnected_iff_pathConnectedSpace.1 hB.isPathConnected
  have := hB.locallyPathConnected
  have hy : y ∈ B := α.source ▸ hα 0
  let ι : C(B, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let lift : ∀ {z : M} (a : Path y z) (ha : ∀ t, a t ∈ B),
      Path (⟨y, hy⟩ : B) ⟨z, a.target ▸ ha 1⟩ := fun a ha =>
    ⟨⟨fun t => ⟨a t, ha t⟩, a.continuous.subtype_mk _⟩, Subtype.ext a.source, Subtype.ext a.target⟩
  let u : Piece (⟨y, hy⟩ : B) hB.cut.surfaceᶜ :=
    Piece.of (show (⟨x, α.target ▸ hα 1⟩ : B) ∈ hB.cut.surfaceᶜ from hx.2) (qmk (lift α hα))
  let u' : Piece (⟨y, hy⟩ : B) hB.cut.surfaceᶜ :=
    Piece.of (show (⟨x', α'.target ▸ hα' 1⟩ : B) ∈ hB.cut.surfaceᶜ from hx'.2)
      (qmk (lift α' hα'))
  let q : Piece (⟨y, hy⟩ : B) hB.cut.surfaceᶜ → Piece y (B \ C.surface) :=
    Piece.map ι fun z hz => ⟨z.2, hz⟩
  have hmap : Piece.map ι hB.mapsTo_compl u = Piece.map ι hB.mapsTo_compl u' :=
    shift_injective p h
  have hq : q u = q u' := by
    refine hB.cut.apply_eq_of_map_compl_eq C ι hB.loops_null hloc hB.mapsTo_surface hB.mapsTo_compl
      (fun s t => rfl) q (fun v w hvw => ?_) (fun e e' he _ => ?_) hmap
    · obtain ⟨a, ha, r, rfl⟩ := v.exists_of
      obtain ⟨b, hb, r', rfl⟩ := w.exists_of
      obtain ⟨η, hη, e⟩ := Piece.of_eq_of_iff.1 hvw
      exact Piece.of_eq_of_iff.2 ⟨η, fun t => (hη t).2, e⟩
    · -- edges with one image differ by a path along the colour in the set
      obtain ⟨⟨a, haB⟩, ha, r, rfl⟩ := e.exists_of
      obtain ⟨⟨b, hbB⟩, hb, r', rfl⟩ := e'.exists_of
      obtain ⟨η, hη, heq⟩ := Piece.of_eq_of_iff.1 he
      obtain ⟨ζ, hζ⟩ := hB.joinedIn ⟨a, ha⟩ ⟨b, hb⟩ haB hbB ⟨η, hη⟩
      have hqs : qmk η = qmk ζ :=
        Path.Homotopic.Quotient.eq.2 (hsc _ _ η ζ hη fun t => (hζ t).2)
      rw [hqs] at heq
      have key : ∀ {c : ℝ} (hc : c ≠ 0),
          q (hB.cut.side hc (Piece.of ha r)) = q (hB.cut.side hc (Piece.of hb r')) := by
        intro c hc
        let η' : Path (⟨a, ha⟩ : C.surface) ⟨b, hb⟩ :=
          ⟨⟨fun t => ⟨ζ t, (hζ t).2⟩, ζ.continuous.subtype_mk _⟩, Subtype.ext ζ.source,
            Subtype.ext ζ.target⟩
        have hout : (C.out ⟨a, ha⟩ c).trans
            (qmk ((η'.prod (Path.refl c)).map C.isOpenEmbedding.continuous)) =
              (qmk ζ).trans (C.out ⟨b, hb⟩ c) :=
          C.out_trans_collar (η'.prod (Path.refl c))
        refine Piece.of_eq_of_iff.2 ⟨(η'.prod (Path.refl c)).map C.isOpenEmbedding.continuous,
          fun t => ⟨(hB.collar_mem_iff (η' t) c).2 (hζ t).1,
            fun hu => hc (C.collar_mem_surface_iff.1 hu)⟩, ?_⟩
        have hmapout : ∀ {z : B} (hz : z ∈ hB.cut.surface) (r : Quotient (⟨y, hy⟩ : B) z),
            (r.trans (hB.cut.out ⟨z, hz⟩ c)).map ι =
              (r.map ι).trans (C.out ⟨(z : M), hz⟩ c) := by
          intro z hz r
          induction r using Path.Homotopic.Quotient.ind with | mk l => ?_
          rw [hB.cut.out_eq, C.out_eq]
          simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map]
          refine congrArg qmk ((Path.map_trans _ _ _).trans (congrArg _ (Path.ext ?_)))
          rfl
        exact (hmapout hb r').trans ((congrArg (fun u => u.trans (C.out ⟨b, hb⟩ c)) heq).trans
          (((Path.Homotopic.Quotient.trans_assoc _ _ _).trans (congrArg _ hout.symm)).trans
            ((Path.Homotopic.Quotient.trans_assoc _ _ _).symm.trans
              (congrArg (fun u => u.trans
                (qmk ((η'.prod (Path.refl c)).map C.isOpenEmbedding.continuous)))
                (hmapout ha r).symm))))
      exact ⟨key _, key _⟩
  obtain ⟨η, hη, e⟩ := Piece.of_eq_of_iff.1 hq
  refine ⟨η, hη, ?_⟩
  rw [Path.Homotopic.Quotient.trans_assoc]
  exact congrArg p.trans e

end LowDimensionalTopology

end
