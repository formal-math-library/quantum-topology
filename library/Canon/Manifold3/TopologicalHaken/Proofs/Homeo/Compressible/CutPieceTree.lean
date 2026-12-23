/-
The piece tree of a cut by discs with marked pieces and coloured components.
-/
import Canon.Lemmas.LowDimensionalTopology.FreeSplitting.PieceTree
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.CutColour

/-!
# The piece tree of a cut

A marking of a collared set chooses a point and a path to it in each piece that is not simply
connected, and in each colour and each of its parts off the set a point joined to the chosen point
of its piece off the set and to the chosen point of the colour along it.  When paths in the set
with common ends are homotopic, the group acts on the tree of the cut freely on the edges, and the
marking gives a piece tree: the vertices of the pieces, the groups of the colours, and the groups
of their parts off the set.

## Main definitions

* `LowDimensionalTopology.CutMarking`, `LowDimensionalTopology.CutMarking.toPieceTree`.

## Main results

* `LowDimensionalTopology.stabilizer_of`, `LowDimensionalTopology.isFreeOnEdges_graph`.
* `LowDimensionalTopology.IsCutColour.inf_stabilizer_eq`: the stabiliser of a colour at a vertex of its part.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology MulAction
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut)
open Canon.CharacterVariety (pi1Image)
open TreeAction (IsFreeOnEdges)

noncomputable section

namespace LowDimensionalTopology

variable {M : Type} [TopologicalSpace M] {x₀ y : M}

/-- The stabiliser of a piece is the group of the set along the path. -/
theorem stabilizer_of {W : Set M} {x : M} (hx : x ∈ W) (γ : Path x₀ x) :
    stabilizer (FundamentalGroup M x₀) (Piece.of hx (qmk γ)) = pi1Image W ⟨x, hx⟩ γ := by
  ext g
  rw [mem_stabilizer_iff, Piece.smul_mk_eq_iff]

/-- A loop read through two paths. -/
theorem exists_smul_of_eq {W : Set M} {x : M} (hx : x ∈ W) (p q : Path x₀ x) :
    ∃ g : FundamentalGroup M x₀, g⁻¹.toPath.trans (qmk p) = qmk q ∧
      g • Piece.of hx (qmk p) = Piece.of hx (qmk q) := by
  refine ⟨(FundamentalGroup.fromPath (qmk (q.trans p.symm)))⁻¹, ?_, ?_⟩ <;>
    simp only [Piece.smul_of, inv_inv] <;>
    (try refine congrArg (Piece.of hx) ?_) <;>
    · show (qmk (q.trans p.symm)).trans (qmk p) = qmk q
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]

variable {C : TwoSidedCut M}

/-- Loops in a set whose paths are determined by their ends are null. -/
theorem pi1Image_surface_eq_bot
    (hsc : ∀ (z w : M) (η ζ : Path z w), (∀ t, η t ∈ C.surface) → (∀ t, ζ t ∈ C.surface) →
      η.Homotopic ζ) {x : M} (hx : x ∈ C.surface) (γ : Path x₀ x) :
    pi1Image C.surface ⟨x, hx⟩ γ = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_
  obtain ⟨l, hl, e⟩ := (mem_pi1Image_iff hx γ).1 hg
  rw [Path.Homotopic.Quotient.eq.2 (hsc _ _ l (Path.refl x) hl fun _ => hx),
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl] at e
  have e' := congrArg (fun u => u.trans (qmk γ).symm) e
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at e'
  exact inv_eq_one.1 e'

/-- A marking of a collared set by pieces, colours and the parts of the colours off the set. -/
structure CutMarking (C : TwoSidedCut M) (x₀ : M) (ι : Type*) (J : ι → Type*) (κ : Type*)
    where
  /-- The point of a piece. -/
  point : ι → M
  /-- It is off the set. -/
  point_mem : ∀ i, point i ∈ C.surfaceᶜ
  /-- The path to it. -/
  path : ∀ i, Path x₀ (point i)
  /-- The group of a piece is not trivial. -/
  piece_ne_bot : ∀ i, pi1Image C.surfaceᶜ ⟨point i, point_mem i⟩ (path i) ≠ ⊥
  /-- The group of a piece is indecomposable. -/
  piece_fixes : ∀ i, FixesVertexInTrees (pi1Image C.surfaceᶜ ⟨point i, point_mem i⟩ (path i))
  /-- Every piece with a nontrivial group is marked. -/
  piece_cover : ∀ (x : M) (hx : x ∈ C.surfaceᶜ) (q : Path x₀ x),
    pi1Image C.surfaceᶜ ⟨x, hx⟩ q ≠ ⊥ → ∃ i, JoinedIn C.surfaceᶜ (point i) x
  /-- A piece is marked once. -/
  piece_unique : ∀ i i', JoinedIn C.surfaceᶜ (point i) (point i') → i = i'
  /-- The colours. -/
  col : κ → Set M
  /-- They are colours of the set. -/
  isColour : ∀ b, IsCutColour C (col b)
  /-- The point of a colour. -/
  base : κ → M
  /-- It is in the colour. -/
  base_mem : ∀ b, base b ∈ col b
  /-- The path to it. -/
  basePath : ∀ b, Path x₀ (base b)
  /-- The colour of a part. -/
  colour : ∀ i, J i → κ
  /-- The point of a part. -/
  compPoint : ∀ i, J i → M
  /-- It is in the colour off the set. -/
  compPoint_mem : ∀ i j, compPoint i j ∈ col (colour i j) \ C.surface
  /-- The path to it in its piece. -/
  inPiece : ∀ i j, Path (point i) (compPoint i j)
  /-- It is off the set. -/
  inPiece_mem : ∀ i j t, inPiece i j t ∈ C.surfaceᶜ
  /-- The path to it along its colour. -/
  inColour : ∀ i j, Path (base (colour i j)) (compPoint i j)
  /-- It is in the colour. -/
  inColour_mem : ∀ i j t, inColour i j t ∈ col (colour i j)
  /-- The group of a part is not trivial. -/
  comp_ne_bot : ∀ i j, pi1Image (col (colour i j) \ C.surface) ⟨compPoint i j, compPoint_mem i j⟩
    ((path i).trans (inPiece i j)) ≠ ⊥
  /-- The group of a part is indecomposable. -/
  comp_fixes : ∀ i j, FixesVertexInTrees (pi1Image (col (colour i j) \ C.surface)
    ⟨compPoint i j, compPoint_mem i j⟩ ((path i).trans (inPiece i j)))
  /-- Every part of a colour with a nontrivial group is marked once. -/
  comp_cover : ∀ b (x : M) (hx : x ∈ col b \ C.surface) (q : Path x₀ x),
    pi1Image (col b \ C.surface) ⟨x, hx⟩ q ≠ ⊥ → ∃! p : Σ i, J i,
      colour p.1 p.2 = b ∧ JoinedIn (col b \ C.surface) (compPoint p.1 p.2) x

namespace CutMarking

variable {ι : Type*} {J : ι → Type*} {κ : Type*} (K : CutMarking C x₀ ι J κ)

/-- The element carrying a part into the part of the tree of its colour. -/
def carry (i : ι) (j : J i) : FundamentalGroup M x₀ :=
  (exists_smul_of_eq (W := univ) (mem_univ (K.compPoint i j))
    ((K.path i).trans (K.inPiece i j)) ((K.basePath _).trans (K.inColour i j))).choose

theorem carry_spec (i : ι) (j : J i) :
    (K.carry i j)⁻¹.toPath.trans (qmk ((K.path i).trans (K.inPiece i j))) =
      qmk ((K.basePath _).trans (K.inColour i j)) :=
  (exists_smul_of_eq (W := univ) (mem_univ (K.compPoint i j))
    ((K.path i).trans (K.inPiece i j)) ((K.basePath _).trans (K.inColour i j))).choose_spec.1

/-- The vertex of a piece. -/
def vertex (i : ι) : Piece x₀ C.surfaceᶜ := Piece.of (K.point_mem i) (qmk (K.path i))

theorem carry_smul_vertex (i : ι) (j : J i) :
    K.carry i j • K.vertex i = Piece.of (W := C.surfaceᶜ) (K.compPoint_mem i j).2
      (qmk ((K.basePath _).trans (K.inColour i j))) := by
  rw [← K.carry_spec i j, ← Piece.smul_of]
  refine congrArg _ (Piece.of_eq_of_iff.2 ⟨K.inPiece i j, K.inPiece_mem i j, ?_⟩)
  rw [Path.Homotopic.Quotient.mk_trans]

theorem mem_orbit_vertex_iff (i : ι) {x : M} (hx : x ∈ C.surfaceᶜ) (q : Path x₀ x) :
    Piece.of hx (qmk q) ∈ orbit (FundamentalGroup M x₀) (K.vertex i) ↔
      JoinedIn C.surfaceᶜ (K.point i) x := by
  constructor
  · rintro ⟨g, h⟩
    obtain ⟨η, hη, -⟩ := Piece.of_eq_of_iff.1 ((Piece.smul_of _ _ _).symm.trans h)
    exact ⟨η, hη⟩
  · rintro ⟨η, hη⟩
    obtain ⟨g, hg, -⟩ := exists_smul_of_eq hx ((K.path i).trans η) q
    refine ⟨g, ?_⟩
    show g • Piece.of (K.point_mem i) (qmk (K.path i)) = _
    rw [Piece.smul_of]
    refine Piece.of_eq_of_iff.2 ⟨η, hη, ?_⟩
    rw [← hg, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

end CutMarking

variable [T2Space M]

/-- **The group acts on the tree of a cut by discs freely on the edges.** -/
theorem isFreeOnEdges_graph [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (hsc : ∀ (z w : M) (η ζ : Path z w), (∀ t, η t ∈ C.surface) → (∀ t, ζ t ∈ C.surface) →
      η.Homotopic ζ) :
    IsFreeOnEdges (FundamentalGroup M x₀) (C.graph x₀) where
  isTree := C.isTree_graph hloc
  adj g u v h := by
    rcases (C.graph_adj_iff hloc).1 h with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · rw [← C.minus_smul, ← C.plus_smul]
      exact C.adj_ends hloc _
    · rw [← C.minus_smul, ← C.plus_smul]
      exact (C.adj_ends hloc _).symm
  eq_one g u v h hs := by
    rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have key : ∀ e : Piece x₀ C.surface, g • C.minus e = C.minus e →
          g • C.plus e = C.plus e → g = 1 := by
        intro e hm hp
        rw [← C.minus_smul] at hm
        rw [← C.plus_smul] at hp
        have hge := C.ends_injective hloc hm hp
        obtain ⟨x, hx, q, rfl⟩ := e.exists_of
        induction q using Path.Homotopic.Quotient.ind with | mk γ => ?_
        rw [Piece.smul_mk_eq_iff, pi1Image_surface_eq_bot hsc, Subgroup.mem_bot] at hge
        exact hge
      rcases (C.graph_adj_iff hloc).1 h with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      exacts [key e h1 h2, key e h2 h1]
    · exact (C.noInversion hloc g h h1 h2).elim

/-- **The stabiliser of a colour at a vertex of its part is the group of the colour off the set
there.** -/
theorem IsCutColour.inf_stabilizer_eq [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (hsc : ∀ (z w : M) (η ζ : Path z w), (∀ t, η t ∈ C.surface) → (∀ t, ζ t ∈ C.surface) →
      η.Homotopic ζ)
    {B : Set M} (hB : IsCutColour C B) (hy : y ∈ B) (β : Path x₀ y) {x : M}
    (hx : x ∈ B \ C.surface) (α : Path y x) (hα : ∀ t, α t ∈ B) :
    pi1Image B ⟨y, hy⟩ β ⊓
        stabilizer (FundamentalGroup M x₀) (Piece.of (W := C.surfaceᶜ) hx.2 (qmk (β.trans α))) =
      pi1Image (B \ C.surface) ⟨x, hx⟩ (β.trans α) := by
  ext g
  rw [Subgroup.mem_inf, stabilizer_of]
  constructor
  · rintro ⟨hg, hg'⟩
    obtain ⟨l, hl, e⟩ := (mem_pi1Image_iff hy β).1 hg
    rw [← Piece.smul_mk_eq_iff, Piece.smul_of, Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.trans_assoc, e, Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.mk_trans] at hg'
    obtain ⟨η, hη, e'⟩ := hB.exists_path_of_eq hloc hsc (qmk β) hx hx α (l.trans α) hα
      (fun t => by
        rw [Path.trans_apply]
        split_ifs <;> first | exact hl _ | exact hα _) hg'.symm
    refine (mem_pi1Image_iff hx _).2 ⟨η, hη, ?_⟩
    rw [Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc, e,
      Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans, e']
  · intro hg
    obtain ⟨η, hη, e⟩ := (mem_pi1Image_iff hx _).1 hg
    refine ⟨(mem_pi1Image_iff hy β).2 ⟨(α.trans η).trans α.symm, fun t => ?_, ?_⟩,
      (mem_pi1Image_iff hx.2 _).2 ⟨η, fun t => (hη t).2, e⟩⟩
    · simp only [Path.trans_apply, Path.symm_apply]
      split_ifs <;> first | exact hα _ | exact (hη _).1
    · have e' := congrArg (fun u => u.trans (qmk α).symm) e
      simpa only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.trans_refl] using e'

namespace CutMarking

variable {ι : Type*} {J : ι → Type*} {κ : Type*} (K : CutMarking C x₀ ι J κ)
variable [PathConnectedSpace M] [LocallyPathConnectedSpace M]

/-- **The piece tree of a marked cut by discs.** -/
def toPieceTree
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (hsc : ∀ (z w : M) (η ζ : Path z w), (∀ t, η t ∈ C.surface) → (∀ t, ζ t ∈ C.surface) →
      η.Homotopic ζ) :
    PieceTree (FundamentalGroup M x₀) ι J κ where
  Vertex := Piece x₀ C.surfaceᶜ
  graph := C.graph x₀
  isFreeOnEdges := isFreeOnEdges_graph hloc hsc
  vertex := K.vertex
  vertex_ne_bot i := by
    rw [vertex, stabilizer_of]
    exact K.piece_ne_bot i
  vertex_fixes i := by
    rw [vertex, stabilizer_of]
    exact K.piece_fixes i
  existsUnique_vertex v hv := by
    obtain ⟨x, hx, q, rfl⟩ := v.exists_of
    induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
    rw [stabilizer_of] at hv
    obtain ⟨i, hi⟩ := K.piece_cover x hx q hv
    exact ⟨i, (K.mem_orbit_vertex_iff i hx q).2 hi, fun i' hi' =>
      K.piece_unique i' i (((K.mem_orbit_vertex_iff i' hx q).1 hi').trans hi.symm)⟩
  colour := K.colour
  surf i j := pi1Image (K.col (K.colour i j) \ C.surface)
    ⟨K.compPoint i j, K.compPoint_mem i j⟩ ((K.path i).trans (K.inPiece i j))
  sub b := pi1Image (K.col b) ⟨K.base b, K.base_mem b⟩ (K.basePath b)
  part b := colourPart C (K.col b) (K.basePath b)
  part_nonempty b := by
    by_cases hy : K.base b ∈ C.surface
    · have hB := (K.isColour b).collar_mem_iff ⟨_, hy⟩
      refine ⟨_, C.collar (⟨_, hy⟩, 1), fun h => one_ne_zero (C.collar_mem_surface_iff.1 h),
        (C.fibrePath ⟨_, hy⟩ 0 1).cast (C.collar_zero ⟨_, hy⟩).symm rfl, fun t => ?_, rfl⟩
      rw [Path.cast_coe, TwoSidedCut.fibrePath_apply]
      exact (hB _).2 (K.base_mem b)
    · exact ⟨_, K.base b, hy, Path.refl _, fun _ => K.base_mem b, rfl⟩
  part_connected b := (K.isColour b).preconnected_colourPart hloc (K.base_mem b) _
  part_invariant b h hh v hv := IsCutColour.smul_mem (K.base_mem b) hh hv
  carry := K.carry
  carry_mem i j := by
    rw [K.carry_smul_vertex]
    exact ⟨_, (K.compPoint_mem i j).2, K.inColour i j, K.inColour_mem i j,
      congrArg _ (Path.Homotopic.Quotient.mk_trans _ _)⟩
  inf_stabilizer i j := by
    rw [K.carry_smul_vertex, (K.isColour _).inf_stabilizer_eq hloc hsc (K.base_mem _) _
      (K.compPoint_mem i j) _ (K.inColour_mem i j), ← stabilizer_of, ← stabilizer_of,
      ← K.carry_spec i j, ← Piece.smul_of, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  surf_ne_bot := K.comp_ne_bot
  surf_fixes := K.comp_fixes
  part_cover b v hv hne := by
    obtain ⟨x, hx, α, hα, rfl⟩ := hv
    have hxB : x ∈ K.col b \ C.surface := ⟨α.target ▸ hα 1, hx⟩
    rw [← Path.Homotopic.Quotient.mk_trans, (K.isColour b).inf_stabilizer_eq hloc hsc
      (K.base_mem b) _ hxB α hα] at hne
    have key : ∀ p : Σ i, J i, K.colour p.1 p.2 = b →
        (JoinedIn (K.col b \ C.surface) (K.compPoint p.1 p.2) x ↔
          ∃ h ∈ pi1Image (K.col b) ⟨K.base b, K.base_mem b⟩ (K.basePath b),
            Piece.of (W := C.surfaceᶜ) hx ((qmk (K.basePath b)).trans (qmk α)) =
              h • K.carry p.1 p.2 • K.vertex p.1) := by
      rintro ⟨i, j⟩ hp
      dsimp only at hp ⊢
      subst hp
      rw [K.carry_smul_vertex]
      constructor
      · rintro ⟨η, hη⟩
        let l := (α.trans η.symm).trans (K.inColour i j).symm
        have hl : ∀ t, l t ∈ K.col (K.colour i j) := fun t => by
          simp only [l, Path.trans_apply, Path.symm_apply]
          split_ifs <;> first | exact K.inColour_mem i j _ | exact (hη _).1 | exact hα _
        obtain ⟨h, hh, -⟩ := exists_smul_of_eq (W := univ) (mem_univ _) (K.basePath _)
          ((K.basePath _).trans l)
        have hh' := hh.trans (Path.Homotopic.Quotient.mk_trans _ _)
        refine ⟨h, (mem_pi1Image_iff _ _).2 ⟨l, hl, hh'⟩, ?_⟩
        rw [Piece.smul_of, Path.Homotopic.Quotient.mk_trans,
          ← Path.Homotopic.Quotient.trans_assoc, hh', eq_comm]
        refine Piece.of_eq_of_iff.2 ⟨η, fun t => (hη t).2, ?_⟩
        simp only [l, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl]
      · rintro ⟨h, hh, e⟩
        obtain ⟨l, hl, hh'⟩ := (mem_pi1Image_iff _ _).1 hh
        rw [Piece.smul_of, Path.Homotopic.Quotient.mk_trans,
          ← Path.Homotopic.Quotient.trans_assoc, hh', Path.Homotopic.Quotient.trans_assoc,
          ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.mk_trans (K.basePath _), eq_comm] at e
        obtain ⟨η, hη, -⟩ := (K.isColour _).exists_path_of_eq hloc hsc (qmk (K.basePath _))
          (K.compPoint_mem i j) hxB (l.trans (K.inColour i j)) α (fun t => by
            rw [Path.trans_apply]
            split_ifs <;> first | exact hl _ | exact K.inColour_mem i j _) hα e
        exact ⟨η, hη⟩
    obtain ⟨p, ⟨hp, hj⟩, hu⟩ := K.comp_cover b x hxB _ hne
    exact ⟨p, ⟨hp, (key p hp).1 hj⟩, fun p' hp' => hu p' ⟨hp'.1, (key p' hp'.1).2 hp'.2⟩⟩

end CutMarking

end LowDimensionalTopology

end
