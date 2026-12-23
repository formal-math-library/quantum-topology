/-
Reflections of a double.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.Basic
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Tree

/-!
# Reflections of a double

Let the seam of a double have a collar that the flip turns round, and let the fundamental group of
the double have no involution.  An element whose product with its flip is trivial gives, with the
flip, an involution of the tree of the seam; it fixes no vertex, so it inverts exactly one edge,
and the element is the crossing of that edge.  An element that commutes with this involution fixes
the edge, so it is carried by the seam.

## Main results

* `LowDimensionalTopology.Doubling.exists_eq_crossing`: such elements are crossings.
* `LowDimensionalTopology.Doubling.mul_crossing_eq_iff`: the twisted centraliser of a crossing.
-/

noncomputable section

open Set Topology
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology

/-- An involution of a tree fixes a vertex or inverts an edge. -/
theorem exists_fixed_or_inverted {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (f : T →g T)
    (hf : ∀ v, f (f v) = v) : (∃ v, f v = v) ∨ ∃ u, T.Adj u (f u) := by
  obtain ⟨v⟩ := hT.connected.nonempty
  obtain ⟨p, hp, huniq⟩ := hT.existsUnique_path v (f v)
  have hinj : Function.Injective f := Function.LeftInverse.injective hf
  have hq : ((p.map f).copy rfl (hf v)).reverse.IsPath := by
    rw [SimpleGraph.Walk.isPath_reverse_iff, SimpleGraph.Walk.isPath_copy]
    exact hp.map hinj
  have hmove : ∀ k ≤ p.length, f (p.getVert k) = p.getVert (p.length - k) := fun k hk => by
    have h := congrArg (fun w => SimpleGraph.Walk.getVert w (p.length - k)) (huniq _ hq)
    simp only [SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.length_copy,
      SimpleGraph.Walk.length_map, SimpleGraph.Walk.getVert_copy,
      SimpleGraph.Walk.getVert_map] at h
    rwa [Nat.sub_sub_self hk] at h
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' p.length
  · exact .inl ⟨p.getVert m, (hmove m (by omega)).trans (congrArg p.getVert (by omega))⟩
  · refine .inr ⟨p.getVert m, ?_⟩
    rw [hmove m (by omega), show p.length - m = m + 1 by omega]
    exact p.adj_getVert_succ (by omega)

/-- An involution of a tree inverts at most one edge. -/
theorem eq_of_inverted {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (f : T →g T)
    (hf : ∀ v, f (f v) = v) {u u' : V} (hu : T.Adj u (f u)) (hu' : T.Adj u' (f u')) :
    s(u', f u') = s(u, f u) := by
  classical
  by_contra hne
  have hb : T.IsBridge s(u, f u) := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hT.isAcyclic hu
  let T' := T.deleteEdges {s(u, f u)}
  have hadj : T'.Adj u' (f u') := by simp [T', hu', hne]
  let f' : T' →g T' := ⟨f, fun {a b} h => by
    rw [SimpleGraph.deleteEdges_adj, mem_singleton_iff] at h ⊢
    refine ⟨f.map_adj h.1, fun e => h.2 ?_⟩
    have := congrArg (Sym2.map f) e
    simpa [hf, Sym2.eq_swap] using this⟩
  refine SimpleGraph.isBridge_iff.1 hb (?_ : T'.Reachable u (f u))
  -- each vertex stays joined to one end
  have hside : ∀ {a b : V}, T.Walk a b → T'.Reachable a b ∨ T'.Reachable a u ∨
      T'.Reachable a (f u) := fun {a b} w => by
    induction w with
    | nil => exact .inl .rfl
    | @cons a c b h w ih =>
      by_cases he : s(a, c) = s(u, f u)
      · rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [.inr (.inl .rfl), .inr (.inr .rfl)]
      · have hac : T'.Reachable a c := SimpleGraph.Adj.reachable (by simp [T', h, he])
        exact ih.imp hac.trans (Or.imp hac.trans hac.trans)
  obtain ⟨w⟩ := hT.connected.preconnected u' u
  rcases hside w with h | h | h
  · exact (h.symm.trans hadj.reachable).trans (h.map f')
  · exact (h.symm.trans hadj.reachable).trans (h.map f')
  · have h' : T'.Reachable (f u') u := hf u ▸ h.map f'
    exact (h'.symm.trans hadj.reachable.symm).trans h

namespace Doubling

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] (D : Doubling X M) (a₀ : D.seam)

/-- The flip on pieces over a set that it keeps. -/
def pushPiece {W : Set M} (hW : MapsTo D.flip W W) :
    Canon.Piece (D.base a₀) W → Canon.Piece (D.base a₀) W :=
  _root_.Quotient.map (fun a => ⟨⟨D.flip a.1, hW a.1.2⟩, D.flipPath a₀ a.2⟩) fun a b ⟨η, h⟩ => by
    refine ⟨η.map (continuous_induced_rng.2 (D.flip.continuous.comp continuous_subtype_val)
      : Continuous fun z : W => (⟨D.flip z, hW z.2⟩ : W)), ?_⟩
    show D.flipPath a₀ b.2 = _
    rw [h, D.flipPath_trans]
    rfl

/-- The flip of the piece of a class. -/
theorem pushPiece_of {W : Set M} (hW : MapsTo D.flip W W) {z : M} (hz : z ∈ W)
    (p : Quotient (D.base a₀) z) :
    D.pushPiece a₀ hW (Canon.Piece.of hz p) = Canon.Piece.of (hW hz) (D.flipPath a₀ p) :=
  rfl

/-- The flip twists the action. -/
theorem pushPiece_smul {W : Set M} (hW : MapsTo D.flip W W) (g : FundamentalGroup M (D.base a₀))
    (v : Canon.Piece (D.base a₀) W) :
    D.pushPiece a₀ hW (g • v) = D.flipHom a₀ g • D.pushPiece a₀ hW v := by
  obtain ⟨z, hz, p, rfl⟩ := v.exists_of
  rw [pushPiece_of, Canon.Piece.smul_of, Canon.Piece.smul_of, pushPiece_of, D.flipPath_trans_loop,
    ← map_inv, D.toPath_flipHom]

/-- The flip on pieces is an involution. -/
theorem pushPiece_pushPiece {W : Set M} (hW : MapsTo D.flip W W) (v : Canon.Piece (D.base a₀) W) :
    D.pushPiece a₀ hW (D.pushPiece a₀ hW v) = v := by
  obtain ⟨z, hz, p, rfl⟩ := v.exists_of
  rw [pushPiece_of, pushPiece_of]
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  have h : D.flipPath a₀ (D.flipPath a₀ (qmk p)) = (qmk p).cast rfl (D.flip_flip z) := by
    simp only [flipPath, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg qmk (Path.ext (funext fun t => D.flip_flip (p t)))
  rw [h, Canon.Piece.of_cast (D.flip_flip z) _ hz]

/-- What is asked of the seam as a collared set: it is the fixed set, the flip turns its collar
round, and the double has no involution. -/
structure IsFlipCut (C : Canon.TwoSidedCut M) : Prop where
  /-- The collared set is the seam. -/
  surface_eq : C.surface = D.copy false '' D.seam
  /-- The flip turns the collar round. -/
  flip_collar : ∀ s t, D.flip (C.collar (s, t)) = C.collar (s, -t)
  /-- Small loops are null. -/
  smallLoops : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
    l.Homotopic (Path.refl a)
  /-- The group has no involution. -/
  noInvolution : ∀ g : FundamentalGroup M (D.base a₀), g * g = 1 → g = 1

variable {D a₀} {C : Canon.TwoSidedCut M} (hC : D.IsFlipCut a₀ C)

include hC

/-- The flip keeps the seam. -/
theorem IsFlipCut.mapsTo_surface : MapsTo D.flip C.surface C.surface := fun z hz => by
  rwa [D.flip_eq_self_iff.2 (hC.surface_eq ▸ hz)]

/-- The flip keeps what is off the seam. -/
theorem IsFlipCut.mapsTo_compl : MapsTo D.flip C.surfaceᶜ C.surfaceᶜ := fun z hz h =>
  hz (D.flip_flip z ▸ hC.mapsTo_surface h)

/-- The flip exchanges the two ends of an edge. -/
theorem IsFlipCut.pushPiece_side {a : ℝ} (ha : a ≠ 0) (e : Canon.Piece (D.base a₀) C.surface) :
    D.pushPiece a₀ hC.mapsTo_compl (C.side ha e) =
      C.side (neg_ne_zero.2 ha) (D.pushPiece a₀ hC.mapsTo_surface e) := by
  obtain ⟨x, hx, p, rfl⟩ := e.exists_of
  rw [C.side_of, pushPiece_of, pushPiece_of, C.side_of]
  have hfix : D.flip x = x := D.flip_eq_self_iff.2 (hC.surface_eq ▸ hx)
  have hz : D.flip (C.collar (⟨x, hx⟩, a)) = C.collar (⟨D.flip x, hC.mapsTo_surface hx⟩, -a) := by
    rw [hC.flip_collar]
    congr
    exact hfix.symm
  have key : D.flipPath a₀ (p.trans (C.out ⟨x, hx⟩ a)) =
      ((D.flipPath a₀ p).trans (C.out ⟨D.flip x, hC.mapsTo_surface hx⟩ (-a))).cast rfl hz := by
    rw [D.flipPath_trans, trans_cast rfl rfl hz, Path.Homotopic.Quotient.cast_rfl_rfl]
    congr 1
    rw [C.out_eq, C.out_eq, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    refine congrArg qmk (Path.ext (funext fun u => ?_))
    simp only [Path.map_coe, Path.cast_coe, Function.comp_apply, C.fibrePath_apply,
      hC.flip_collar]
    congr 1
    exact Prod.ext (Subtype.ext hfix.symm) (by simp [AffineMap.lineMap_apply_ring'])
  rw [key, Canon.Piece.of_cast hz]

/-- The involution of the tree of an element. -/
def IsFlipCut.mirror (c : FundamentalGroup M (D.base a₀)) :
    Canon.Piece (D.base a₀) C.surfaceᶜ → Canon.Piece (D.base a₀) C.surfaceᶜ :=
  fun v => c • D.pushPiece a₀ hC.mapsTo_compl v

/-- It is an involution when the element times its flip is trivial. -/
theorem IsFlipCut.mirror_mirror {c : FundamentalGroup M (D.base a₀)}
    (hc : c * D.flipHom a₀ c = 1) (v : Canon.Piece (D.base a₀) C.surfaceᶜ) :
    hC.mirror c (hC.mirror c v) = v := by
  rw [mirror, mirror, D.pushPiece_smul, D.pushPiece_pushPiece, ← mul_smul, hc, one_smul]

/-- It carries ends to opposite ends. -/
theorem IsFlipCut.mirror_ends (c : FundamentalGroup M (D.base a₀))
    (e : Canon.Piece (D.base a₀) C.surface) :
    hC.mirror c (C.minus e) = C.plus (c • D.pushPiece a₀ hC.mapsTo_surface e) ∧
      hC.mirror c (C.plus e) = C.minus (c • D.pushPiece a₀ hC.mapsTo_surface e) := by
  rw [C.plus_smul, C.minus_smul, mirror, mirror, Canon.TwoSidedCut.minus, Canon.TwoSidedCut.plus,
    hC.pushPiece_side, hC.pushPiece_side]
  simp

variable [T2Space M]

/-- No vertex is fixed, as the flip exchanges the copies. -/
theorem IsFlipCut.mirror_ne (c : FundamentalGroup M (D.base a₀))
    (v : Canon.Piece (D.base a₀) C.surfaceᶜ) : hC.mirror c v ≠ v := fun h => by
  obtain ⟨z, hz, p, rfl⟩ := v.exists_of
  rw [mirror, pushPiece_of, Canon.Piece.smul_of, Canon.Piece.of_eq_of_iff] at h
  obtain ⟨η, hη, -⟩ := h
  obtain ⟨b, x, rfl⟩ := D.exists_copy z
  have hoff : ∀ {b : Bool} {x : X}, D.copy b x ∈ C.surfaceᶜ → x ∉ D.seam := fun {b x} h hx =>
    h (hC.surface_eq ▸ ⟨x, hx, D.copy_seam hx false b⟩)
  have hsub : range η ⊆ (range (D.copy false))ᶜ ∪ (range (D.copy true))ᶜ := by
    rintro w ⟨t, rfl⟩
    rw [← compl_inter]
    rintro ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩⟩
    exact absurd (D.eq_of_copy_eq (h₁.trans h₂.symm) (hoff (h₁ ▸ hη t))) Bool.false_ne_true
  have hdis : Disjoint (range (D.copy false))ᶜ (range (D.copy true))ᶜ := disjoint_left.2
    fun w h₁ h₂ => by
      obtain ⟨b', x', rfl⟩ := D.exists_copy w
      cases b'
      exacts [h₁ (mem_range_self x'), h₂ (mem_range_self x')]
  have hends : ∀ b', D.copy b' x ∈ range η ∧ D.copy b' x ∉ range (D.copy (!b')) := fun b' => by
    refine ⟨?_, fun ⟨x', h⟩ => ?_⟩
    · by_cases hb : b' = b
      · subst hb
        exact ⟨1, η.target⟩
      · obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
        exact ⟨0, η.source.trans (D.flip_copy b x)⟩
    · simpa using D.eq_of_copy_eq h.symm (hoff hz)
  rcases (isPreconnected_range η.continuous).subset_or_subset
      (D.isClosed_range_copy false).isOpen_compl (D.isClosed_range_copy true).isOpen_compl hdis hsub
    with h | h
  · exact h (hends false).1 (mem_range_self x)
  · exact h (hends true).1 (mem_range_self x)

variable [PathConnectedSpace M] [LocallyPathConnectedSpace M]

/-- The involution as a map of the tree. -/
def IsFlipCut.mirrorHom (c : FundamentalGroup M (D.base a₀)) :
    C.graph (D.base a₀) →g C.graph (D.base a₀) where
  toFun := hC.mirror c
  map_rel' {u v} h := by
    rcases (C.graph_adj_iff hC.smallLoops).1 h with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · rw [(hC.mirror_ends c e).1, (hC.mirror_ends c e).2]
      exact (C.adj_ends hC.smallLoops _).symm
    · rw [(hC.mirror_ends c e).1, (hC.mirror_ends c e).2]
      exact C.adj_ends hC.smallLoops _

/-- **An element whose product with its flip is trivial is a crossing.** -/
theorem IsFlipCut.exists_eq_crossing {c : FundamentalGroup M (D.base a₀)}
    (hc : c * D.flipHom a₀ c = 1) :
    ∃ (a : D.seam) (p : Quotient (D.base a₀) (D.copy false a)), c = D.crossing a₀ p := by
  obtain ⟨v, hv⟩ | ⟨u, hu⟩ := exists_fixed_or_inverted (C.isTree_graph hC.smallLoops)
    (hC.mirrorHom c) (hC.mirror_mirror hc)
  · exact absurd hv (hC.mirror_ne c v)
  -- the edge between the two vertices is kept
  obtain ⟨e, he⟩ : ∃ e, c • D.pushPiece a₀ hC.mapsTo_surface e = e := by
    rcases (C.graph_adj_iff hC.smallLoops).1 hu with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
    · refine ⟨e, C.ends_injective hC.smallLoops ?_ ?_⟩
      · rw [← (hC.mirror_ends c e).2, h2]
        exact (hC.mirror_mirror hc u).trans h1.symm
      · rw [← (hC.mirror_ends c e).1, h1]
        exact h2.symm
    · refine ⟨e, C.ends_injective hC.smallLoops ?_ ?_⟩
      · rw [← (hC.mirror_ends c e).2, h2]
        exact h1.symm
      · rw [← (hC.mirror_ends c e).1, h1]
        exact (hC.mirror_mirror hc u).trans h2.symm
  obtain ⟨z, hz, q, rfl⟩ := e.exists_of
  obtain ⟨x, hx, rfl⟩ : z ∈ D.copy false '' D.seam := hC.surface_eq ▸ hz
  rw [pushPiece_of, Canon.Piece.smul_of, Canon.Piece.of_eq_of_iff] at he
  obtain ⟨η, hη, hq⟩ := he
  let a : D.seam := ⟨x, hx⟩
  let η' : Path (D.copy false a) (D.copy false a) := η.cast (D.flip_seam a).symm rfl
  have hfix : (qmk η').map D.flip = (qmk η').cast (D.flip_seam a) (D.flip_seam a) := by
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg qmk (Path.ext (funext fun t =>
      D.flip_eq_self_iff.2 (hC.surface_eq ▸ hη t)))
  refine ⟨a, q, ?_⟩
  -- the loop in the seam is an involution, so it is trivial
  have hq' : q = (c⁻¹.toPath.trans (D.flipTo a₀ (a := a) q)).trans (qmk η') := by
    conv_lhs => rw [hq]
    rw [flipTo, flipPath]
    induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
    induction c⁻¹.toPath using Path.Homotopic.Quotient.ind with | mk d => ?_
    simp only [η', ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
      ← Path.Homotopic.Quotient.mk_trans]
    refine congrArg qmk (Path.ext (funext fun t => ?_))
    simp only [Path.trans_apply, Path.cast_coe, Path.map_coe]
  have hflip : D.flipTo a₀ (a := a) q =
      ((D.flipHom a₀ c⁻¹).toPath.trans q).trans (qmk η') := by
    conv_lhs => rw [hq']
    rw [flipTo, map_trans_quotient, hfix,
      trans_cast (D.flip_seam a₀).symm (D.flip_seam a).symm (D.flip_seam a).symm,
      Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl, ← flipTo,
      D.flipTo_trans_loop, D.flipTo_flipTo, D.toPath_flipHom]
  have hinv : (D.flipHom a₀ c⁻¹).toPath = c.toPath := by
    rw [map_inv, show D.flipHom a₀ c = c⁻¹ from eq_inv_of_mul_eq_one_right hc, inv_inv]
  rw [hinv] at hflip
  have hq2 : q.trans ((qmk η').trans (qmk η')) = q := by
    conv_rhs => rw [hq', hflip]
    rw [← Path.Homotopic.Quotient.trans_assoc c⁻¹.toPath,
      ← Path.Homotopic.Quotient.trans_assoc c⁻¹.toPath,
      show c⁻¹.toPath.trans c.toPath = Path.Homotopic.Quotient.refl _ from
        congrArg FundamentalGroup.toPath (mul_inv_cancel c),
      Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_assoc]
  have hone : qmk η' = Path.Homotopic.Quotient.refl _ := by
    have h := hC.noInvolution (FundamentalGroup.fromPath ((q.trans (qmk η')).trans q.symm)) (by
      show FundamentalGroup.fromPath (((q.trans (qmk η')).trans q.symm).trans
        ((q.trans (qmk η')).trans q.symm)) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.refl _)
      congr 1
      rw [Path.Homotopic.Quotient.trans_assoc (q.trans (qmk η')) q.symm,
        ← Path.Homotopic.Quotient.trans_assoc q.symm, ← Path.Homotopic.Quotient.trans_assoc q.symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
        ← Path.Homotopic.Quotient.trans_assoc (q.trans (qmk η')),
        Path.Homotopic.Quotient.trans_assoc q, hq2, Path.Homotopic.Quotient.trans_symm])
    have h' : (q.trans (qmk η')).trans q.symm = Path.Homotopic.Quotient.refl _ :=
      congrArg FundamentalGroup.toPath h
    have h'' := congrArg (fun r => q.symm.trans (r.trans q)) h'
    simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.trans_assoc q.symm q] using h''
  rw [hone, Path.Homotopic.Quotient.trans_refl] at hflip
  show c = FundamentalGroup.fromPath ((D.flipTo a₀ (a := a) q).trans q.symm)
  rw [hflip, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]

/-- **The twisted centraliser of a crossing is carried by the seam.** -/
theorem IsFlipCut.mul_crossing_eq_iff {a : D.seam} (p : Quotient (D.base a₀) (D.copy false a))
    (g : FundamentalGroup M (D.base a₀)) :
    g * D.crossing a₀ p = D.crossing a₀ p * D.flipHom a₀ g ↔
      ∃ l : Path (D.copy false a) (D.copy false a), (∀ t, l t ∈ C.surface) ∧
        g.toPath = p.trans ((qmk l).trans p.symm) := by
  have ha : D.copy false a ∈ C.surface := hC.surface_eq ▸ mem_image_of_mem _ a.2
  constructor
  · intro hg
    set c := D.crossing a₀ p with hc
    set e : Canon.Piece (D.base a₀) C.surface := Canon.Piece.of ha p with he
    have hkeep : c • D.pushPiece a₀ hC.mapsTo_surface e = e := by
      rw [he, pushPiece_of, Canon.Piece.smul_of]
      show Canon.Piece.of _ (((D.flipTo a₀ p).trans p.symm).symm.trans (D.flipPath a₀ p)) = _
      have h : ((D.flipTo a₀ p).trans p.symm).symm.trans (D.flipPath a₀ p) =
          p.cast rfl (D.flip_seam a) := by
        rw [show D.flipPath a₀ p = (D.flipTo a₀ p).cast rfl (D.flip_seam a) by
          rw [flipTo, flipPath, Path.Homotopic.Quotient.cast_cast],
          ← Path.Homotopic.Quotient.cast_rfl_rfl (Quotient.symm ((D.flipTo a₀ p).trans p.symm)),
          ← trans_cast rfl rfl (D.flip_seam a)]
        congr 1
        generalize D.flipTo a₀ p = B
        induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
        induction B using Path.Homotopic.Quotient.ind with | mk B => ?_
        simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
          Path.trans_symm, Path.symm_symm]
        simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl]
      rw [h, Canon.Piece.of_cast (D.flip_seam a) _ ha]
    have hge : c • D.pushPiece a₀ hC.mapsTo_surface (g • e) = g • e := by
      rw [D.pushPiece_smul, ← mul_smul, ← hg, mul_smul, hkeep]
    have hinv : ∀ e', c • D.pushPiece a₀ hC.mapsTo_surface e' = e' →
        (C.graph (D.base a₀)).Adj (C.minus e') (hC.mirrorHom c (C.minus e')) := fun e' h => by
      show (C.graph (D.base a₀)).Adj _ (hC.mirror c _)
      rw [(hC.mirror_ends c e').1, h]
      exact C.adj_ends hC.smallLoops e'
    have h := eq_of_inverted (C.isTree_graph hC.smallLoops) (hC.mirrorHom c)
      (hC.mirror_mirror (D.crossing_mul_flipHom a₀ p)) (hinv e hkeep) (hinv _ hge)
    change s(C.minus (g • e), hC.mirror c _) = s(C.minus e, hC.mirror c _) at h
    rw [(hC.mirror_ends c (g • e)).1, (hC.mirror_ends c e).1, hge, hkeep, Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hfix := C.ends_injective hC.smallLoops h1 h2
      rw [he, Canon.Piece.smul_of, Canon.Piece.of_eq_of_iff] at hfix
      obtain ⟨η, hη, hp⟩ := hfix
      refine ⟨η, hη, ?_⟩
      have h' : g⁻¹.toPath.trans p = g.toPath.symm.trans p := rfl
      have := congrArg (fun r => g.toPath.trans (r.trans p.symm)) hp
      simp only [h', ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl] at this
      simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.trans_refl] using this
    · exact absurd ⟨h1, h2⟩ (C.minus_ne_plus hC.smallLoops (g • e) e)
  · rintro ⟨l, hl, hg⟩
    have hfl : (D.flipHom a₀ g).toPath =
        (D.flipTo a₀ p).trans ((qmk l).trans (D.flipTo a₀ p).symm) := by
      rw [D.toPath_flipHom, hg]
      unfold flipTo
      induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
      simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
        ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
      refine congrArg qmk (Path.ext (funext fun t => ?_))
      simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply,
        Path.symm_apply]
      split_ifs <;> first | rfl | exact D.flip_eq_self_iff.2 (hC.surface_eq ▸ hl _)
    show FundamentalGroup.fromPath (((D.flipTo a₀ p).trans p.symm).trans g.toPath) =
      FundamentalGroup.fromPath
        ((D.flipHom a₀ g).toPath.trans ((D.flipTo a₀ p).trans p.symm))
    rw [hfl, hg]
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc p.symm p, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.trans_assoc (D.flipTo a₀ p).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

end Doubling

end LowDimensionalTopology

end
