/-
Simply connected surfaces with marked sides.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Next

/-!
# Polygons

A polygon is a simply connected surface with open boundaries whose sides are marked, so that sides
with the same mark belong to the same part of the free boundary. Two polygons that are glued along
one open boundary form a polygon.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.IsPolygon`: polygons.
* `StatementNotions.OpenModuli.SurfaceFamily.IsGluedAt`: surfaces glued along one open boundary.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsPolygon.glue`: gluing along one open boundary.
-/

open ChainFactorization Set Function Topology Manifold
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- Two simply connected pieces with a connected intersection form a simply connected space. -/
theorem simplyConnectedSpace_of_pieces {S T U : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace U] [SimplyConnectedSpace S] [SimplyConnectedSpace T] {i : S → U} {j : T → U}
    (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j) (hij : ∀ z, z ∈ range i ∨ z ∈ range j)
    (h : IsPathConnected (range i ∩ range j)) : SimplyConnectedSpace U :=
  .of_isOpen_union hi.isOpen_range hj.isOpen_range (eq_univ_of_forall hij)
    hi.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
    hj.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace h

namespace SurfaceFamily

variable {L : Type u} {α α' α'' β β' β'' : OpenClosedBoundary L} {n : ℕ} {V : Type*}
  {X : SurfaceFamily α β n} {Y : SurfaceFamily α' β' n} {Z : SurfaceFamily α'' β'' n}

/-- The surfaces are simply connected, and sides of open boundaries that have the same mark belong
to the same part of the free boundary. The mark `v e false` is that of the source of `e`. -/
structure IsPolygon (X : SurfaceFamily α β n) (v : Fin α.numOpen ⊕ Fin β.numOpen → Bool → V) :
    Prop where
  simplyConnectedSpace : SimplyConnectedSpace X.carrier
  side_eq : ∀ {e e' s s'}, v e s = v e' s' → X.side e s = X.side e' s'

/-- A disc is a polygon if a locally constant function takes the marks as values next to the open
boundaries and distinguishes these. -/
theorem isPolygon_of_isLocallyConstant [SimplyConnectedSpace X.carrier]
    {c : (𝓡∂ 2).boundary X.carrier → V} (hc : IsLocallyConstant c)
    {v : Fin α.numOpen ⊕ Fin β.numOpen → Bool → V} (h : ∀ b e z (x : (𝓡∂ 2).boundary X.carrier),
      x.1 = (X.collarStrip b e).toFun z → c x = v e !(z.1.1 1 < 0))
    (hv : ∀ e e', v e e.isLeft = v e' e'.isLeft → e = e') : X.IsPolygon v := by
  have h1 : ∀ {e e' s s'}, X.side e s = X.side e' s' → v e s = v e' s' := fun {e e' s s'} he => by
    have key : ∀ e s, ∃ x, c x = v e s ∧ ConnectedComponents.mk x = X.side e s := fun e s => by
      obtain ⟨z, x, hx, hz, hs⟩ := X.exists_mk_eq_side ((ExtendedSimplex.chart n).symm 0) e s
      refine ⟨x, (h _ _ _ _ hx.symm).trans (congrArg _ ?_), hs⟩
      cases s <;> simp [hz]
    obtain ⟨x, hx, hs⟩ := key e s
    obtain ⟨y, hy, hs'⟩ := key e' s'
    rw [← hx, ← hy]
    exact hc.apply_eq_of_isPreconnected isPreconnected_connectedComponent mem_connectedComponent
      (ConnectedComponents.coe_eq_coe'.1 (hs'.trans (he.symm.trans hs.symm)))
  have h2 : ∀ e s, ∃ e', X.side e s = X.side e' e'.isLeft := fun e s => by
    by_cases hs : s = e.isLeft
    · exact ⟨e, by rw [hs]⟩
    · exact ⟨X.next e, by rw [side_next, Bool.eq_not_of_ne hs, Sum.bnot_isLeft]⟩
  refine ⟨inferInstance, fun {e e' s s'} he => ?_⟩
  obtain ⟨i, hi⟩ := h2 e s
  obtain ⟨i', hi'⟩ := h2 e' s'
  rw [hi, hi', hv i i' ((h1 hi).symm.trans (he.trans (h1 hi')))]

/-- The surfaces of `Z` are glued from those of `X` and `Y` along the open boundaries `p` and `q`,
and the function `f` tells which open boundaries of `X` and `Y` are those of `Z`. -/
structure IsGluedAt (X : SurfaceFamily α β n) (Y : SurfaceFamily α' β' n)
    (Z : SurfaceFamily α'' β'' n) (i : ExtendedSimplex n → X.carrier → Z.carrier)
    (j : ExtendedSimplex n → Y.carrier → Z.carrier) (p : Fin α.numOpen ⊕ Fin β.numOpen)
    (q : Fin α'.numOpen ⊕ Fin β'.numOpen) (f : Fin α''.numOpen ⊕ Fin β''.numOpen →
      (Fin α.numOpen ⊕ Fin β.numOpen) ⊕ (Fin α'.numOpen ⊕ Fin β'.numOpen)) : Prop where
  left : IsEmbeddingFamily i
  right : IsEmbeddingFamily j
  mem_range : ∀ b z, z ∈ range (i b) ∨ z ∈ range (j b)
  eq_iff : ∀ b x y, i b x = j b y ↔
    ∃ z, (X.collarStrip b p).toFun z = x ∧ (Y.collarStrip b q).toFun z = y
  collarStrip : ∀ b e z, (Z.collarStrip b e).toFun z = (f e).elim
    (fun k => i b ((X.collarStrip b k).toFun z)) fun k => j b ((Y.collarStrip b k).toFun z)
  exists_eq : ∀ k, k ≠ .inl p → k ≠ .inr q → ∃ e, f e = k

namespace IsPolygon

variable {v : Fin α.numOpen ⊕ Fin β.numOpen → Bool → V}
  {w : Fin α'.numOpen ⊕ Fin β'.numOpen → Bool → V}

/-- The marks determine the order of the open boundaries. -/
theorem next_eq (h : X.IsPolygon v) {e e' : Fin α.numOpen ⊕ Fin β.numOpen}
    (he : v e e.isRight = v e' e'.isLeft) : X.next e = e' :=
  next_eq_iff.2 (h.side_eq he)

/-- Polygons with the same marks have the same order of open boundaries. -/
theorem next_eq_of_marks {m : ℕ} {Y : SurfaceFamily α β m} (h : X.IsPolygon v) (h' : Y.IsPolygon v)
    (hv : ∀ e, ∃ e', v e e.isRight = v e' e'.isLeft) : X.next = Y.next :=
  Equiv.ext fun e => by
    obtain ⟨e', he⟩ := hv e
    rw [h.next_eq he, h'.next_eq he]

/-- Surfaces identified with a polygon are polygons. -/
theorem of_surjective (h : X.IsPolygon v) {i : ExtendedSimplex n → X.carrier → Z.carrier}
    (hi : IsEmbeddingFamily i) (hs : ∀ b, Surjective (i b))
    {f : Fin α''.numOpen ⊕ Fin β''.numOpen → Fin α.numOpen ⊕ Fin β.numOpen}
    (hf : ∀ e b z, (Z.collarStrip b e).toFun z = i b ((X.collarStrip b (f e)).toFun z)) :
    Z.IsPolygon fun e => v (f e) := by
  have := h.simplyConnectedSpace
  refine ⟨?_, fun {e e' s s'} he => ?_⟩
  · let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
    exact ((hi.isOpenEmbedding b).isEmbedding.toHomeomorphOfSurjective
      (hs b)).symm.toHomotopyEquiv.simplyConnectedSpace
  · rw [← mapParts_side hi (hf e), ← mapParts_side hi (hf e'), h.side_eq he]

end IsPolygon

namespace IsGluedAt

variable {i : ExtendedSimplex n → X.carrier → Z.carrier}
  {j : ExtendedSimplex n → Y.carrier → Z.carrier} {p : Fin α.numOpen ⊕ Fin β.numOpen}
  {q : Fin α'.numOpen ⊕ Fin β'.numOpen} {f : Fin α''.numOpen ⊕ Fin β''.numOpen →
    (Fin α.numOpen ⊕ Fin β.numOpen) ⊕ (Fin α'.numOpen ⊕ Fin β'.numOpen)}
  {v : Fin α.numOpen ⊕ Fin β.numOpen → Bool → V} {w : Fin α'.numOpen ⊕ Fin β'.numOpen → Bool → V}
  (h : IsGluedAt X Y Z i j p q f)

include h

/-- The part of the free boundary of the glued surface on one side of an open boundary of one of the
pieces. -/
def side (k : (Fin α.numOpen ⊕ Fin β.numOpen) ⊕ (Fin α'.numOpen ⊕ Fin β'.numOpen)) (s : Bool) :
    ConnectedComponents ((𝓡∂ 2).boundary Z.carrier) :=
  k.elim (fun k => h.left.mapParts (X.side k s)) fun k => h.right.mapParts (Y.side k s)

/-- The sides of the open boundaries of the glued surface. -/
theorem side_apply (e : Fin α''.numOpen ⊕ Fin β''.numOpen) (s : Bool) :
    h.side (f e) s = Z.side e s := by
  have h' := fun b z => h.collarStrip b e z
  generalize f e = k at h'
  rcases k with k | k
  exacts [mapParts_side h.left h' s, mapParts_side h.right h' s]

/-- The open boundaries along which two surfaces are glued have the same sides. -/
theorem side_seam (s : Bool) : h.side (.inl p) s = h.side (.inr q) s :=
  mapParts_side_eq h.left h.right (fun b z => (h.eq_iff b _ _).2 ⟨z, rfl, rfl⟩) s

/-- The marks of two polygons determine the common sides after gluing, if those that occur in both
are the marks of the open boundaries along which the polygons are glued. -/
theorem side_eq (hX : X.IsPolygon v) (hY : Y.IsPolygon w)
    (hvw : ∀ e s e' s', v e s = w e' s' → ∃ t, v p t = v e s ∧ w q t = v e s) {k k' s s'}
    (hk : k.elim v w s = k'.elim v w s') : h.side k s = h.side k' s' := by
  have key : ∀ e s e' s', v e s = w e' s' → h.side (.inl e) s = h.side (.inr e') s' :=
    fun e s e' s' h' => by
      obtain ⟨t, h1, h2⟩ := hvw e s e' s' h'
      exact ((congrArg h.left.mapParts (hX.side_eq h1)).symm.trans (h.side_seam t)).trans
        (congrArg h.right.mapParts (hY.side_eq (h2.trans h')))
  rcases k with k | k <;> rcases k' with k' | k'
  exacts [congrArg h.left.mapParts (hX.side_eq hk), key _ _ _ _ hk, (key _ _ _ _ hk.symm).symm,
    congrArg h.right.mapParts (hY.side_eq hk)]

/-- Two simply connected surfaces glued along one open boundary form a simply connected one. -/
theorem simplyConnectedSpace [SimplyConnectedSpace X.carrier] [SimplyConnectedSpace Y.carrier] :
    SimplyConnectedSpace Z.carrier := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  refine simplyConnectedSpace_of_pieces (h.left.isOpenEmbedding b) (h.right.isOpenEmbedding b)
    (h.mem_range b) ?_
  have h1 := isSimplyConnected_between le_rfl (by norm_num : (1 : ℝ) < 8) le_rfl
  have h2 : Continuous fun z => i b ((X.collarStrip b p).toFun z) :=
    (h.left.isOpenEmbedding b).continuous.comp
      (X.collarStrip b p).isLocalDiffeomorph.contMDiff.continuous
  convert h1.isPathConnected.image h2 using 1
  ext z
  constructor
  · rintro ⟨⟨x, rfl⟩, y, hy⟩
    obtain ⟨z, rfl, -⟩ := (h.eq_iff b x y).1 hy.symm
    exact ⟨z, z.2, rfl⟩
  · rintro ⟨z, -, rfl⟩
    exact ⟨⟨_, rfl⟩, _, ((h.eq_iff b _ _).2 ⟨z, rfl, rfl⟩).symm⟩

end IsGluedAt

/-- **Two polygons glued along one open boundary** form a polygon, if the marks that occur in both
are those of the sides of this open boundary. -/
theorem IsPolygon.glue {v : Fin α.numOpen ⊕ Fin β.numOpen → Bool → V}
    {w : Fin α'.numOpen ⊕ Fin β'.numOpen → Bool → V} (hX : X.IsPolygon v) (hY : Y.IsPolygon w)
    {i j p q f} (h : IsGluedAt X Y Z i j p q f)
    (hvw : ∀ e s e' s', v e s = w e' s' → ∃ t, v p t = v e s ∧ w q t = v e s) :
    Z.IsPolygon fun e => (f e).elim v w := by
  have := hX.simplyConnectedSpace
  have := hY.simplyConnectedSpace
  exact ⟨h.simplyConnectedSpace, fun {e e' s s'} he => by
    rw [← h.side_apply, ← h.side_apply, h.side_eq hX hY hvw he]⟩

end SurfaceFamily

end StatementNotions.OpenModuli
