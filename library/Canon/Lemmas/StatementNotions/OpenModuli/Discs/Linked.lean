/-
The components of a surface that is glued from simply connected ones.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Classification

/-!
# The components of a composite

In a surface with simply connected components, the open boundaries of a component follow each other
along the free boundary. So two collars along which such surfaces are glued lie in one component of
the composite only if they are linked by cycles of open boundaries.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.sameCycle_next_of_mem`: one surface.
* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite.reflTransGen_sameCycle`: a composite.
-/

open Set Function Topology Manifold ChainFactorization OpenClosedTFT
open scoped ContDiff unitInterval

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {α β γ : OpenClosedBoundary L} {n : ℕ}

/-- All points of a collar lie in one component. -/
theorem collarStrip_mem_connectedComponent (X : SurfaceFamily α β n) (b : ExtendedSimplex n)
    (e : Fin α.numOpen ⊕ Fin β.numOpen) (z w : halfAnnulus) :
    (X.collarStrip b e).toFun w ∈ connectedComponent ((X.collarStrip b e).toFun z) :=
  (isPreconnected_range ((isEmbeddingFamily_collarStrip (X := X) e).isOpenEmbedding
    b).continuous).subset_connectedComponent (mem_range_self z) (mem_range_self w)

/-- The open boundaries of a simply connected component follow each other. -/
theorem sameCycle_next_of_mem {X : SurfaceFamily α β n} {b : ExtendedSimplex n}
    {e e' : Fin α.numOpen ⊕ Fin β.numOpen} {z w : halfAnnulus}
    (hX : SimplyConnectedSpace (connectedComponent ((X.collarStrip b e).toFun z)))
    (h : (X.collarStrip b e').toFun w ∈ connectedComponent ((X.collarStrip b e).toFun z)) :
    X.next.SameCycle e e' := by
  obtain ⟨o, ho⟩ := X.exists_isComplexOrientation b
  have he := isEnds ho
  have h1 : (1 : ℝ) < 3 / 2 := by norm_num
  have h2 : (3 / 2 : ℝ) < 2 := by norm_num
  have h3 : |(3 / 2 : ℝ)| = 3 / 2 := by norm_num
  have h4 : |(-(3 / 2) : ℝ)| = 3 / 2 := by norm_num
  have h5 : ∀ e, ∃ z, (X.collarStrip b e).toFun z = X.ends b e (edgePoint (3 / 2)) := fun e => by
    rcases e with k | k
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  obtain ⟨z', hz⟩ := h5 e
  obtain ⟨w', hw⟩ := h5 e'
  have h6 : connectedComponent (X.ends b e (edgePoint (3 / 2))) =
      connectedComponent ((X.collarStrip b e).toFun z) :=
    hz ▸ (connectedComponent_eq (X.collarStrip_mem_connectedComponent b e z z')).symm
  refine he.sameCycle_of_mem h1 h2 (fun i k => ?_) (h6 ▸ hX) ?_
  · rw [mem_connectedComponentIn_iff
      (x := ⟨_, he.edge_mem_boundary i (h1.trans_eq h4.symm) (h4.trans_lt h2)⟩)
      (y := ⟨_, he.edge_mem_boundary k (h1.trans_eq h3.symm) (h3.trans_lt h2)⟩),
      mk_ends_edgePoint (h1.trans_eq h4.symm) (by rw [h4]; norm_num) rfl,
      mk_ends_edgePoint (h1.trans_eq h3.symm) (by rw [h3]; norm_num) rfl, if_neg (by norm_num),
      if_pos (by norm_num), next_eq_iff]
  · rw [h6, connectedComponent_eq h, ← hw]
    exact X.collarStrip_mem_connectedComponent b e' w w'

variable {B : SurfaceFamily α γ n} {D : SurfaceFamily γ β n} {Z : SurfaceFamily α β n}
  {i : ExtendedSimplex n → B.carrier → Z.carrier} {j : ExtendedSimplex n → D.carrier → Z.carrier}

/-- Collars of one component of a composite are linked by components of the pieces. -/
theorem IsComposite.reflTransGen_sameCycle (h : IsComposite B D Z i j)
    (hB : ∀ x : B.carrier, SimplyConnectedSpace (connectedComponent x))
    (hD : ∀ x : D.carrier, SimplyConnectedSpace (connectedComponent x)) (b : ExtendedSimplex n)
    {s t : Fin γ.numOpen} {z w : halfAnnulus}
    (hst : j b (D.incoming t b w) ∈ connectedComponent (j b (D.incoming s b z))) :
    Relation.ReflTransGen (fun s t : Fin γ.numOpen => B.next.SameCycle (.inr s) (.inr t) ∨
      D.next.SameCycle (.inl s) (.inl t)) s t := by
  have : LocallyConnectedSpace B.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) B.carrier
  have : LocallyConnectedSpace D.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) D.carrier
  let T : Set (Fin γ.numOpen) := {t | Relation.ReflTransGen (fun s t : Fin γ.numOpen =>
    B.next.SameCycle (.inr s) (.inr t) ∨ D.next.SameCycle (.inl s) (.inl t)) s t}
  let P : Set B.carrier := ⋃ k ∈ T, connectedComponent (B.outgoing k b z)
  let Q : Set D.carrier := ⋃ k ∈ T, connectedComponent (D.incoming k b z)
  have hP : IsClopen P := T.toFinite.isClopen_biUnion fun _ _ => isClopen_connectedComponent
  have hQ : IsClopen Q := T.toFinite.isClopen_biUnion fun _ _ => isClopen_connectedComponent
  have hPQ : ∀ k w, B.outgoing k b w ∈ P ↔ D.incoming k b w ∈ Q := fun k w => by
    constructor <;> intro hk <;> obtain ⟨l, hl, hk⟩ := mem_iUnion₂.1 hk
    · exact mem_iUnion₂.2 ⟨k, hl.tail (.inl (sameCycle_next_of_mem (e := .inr l) (e' := .inr k)
        (hB _) hk)), D.collarStrip_mem_connectedComponent b (.inl k) z w⟩
    · exact mem_iUnion₂.2 ⟨k, hl.tail (.inr (sameCycle_next_of_mem (e := .inl l) (e' := .inl k)
        (hD _) hk)), B.collarStrip_mem_connectedComponent b (.inr k) z w⟩
  let U : Set Z.carrier := i b '' P ∪ j b '' Q
  have hi : i b ⁻¹' U = P := by
    ext x
    constructor
    · rintro (⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩)
      · exact h.left.injective b hxy ▸ hy
      · obtain ⟨k, v, rfl, rfl⟩ := (h.eq_iff b x y).1 hxy.symm
        exact (hPQ k v).2 hy
    · exact fun hx => .inl ⟨x, hx, rfl⟩
  have hj : j b ⁻¹' U = Q := by
    ext y
    constructor
    · rintro (⟨x, hx, hxy⟩ | ⟨x, hx, hxy⟩)
      · obtain ⟨k, v, rfl, rfl⟩ := (h.eq_iff b x y).1 hxy
        exact (hPQ k v).1 hx
      · exact h.right.injective b hxy ▸ hx
    · exact fun hy => .inr ⟨y, hy, rfl⟩
  have hV : ∀ V : Set Z.carrier, IsOpen (i b ⁻¹' V) → IsOpen (j b ⁻¹' V) → IsOpen V :=
    fun V h1 h2 => by
      have h3 : V = i b '' (i b ⁻¹' V) ∪ j b '' (j b ⁻¹' V) := by
        rw [image_preimage_eq_inter_range, image_preimage_eq_inter_range, ← inter_union_distrib_left,
          eq_comm, inter_eq_left]
        exact fun x _ => h.mem_range b x
      rw [h3]
      exact ((h.left.isEmbeddingFamily.isOpenEmbedding b).isOpenMap _ h1).union
        ((h.right.isEmbeddingFamily.isOpenEmbedding b).isOpenMap _ h2)
  have hU : IsClopen U := by
    refine ⟨isOpen_compl_iff.1 (hV _ ?_ ?_), hV _ (hi ▸ hP.isOpen) (hj ▸ hQ.isOpen)⟩
    · rw [preimage_compl, hi]
      exact hP.isClosed.isOpen_compl
    · rw [preimage_compl, hj]
      exact hQ.isClosed.isOpen_compl
  have h1 : D.incoming s b z ∈ Q := mem_iUnion₂.2 ⟨s, .refl, mem_connectedComponent⟩
  have h2 : D.incoming t b w ∈ Q :=
    hj ▸ hU.connectedComponent_subset (show j b (D.incoming s b z) ∈ U from hj.ge h1) hst
  obtain ⟨k, hk, h3⟩ := mem_iUnion₂.1 h2
  exact hk.tail (.inr (sameCycle_next_of_mem (e := .inl k) (e' := .inl t) (hD _) h3))

end StatementNotions.OpenModuli.SurfaceFamily

end
