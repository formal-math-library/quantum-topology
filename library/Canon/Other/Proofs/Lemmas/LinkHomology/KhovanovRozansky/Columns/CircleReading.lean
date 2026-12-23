import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CrossingFree
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.EdgeSpot
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MoveColumn
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.MissedRelabelling

/-!
# Which marks of a cut drawn diagram are on free circles

In a cut of a drawn diagram that goes by places, the places joined along the edges lie on one
component. So the mark at a point where an arc meets a hole is on a free circle exactly when that
point is.

## Main results

* `FilledMarking.mem_circleSet_iff`;
* `FilledMarking.strand_eq_of_markLiesOn`.
-/

noncomputable section

open Set

namespace Canon

namespace Link.IsPiece

variable {L : Link} {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {R : PictureRegion d} {A : ArcCode k l}
  {hole : ∀ i, Fin (k i) → PictureEnd} {rim : Fin l → PictureEnd}
  {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {T : ∀ i, VirtualTangleDiagram (k i)} {point : ∀ i, Fin (T i).numCrossings → ℝ × ℝ}
  {ends : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd}
  {inner : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- A point at a hole and a slot that are joined along the edges lie on the same components. -/
theorem mem_range_of_joined (hA : L.IsPiece R hole rim circle A.arc) (hT : ∀ i, (T i).IsPlanar)
    (hfill : ∀ i, L.IsFilling (R.hole i) (hole i) (T i) (point i) (ends i) (inner i))
    {y : Σ i, Fin (k i)} {i : Fin d} {x : Fin (T i).numCrossings} {s : Fin 4}
    (h : A.glueSetoid (fun i => (T i).edge) (.inr (.inl y)) (.inl ⟨i, .inl (x, s)⟩))
    (m : Fin L.numComponents) :
    (hole y.1 y.2).1 ∈ range (L.curve m) ↔ (ends i x s).1 ∈ range (L.curve m) := by
  obtain ⟨E, hE, hfree, hR⟩ := exists_refinedPiece hA hT hfill
  let f : ∀ i, (Σ _ : Fin (T i).numCrossings, Fin 4) ≃ Fin (T i).numCrossings × Fin 4 :=
    fun i => Equiv.sigmaEquivProd _ _
  have h' : A.glueSetoid (fun i => (E i).arc) (.inr (.inl y)) (.inl ⟨i, .inl ⟨x, s⟩⟩) :=
    (A.glueSetoid_placeMap f (fun i z => edge_eq_arc (hE i) z)).1 h
  exact hR.mem_range_of_glueSetoid h' m

end Link.IsPiece

namespace LinkHomology.KhovanovRozansky

open BarNatan CutMarking

namespace FilledMarking

section

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {A : ArcCode k l}
  {T : ∀ i, VirtualTangleDiagram (k i)} {D : VirtualTangleDiagram l}
  {c : Cut A T D} {hdir : A.IsDirected (fun i => (T i).isInward) D.isInward}
  {ν : ∀ i, Marking (T i)} (F : FilledMarking c hdir ν)

/-- A mark on an edge is on the line of that edge. -/
lemma lineOf_eq_of_edge {n : Name A ν} {x : DiagramEdge D} {j : Fin (F.marking.edgeMarks x)}
    (h : F.mark n = .inl ⟨x, j⟩) : lineOf c ν (.inr n) = lineOf c ν (.inl x) := by
  obtain ⟨N, hN⟩ := (F.marking.sameCycle_of_itemLine_eq_inl
    (z := .inr (.inl ⟨x, j⟩)) rfl).exists_nat_pow_eq
  refine (lineOf_eq_of_sameCycle c hdir ν ⟨N, ?_⟩).symm
  have hmap : Function.Injective (Sum.map id F.mark : DiagramEdge D ⊕ Name A ν → _) :=
    Sum.map_injective.2 ⟨Function.injective_id, F.mark.injective⟩
  refine hmap ?_
  rw [zpow_natCast, Equiv.Perm.coe_pow,
    (Function.Semiconj.iterate_right (fun z => (F.next_eq z).symm) N).eq, ← Equiv.Perm.coe_pow,
    Sum.map_inl, Sum.map_inr, id, hN, h]

/-- The mark of a closed arc is on a free circle. -/
lemma exists_mark_closedArc (a : Fin A.numFreeCircles) :
    ∃ p, F.mark (.inr (.inl a)) = .inr p := by
  rcases h : F.mark (.inr (.inl a)) with ⟨x, j⟩ | p
  · exact absurd (F.lineOf_eq_of_edge h) Sum.inr_ne_inl
  · exact ⟨p, rfl⟩

end

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {R : PictureRegion d}
  {hole : ∀ i, Fin (k i) → PictureEnd}
  {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {T : ∀ i, VirtualTangleDiagram (k i)} {point : ∀ i, Fin (T i).numCrossings → ℝ × ℝ}
  {ends : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd}
  {inner : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {D : LinkDiagram} {L : Link} {V : D.Drawing L}
  {c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)}
  {hdir : A.IsDirected (fun i => (T i).isInward) (VirtualTangleDiagram.ofLinkDiagram D).isInward}
  {ν : ∀ i, Marking (T i)} (F : FilledMarking c hdir ν)
  (hV : V.IsCutBy R hole circle point ends inner c) (hT : ∀ i, (T i).IsPlanar)

include hV hT

/-- The component through the point where an arc meets a hole is that of the edge that the mark
there lies on. -/
theorem strand_eq_of_markLiesOn {y : Σ i, Fin (k i)} {z : Fin D.numCrossings × Fin 4}
    (hz : LinkMarking.MarkLiesOn F.marking (F.mark (.inl y)) (.inl z))
    {m : Fin L.numComponents} (hm : (hole y.1 y.2).1 ∈ range (L.curve m)) :
    (V.strand (z.1, LinkDiagram.isUpper z)).1 = m := by
  rcases hn : F.mark (.inl y) with ⟨X, j⟩ | p <;> rw [hn] at hz
  swap
  · exact hz.elim
  have hj : joinedSetoid A T (.inr (.inl y)) (ArcCode.remainingIncl k ((place c).symm X.1)) :=
    Quotient.exact (Sum.inl_injective (F.lineOf_eq_of_edge hn))
  obtain ⟨a, ha⟩ := (place c).surjective (.inl z)
  have hjz : joinedSetoid A T (.inr (.inl y)) (ArcCode.remainingIncl k a) := by
    rcases hz with h | h <;> rw [h] at hj
    · rw [← (place c).symm_apply_apply a, ha]
      exact hj
    · have he : place c (A.pathPartner (fun i => (T i).edge_edge) (fun i => (T i).edge_ne) a) =
          Sum.inl (D.edge z) :=
        (edge_place c a).symm.trans (congrArg (VirtualTangleDiagram.ofLinkDiagram D).edge ha)
      erw [← he, Equiv.symm_apply_apply] at hj
      exact Setoid.trans' _ hj (Setoid.symm' _
        ((A.mem_glueClass_iff fun i => (T i).edge_edge).1
          (A.pathJoins_pathPartner (fun i => (T i).edge_edge) (fun i => (T i).edge_ne) a).2))
  rcases a with ⟨i, x, s⟩ | o
  swap
  · exact o.elim0
  obtain rfl : (c.crossing ⟨i, x⟩, s) = z := Sum.inl_injective ha
  obtain ⟨u, hu⟩ := (hV.isPiece.mem_range_of_joined hT hV.isFilling hjz m).1 hm
  rw [hV.ends_eq_slotEnd i x] at hu
  exact (L.eq_imp _ _ _ _ hu).1.symm

/-- The mark at a point where an arc meets a hole is on a free circle exactly when the point is
on it. -/
theorem mem_circleSet_iff (y : Σ i, Fin (k i)) (f : Fin D.numFreeCircles) :
    (hole y.1 y.2).1 ∈ V.circleSet f ↔ ∃ p, F.mark (.inl y) = .inr p ∧ p.1 = f := by
  obtain ⟨m, hm⟩ := (hV.isPiece.isHoleList y.1).mem_image y.2
  have mem : ∀ p, F.mark (.inl y) = .inr p → (hole y.1 y.2).1 ∈ V.circleSet p.1 := fun p hp => by
    obtain ⟨S, hS, hy⟩ := F.mem_loop_of_circle hp
    rw [← hS, hV.circleSet_cut]
    exact (Link.mem_loopCircle_iff _).2 ⟨m, hm, .inr (.inl y), by
      simpa [ArcCode.loopsEquiv, ArcCode.placeMap, Finset.mem_map_equiv] using hy, hm⟩
  refine ⟨fun hf => ?_, fun ⟨p, hp, hpf⟩ => hpf ▸ mem p hp⟩
  rcases h : F.mark (.inl y) with ⟨x, j⟩ | p
  · exfalso
    rcases hx : x.1 with z | o
    swap
    · exact o.elim0
    exact (V.freeCircle f).2 _
      (F.strand_eq_of_markLiesOn hV hT (z := z) (by rw [h]; exact Or.inl hx) hf)
  · refine ⟨p, rfl, V.circleSet_injective ?_⟩
    obtain ⟨t, ht⟩ := mem p h
    obtain ⟨u, hu⟩ := hf
    show range (L.curve _) = range (L.curve _)
    rw [(L.eq_imp _ _ _ _ (ht.trans hu.symm)).1]

end FilledMarking

end LinkHomology.KhovanovRozansky

end Canon

end
