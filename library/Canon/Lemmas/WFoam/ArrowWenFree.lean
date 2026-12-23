import Canon.Lemmas.WFoam.ArrowOnSkeleton
import Canon.Lemmas.WFoam.RelSpan.Frame

/-!
# Arrow diagrams on orientable foam skeleta carry no wens

The generators of the orientable w-tangled foams carry no wens, and neither the disjoint
union, nor the action of a wiring diagram, nor the auxiliary operations on arrow diagrams
create wens. Hence every formal combination of arrow diagrams on a skeleton of orientable
foams is a combination of diagrams without wens
(`WFoamB.ArrowSpace.combOn_le_supported_wenFree`), and every element of the space of arrow
diagrams of degree `m` on such a skeleton is the class of a combination of valid diagrams
without wens, with `m` arrows, on that skeleton
(`WFoamB.ArrowSpace.exists_wenFree_of_mem_part_true`).
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type}

/-- The diagram carries no wens. -/
def WenFree (d : Diagram σ) : Prop :=
  Mark.wen ∉ d.marks

/-- Whether a diagram carries no wens can be decided. -/
instance (d : Diagram σ) : Decidable d.WenFree := by
  unfold WenFree
  infer_instance

/-- Reversing an edge neither creates nor removes wens. -/
theorem wenFree_switch (flip : σ → σ) (ε : End) (d : Diagram σ) :
    (d.switch flip ε).WenFree ↔ d.WenFree :=
  not_congr (mem_marks_switch flip ε d Mark.wen)

/-- A disjoint union carries no wens exactly when neither diagram does. -/
theorem wenFree_juxt (a b : Diagram σ) : (juxt a b).WenFree ↔ a.WenFree ∧ b.WenFree := by
  unfold WenFree
  rw [(marks_juxt_perm a b).mem_iff, List.mem_append, List.mem_map, not_or]
  refine and_congr_right fun _ => not_congr ⟨?_, fun h => ⟨Mark.wen, h, rfl⟩⟩
  rintro ⟨x, hx, hxw⟩
  rwa [(Mark.map_eq_wen_iff _ x).1 hxw] at hx

/-- A wiring diagram, as a diagram without marks, carries no wens. -/
theorem wenFree_ofWiring {ins : List (List Bool)} {out : List Bool} (W : WiringDiagram ins out) :
    (ofWiring W : Diagram σ).WenFree := by
  intro h
  rcases mem_marks.1 h with ⟨s, hs, hx⟩ | ⟨w, hw, hx⟩
  · simp only [strands_mk, ofWiring, List.mem_map] at hs
    obtain ⟨p, -, rfl⟩ := hs
    simp at hx
  · simp only [loops_mk, ofWiring] at hw
    rw [List.eq_of_mem_replicate hw] at hx
    simp at hx

/-- The action of a wiring diagram neither creates nor removes wens. -/
theorem wenFree_rewire {ins : List (List Bool)} {out : List Bool} (W : WiringDiagram ins out)
    (d : Diagram σ) : (rewire W d).WenFree ↔ d.WenFree := by
  unfold rewire
  split_ifs with h
  · unfold WenFree
    rw [mem_marks_contractLast]
    exact (wenFree_juxt _ d).trans (and_iff_right (wenFree_ofWiring W))
  · exact Iff.rfl

/-- Removing chords creates no wens. -/
theorem WenFree.removeChords {d : Diagram σ} (hd : d.WenFree) (cs : List ℕ) :
    (removeChords cs d).WenFree := by
  obtain ⟨f, hf⟩ := removeChords_eq cs d
  intro h
  rw [hf] at h
  change Mark.wen ∈ (d.mapWords (Mark.restrict cs f)).marks at h
  rw [marks_mapWords_restrict] at h
  obtain ⟨x, hx, hxw⟩ := List.mem_map.1 h
  rw [(Mark.map_eq_wen_iff _ x).1 hxw] at hx
  exact hd (List.mem_filter.1 hx).1

/-- Deleting a long strand creates no wens. -/
theorem WenFree.delete {d : Diagram σ} (hd : d.WenFree) (ε : End) : (d.delete ε).WenFree := by
  unfold Diagram.delete
  split
  · next i w j h =>
    have hs : (End.tangle i, w, End.tangle j) ∈ d.strands := List.mem_of_find?_eq_some h
    split_ifs
    · have h1 : (d.setStrands (d.strands.erase (End.tangle i, w, End.tangle j))).WenFree :=
        fun hw => hd ((mem_marks_erase hs _).2 (Or.inr hw))
      have h2 := h1.removeChords (w.filterMap Mark.chord)
      intro hw
      rw [marks_setEnds, marks_mapEnds] at hw
      exact h2 hw
    · exact hd
  · exact hd
  · exact hd
  · exact hd

end Diagram

namespace ArrowOp

variable {d : Diagram Unit}

/-- The orientation switch of an arrow diagram creates no wens. -/
theorem wenFree_of_mem_switch (ε : End) (hd : d.WenFree) :
    ∀ t ∈ switch ε d, t.2.WenFree := by
  unfold switch
  cases h : d.strandAt ε with
  | none =>
    intro t ht
    rw [List.mem_singleton.1 ht]
    exact hd
  | some s =>
    intro t ht
    rw [List.mem_singleton.1 ht]
    exact (wenFree_switch id ε d).2 hd

/-- Wenjugation of an arrow diagram creates no wens. -/
theorem wenFree_of_mem_wenjugate (hd : d.WenFree) : ∀ t ∈ wenjugate d, t.2.WenFree := by
  intro t ht
  rw [List.mem_singleton.1 ht]
  exact hd

/-- The deletion of a long strand of an arrow diagram creates no wens. -/
theorem wenFree_of_mem_delete (ε : End) (hd : d.WenFree) :
    ∀ t ∈ delete ε d, t.2.WenFree := by
  unfold delete
  split
  · split_ifs
    · intro t ht
      rw [List.mem_singleton.1 ht]
      exact hd.delete ε
    · exact fun t ht => absurd ht List.not_mem_nil
  · intro t ht
    rw [List.mem_singleton.1 ht]
    exact hd

/-- The unzip of the edge that starts at the stem of a vertex creates no wens. -/
theorem wenFree_of_mem_unzipFrom (v : ℕ) (hd : d.WenFree) :
    ∀ t ∈ unzipFrom v d, t.2.WenFree := by
  have hself : ∀ t ∈ [((1 : ℤ), d)], t.2.WenFree := by
    intro t ht
    rw [List.mem_singleton.1 ht]
    exact hd
  unfold unzipFrom
  cases h : d.strandFrom (End.leg v 0) with
  | none => exact hself
  | some s =>
    have hs : s ∈ d.strands := List.mem_of_find?_eq_some h
    have hmarks : ∀ (e : Diagram Unit) (p : List Mark × List Mark), p ∈ splitWord s.2.1 →
        (∀ z, z ∈ e.marks ↔ z ∈ p.1 ∨ z ∈ p.2 ∨
          z ∈ (d.setStrands (d.strands.erase s)).marks) → e.WenFree := by
      intro e p hp he hw
      rw [he, ← or_assoc, mem_of_mem_splitWord hp] at hw
      exact hd ((mem_marks_erase hs _).2 hw)
    simp only
    split
    · next v' l =>
      split_ifs with hc
      · intro t ht
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
        exact hmarks _ p hp (mem_marks_edgeUnzipWith p.1 p.2 h)
      · exact hself
    · next c =>
      split_ifs with hc
      · intro t ht
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
        exact hmarks _ p hp (mem_marks_discUnzipWith p.1 p.2 h)
      · exact hself
    · exact hself

/-- The unzip of an arrow diagram creates no wens. -/
theorem wenFree_of_mem_unzip (ε : End) (hd : d.WenFree) :
    ∀ t ∈ unzip ε d, t.2.WenFree := by
  have hself : ∀ t ∈ [((1 : ℤ), d)], t.2.WenFree := by
    intro t ht
    rw [List.mem_singleton.1 ht]
    exact hd
  unfold unzip
  split
  · next v l =>
    split_ifs with hl
    · split
      · exact wenFree_of_mem_unzipFrom v hd
      · split_ifs
        · exact wenFree_of_mem_unzipFrom _ hd
        · exact hself
      · split_ifs
        · intro t ht
          obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
          have h3 := wenFree_of_mem_unzipFrom v
            (d := ((d.switch id (End.leg v 0)).switch id (End.leg v 1)).switch id (End.leg v 2))
            (by rw [wenFree_switch, wenFree_switch, wenFree_switch]; exact hd) t' ht'
          change ((t'.2.switch id _).switch id _).WenFree
          rw [wenFree_switch, wenFree_switch]
          exact h3
        · exact hself
      · exact hself
    · exact hself
  · exact hself

/-- **The auxiliary operations on arrow diagrams create no wens.** -/
theorem wenFree_of_mem_aux (i : (End ⊕ End ⊕ End) ⊕ Unit) (hd : d.WenFree) :
    ∀ t ∈ aux i d, t.2.WenFree := by
  rcases i with (ε | ε | ε) | u
  · exact wenFree_of_mem_switch ε hd
  · exact wenFree_of_mem_unzip ε hd
  · exact wenFree_of_mem_delete ε hd
  · exact wenFree_of_mem_wenjugate hd

end ArrowOp

namespace ArrowSpace

variable {K : Type*} [Field K]

/-- A combination of combinations of diagrams without wens is one. -/
theorem linearCombination_mem_supported_wenFree {v : Diagram Unit → Diagram Unit →₀ K}
    {x : Diagram Unit →₀ K}
    (hv : ∀ d ∈ x.support, v d ∈ Finsupp.supported K K {d : Diagram Unit | d.WenFree}) :
    Finsupp.linearCombination K v x ∈ Finsupp.supported K K {d : Diagram Unit | d.WenFree} := by
  rw [Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ (hv d hd)

/-- An auxiliary operation sends combinations of diagrams without wens to such
combinations. -/
theorem auxLin_mem_supported_wenFree (i : (End ⊕ End ⊕ End) ⊕ Unit) {x : Diagram Unit →₀ K}
    (hx : x ∈ Finsupp.supported K K {d : Diagram Unit | d.WenFree}) :
    auxLin K i x ∈ Finsupp.supported K K {d : Diagram Unit | d.WenFree} := by
  refine linearCombination_mem_supported_wenFree fun d hd =>
    formalSum_mem_supported K fun t ht => ?_
  have hw : d.WenFree := (Finsupp.mem_supported K x).1 hx hd
  unfold guard at ht
  split_ifs at ht with h1 h2
  · exact ArrowOp.wenFree_of_mem_aux i hw t ht
  · rw [List.mem_singleton.1 ht]
    exact hw
  · cases ht

/-- The action of a wiring diagram sends combinations of diagrams without wens to such
combinations. -/
theorem rewireLin_mem_supported_wenFree {ins : List (List Bool)} {out : List Bool}
    (W : WiringDiagram ins out) {x : Diagram Unit →₀ K}
    (hx : x ∈ Finsupp.supported K K {d : Diagram Unit | d.WenFree}) :
    rewireLin K W x ∈ Finsupp.supported K K {d : Diagram Unit | d.WenFree} := by
  refine linearCombination_mem_supported_wenFree fun d hd =>
    formalSum_mem_supported K fun t ht => ?_
  have hw : d.WenFree := (Finsupp.mem_supported K x).1 hx hd
  unfold guard at ht
  split_ifs at ht with h1 h2
  · rw [List.mem_singleton.1 ht]
    exact (wenFree_rewire W d).2 hw
  · rw [List.mem_singleton.1 ht]
    exact hw
  · cases ht

/-- The disjoint union of combinations of diagrams without wens is such a combination. -/
theorem juxtLin_mem_supported_wenFree {x y : Diagram Unit →₀ K}
    (hx : x ∈ Finsupp.supported K K {d : Diagram Unit | d.WenFree})
    (hy : y ∈ Finsupp.supported K K {d : Diagram Unit | d.WenFree}) :
    juxtLin K x y ∈ Finsupp.supported K K {d : Diagram Unit | d.WenFree} := by
  unfold juxtLin
  rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ (linearCombination_mem_supported_wenFree fun b hb =>
    formalSum_mem_supported K fun t ht => ?_)
  unfold juxtTerms at ht
  split_ifs at ht
  · rw [List.mem_singleton.1 ht]
    exact (wenFree_juxt a b).2 ⟨(Finsupp.mem_supported K x).1 hx ha,
      (Finsupp.mem_supported K y).1 hy hb⟩
  · cases ht

/-- The disjoint union of a list of combinations of diagrams without wens is such a
combination. -/
theorem foldr_juxtLin_mem_supported_wenFree (l : List (Diagram Unit →₀ K))
    (h : ∀ p ∈ l, p ∈ Finsupp.supported K K {d : Diagram Unit | d.WenFree}) :
    l.foldr (fun x z => juxtLin K x z) (Finsupp.single Diagram.empty 1) ∈
      Finsupp.supported K K {d : Diagram Unit | d.WenFree} := by
  induction l with
  | nil =>
    exact Finsupp.single_mem_supported K 1
      (show (Diagram.empty : Diagram Unit).WenFree from List.not_mem_nil)
  | cons p l ih =>
    rw [List.foldr_cons]
    exact juxtLin_mem_supported_wenFree (h p List.mem_cons_self)
      (ih fun p' hp' => h p' (List.mem_cons_of_mem _ hp'))

/-- **The arrow diagrams on a skeleton carry no wens when the generators carry none**: every
formal combination of arrow diagrams on a skeleton is then a combination of diagrams without
wens. -/
theorem combOn_le_supported_wenFree {S γ κ : Type} (k : γ → S) (G : γ → Diagram Bool)
    (W : (Σ (ins : List (List Bool)) (out : List Bool), WiringDiagram ins out) → List S → S)
    (U : κ → S → S) (a : κ → (End ⊕ End ⊕ End) ⊕ Unit)
    (hG : ∀ g, ((G g).mapChords fun _ => ()).WenFree) (s : S) (m : ℕ) :
    combOn K k G W U a s m ≤ Finsupp.supported K K {d : Diagram Unit | d.WenFree} := fun _ hx =>
  mem_combOn_iff.1 hx (fun _ _ => Finsupp.supported K K {d : Diagram Unit | d.WenFree})
    (fun g => Finsupp.single_mem_supported K 1 (hG g))
    (fun D l t y hy => rewireLin_mem_supported_wenFree D.2.2
      (foldr_juxtLin_mem_supported_wenFree _ fun p hp => by
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp
        exact hy i))
    (fun i _ _ _ hy => auxLin_mem_supported_wenFree (a i) hy)

/-- The generators of the orientable w-tangled foams carry no wens. -/
theorem wenFree_foamGen (g : Bool ⊕ (Bool × Bool × Bool × Bool) ⊕ Unit) :
    ((foamGen (Sum.inl g)).mapChords fun _ => ()).WenFree := by
  revert g
  decide

variable (K)

/-- **Every arrow diagram on a skeleton of orientable w-tangled foams is a combination of
diagrams without wens on that skeleton**: every element of the space of arrow diagrams of
degree `m` on the skeleton `s` is the class of a formal combination of valid diagrams without
wens, with exactly `m` arrows, whose skeleton has the class `s`. -/
theorem exists_wenFree_of_mem_part_true (s : oSkeletonSig.Kind) (m : ℕ) {x : Raw K true}
    (h : x ∈ part K true s m) :
    ∃ y : Diagram Unit →₀ K, mk K true y = x ∧ ∀ d ∈ y.support, d.Valid ∧
      d.chords.length = m ∧ d.WenFree ∧
      (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton ORel ofoamAux) = s.1 := by
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 h
  have h1 := mem_degreeSpan.1 (combOn_le_degreeSpan _ _ _ _ _ s m hy)
  have h2 := mem_skeletonSpan.1 (combOn_le_skeletonSpan (M := ORel) (u := ofoamAux) _ _ _ _ _
    Subtype.val id
    (fun g => ⟨foamGen_valid (Sum.inl g), ArrowFlow.valid_foamGen (Sum.inl g), rfl⟩)
    mk_skeleton_eq_mk (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) s m hy)
  have h3 := (Finsupp.mem_supported K y).1
    (combOn_le_supported_wenFree _ _ _ _ _ wenFree_foamGen s m hy)
  exact ⟨y, rfl, fun d hd => ⟨(h2 d hd).1, h1 d hd, h3 hd, (h2 d hd).2⟩⟩

end ArrowSpace

end WFoamB
