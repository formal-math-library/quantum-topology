import Canon.Lemmas.WFoam.Eval.StandardFamily
import Canon.Lemmas.WFoam.RelSpan.UnzipDiscRev
import Canon.Lemmas.WFoam.ArrowOperationSame

/-!
# The cases of the unzip at an end, on values

Whether and how the unzip at the stem of a vertex applies depends only on the skeleton of a
diagram, and the arrow diagrams of a value have the skeleton of the diagram. So, for a value,
the unzip at an end is the unzip of an edge between two vertices named at its first vertex, the
unzip of a capped edge that starts at the stem, the same between orientation switches, or the
identity, as it is for the diagram.

## Main results

* `WFoamB.ArrowSpace.map_value_congr`: two linear maps that agree on the arrow diagrams on a
  skeleton agree on the values on this skeleton.
* `WFoamB.ArrowSpace.aux_unzip_value_of_edgeUnzippable`,
  `WFoamB.ArrowSpace.unzipAt_eq_self_and_aux_value`,
  `WFoamB.ArrowSpace.value_unzipAt_rev_sub_mem`: the cases on values.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ τ : Type}

/-- The edge that starts at an end has the ends of that of a diagram on the same skeleton. -/
theorem map_strandFrom_of_skeleton {d : Diagram σ} {e : Diagram τ} (hd : d.Valid)
    (h : Same (d.skeleton : Diagram Unit) e.skeleton) (ε : End) :
    (e.strandFrom ε).map (fun s => (s.1, s.2.2)) =
      (d.strandFrom ε).map fun s => (s.1, s.2.2) := by
  have hn : (d.skeleton : Diagram Unit).starts.Nodup :=
    HasSkeleton.nodup_starts (hd.skeleton (τ := Unit)).1
  have := h.strandFrom_eq hn ε
  rw [skeleton_eq_reword, skeleton_eq_reword, strandFrom_reword, strandFrom_reword] at this
  simpa [Option.map_map, Function.comp_def] using
    congrArg (Option.map fun s : Strand => (s.1, s.2.2)) this

/-- The edge that stops at an end has the ends of that of a diagram on the same skeleton. -/
theorem map_strandInto_of_skeleton {d : Diagram σ} {e : Diagram τ} (hd : d.Valid)
    (h : Same (d.skeleton : Diagram Unit) e.skeleton) (ε : End) :
    (e.strandInto ε).map (fun s => (s.1, s.2.2)) =
      (d.strandInto ε).map fun s => (s.1, s.2.2) := by
  have hn : (d.skeleton : Diagram Unit).stops.Nodup :=
    HasSkeleton.nodup_stops (hd.skeleton (τ := Unit)).1
  have := h.strandInto_eq hn ε
  rw [skeleton_eq_reword, skeleton_eq_reword, strandInto_reword, strandInto_reword] at this
  simpa [Option.map_map, Function.comp_def] using
    congrArg (Option.map fun s : Strand => (s.1, s.2.2)) this

/-- Whether an edge between two vertices can be unzipped depends only on the skeleton. -/
theorem edgeUnzippable_iff_of_skeleton {d : Diagram σ} {e : Diagram τ} (hd : d.Valid)
    (h : Same (d.skeleton : Diagram Unit) e.skeleton) (v v' : ℕ) :
    EdgeUnzippable v v' e ↔ EdgeUnzippable v v' d := by
  have hw : ∀ u : List Mark, wenCount (u.filter fun x => decide (x = Mark.wen)) = wenCount u :=
    fun u => List.count_filter (decide_eq_true rfl)
  have hn : (d.skeleton : Diagram Unit).starts.Nodup :=
    HasSkeleton.nodup_starts (hd.skeleton (τ := Unit)).1
  rw [← edgeUnzippable_reword _ ([] : List Unit) hw v v' e,
    ← edgeUnzippable_reword _ ([] : List Unit) hw v v' d, ← skeleton_eq_reword,
    ← skeleton_eq_reword]
  simp only [EdgeUnzippable, h.isOut_eq, h.strandFrom_eq hn, h.2.1]

/-- Whether a capped edge can be unzipped depends only on the skeleton. -/
theorem discUnzippable_iff_of_skeleton {d : Diagram σ} {e : Diagram τ} (hd : d.Valid)
    (h : Same (d.skeleton : Diagram Unit) e.skeleton) (v c : ℕ) :
    DiscUnzippable v c e ↔ DiscUnzippable v c d := by
  have hn : (d.skeleton : Diagram Unit).starts.Nodup :=
    HasSkeleton.nodup_starts (hd.skeleton (τ := Unit)).1
  rw [← discUnzippable_reword (fun w => w.filter fun x => decide (x = Mark.wen))
      ([] : List Unit) v c e,
    ← discUnzippable_reword (fun w => w.filter fun x => decide (x = Mark.wen))
      ([] : List Unit) v c d, ← skeleton_eq_reword, ← skeleton_eq_reword]
  simp only [DiscUnzippable, h.isOut_eq, h.strandFrom_eq hn]

/-- The strands of a diagram with a reversed edge do not depend on the chords. -/
theorem strands_switch_congr (flip : σ → σ) (flip' : τ → τ) {d : Diagram σ} {e : Diagram τ}
    (h : d.strands = e.strands) (ε : End) :
    (d.switch flip ε).strands = (e.switch flip' ε).strands := by
  have hs : d.strandAt ε = e.strandAt ε := by unfold Diagram.strandAt; rw [h]
  unfold Diagram.switch
  rw [hs]
  cases e.strandAt ε with
  | none => exact h
  | some s => simp [setChords, setStrands, h]

/-- An edge from a cap into a stem that can be unzipped after the three edges at the vertex are
reversed, in the strands of the diagram. -/
theorem discUnzippable_switchEdge_iff {d : Diagram Bool} (hd : d.Valid) (v c : ℕ) :
    DiscUnzippable v c (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
        (switchEdge (End.leg v 0) d))) ↔
      ∃ (w w₁ w₂ : List Mark) (e₁ e₂ : End), (End.cap c, w, End.leg v 0) ∈ d.strands ∧
        (End.leg v 1, w₁, e₁) ∈ d.strands ∧ (End.leg v 2, w₂, e₂) ∈ d.strands := by
  set d₀ : Diagram Unit := d.setChords (List.replicate d.chords.length ())
  have hd₀ : d₀.Valid := by
    refine ⟨hd.1, ?_⟩
    change HasChords (d.setChords _)
    unfold HasChords at *
    simpa [setChords, marks, words] using hd.2
  have hs : (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
      (switchEdge (End.leg v 0) d))).strands = (ArrowOp.switchLegs v d₀).strands :=
    strands_switch_congr not id (strands_switch_congr not id
      (strands_switch_congr not id (e := d₀) rfl _) _) _
  have hiff : DiscUnzippable v c (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
      (switchEdge (End.leg v 0) d))) ↔ DiscUnzippable v c (ArrowOp.switchLegs v d₀) := by
    simp only [DiscUnzippable, Diagram.isOut, Diagram.strandInto, Diagram.strandFrom, hs]
  rw [hiff]
  refine ⟨fun h => ArrowSpace.exists_mem_strands_of_discUnzippable_switchLegs hd₀ h, ?_⟩
  rintro ⟨w, w₁, w₂, e₁, e₂, hS, h1, h2⟩
  obtain ⟨hd2, -, c0, c1, c2, -⟩ :=
    ArrowSpace.switchLegs_spec ℚ (d := d₀) (e₁ := e₁) (e₂ := e₂) hd₀ hS h1 h2
  exact ⟨isOut_iff.2 (List.mem_map.2 ⟨_, c1, rfl⟩), isOut_iff.2 (List.mem_map.2 ⟨_, c2, rfl⟩),
    w.reverse, ArrowFlow.strandFrom_eq_some (ArrowFlow.sep2_of_valid hd2) c0 rfl⟩

/-- An edge from a cap into a stem that can be unzipped after the three edges at the vertex are
reversed is one on every diagram on the skeleton. -/
theorem discUnzippableRev_of_skeleton {d : Diagram σ} {e : Diagram τ}
    (h : Same (d.skeleton : Diagram Unit) e.skeleton) {v c : ℕ}
    (hex : ∃ (w w₁ w₂ : List Mark) (e₁ e₂ : End), (End.cap c, w, End.leg v 0) ∈ d.strands ∧
      (End.leg v 1, w₁, e₁) ∈ d.strands ∧ (End.leg v 2, w₂, e₂) ∈ d.strands) :
    ∃ (w w₁ w₂ : List Mark) (e₁ e₂ : End), (End.cap c, w, End.leg v 0) ∈ e.strands ∧
      (End.leg v 1, w₁, e₁) ∈ e.strands ∧ (End.leg v 2, w₂, e₂) ∈ e.strands := by
  obtain ⟨w, w₁, w₂, e₁, e₂, hS, h1, h2⟩ := hex
  have key : ∀ {a : End} {u : List Mark} {b : End}, (a, u, b) ∈ d.strands →
      ∃ u', (a, u', b) ∈ e.strands := by
    intro a u b hm
    have hm' : (a, u.filter (fun x => decide (x = Mark.wen)), b) ∈
        (d.skeleton : Diagram Unit).strands := List.mem_map.2 ⟨_, hm, rfl⟩
    obtain ⟨t, ht, et⟩ := List.mem_map.1 (h.2.2.2.2.1.mem_iff.2 hm')
    obtain ⟨t1, t2, t3⟩ := t
    simp only [Prod.mk.injEq] at et
    obtain ⟨rfl, -, rfl⟩ := et
    exact ⟨t2, ht⟩
  obtain ⟨x, hx⟩ := key hS
  obtain ⟨x₁, hx₁⟩ := key h1
  obtain ⟨x₂, hx₂⟩ := key h2
  exact ⟨x, x₁, x₂, e₁, e₂, hx, hx₁, hx₂⟩

end Diagram

namespace ArrowSpace

open ArrowAlgebra

variable {K : Type*} [Field K] (o : Bool)

/-- **Two linear maps that agree on the arrow diagrams on a skeleton agree on the values** of
the diagrams on this skeleton. -/
theorem map_value_congr (X : BoxValues K) {d : Diagram Bool} (hd : d.Valid)
    {f g : Raw K o →ₗ[K] Raw K o}
    (h : ∀ e : Diagram Unit, e.Valid → Same (d.skeleton : Diagram Unit) e.skeleton →
      f (of K o e) = g (of K o e)) (m : ℕ) :
    f (value K o X d m) = g (value K o X d m) := by
  classical
  set F := d.frameWith fun x => (d.slotAt x).map
    (Fintype.equivFin (BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps)))
  have hF : F.IsFrame _ := IsLabelling.isFrame (hd.isLabelling_slotAt.map (Fintype.equivFin _))
  change f (fillSeries K o F _ m) = g (fillSeries K o F _ m)
  rw [fillSeries]
  generalize GradedCompletion.component (degreePart K _) m _ = x
  induction x using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    simp only [map_smul, fill_of K o hF]
    rw [h _ (StrandDiagram.valid_fillIn hF D) (Same.of_eq ?_)]
    rw [StrandDiagram.skeleton_fillIn, skeleton_frameWith]

/-- An auxiliary operation on a valid arrow diagram that it returns unchanged. -/
theorem aux_of_eq_self {i : (End ⊕ End ⊕ End) ⊕ Unit} {e : Diagram Unit} (he : e.Valid)
    (h : ArrowOp.aux i e = [(1, e)]) : aux K o i (of K o e) = of K o e := by
  rw [aux_of K o i he, h]
  simp

/-- Two auxiliary operations with the same terms on a valid arrow diagram. -/
theorem aux_of_congr {i j : (End ⊕ End ⊕ End) ⊕ Unit} {e : Diagram Unit} (he : e.Valid)
    (h : ArrowOp.aux i e = ArrowOp.aux j e) : aux K o i (of K o e) = aux K o j (of K o e) := by
  rw [aux_of K o i he, aux_of K o j he, h]

/-- An auxiliary operation on a class is the class of its extension to formal combinations. -/
theorem aux_of_eq_mk {i : (End ⊕ End ⊕ End) ⊕ Unit} (x : Diagram Unit →₀ K) :
    aux K o i (Submodule.Quotient.mk x) = Submodule.Quotient.mk (auxLin K i x) :=
  rfl

end ArrowSpace

namespace Diagram

variable {d : Diagram Bool} {ε : End}

/-- An edge that can be unzipped is named at either of its stems. -/
theorem unzipAt_of_edgeUnzippable (hd : d.Valid) {a b : ℕ} (hu : EdgeUnzippable a b d)
    (hε : ε = End.leg a 0 ∨ ε = End.leg b 0) : unzipAt ε d = edgeUnzipFrom a d := by
  obtain ⟨hab, -, -, -, -, w, hw, -⟩ := id hu
  have hsm := List.mem_of_find?_eq_some hw
  unfold unzipAt
  rcases hε with rfl | rfl
  · have hdisc : discUnzip (End.leg a 0) d = d := by
      rw [discUnzip_of_from hw]
      refine discUnzipFrom_of_not fun c hc => ?_
      obtain ⟨-, -, u, hu'⟩ := hc
      rw [hw] at hu'
      cases hu'
    rw [unzip_of_from hw, hdisc]
    split_ifs with h
    · exact h.symm
    · rfl
  · have hn : d.strandFrom (End.leg b 0) = none := by
      refine List.find?_eq_none.2 fun s hs => ?_
      simpa using ArrowFlow.start_ne_stop_of_valid hd hs hsm
    have hi : d.strandInto (End.leg b 0) = some (End.leg a 0, w, End.leg b 0) :=
      ArrowFlow.strandInto_eq_some (ArrowFlow.sep2_of_valid hd) hsm rfl
    rw [unzip_of_into_leg hn hi, if_pos rfl, discUnzip_of_into_not_cap hn fun t ht c => by
      rw [hi] at ht
      cases ht
      intro h
      cases h]
    split_ifs with h
    · exact h.symm
    · rfl

/-- A capped edge that starts at the stem is unzipped as a capped edge. -/
theorem unzipAt_of_discUnzippable {v c : ℕ} (hu : DiscUnzippable v c d) :
    unzipAt (End.leg v 0) d = discUnzipFrom v d := by
  obtain ⟨-, -, w, hw⟩ := id hu
  unfold unzipAt
  rw [unzip_of_from hw, discUnzip_of_from hw, if_pos]
  refine edgeUnzipFrom_of_not fun v' hv => ?_
  obtain ⟨-, -, -, -, -, u, hu', -⟩ := hv
  rw [hw] at hu'
  cases hu'

/-- A capped edge that stops at the stem is unzipped between orientation switches. -/
theorem unzipAt_of_discUnzippableRev (hd : d.Valid) {v c : ℕ}
    (hu : DiscUnzippable v c (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
      (switchEdge (End.leg v 0) d)))) :
    unzipAt (End.leg v 0) d = switchEdge (End.cap d.caps) (switchEdge (End.cap c)
      (discUnzipFrom v (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
        (switchEdge (End.leg v 0) d))))) := by
  obtain ⟨w, w₁, w₂, e₁, e₂, hS, -, -⟩ := (discUnzippable_switchEdge_iff hd v c).1 hu
  have hn : d.strandFrom (End.leg v 0) = none := by
    refine List.find?_eq_none.2 fun s hs => ?_
    simpa using ArrowFlow.start_ne_stop_of_valid hd hs hS
  have hi : d.strandInto (End.leg v 0) = some (End.cap c, w, End.leg v 0) :=
    ArrowFlow.strandInto_eq_some (ArrowFlow.sep2_of_valid hd) hS rfl
  unfold unzipAt
  rw [unzip_of_into_not_leg hn (fun t ht v' l' => by
    rw [hi] at ht
    cases ht
    intro h
    cases h), if_pos rfl, discUnzip_of_into_cap hn hi, if_pos hu]

end Diagram

namespace ArrowOp

variable {d : Diagram Bool} {e : Diagram Unit}

/-- Where no unzip applies, the diagram and the arrow diagrams on its skeleton are unchanged. -/
theorem unzipAt_eq_self_and_unzip_eq_self (hd : d.Valid) (he : e.Valid)
    (h : Same (d.skeleton : Diagram Unit) e.skeleton) {ε : End}
    (hE : ∀ a b, EdgeUnzippable a b d → ε ≠ End.leg a 0 ∧ ε ≠ End.leg b 0)
    (hD : ∀ v c, ε = End.leg v 0 → ¬ DiscUnzippable v c d)
    (hR : ∀ v c, ε = End.leg v 0 → ¬ DiscUnzippable v c (switchEdge (End.leg v 2)
      (switchEdge (End.leg v 1) (switchEdge (End.leg v 0) d)))) :
    unzipAt ε d = d ∧ ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl ε))) e = [(1, e)] := by
  change _ ∧ ArrowOp.unzip ε e = _
  by_cases hε : ∃ v, ε = End.leg v 0
  swap
  · refine ⟨?_, unzip_of_not_stem (fun v hv => hε ⟨v, hv⟩) e⟩
    unfold unzipAt
    rw [unzip_of_ne fun v hv => hε ⟨v, hv⟩, discUnzip_of_ne fun v hv => hε ⟨v, hv⟩, if_pos rfl]
  obtain ⟨v, rfl⟩ := hε
  have hF := map_strandFrom_of_skeleton hd h (End.leg v 0)
  have hI := map_strandInto_of_skeleton hd h (End.leg v 0)
  cases hdf : d.strandFrom (End.leg v 0) with
  | some s =>
    have hd1 : ∀ v', ¬ EdgeUnzippable v v' d := fun v' hv => (hE v v' hv).1 rfl
    have hd2 : ∀ c, ¬ DiscUnzippable v c d := fun c => hD v c rfl
    refine ⟨?_, ?_⟩
    · unfold unzipAt
      rw [unzip_of_from hdf, edgeUnzipFrom_of_not hd1, if_pos rfl, discUnzip_of_from hdf,
        discUnzipFrom_of_not hd2]
    rw [hdf] at hF
    cases hef : e.strandFrom (End.leg v 0) with
    | none => rw [hef] at hF; cases hF
    | some t =>
      rw [unzip_stem_of_some hef]
      unfold unzipFrom
      rw [hef]
      obtain ⟨a, u, b⟩ := t
      rcases b with k | ⟨v', l⟩ | c
      · rfl
      · exact if_neg fun hc => hd1 v' ((edgeUnzippable_iff_of_skeleton hd h v v').1 hc.2)
      · exact if_neg fun hc => hd2 c ((discUnzippable_iff_of_skeleton hd h v c).1 hc)
  | none =>
    rw [hdf] at hF
    have hef : e.strandFrom (End.leg v 0) = none := by simpa using hF
    cases hdi : d.strandInto (End.leg v 0) with
    | none =>
      rw [hdi] at hI
      refine ⟨?_, unzip_stem_of_none_none hef (by simpa using hI)⟩
      unfold unzipAt
      rw [unzip_of_into_not_leg hdf (fun t ht => by rw [hdi] at ht; cases ht), if_pos rfl,
        discUnzip_of_into_not_cap hdf (fun t ht => by rw [hdi] at ht; cases ht)]
    | some s =>
      obtain ⟨a, w, b⟩ := s
      rw [hdi] at hI
      cases hei : e.strandInto (End.leg v 0) with
      | none => rw [hei] at hI; cases hI
      | some t =>
        obtain ⟨a', u, b'⟩ := t
        rw [hei] at hI
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hI
        obtain ⟨rfl, rfl⟩ := hI
        have hb : b' = End.leg v 0 := by simpa using List.find?_some hdi
        rcases a' with k | ⟨v', l'⟩ | c
        · refine ⟨?_, unzip_stem_of_none_tangle hef hei⟩
          unfold unzipAt
          rw [unzip_of_into_not_leg hdf (fun t ht v' l' => by
              rw [hdi] at ht; cases ht; intro h; cases h), if_pos rfl,
            discUnzip_of_into_not_cap hdf (fun t ht c => by
              rw [hdi] at ht; cases ht; intro h; cases h)]
        · have hdisc : discUnzip (End.leg v 0) d = d :=
            discUnzip_of_into_not_cap hdf fun t ht c => by
              rw [hdi] at ht; cases ht; intro h; cases h
          have h1 : ∀ x, l' = 0 → ¬ EdgeUnzippable v' x d := by
            intro x hl hx
            subst hl
            obtain ⟨-, -, -, -, -, u', hu', -⟩ := id hx
            have hfrom : d.strandFrom (End.leg v' 0) = some (End.leg v' 0, w, b') :=
              strandFrom_eq_some_of_mem (HasSkeleton.nodup_starts hd.1)
                (List.mem_of_find?_eq_some hdi)
            rw [hfrom] at hu'
            cases hu'
            exact (hE v' x hx).2 hb.symm
          refine ⟨?_, ?_⟩
          · unfold unzipAt
            rw [unzip_of_into_leg hdf hdi, hdisc]
            by_cases hl : l' = 0
            · rw [if_pos hl, edgeUnzipFrom_of_not (fun x => h1 x hl), if_pos rfl]
            · rw [if_neg hl, if_pos rfl]
          · rw [unzip_stem_of_none_leg hef hei]
            by_cases hl : l' = 0
            · subst hl
              rw [if_pos rfl]
              have hfrom : e.strandFrom (End.leg v' 0) = some (End.leg v' 0, u, b') :=
                strandFrom_eq_some_of_mem (HasSkeleton.nodup_starts he.1)
                  (List.mem_of_find?_eq_some hei)
              rw [hb] at hfrom
              rw [unzipFrom_of_leg hfrom, if_neg]
              exact fun hc => h1 v rfl ((edgeUnzippable_iff_of_skeleton hd h v' v).1 hc.2)
            · rw [if_neg hl]
        · refine ⟨?_, ?_⟩
          · unfold unzipAt
            rw [unzip_of_into_not_leg hdf (fun t ht v' l' => by
                rw [hdi] at ht; cases ht; intro h; cases h), if_pos rfl,
              discUnzip_of_into_cap hdf hdi, if_neg (hR v c rfl)]
          · rw [unzip_stem_of_none_cap hef hei, if_neg]
            intro hc
            refine hR v c rfl ((discUnzippable_switchEdge_iff hd v c).2
              (discUnzippableRev_of_skeleton h.symm
                (ArrowSpace.exists_mem_strands_of_discUnzippable_switchLegs he hc)))

/-- The unzip named at either stem of an edge is the same on arrow diagrams on the skeleton. -/
theorem unzip_of_edgeUnzippable_skeleton (hd : d.Valid) (he : e.Valid)
    (h : Same (d.skeleton : Diagram Unit) e.skeleton) {a b : ℕ} (hu : EdgeUnzippable a b d) :
    ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg b 0)))) e =
      ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg a 0)))) e := by
  obtain ⟨-, -, -, -, -, w, hw, -⟩ := (edgeUnzippable_iff_of_skeleton hd h a b).2 hu
  have hsm := List.mem_of_find?_eq_some hw
  have hn : e.strandFrom (End.leg b 0) = none := by
    refine List.find?_eq_none.2 fun s hs => ?_
    simpa using ArrowFlow.start_ne_stop_of_valid he hs hsm
  change ArrowOp.unzip (End.leg b 0) e = ArrowOp.unzip (End.leg a 0) e
  rw [unzip_stem_of_none_leg hn (ArrowFlow.strandInto_eq_some (ArrowFlow.sep2_of_valid he) hsm rfl),
    if_pos rfl, unzip_stem_of_some hw]

end ArrowOp

namespace ArrowSpace

open ArrowAlgebra

variable {K : Type*} [Field K] (o : Bool)

/-- The unzip of a capped edge that stops at the stem, on an arrow diagram on the skeleton, is
the unzip between the orientation switches. -/
theorem aux_unzip_of_discUnzippableRev {e : Diagram Unit} (he : e.Valid) {v c : ℕ}
    (hex : ∃ (w w₁ w₂ : List Mark) (e₁ e₂ : End), (End.cap c, w, End.leg v 0) ∈ e.strands ∧
      (End.leg v 1, w₁, e₁) ∈ e.strands ∧ (End.leg v 2, w₂, e₂) ∈ e.strands) :
    aux K o (Sum.inl (Sum.inr (Sum.inl (End.leg v 0)))) (of K o e) =
      aux K o (Sum.inl (Sum.inl (End.cap e.caps))) (aux K o (Sum.inl (Sum.inl (End.cap c)))
        (aux K o (Sum.inl (Sum.inr (Sum.inl (End.leg v 0))))
          (aux K o (Sum.inl (Sum.inl (End.leg v 2))) (aux K o (Sum.inl (Sum.inl (End.leg v 1)))
            (aux K o (Sum.inl (Sum.inl (End.leg v 0))) (of K o e)))))) := by
  obtain ⟨w, w₁, w₂, e₁, e₂, hS, h1, h2⟩ := hex
  have key := opLin_revDiscTerms_single (K := K) he hS h1 h2
  obtain ⟨hd2, -, c0, c1, c2, hsw⟩ := switchLegs_spec K he hS h1 h2
  have hn : e.strandFrom (End.leg v 0) = none := by
    refine List.find?_eq_none.2 fun s hs => ?_
    simpa using ArrowFlow.start_ne_stop_of_valid he hs hS
  have hi : e.strandInto (End.leg v 0) = some (End.cap c, w, End.leg v 0) :=
    ArrowFlow.strandInto_eq_some (ArrowFlow.sep2_of_valid he) hS rfl
  have hrev : ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg v 0)))) e =
      ArrowOp.revDiscTerms v c e := by
    change ArrowOp.unzip (End.leg v 0) e = _
    rw [ArrowOp.unzip_stem_of_none_cap hn hi]
    unfold ArrowOp.revDiscTerms
    rw [hn, hi]
    simp only [true_and]
    rfl
  have hsf := ArrowFlow.strandFrom_eq_some (ArrowFlow.sep2_of_valid hd2) c0 rfl
  have hdisc : ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg v 0)))) (ArrowOp.switchLegs v e) =
      ArrowOp.discTerms v c (ArrowOp.switchLegs v e) := by
    change ArrowOp.unzip (End.leg v 0) (ArrowOp.switchLegs v e) = _
    rw [ArrowOp.unzip_stem_of_some hsf, ArrowOp.unzipFrom_of_cap hsf]
    unfold ArrowOp.discTerms
    rw [hsf]
    simp only [true_and]
  change aux K o _ (Submodule.Quotient.mk (Finsupp.single e (1 : K))) = _
  simp only [aux_of_eq_mk]
  refine congrArg Submodule.Quotient.mk (Eq.trans ?_ (key.trans ?_))
  · rw [auxLin_eq_opLin]
    exact opLin_congr K fun x hx _ => by
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hx)]
      exact hrev
  · refine congrArg _ (congrArg _ ?_)
    rw [hsw 1, auxLin_eq_opLin K (Sum.inl (Sum.inr (Sum.inl (End.leg v 0))))]
    exact opLin_congr K fun x hx _ => by
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hx)]
      exact hdisc.symm

/-- **The unzip of an edge between two vertices on a value**, named at either stem. -/
theorem aux_unzip_value_of_edgeUnzippable (X : BoxValues K) {d : Diagram Bool} (hd : d.Valid)
    {a b : ℕ} (hu : EdgeUnzippable a b d) {ε : End} (hε : ε = End.leg a 0 ∨ ε = End.leg b 0)
    (m : ℕ) :
    aux K o (Sum.inl (Sum.inr (Sum.inl ε))) (value K o X d m) =
      aux K o (Sum.inl (Sum.inr (Sum.inl (End.leg a 0)))) (value K o X d m) := by
  rcases hε with rfl | rfl
  · rfl
  · exact map_value_congr o X hd (fun e he hsk => aux_of_congr o he
      (ArrowOp.unzip_of_edgeUnzippable_skeleton hd he hsk hu)) m

/-- **Where no unzip applies**, the diagram and its values are unchanged. -/
theorem unzipAt_eq_self_and_aux_value (X : BoxValues K) {d : Diagram Bool} (hd : d.Valid) {ε : End}
    (hE : ∀ a b, EdgeUnzippable a b d → ε ≠ End.leg a 0 ∧ ε ≠ End.leg b 0)
    (hD : ∀ v c, ε = End.leg v 0 → ¬ DiscUnzippable v c d)
    (hR : ∀ v c, ε = End.leg v 0 → ¬ DiscUnzippable v c (switchEdge (End.leg v 2)
      (switchEdge (End.leg v 1) (switchEdge (End.leg v 0) d)))) :
    unzipAt ε d = d ∧
      ∀ m, aux K o (Sum.inl (Sum.inr (Sum.inl ε))) (value K o X d m) = value K o X d m := by
  have hskel : Same (d.skeleton : Diagram Unit) (d.skeleton : Diagram Unit).skeleton :=
    Same.of_eq (by simp [Diagram.skeleton, List.map_map, List.filter_filter, Function.comp_def])
  exact ⟨(ArrowOp.unzipAt_eq_self_and_unzip_eq_self hd hd.skeleton hskel hE hD hR).1,
    map_value_congr o X hd (g := LinearMap.id) fun e he hsk => aux_of_eq_self o he
      (ArrowOp.unzipAt_eq_self_and_unzip_eq_self hd he hsk hE hD hR).2⟩

variable [CharZero K]

/-- **The unzip of a capped edge that stops at the stem, on values**: a congruence follows from
the one for the diagram with the three edges at the vertex reversed. -/
theorem value_unzipAt_rev_sub_mem {S : Submodule K (Raw K o)}
    (hS : ∀ ε, ∀ x ∈ S, aux K o (Sum.inl (Sum.inl ε)) x ∈ S) {W W' : ℕ → Series K 2}
    {C C' : Series K 1} {d : Diagram Bool} (hd : d.Valid) {v c : ℕ}
    (hu : DiscUnzippable v c (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
      (switchEdge (End.leg v 0) d))))
    (h : ∀ m, value K o (BoxValues.standard W C) (discUnzipFrom v (switchEdge (End.leg v 2)
        (switchEdge (End.leg v 1) (switchEdge (End.leg v 0) d)))) m -
      aux K o (Sum.inl (Sum.inr (Sum.inl (End.leg v 0))))
        (value K o (BoxValues.standard W' C') (switchEdge (End.leg v 2)
          (switchEdge (End.leg v 1) (switchEdge (End.leg v 0) d))) m) ∈ S) (m : ℕ) :
    value K o (BoxValues.standard W C) (unzipAt (End.leg v 0) d) m -
      aux K o (Sum.inl (Sum.inr (Sum.inl (End.leg v 0))))
        (value K o (BoxValues.standard W' C') d m) ∈ S := by
  have hex := (discUnzippable_switchEdge_iff hd v c).1 hu
  have hd1 := (valid_switchEdge (End.leg v 0) d).2 hd
  have hd2 := (valid_switchEdge (End.leg v 1) _).2 hd1
  have hd3 := (valid_switchEdge (End.leg v 2) _).2 hd2
  have hd4 := valid_discUnzipFrom hd3 v
  have hd5 := (valid_switchEdge (End.cap c) _).2 hd4
  rw [unzipAt_of_discUnzippableRev hd hu, value_switchEdge K o W C hd5,
    value_switchEdge K o W C hd4]
  let T : Raw K o →ₗ[K] Raw K o := (aux K o (Sum.inl (Sum.inl (End.cap d.caps)))).comp
    ((aux K o (Sum.inl (Sum.inl (End.cap c)))).comp
      ((aux K o (Sum.inl (Sum.inr (Sum.inl (End.leg v 0))))).comp
        ((aux K o (Sum.inl (Sum.inl (End.leg v 2)))).comp
          ((aux K o (Sum.inl (Sum.inl (End.leg v 1)))).comp
            (aux K o (Sum.inl (Sum.inl (End.leg v 0))))))))
  rw [map_value_congr o (BoxValues.standard W' C') hd
    (f := aux K o (Sum.inl (Sum.inr (Sum.inl (End.leg v 0))))) (g := T) fun e he hsk => by
      have hk : e.caps = d.caps := hsk.2.2.1
      simpa [T, hk] using aux_unzip_of_discUnzippableRev o he
        (discUnzippableRev_of_skeleton hsk hex)]
  simp only [T, LinearMap.coe_comp, Function.comp_apply]
  have hval : aux K o (Sum.inl (Sum.inl (End.leg v 2))) (aux K o (Sum.inl (Sum.inl (End.leg v 1)))
      (aux K o (Sum.inl (Sum.inl (End.leg v 0))) (value K o (BoxValues.standard W' C') d m))) =
      value K o (BoxValues.standard W' C') (switchEdge (End.leg v 2)
        (switchEdge (End.leg v 1) (switchEdge (End.leg v 0) d))) m := by
    rw [value_switchEdge K o W' C' hd2, value_switchEdge K o W' C' hd1,
      value_switchEdge K o W' C' hd]
  rw [hval, ← map_sub, ← map_sub]
  exact hS _ _ (hS _ _ (h m))

end ArrowSpace

end WFoamB
