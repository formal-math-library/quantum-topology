import Canon.Lemmas.WFoam.RelSpan.UnzipBasic
import Canon.Lemmas.WFoam.RelSpan.Contract

/-!
# The two unzips and the relation CW

A valid arrow diagram with a wen next to a cap is the twist, at this cap, of the diagram
without the wen (`WFoamB.Diagram.capWen`), and the unzips commute with the twists of the caps.
So the unzip of an edge between two vertices and the unzip of a capped edge, on formal
combinations of arrow diagrams, send the relation CW into the linear span of the relations of
arrow diagrams on foam skeleta with wens
(`WFoamB.ArrowSpace.opLin_edgeTerms_dropAt_cap_mem_span`,
`WFoamB.ArrowSpace.opLin_discTerms_dropAt_cap_mem_span`): the differences of a valid diagram
and its twist at a cap are relations CW
(`WFoamB.ArrowSpace.capWenSpan_le_span_arrowRel`), and an operation whose terms commute with
the twists preserves their span (`WFoamB.ArrowSpace.opLin_sub_opLin_capWen_mem`).
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type}

/-- Removing the wen that the twist of a cap has put next to the cap gives back a valid
diagram. -/
theorem dropAt_capWen {d : Diagram σ} (hd : d.Valid) (c : ℕ) :
    dropAt (End.cap c) (d.capWen c) = d := by
  have hnd : (endsOf d.strands).Nodup := ((valid_iff d).1 hd).1.nodup_strandEnds
  have key : ∀ s ∈ d.strands, dropStrand (End.cap c) (capWenStrand c s) = s := by
    intro s hs
    have hss := (eq_of_nodup_endsOf hnd hs hs).1
    obtain ⟨a, w, b⟩ := s
    unfold dropStrand capWenStrand
    by_cases h1 : a = End.cap c
    · have h2 : b ≠ End.cap c := fun e => hss (h1.trans e.symm)
      simp [h1, h2]
    · by_cases h2 : b = End.cap c
      · simp [h1, h2]
      · simp [h1, h2]
  rw [dropAt_eq_edit]
  unfold edit
  rw [strands_capWen, List.map_map, List.map_id]
  have e : d.strands.map (dropStrand (End.cap c) ∘ capWenStrand c) = d.strands := by
    conv_rhs => rw [← List.map_id d.strands]
    exact List.map_congr_left key
  rw [e]
  exact mk_eta d

/-- The twist of a cap of a valid diagram has a wen next to the cap. -/
theorem nextTo_capWen {d : Diagram σ} (hd : d.Valid) {c : ℕ} (hc : c < d.caps) :
    NextTo Mark.wen (End.cap c) (d.capWen c) := by
  obtain ⟨s, hs, h⟩ := hd.exists_strand_cap hc
  refine ⟨capWenStrand c s, List.mem_map_of_mem hs, ?_⟩
  unfold capWenStrand
  rcases h with h | h
  · exact Or.inl ⟨h, by simp [h]⟩
  · exact Or.inr ⟨h, by simp [h]⟩

end Diagram

namespace ArrowOp

/-- The unzip of an edge between two vertices of a twisted valid arrow diagram: its terms are
the twists of the terms of the unzip, at the same cap. The second form, with the twist at a
new cap, is the one that occurs for the unzip of a capped edge; it is stated here so that the
two unzips are of one kind. -/
theorem edgeTerms_capWen {e : Diagram Unit} (he : e.Valid) {k : ℕ} (hk : k < e.caps)
    (v v' : ℕ) :
    edgeTerms v v' (e.capWen k) = (edgeTerms v v' e).map (Prod.map id (capWen k)) ∨
      edgeTerms v v' (e.capWen k) =
        (edgeTerms v v' e).map (Prod.map id fun t => (t.capWen e.caps).capWen k) := by
  by_cases hU : EdgeUnzippable v v' e
  · have hU' := (edgeUnzippable_capWen k v v' e).2 hU
    obtain ⟨-, -, -, -, -, w, hw, -⟩ := id hU
    obtain ⟨-, -, -, -, -, w', hw', -⟩ := id hU'
    have e1 : edgeTerms v v' e = unzipFrom v e := by
      rw [edgeTerms_of_unzippable hw hU, unzipFrom_of_leg hw, if_pos ⟨rfl, hU⟩]
    have e2 : edgeTerms v v' (e.capWen k) = unzipFrom v (e.capWen k) := by
      rw [edgeTerms_of_unzippable hw' hU', unzipFrom_of_leg hw', if_pos ⟨rfl, hU'⟩]
    rw [e1, e2]
    exact unzipFrom_capWen he hk v
  · have hU' : ¬EdgeUnzippable v v' (e.capWen k) := fun h =>
      hU ((edgeUnzippable_capWen k v v' e).1 h)
    left
    rw [edgeTerms_of_not_unzippable hU, edgeTerms_of_not_unzippable hU']
    rfl

/-- The unzip of a capped edge of a twisted valid arrow diagram: its terms are the twists of
the terms of the unzip, at the same cap or, when the unzipped edge ends at the twisted cap, at
this cap and the new one. -/
theorem discTerms_capWen {e : Diagram Unit} (he : e.Valid) {k : ℕ} (hk : k < e.caps)
    (v c : ℕ) :
    discTerms v c (e.capWen k) = (discTerms v c e).map (Prod.map id (capWen k)) ∨
      discTerms v c (e.capWen k) =
        (discTerms v c e).map (Prod.map id fun t => (t.capWen e.caps).capWen k) := by
  by_cases hD : DiscUnzippable v c e
  · have hD' := (discUnzippable_capWen k v c e).2 hD
    obtain ⟨-, -, w, hw⟩ := id hD
    obtain ⟨-, -, w', hw'⟩ := id hD'
    have e1 : discTerms v c e = unzipFrom v e := by
      rw [discTerms_of_unzippable hw hD, unzipFrom_of_cap hw, if_pos hD]
    have e2 : discTerms v c (e.capWen k) = unzipFrom v (e.capWen k) := by
      rw [discTerms_of_unzippable hw' hD', unzipFrom_of_cap hw', if_pos hD']
    rw [e1, e2]
    exact unzipFrom_capWen he hk v
  · have hD' : ¬DiscUnzippable v c (e.capWen k) := fun h =>
      hD ((discUnzippable_capWen k v c e).1 h)
    left
    rw [discTerms_of_not_unzippable hD, discTerms_of_not_unzippable hD']
    rfl

end ArrowOp

namespace ArrowSpace

variable (K : Type*) [Field K]

/-- The differences of a valid diagram and its twist at one of its caps lie in the span of
the relations of arrow diagrams on skeleta with wens: they are the relations CW. -/
theorem capWenSpan_le_span_arrowRel : capWenSpan K ≤ Submodule.span K (ArrowRel K false) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨e, c, he, hc, rfl⟩
  have hv := (valid_capWen c e).2 he
  have h := single_sub_single_dropAt_cap_mem_span K hv (k := c) hc (nextTo_capWen he hc)
    (by rw [dropAt_capWen he]; exact he)
  rw [dropAt_capWen he] at h
  have h2 := Submodule.neg_mem _ h
  rwa [neg_sub] at h2

/-- An operation on arrow diagrams, given by terms that are valid on valid diagrams and that
commute with the twists of the caps, sends the difference of a valid diagram and its twist at
a cap into the span of such differences. -/
theorem opLin_sub_opLin_capWen_mem {T : Diagram Unit → List (ℤ × Diagram Unit)}
    (hT : ∀ e : Diagram Unit, e.Valid → ∀ t ∈ T e, t.2.Valid)
    (hc : ∀ (e : Diagram Unit) (k : ℕ), e.Valid → k < e.caps →
      T (e.capWen k) = (T e).map (Prod.map id (capWen k)) ∨
        T (e.capWen k) = (T e).map (Prod.map id fun t => (t.capWen e.caps).capWen k))
    {e : Diagram Unit} (he : e.Valid) {k : ℕ} (hk : k < e.caps) :
    opLin K T (Finsupp.single e 1) - opLin K T (Finsupp.single (e.capWen k) 1) ∈
      capWenSpan K := by
  have hv := (valid_capWen k e).2 he
  rw [opLin_single_of_valid K he (hT e he), opLin_single_of_valid K hv (hT _ hv), one_smul,
    one_smul]
  rcases hc e k he hk with h | h
  · rw [h]
    exact formalSum_sub_formalSum_map_mem K _ _ fun t ht =>
      single_sub_single_capWen_mem K (hT e he t ht) k
  · rw [h]
    refine formalSum_sub_formalSum_map_mem K _ _ fun t ht => ?_
    have ht' := hT e he t ht
    have e1 := single_sub_single_capWen_mem K ht' e.caps
    have e2 := single_sub_single_capWen_mem K ((valid_capWen e.caps t.2).2 ht') k
    have e3 := Submodule.add_mem _ e1 e2
    rwa [sub_add_sub_cancel] at e3

/-- An operation on arrow diagrams, given by terms that are valid on valid diagrams and that
commute with the twists of the caps, sends the relation CW, a wen next to a cap being removed,
into the span of the relations. -/
theorem opLin_dropAt_cap_mem_span {T : Diagram Unit → List (ℤ × Diagram Unit)}
    (hT : ∀ e : Diagram Unit, e.Valid → ∀ t ∈ T e, t.2.Valid)
    (hc : ∀ (e : Diagram Unit) (k : ℕ), e.Valid → k < e.caps →
      T (e.capWen k) = (T e).map (Prod.map id (capWen k)) ∨
        T (e.capWen k) = (T e).map (Prod.map id fun t => (t.capWen e.caps).capWen k))
    {d : Diagram Unit} {k : ℕ} (hd : d.Valid) (hk : k < d.caps)
    (h : NextTo Mark.wen (End.cap k) d) (hd' : (dropAt (End.cap k) d).Valid) :
    opLin K T (Finsupp.single d 1 - Finsupp.single (dropAt (End.cap k) d) 1) ∈
      Submodule.span K (ArrowRel K false) := by
  have h1 := opLin_sub_opLin_capWen_mem K hT hc hd' (k := k) hk
  rw [capWen_dropAt hd h] at h1
  have h2 := Submodule.neg_mem _ (capWenSpan_le_span_arrowRel K h1)
  rwa [neg_sub, ← map_sub] at h2

/-- The unzip of an edge between two vertices sends the relation CW, a wen next to a cap being
removed, into the span of the relations. -/
theorem opLin_edgeTerms_dropAt_cap_mem_span (v v' : ℕ) {d : Diagram Unit} {k : ℕ}
    (hd : d.Valid) (hk : k < d.caps) (h : NextTo Mark.wen (End.cap k) d)
    (hd' : (dropAt (End.cap k) d).Valid) :
    opLin K (ArrowOp.edgeTerms v v')
        (Finsupp.single d 1 - Finsupp.single (dropAt (End.cap k) d) 1) ∈
      Submodule.span K (ArrowRel K false) :=
  opLin_dropAt_cap_mem_span K (fun _ he _ ht => ArrowOp.valid_of_mem_edgeTerms he v v' ht)
    (fun _ _ he hk' => ArrowOp.edgeTerms_capWen he hk' v v') hd hk h hd'

/-- The unzip of a capped edge sends the relation CW, a wen next to a cap being removed, into
the span of the relations. -/
theorem opLin_discTerms_dropAt_cap_mem_span (v c : ℕ) {d : Diagram Unit} {k : ℕ} (hd : d.Valid)
    (hk : k < d.caps) (h : NextTo Mark.wen (End.cap k) d)
    (hd' : (dropAt (End.cap k) d).Valid) :
    opLin K (ArrowOp.discTerms v c)
        (Finsupp.single d 1 - Finsupp.single (dropAt (End.cap k) d) 1) ∈
      Submodule.span K (ArrowRel K false) :=
  opLin_dropAt_cap_mem_span K (fun _ he _ ht => ArrowOp.valid_of_mem_discTerms he v c ht)
    (fun _ _ he hk' => ArrowOp.discTerms_capWen he hk' v c) hd hk h hd'

end ArrowSpace

end WFoamB
