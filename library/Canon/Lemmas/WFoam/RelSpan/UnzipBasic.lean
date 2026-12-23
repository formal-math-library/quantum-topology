import Canon.Lemmas.WFoam.RelSpan.Frame

/-!
# The span of the relations of arrow diagrams: the two unzips, reduction

An operation on arrow diagrams that is given by its terms and returns unchanged every diagram
without a property that only depends on the edges and parities sends every relation into the
span of the relations as soon as it does so for each form of relation whose diagram has the
property (`WFoamB.ArrowSpace.opLin_mem_span_arrowRel_of`). This applies to the unzip of an
edge between two vertices and to the unzip of a capped edge, with the property that the edge
can be unzipped: on such a diagram the terms of the operation are the unzipped diagrams for
the distributions of the marks of the edge (`WFoamB.ArrowOp.edgeTerms_of_unzippable`,
`WFoamB.ArrowOp.discTerms_of_unzippable`), and they are valid
(`WFoamB.ArrowOp.valid_of_mem_edgeTerms`, `WFoamB.ArrowOp.valid_of_mem_discTerms`).
-/

namespace WFoamB

open Diagram

namespace ArrowOp

/-- The unzip of an edge between two vertices returns unchanged a diagram in which the edge
cannot be unzipped. -/
theorem edgeTerms_of_not_unzippable {v v' : ℕ} {d : Diagram Unit}
    (h : ¬ EdgeUnzippable v v' d) : edgeTerms v v' d = [(1, d)] := by
  unfold edgeTerms
  cases hs : d.strandFrom (End.leg v 0) with
  | none => rfl
  | some s => exact if_neg fun hc => h hc.2

/-- The unzip of an edge between two vertices, on a diagram in which the edge can be unzipped:
one term for each distribution of the marks of the edge. -/
theorem edgeTerms_of_unzippable {v v' : ℕ} {d : Diagram Unit} {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    (h : EdgeUnzippable v v' d) :
    edgeTerms v v' d = (splitWord w).map fun p => (1, edgeUnzipWith v v' p.1 p.2 d) := by
  unfold edgeTerms
  rw [hs]
  exact if_pos ⟨rfl, h⟩

/-- The terms of the unzip of an edge between two vertices of a valid diagram are valid. -/
theorem valid_of_mem_edgeTerms {d : Diagram Unit} (hd : d.Valid) (v v' : ℕ)
    {t : ℤ × Diagram Unit} (ht : t ∈ edgeTerms v v' d) : t.2.Valid := by
  by_cases h : EdgeUnzippable v v' d
  · obtain ⟨-, -, -, -, -, w, hw, -⟩ := id h
    have e : edgeTerms v v' d = unzipFrom v d := by
      rw [edgeTerms_of_unzippable hw h, unzipFrom_of_leg hw, if_pos ⟨rfl, h⟩]
    rw [e] at ht
    exact valid_of_mem_unzipFrom hd v ht
  · rw [edgeTerms_of_not_unzippable h, List.mem_singleton] at ht
    subst ht
    exact hd

/-- The unzip of a capped edge returns unchanged a diagram in which the edge cannot be
unzipped. -/
theorem discTerms_of_not_unzippable {v c : ℕ} {d : Diagram Unit}
    (h : ¬ DiscUnzippable v c d) : discTerms v c d = [(1, d)] := by
  unfold discTerms
  cases hs : d.strandFrom (End.leg v 0) with
  | none => rfl
  | some s => exact if_neg fun hc => h hc.2

/-- The unzip of a capped edge, on a diagram in which the edge can be unzipped: one term for
each distribution of the marks of the edge. -/
theorem discTerms_of_unzippable {v c : ℕ} {d : Diagram Unit} {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c))
    (h : DiscUnzippable v c d) :
    discTerms v c d = (splitWord w).map fun p => (1, discUnzipWith v c p.1 p.2 d) := by
  unfold discTerms
  rw [hs]
  exact if_pos ⟨rfl, h⟩

/-- The terms of the unzip of a capped edge of a valid diagram are valid. -/
theorem valid_of_mem_discTerms {d : Diagram Unit} (hd : d.Valid) (v c : ℕ)
    {t : ℤ × Diagram Unit} (ht : t ∈ discTerms v c d) : t.2.Valid := by
  by_cases h : DiscUnzippable v c d
  · obtain ⟨-, -, w, hw⟩ := id h
    have e : discTerms v c d = unzipFrom v d := by
      rw [discTerms_of_unzippable hw h, unzipFrom_of_cap hw, if_pos h]
    rw [e] at ht
    exact valid_of_mem_unzipFrom hd v ht
  · rw [discTerms_of_not_unzippable h, List.mem_singleton] at ht
    subst ht
    exact hd

end ArrowOp

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-- An operation given by its terms, on a valid diagram all of whose terms are valid. -/
theorem opLin_single_of_valid {T : Diagram Unit → List (ℤ × Diagram Unit)} {d : Diagram Unit}
    (hd : d.Valid) (hT : ∀ t ∈ T d, t.2.Valid) (c : K) :
    opLin K T (Finsupp.single d c) = c • ArrowRel.formalSum K (T d) := by
  rw [opLin_single]
  unfold guard
  rw [if_pos hd, if_pos hT]

/-- An operation given by its terms that returns unchanged every diagram that occurs in a
combination of valid diagrams fixes the combination. -/
theorem opLin_eq_self_of_forall {T : Diagram Unit → List (ℤ × Diagram Unit)}
    {x : Diagram Unit →₀ K} (hx : ∀ d ∈ x.support, d.Valid ∧ T d = [(1, d)]) :
    opLin K T x = x := by
  rw [opLin_congr K (T' := fun d => [(1, d)]) fun d hd _ => (hx d hd).2]
  exact opLin_id_of_valid K fun d hd => (hx d hd).1

/-- An operation on arrow diagrams that is given by its terms and returns unchanged every
diagram without a property `U`, where `U` only depends on the edges and parities of a valid
diagram, sends every relation into the span of the relations as soon as it does so for each
form of relation whose diagram has the property `U`. -/
theorem opLin_mem_span_arrowRel_of {T : Diagram Unit → List (ℤ × Diagram Unit)}
    {U : Diagram Unit → Prop}
    (hU : ∀ a b : Diagram Unit, a.Valid → b.Valid → ParityEq a b → U a → U b)
    (hT : ∀ d : Diagram Unit, ¬ U d → T d = [(1, d)])
    (same : ∀ d d' : Diagram Unit, d.Valid → d'.Valid → Same d d' → U d →
      opLin K T (Finsupp.single d 1 - Finsupp.single d' 1) ∈ Submodule.span K (ArrowRel K o))
    (rename : ∀ (d : Diagram Unit) (σ : ℕ → ℕ), d.Valid → (d.mapMarks (Mark.map σ)).Valid →
      U d → opLin K T (Finsupp.single d 1 - Finsupp.single (d.mapMarks (Mark.map σ)) 1) ∈
        Submodule.span K (ArrowRel K o))
    (tc : ∀ (d : Diagram Unit) (a b : ℕ), d.Valid → a < d.chords.length →
      b < d.chords.length → a ≠ b → U d →
      opLin K T (ArrowRel.formalSum K (ArrowRel.tcTerms d a b)) ∈
        Submodule.span K (ArrowRel K o))
    (fourT : ∀ (d : Diagram Unit) (a b : ℕ), d.Valid → a < d.chords.length →
      b < d.chords.length → a ≠ b → U d →
      opLin K T (ArrowRel.formalSum K (ArrowRel.fourTTerms d a b)) ∈
        Submodule.span K (ArrowRel K o))
    (ri : ∀ (d : Diagram Unit) (a : ℕ), d.Valid → a < d.chords.length → U d →
      opLin K T (ArrowRel.formalSum K (ArrowRel.riTerms d a)) ∈
        Submodule.span K (ArrowRel K o))
    (vi : ∀ (d : Diagram Unit) (v : ℕ) (m : Mark), d.Valid → v < d.vertices.length →
      m ∈ d.marks → m ≠ Mark.wen → U d →
      opLin K T (ArrowRel.formalSum K (ArrowRel.viTerms d v m)) ∈
        Submodule.span K (ArrowRel K o))
    (cp : ∀ (d : Diagram Unit) (k a : ℕ), d.Valid → k < d.caps → a < d.chords.length → U d →
      opLin K T (Finsupp.single (ArrowRel.cpTerm d k a) 1) ∈ Submodule.span K (ArrowRel K o))
    (frHead : o = false → ∀ (d : Diagram Unit) (c : ℕ), d.Valid → c < d.chords.length →
      (d.mapWords (swapAdj Mark.wen (Mark.under c))).Valid → U d →
      opLin K T (Finsupp.single d 1 -
        Finsupp.single (d.mapWords (swapAdj Mark.wen (Mark.under c))) 1) ∈
          Submodule.span K (ArrowRel K o))
    (w2 : o = false → ∀ d : Diagram Unit, d.Valid → (d.mapWords dropWens).Valid → U d →
      opLin K T (Finsupp.single d 1 - Finsupp.single (d.mapWords dropWens) 1) ∈
        Submodule.span K (ArrowRel K o))
    (cw : o = false → ∀ (d : Diagram Unit) (k : ℕ), d.Valid → k < d.caps →
      NextTo Mark.wen (End.cap k) d → (dropAt (End.cap k) d).Valid → U d →
      opLin K T (Finsupp.single d 1 - Finsupp.single (dropAt (End.cap k) d) 1) ∈
        Submodule.span K (ArrowRel K o))
    (tv : o = false → ∀ (d : Diagram Unit) (v : ℕ), d.Valid → v < d.vertices.length →
      NextTo Mark.wen (End.leg v 0) d →
      NextTo Mark.wen (End.leg v 1) (dropAt (End.leg v 0) d) →
      NextTo Mark.wen (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d)) →
      ((dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).setVertices
        (d.vertices.modify v not)).Valid → U d →
      opLin K T (Finsupp.single d 1 - Finsupp.single
        ((dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).setVertices
          (d.vertices.modify v not)) 1) ∈ Submodule.span K (ArrowRel K o))
    (frTail : o = false → ∀ (d : Diagram Unit) (c : ℕ), d.Valid → c < d.chords.length →
      Before Mark.wen (Mark.over c) d → U d →
      opLin K T (Finsupp.single d 1 +
        Finsupp.single (d.mapWords (swapAdj Mark.wen (Mark.over c))) 1) ∈
          Submodule.span K (ArrowRel K o))
    {r : Diagram Unit →₀ K} (hr : r ∈ ArrowRel K o) :
    opLin K T r ∈ Submodule.span K (ArrowRel K o) := by
  obtain ⟨d, hd, hs, hP⟩ := exists_base_of_mem_arrowRel K o
    (P := fun d r => U d → opLin K T r ∈ Submodule.span K (ArrowRel K o))
    same rename tc fourT ri vi cp frHead w2 cw tv frTail hr
  by_cases hu : U d
  · exact hP hu
  · have hv := ArrowFlow.mem_validSpan.1 (ArrowFlow.rel_subset_validSpan K o hr)
    rw [opLin_eq_self_of_forall K fun e he => ⟨hv e he, hT e fun hue =>
      hu (hU e d (hv e he) hd ((Finsupp.mem_supported K r).1 hs he).symm hue)⟩]
    exact Submodule.subset_span hr

end ArrowSpace

end WFoamB
