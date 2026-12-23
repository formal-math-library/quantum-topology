import Canon.Lemmas.WFoam.Eval.UnzipCases
import Canon.Lemmas.WFoam.Eval.UnzipClear
import Canon.Lemmas.WFoam.Eval.UnzipDiscClear
import Canon.Lemmas.WFoam.Wen.StemWen

/-!
# The value commutes with the unzips of edges with wens

For boxes whose value does not change under the relations of w-tangled foams, the unzip of an
edge with wens commutes with the value. The crossings before the first wen of the edge slide off
by R4 and OC, this wen passes the vertex, and what is left is an edge with one wen fewer; an
edge without wens is the case of orientable foams. With one vertex series and a cap series that
is its own conjugate, this holds for the unzip at every end of every valid diagram.

## Main results

* `WFoamB.ArrowSpace.value_edgeUnzipFrom_of_wRel`,
  `WFoamB.ArrowSpace.value_discUnzipFrom_of_wRel`.
* `WFoamB.ArrowSpace.value_unzipAt_wen`.
-/

namespace WFoamB

open Diagram

namespace ArrowSpace

open ArrowAlgebra

variable (K : Type*) [Field K] [CharZero K] (o : Bool)

omit [CharZero K] in
/-- Boxes whose value does not change under the relations of w-tangled foams give diagrams
joined by wen relations one value. -/
theorem value_eq_of_eqvGen_wenRel (X : BoxValues K)
    (hrel : ∀ a b, WRel a b → value K o X b = value K o X a) {d d' : Diagram Bool}
    (h : Relation.EqvGen WenRel d d') : value K o X d' = value K o X d := by
  induction h with
  | rel a b h => exact hrel a b h.wRel
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₂.trans ih₁

/-- **The unzip of an edge between two vertices commutes with the value.** -/
theorem value_edgeUnzipFrom_of_wRel {W W' : ℕ → Series K 2} (C : Series K 1)
    (hW : ∀ u, IsVertexSeries (W u))
    (hrel : ∀ a b, WRel a b →
      value K o (BoxValues.standard W C) b = value K o (BoxValues.standard W C) a)
    {d : Diagram Bool} (hd : d.Valid) {v v' : ℕ} {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    (hu : EdgeUnzippable v v' d) (heq : W v' = W v)
    (hW' : ∀ u, u ≠ v → u ≠ v' → W' (shiftDown [v, v'] u) = W u) :
    value K o (BoxValues.standard W' C) (edgeUnzipFrom v d) = fun m =>
      aux K o (Sum.inl (Sum.inr (Sum.inl (End.leg v 0))))
        (value K o (BoxValues.standard W C) d m) := by
  induction hk : wenCount w generalizing d w with
  | zero =>
    exact value_edgeUnzipFrom_of_wenFree K o C hW hd hs (List.count_eq_zero.1 hk) hu heq hW'
  | succ k ih =>
    obtain ⟨d₁, w₁, hm, -, hd₁, hu₁, hs₁, hc, hw₁, hr⟩ := exists_cleared_edgeUnzip hd hu hs
    obtain ⟨w₂, rfl⟩ : ∃ w₂, w₁ = Mark.wen :: w₂ := by
      rcases hw₁ with rfl | hh
      · rw [hk] at hc; simp [wenCount] at hc
      · exact ⟨w₁.tail, (List.eq_cons_of_mem_head? hh)⟩
    have h : StemWen d₁ v w₂ (End.leg v' 0) :=
      ⟨hd₁, lt_of_leg_mem_skeletonEnds (hd₁.ends_mem (List.mem_of_find?_eq_some hs₁)).1, hs₁,
        hu₁.2.1, hu₁.2.2.1, fun l hl e => hl (leg_inj.1 e).2.symm⟩
    have hk₂ : wenCount w₂ = k := by
      have e : wenCount (Mark.wen :: w₂) = wenCount w₂ + 1 := List.count_cons_self ..
      omega
    rw [← value_eq_of_recode K o _ hr,
      (value_same K o _ (valid_edgeUnzipFrom h.valid_passWen v) (valid_edgeUnzipFrom hd₁ v)
        (h.same_edgeUnzipFrom hu₁)).symm,
      ih h.valid_passWen h.strandFrom_passWen (h.edgeUnzippable hu₁) hk₂,
      value_eq_of_eqvGen_wenRel K o _ hrel h.eqvGen_passWen,
      value_eq_of_stemMoves K o hW C hm]

/-- **The unzip of a capped edge that starts at the stem commutes with the value**, when the
vertex series solves the cap equation for the cap and for its conjugate. -/
theorem value_discUnzipFrom_of_wRel {W W' : ℕ → Series K 2} {C : Series K 1}
    (hW : ∀ u, IsVertexSeries (W u))
    (hrel : ∀ a b, WRel a b →
      value K o (BoxValues.standard W C) b = value K o (BoxValues.standard W C) a)
    {d : Diagram Bool} (hd : d.Valid) {v c : ℕ} {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c))
    (hu : DiscUnzippable v c d)
    (hcap : ∀ t : Bool, IsCapSeries (W v) (if t then C else tailSignSeries K (fun _ => true) C))
    (hW' : ∀ u, u ≠ v → W' (shiftDown [v] u) = W u) :
    value K o (BoxValues.standard W' C) (discUnzipFrom v d) = fun m =>
      aux K o (Sum.inl (Sum.inr (Sum.inl (End.leg v 0))))
        (value K o (BoxValues.standard W C) d m) := by
  induction hk : wenCount w generalizing d w with
  | zero =>
    exact value_discUnzipFrom_of_wenFree K o hW hd hs (List.count_eq_zero.1 hk) hu (hcap _) hW'
  | succ k ih =>
    obtain ⟨d₁, w₁, hm, -, hd₁, hu₁, hs₁, hc, hw₁, hr⟩ := exists_cleared_discUnzip hd hu hs
    obtain ⟨w₂, rfl⟩ : ∃ w₂, w₁ = Mark.wen :: w₂ := by
      rcases hw₁ with rfl | hh
      · rw [hk] at hc; simp [wenCount] at hc
      · exact ⟨w₁.tail, (List.eq_cons_of_mem_head? hh)⟩
    have h : StemWen d₁ v w₂ (End.cap c) :=
      ⟨hd₁, lt_of_leg_mem_skeletonEnds (hd₁.ends_mem (List.mem_of_find?_eq_some hs₁)).1, hs₁,
        hu₁.1, hu₁.2.1, fun l _ e => leg_ne_cap _ _ _ e.symm⟩
    have hk₂ : wenCount w₂ = k := by
      have e : wenCount (Mark.wen :: w₂) = wenCount w₂ + 1 := List.count_cons_self ..
      omega
    rw [← value_eq_of_recode K o _ hr,
      (value_same K o _ (valid_discUnzipFrom h.valid_passWen v) (valid_discUnzipFrom hd₁ v)
        (h.same_discUnzipFrom hu₁)).symm,
      ih h.valid_passWen h.strandFrom_passWen (h.discUnzippable hu₁) hk₂,
      value_eq_of_eqvGen_wenRel K o _ hrel h.eqvGen_passWen,
      value_eq_of_stemMoves K o hW C hm]

/-- **The value with one vertex series and a self-conjugate cap commutes with the unzips** on
every valid diagram, when it does not change under the relations of w-tangled foams. -/
theorem value_unzipAt_wen {V : Series K 2} {C : Series K 1} (hV : IsVertexSeries V)
    (hC : IsCapSeries V C) (hself : tailSignSeries K (fun _ => true) C = C)
    (hrel : ∀ a b, WRel a b → value K o (BoxValues.standard (fun _ => V) C) b =
      value K o (BoxValues.standard (fun _ => V) C) a)
    (ε : End) {d : Diagram Bool} (hd : d.Valid) :
    value K o (BoxValues.standard (fun _ => V) C) (unzipAt ε d) = fun m =>
      aux K o (Sum.inl (Sum.inr (Sum.inl ε)))
        (value K o (BoxValues.standard (fun _ => V) C) d m) := by
  have hW : ∀ _u : ℕ, IsVertexSeries V := fun _ => hV
  have hcap : ∀ t : Bool, IsCapSeries V (if t then C else tailSignSeries K (fun _ => true) C) :=
    fun t => by cases t <;> simpa [hself] using hC
  funext m
  by_cases hEc : ∃ a b, EdgeUnzippable a b d ∧ (ε = End.leg a 0 ∨ ε = End.leg b 0)
  · obtain ⟨a, b, hu, hε⟩ := hEc
    obtain ⟨w, hs⟩ : ∃ w, d.strandFrom (End.leg a 0) = some (End.leg a 0, w, End.leg b 0) :=
      ⟨_, hu.2.2.2.2.2.choose_spec.1⟩
    rw [unzipAt_of_edgeUnzippable hd hu hε, aux_unzip_value_of_edgeUnzippable o _ hd hu hε,
      value_edgeUnzipFrom_of_wRel K o C hW hrel hd hs hu rfl fun _ _ _ => rfl]
  by_cases hDc : ∃ v c, DiscUnzippable v c d ∧ ε = End.leg v 0
  · obtain ⟨v, c, hu, rfl⟩ := hDc
    obtain ⟨w, hs⟩ := hu.2.2
    rw [unzipAt_of_discUnzippable hu,
      value_discUnzipFrom_of_wRel K o hW hrel hd hs hu hcap fun _ _ => rfl]
  by_cases hRc : ∃ v c, DiscUnzippable v c (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
      (switchEdge (End.leg v 0) d))) ∧ ε = End.leg v 0
  · obtain ⟨v, c, hu, rfl⟩ := hRc
    obtain ⟨w, hs⟩ := hu.2.2
    have hd₁ : (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
        (switchEdge (End.leg v 0) d))).Valid :=
      (valid_switchEdge _ _).2 ((valid_switchEdge _ _).2 ((valid_switchEdge _ _).2 hd))
    rw [← sub_eq_zero, ← Submodule.mem_bot K]
    refine value_unzipAt_rev_sub_mem o (S := ⊥)
      (fun δ x hx => by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]) hd hu (fun k => ?_) m
    rw [Submodule.mem_bot, sub_eq_zero]
    exact congrFun
      (value_discUnzipFrom_of_wRel K o hW hrel hd₁ hs hu hcap fun _ _ => rfl) k
  · obtain ⟨hid, haux⟩ := unzipAt_eq_self_and_aux_value o
      (BoxValues.standard (fun _ => V) C) hd (ε := ε)
      (fun a b e => ⟨fun hε => hEc ⟨a, b, e, Or.inl hε⟩, fun hε => hEc ⟨a, b, e, Or.inr hε⟩⟩)
      (fun v c hε e => hDc ⟨v, c, e, hε⟩) (fun v c hε e => hRc ⟨v, c, e, hε⟩)
    rw [hid, haux]

end ArrowSpace

end WFoamB
