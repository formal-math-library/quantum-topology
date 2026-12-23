import Canon.Lemmas.WFoam.Eval.UnzipCases
import Canon.Lemmas.WFoam.Eval.UnzipClear
import Canon.Lemmas.WFoam.Eval.UnzipDiscClear
import Canon.Lemmas.WFoam.Eval.WenfulEdge
import Canon.Lemmas.WFoam.Eval.WenfulDisc
import Canon.Lemmas.WFoam.Eval.FoamExpansion
import Canon.Lemmas.WFoam.UnzipRenumber

/-!
# The unzips carry the boxes of a pair of conjugate solutions to themselves

For the boxes of a pair of conjugate solutions the unzip at any end of a diagram carries, modulo
the diagrams with a wen and an arrow end on one word, the value for one member of the family to
the value for another one that depends only on the skeleton: the vertices that the unzip
removes get the series that solves the cap equation for the cap at hand. On diagrams without
wens the standard boxes commute exactly with the unzip, save at a capped stem of a negative
vertex when the cap equation for the conjugate cap does not hold.

## Main results

* `WFoamB.ArrowSpace.IsConjugatePair.isValueFamily_standardFamily`.
* `WFoamB.ArrowSpace.IsConjugatePair.value_unzipAt_of_wenFree`.
-/

namespace WFoamB

open Diagram

namespace ArrowSpace

open ArrowAlgebra

variable {K : Type*} [Field K] [CharZero K] {V V₁ : Series K 2} {C : Series K 1}

/-- The series of a vertex of either type and any directions has leading term `1`. -/
theorem _root_.WFoamB.ArrowAlgebra.IsVertexSeries.component_zero_vertexSeries {U : Series K 2}
    (hU : IsVertexSeries U) (t b c : Bool) :
    GradedCompletion.component (degreePart K 2) 0 (vertexSeries K U t b c) = 1 := by
  refine component_zero_switchSeries _ ?_
  split
  · exact hU.component_zero
  · rw [component_tailSignSeries, hU.component_zero, map_one]

/-- The series for the removed vertex of a capped edge, read from its type and the cap. -/
theorem IsConjugatePair.exists_discSeries (h : IsConjugatePair V V₁ C) {C₁ : Series K 1}
    (hC : C₁ = C ∨ C₁ = tailSignSeries K (fun _ => true) C) (t : Bool) :
    ∃ U, (U = V ∨ U = V₁) ∧
      IsCapSeries U (if t then C₁ else tailSignSeries K (fun _ => true) C₁) := by
  rcases hC with rfl | rfl <;> cases t
  · exact ⟨V₁, Or.inr rfl, h.cap₁⟩
  · exact ⟨V, Or.inl rfl, h.cap⟩
  · refine ⟨V, Or.inl rfl, ?_⟩
    rw [if_neg Bool.false_ne_true, tailSignSeries_tailSignSeries]
    exact h.cap
  · exact ⟨V₁, Or.inr rfl, h.cap₁⟩

/-- The cap series of the family start with the empty diagram. -/
theorem IsConjugatePair.component_zero_of_mem (h : IsConjugatePair V V₁ C) {C₁ : Series K 1}
    (hC : C₁ = C ∨ C₁ = tailSignSeries K (fun _ => true) C) :
    GradedCompletion.component (degreePart K 1) 0 C₁ = 1 := by
  rcases hC with rfl | rfl
  exacts [h.cap.component_zero, h.cap₁.component_zero]

/-- The unzip of a capped edge that starts at the stem commutes with the value modulo the
diagrams with a wen and an arrow end on one word. -/
theorem value_discUnzipFrom_sub_mem {W W' : ℕ → Series K 2} {C₁ : Series K 1}
    (hC₁ : GradedCompletion.component (degreePart K 1) 0 C₁ = 1)
    (hW : ∀ u, IsVertexSeries (W u)) {d : Diagram Bool} (hd : d.Valid) {v c : ℕ}
    (hu : DiscUnzippable v c d)
    (hcap : IsCapSeries (W v)
      (if d.vertices.getD v true then C₁ else tailSignSeries K (fun _ => true) C₁))
    (hW' : ∀ u, u ≠ v → W' (shiftDown [v] u) = W u) (m : ℕ) :
    value K true (BoxValues.standard W' C₁) (discUnzipFrom v d) m -
      aux K true (Sum.inl (Sum.inr (Sum.inl (End.leg v 0))))
        (value K true (BoxValues.standard W C₁) d m) ∈ wenfulSpan K true := by
  obtain ⟨w, hs⟩ := hu.2.2
  by_cases hwen : Mark.wen ∈ w
  · exact value_discUnzipFrom_sub_mem_wenfulSpan
      (X := BoxValues.standard W C₁) (X' := BoxValues.standard W' C₁) (fun _ => rfl) rfl rfl hd hs
      hu hwen ((hW v).component_zero_vertexSeries) (component_zero_switchSeries _ hC₁)
      (fun u h1 => congrArg (fun U => vertexSeries K U) (hW' u h1)) m
  · rw [value_discUnzipFrom_of_wenFree K true hW hd hs hwen hu hcap hW', sub_self]
    exact Submodule.zero_mem _

omit [CharZero K] in
/-- The skeleton as an arrow diagram of two foam diagrams on one skeleton. -/
theorem same_skeleton_unit {d d' : Diagram Bool}
    (h : Same (d.skeleton : Diagram Bool) d'.skeleton) :
    Same (d.skeleton : Diagram Unit) d'.skeleton :=
  h.setChords ([] : List Unit)

/-- **The unzips carry the family to itself.** -/
theorem IsConjugatePair.exists_unzipAt_sub_mem (h : IsConjugatePair V V₁ C) {X : BoxValues K}
    (hX : X ∈ standardFamily V V₁ C) (ε : End) {d : Diagram Bool} (hd : d.Valid) :
    ∃ X' ∈ standardFamily V V₁ C, ∀ d' : Diagram Bool, d'.Valid →
      Same (d.skeleton : Diagram Bool) d'.skeleton → ∀ m,
        value K true X (unzipAt ε d') m -
          aux K true (Sum.inl (Sum.inr (Sum.inl ε))) (value K true X' d' m) ∈
          wenfulSpan K true := by
  classical
  obtain ⟨W, C₁, hW, hC, rfl⟩ := hX
  by_cases hEc : ∃ a b, EdgeUnzippable a b d ∧ (ε = End.leg a 0 ∨ ε = End.leg b 0)
  · obtain ⟨a, b, hu, hε⟩ := hEc
    let W' := fun u => if u = a ∨ u = b then V else W (shiftDown [a, b] u)
    have hW' : ∀ u, W' u = V ∨ W' u = V₁ := fun u => by
      simp only [W']; split_ifs; exacts [Or.inl rfl, hW _]
    refine ⟨_, ⟨W', C₁, hW', hC, rfl⟩, fun d' hd' hsk m => ?_⟩
    have hu' := (edgeUnzippable_iff_of_skeleton hd (same_skeleton_unit hsk) a b).2 hu
    rw [unzipAt_of_edgeUnzippable hd' hu' hε,
      aux_unzip_value_of_edgeUnzippable true _ hd' hu' hε]
    have heq : W' b = W' a := by simp [W']
    have hsh : ∀ u, u ≠ a → u ≠ b → W (shiftDown [a, b] u) = W' u := fun u h1 h2 => by
      simp [W', h1, h2]
    obtain ⟨w, hs⟩ : ∃ w, d'.strandFrom (End.leg a 0) = some (End.leg a 0, w, End.leg b 0) :=
      ⟨_, hu'.2.2.2.2.2.choose_spec.1⟩
    by_cases hwen : Mark.wen ∈ w
    · exact value_edgeUnzipFrom_sub_mem_wenfulSpan
        (X := BoxValues.standard W' C₁) (X' := BoxValues.standard W C₁) (fun _ => rfl) rfl rfl hd'
        hs hu' hwen ((h.isVertexSeries_of_mem hW' a).component_zero_vertexSeries)
        ((h.isVertexSeries_of_mem hW' b).component_zero_vertexSeries)
        (fun u h1 h2 => congrArg (fun U => vertexSeries K U) (hsh u h1 h2)) m
    · rw [value_edgeUnzipFrom_of_wenFree K true C₁ (h.isVertexSeries_of_mem hW') hd' hs hwen hu'
        heq hsh, sub_self]
      exact Submodule.zero_mem _
  by_cases hDc : ∃ v c, DiscUnzippable v c d ∧ ε = End.leg v 0
  · obtain ⟨v, c, hu, rfl⟩ := hDc
    obtain ⟨U, hU, hUc⟩ := h.exists_discSeries hC (d.vertices.getD v true)
    let W' := fun u => if u = v then U else W (shiftDown [v] u)
    have hW' : ∀ u, W' u = V ∨ W' u = V₁ := fun u => by
      simp only [W']; split_ifs; exacts [hU, hW _]
    refine ⟨_, ⟨W', C₁, hW', hC, rfl⟩, fun d' hd' hsk m => ?_⟩
    have hu' := (discUnzippable_iff_of_skeleton hd (same_skeleton_unit hsk) v c).2 hu
    rw [unzipAt_of_discUnzippable hu']
    have hv : d'.vertices = d.vertices := hsk.2.1
    have hsh : ∀ u, u ≠ v → W (shiftDown [v] u) = W' u := fun u h1 => by simp [W', h1]
    refine value_discUnzipFrom_sub_mem (h.component_zero_of_mem hC) (h.isVertexSeries_of_mem hW')
      hd' hu' ?_ hsh m
    simpa [W', hv] using hUc
  by_cases hRc : ∃ v c, DiscUnzippable v c (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
      (switchEdge (End.leg v 0) d))) ∧ ε = End.leg v 0
  · obtain ⟨v, c, hu, rfl⟩ := hRc
    obtain ⟨U, hU, hUc⟩ := h.exists_discSeries hC (d.vertices.getD v true)
    let W' := fun u => if u = v then U else W (shiftDown [v] u)
    have hW' : ∀ u, W' u = V ∨ W' u = V₁ := fun u => by
      simp only [W']; split_ifs; exacts [hU, hW _]
    refine ⟨_, ⟨W', C₁, hW', hC, rfl⟩, fun d' hd' hsk m => ?_⟩
    have hu' := (discUnzippable_switchEdge_iff hd' v c).2
      (discUnzippableRev_of_skeleton (same_skeleton_unit hsk)
        ((discUnzippable_switchEdge_iff hd v c).1 hu))
    have hv : d'.vertices = d.vertices := hsk.2.1
    have hd₁ : (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
        (switchEdge (End.leg v 0) d'))).Valid :=
      (valid_switchEdge _ _).2 ((valid_switchEdge _ _).2 ((valid_switchEdge _ _).2 hd'))
    have hsh : ∀ u, u ≠ v → W (shiftDown [v] u) = W' u := fun u h1 => by simp [W', h1]
    refine value_unzipAt_rev_sub_mem true
      (fun δ x hx => aux_mem_wenfulSpan _ hx) hd' hu' (fun k => ?_) m
    refine value_discUnzipFrom_sub_mem (h.component_zero_of_mem hC) (h.isVertexSeries_of_mem hW')
      hd₁ hu' ?_ hsh k
    simpa [W', hv, vertices_switchEdge] using hUc
  · refine ⟨_, ⟨W, C₁, hW, hC, rfl⟩, fun d' hd' hsk m => ?_⟩
    have hu := same_skeleton_unit hsk
    obtain ⟨hid, haux⟩ := unzipAt_eq_self_and_aux_value true (BoxValues.standard W C₁) hd'
      (ε := ε)
      (fun a b e => ⟨fun hε => hEc ⟨a, b, (edgeUnzippable_iff_of_skeleton hd hu a b).1 e,
          Or.inl hε⟩,
        fun hε => hEc ⟨a, b, (edgeUnzippable_iff_of_skeleton hd hu a b).1 e, Or.inr hε⟩⟩)
      (fun v c hε e => hDc ⟨v, c, (discUnzippable_iff_of_skeleton hd hu v c).1 e, hε⟩)
      (fun v c hε e => hRc ⟨v, c, (discUnzippable_switchEdge_iff hd v c).2
        (discUnzippableRev_of_skeleton hu.symm ((discUnzippable_switchEdge_iff hd' v c).1 e)), hε⟩)
    rw [hid, haux, sub_self]
    exact Submodule.zero_mem _

/-- **The boxes of a pair of conjugate solutions form a family for the congruence of orientable
foams.** -/
theorem IsConjugatePair.isValueFamily_standardFamily (h : IsConjugatePair V V₁ C) :
    IsValueFamily (standardFamily V V₁ C) :=
  h.isValueFamily fun _ hX ε _ hd => h.exists_unzipAt_sub_mem hX ε hd

/-- **On diagrams without wens the standard boxes commute with an unzip** when, at a capped stem
that it doubles, the cap equation holds for the cap series seen from the type of that vertex. -/
theorem value_unzipAt_of_isCapSeries (hV : IsVertexSeries V) (ε : End)
    {d : Diagram Bool} (hd : d.Valid) (hw : d.WenFree)
    (hcap : ∀ v c w, ε = End.leg v 0 →
      ((End.leg v 0, w, End.cap c) ∈ d.strands ∨ (End.cap c, w, End.leg v 0) ∈ d.strands) →
      IsCapSeries V (if d.vertices.getD v true then C else tailSignSeries K (fun _ => true) C)) :
    value K true (BoxValues.standard (fun _ => V) C) (unzipAt ε d) = fun m =>
      aux K true (Sum.inl (Sum.inr (Sum.inl ε)))
        (value K true (BoxValues.standard (fun _ => V) C) d m) := by
  have hV : ∀ _u : ℕ, IsVertexSeries V := fun _ => hV
  have hstem : ∀ {e : Diagram Bool}, e.WenFree → ∀ {s : Strand}, s ∈ e.strands →
      Mark.wen ∉ s.2.1 := fun he _ hs hm =>
    he (mem_marks_of_mem_strand hs hm)
  funext m
  by_cases hEc : ∃ a b, EdgeUnzippable a b d ∧ (ε = End.leg a 0 ∨ ε = End.leg b 0)
  · obtain ⟨a, b, hu, hε⟩ := hEc
    obtain ⟨w, hs⟩ : ∃ w, d.strandFrom (End.leg a 0) = some (End.leg a 0, w, End.leg b 0) :=
      ⟨_, hu.2.2.2.2.2.choose_spec.1⟩
    rw [unzipAt_of_edgeUnzippable hd hu hε, aux_unzip_value_of_edgeUnzippable true _ hd hu hε,
      value_edgeUnzipFrom_of_wenFree K true C hV hd hs (hstem hw (List.mem_of_find?_eq_some hs))
        hu rfl fun _ _ _ => rfl]
  by_cases hDc : ∃ v c, DiscUnzippable v c d ∧ ε = End.leg v 0
  · obtain ⟨v, c, hu, rfl⟩ := hDc
    obtain ⟨w, hs⟩ := hu.2.2
    have hsm := List.mem_of_find?_eq_some hs
    rw [unzipAt_of_discUnzippable hu,
      value_discUnzipFrom_of_wenFree K true hV hd hs (hstem hw hsm) hu
        (hcap v c w rfl (Or.inl hsm)) fun _ _ => rfl]
  by_cases hRc : ∃ v c, DiscUnzippable v c (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
      (switchEdge (End.leg v 0) d))) ∧ ε = End.leg v 0
  · obtain ⟨v, c, hu, rfl⟩ := hRc
    obtain ⟨u, -, -, -, -, hS, -, -⟩ := (discUnzippable_switchEdge_iff hd v c).1 hu
    obtain ⟨w, hs⟩ := hu.2.2
    have hd₁ : (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
        (switchEdge (End.leg v 0) d))).Valid :=
      (valid_switchEdge _ _).2 ((valid_switchEdge _ _).2 ((valid_switchEdge _ _).2 hd))
    have hw₁ : (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
        (switchEdge (End.leg v 0) d))).WenFree :=
      (wenFree_switch not _ _).2 ((wenFree_switch not _ _).2 ((wenFree_switch not _ _).2 hw))
    rw [← sub_eq_zero, ← Submodule.mem_bot K]
    refine value_unzipAt_rev_sub_mem true (S := ⊥)
      (fun δ x hx => by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]) hd hu (fun k => ?_) m
    rw [Submodule.mem_bot, sub_eq_zero]
    exact congrFun (value_discUnzipFrom_of_wenFree K true hV hd₁ hs
      (hstem hw₁ (List.mem_of_find?_eq_some hs)) hu
      (by simpa [vertices_switchEdge] using hcap v c u rfl (Or.inr hS)) fun _ _ => rfl) k
  · obtain ⟨hid, haux⟩ := unzipAt_eq_self_and_aux_value true
      (BoxValues.standard (fun _ => V) C) hd (ε := ε)
      (fun a b e => ⟨fun hε => hEc ⟨a, b, e, Or.inl hε⟩, fun hε => hEc ⟨a, b, e, Or.inr hε⟩⟩)
      (fun v c hε e => hDc ⟨v, c, e, hε⟩) (fun v c hε e => hRc ⟨v, c, e, hε⟩)
    rw [hid, haux]

/-- **On diagrams without wens the standard boxes commute with the unzips**, except possibly
at a capped stem of a negative vertex. -/
theorem IsConjugatePair.value_unzipAt_of_wenFree (h : IsConjugatePair V V₁ C) (ε : End)
    {d : Diagram Bool} (hd : d.Valid) (hw : d.WenFree)
    (hneg : IsCapSeries V (tailSignSeries K (fun _ => true) C) ∨
      ∀ v c w, ε = End.leg v 0 → d.vertices.getD v true = false →
        (End.leg v 0, w, End.cap c) ∉ d.strands ∧ (End.cap c, w, End.leg v 0) ∉ d.strands) :
    value K true (BoxValues.standard (fun _ => V) C) (unzipAt ε d) = fun m =>
      aux K true (Sum.inl (Sum.inr (Sum.inl ε)))
        (value K true (BoxValues.standard (fun _ => V) C) d m) := by
  refine value_unzipAt_of_isCapSeries h.vertex ε hd hw fun v c w hε hs => ?_
  cases ht : d.vertices.getD v true
  · exact hneg.resolve_right fun hn => hs.elim (hn v c w hε ht).1 (hn v c w hε ht).2
  · exact h.cap

end ArrowSpace

end WFoamB
