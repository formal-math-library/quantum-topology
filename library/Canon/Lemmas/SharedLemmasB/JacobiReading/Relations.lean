/-
Readings and the relations AS and IHX.
-/
import Canon.Lemmas.SharedLemmasB.JacobiReading.GraphRelations
import Canon.Lemmas.SharedLemmasB.JacobiReading.Iso

/-!
# Readings and the relations AS and IHX

The relations AS and IHX between diagrams with numbered half-edges and those between diagrams with
lists of legs say the same about the diagrams and their readings.
-/

noncomputable section

namespace SharedLemmasB.JacobiReading

open Jacobi IsAlternating

variable {X : TangleSkeleton} {Y : Type} {M : Type*} [AddCommGroup M]

/-- A function on diagrams with lists of legs that takes equal values on identified diagrams and
respects the relation AS. -/
structure RespectsAS (c : ListedDiagram (Site X Y) → M) : Prop where
  iso : ∀ E E', ListedDiagram.BasedIso Sum.isLeft E E' → c E' = c E
  swap : ∀ (E : ListedDiagram (Site X Y)) (v : E.V) (i j : Fin 3), i ≠ j →
    c (E.swapSlots v i j) = -c E

/-- The same diagram with another graph on its vertices and legs. -/
def withGraph (E : ListedDiagram (Site X Y)) (G : Diagram E.V E.L) : ListedDiagram (Site X Y) :=
  .ofNames E.names G E.legs E.legs_nodup E.legs_disjoint E.legs_cover

/-- With its own graph the diagram is unchanged. -/
theorem withGraph_graph (E : ListedDiagram (Site X Y)) : withGraph E E.graph = E :=
  rfl

/-- Permuting the half-edges of the graph permutes those of the diagram. -/
theorem withGraph_conj (E : ListedDiagram (Site X Y)) (g : Equiv.Perm (HalfEdge E.V E.L)) :
    withGraph E (E.graph.conj g) = E.conj g :=
  rfl

/-- Two diagrams are identified exactly when they are the same without a turn at the vertices. -/
theorem basedIso_iff {E E' : ListedDiagram (Site X Y)} : ListedDiagram.BasedIso Sum.isLeft E E' ↔
    ∃ φ g, Same E E' φ g 0 := by
  refine exists₂_congr fun φ g => and_congr ?_ ?_
  · have h (x) : TangleDiagram.turnMap φ g 0 x =
        Equiv.sumCongr (Equiv.prodCongr φ (Equiv.refl (Fin 3))) g x := by
      rcases x with ⟨v, i⟩ | a
      · exact congrArg (fun j => (Sum.inl (φ v, j) : HalfEdge E'.V E'.L)) (add_zero i)
      · rfl
    simp only [h]
    refine ⟨fun hE x => by rw [hE, Diagram.map_pair_apply], fun hE => Diagram.ext fun x => ?_⟩
    rw [Diagram.map_pair, ← hE, Equiv.apply_symm_apply]
  · refine ⟨fun ⟨h, h'⟩ s => ?_, fun h => ⟨fun j => ?_, fun y => h (.inr y)⟩⟩
    · rcases s with (c | c) | y
      exacts [h (.inl c), h (.inr c), h' y]
    · rcases j with c | c
      exacts [h (.inl (.inl c)), h (.inl (.inr c))]

namespace RespectsAS

variable {c : ListedDiagram (Site X Y) → M} (hc : RespectsAS c) {E E' : ListedDiagram (Site X Y)}

include hc

/-- On the graphs with the vertices and legs of one diagram a function that respects AS changes sign
when two half-edges at a vertex are exchanged. -/
theorem isAlternating (E : ListedDiagram (Site X Y)) : IsAlternating fun G => c (withGraph E G) :=
  fun G v i j hij => hc.swap (withGraph E G) v i j hij

/-- The function does not depend on the slots of the half-edges at the vertices, only on their
cyclic order. -/
theorem eq_of_same {φ : E.V ≃ E'.V} {g : E.L ≃ E'.L} {r : E.V → Fin 3} (h : Same E E' φ g r) :
    c E' = c E := by
  have e := (hc.isAlternating E).conj_turnPerm E.graph r
  rw [withGraph_graph] at e
  rw [← e]
  refine hc.iso _ _ (basedIso_iff.2 ⟨φ, g, fun x => ?_, h.2⟩)
  obtain ⟨y, rfl⟩ := (turnPerm E.L r).surjective x
  have ht (y) : TangleDiagram.turnMap φ g 0 (turnPerm E.L r y) = TangleDiagram.turnMap φ g r y := by
    rcases y with ⟨v, i⟩ | a
    · exact congrArg (fun j => (Sum.inl (φ v, j) : HalfEdge E'.V E'.L)) (add_zero _)
    · rfl
  exact (congrArg E'.graph.pair (ht y)).trans ((h.1 y).trans ((ht _).symm.trans
    (congrArg (TangleDiagram.turnMap φ g 0) (Diagram.map_pair_apply _ _ _).symm)))

/-- The relation IHX with a cyclic permutation of three half-edges. -/
theorem ihx (E : ListedDiagram (Site X Y)) {v w : E.V} (hvw : v ≠ w)
    (hE : E.graph.pair (.inl (v, 0)) = .inl (w, 0)) :
    c (E.conj (ihxPerm v w)) = c (E.ihxX v w) ∧
      c ((E.conj (ihxPerm v w)).conj (ihxPerm v w)) = -c (E.ihxH v w) := by
  have h := hc.isAlternating E
  have hV (G : Diagram E.V E.L) (f : Equiv.Perm E.V) :
      c (withGraph E (G.conj (Diagram.vertexEquiv E.L f))) = c (withGraph E G) := by
    refine hc.iso _ _ ⟨f, Equiv.refl _, rfl, fun j => ?_, fun y => .of_eq (List.map_id _).symm⟩
    have e : E.legs (.inl j) = (E.legs (.inl j)).map (Equiv.refl E.L) := (List.map_id _).symm
    split_ifs
    exacts [(congrArg (List.IsRotated _) e).mp (.refl _), e]
  have e₁ : c (E.ihxX v w) = -c (E.conj (Equiv.swap (.inl (v, 2)) (.inl (w, 1)))) :=
    hc.swap (E.conj _) w 1 2 (by decide)
  have e₂ : c (E.ihxH v w) = c (E.conj (Equiv.swap (.inl (v, 2)) (.inl (w, 2)))) :=
    (hc.swap ((E.conj _).swapSlots v 1 2) w 1 2 (by decide)).trans
      (neg_eq_iff_eq_neg.2 (hc.swap (E.conj _) v 1 2 (by decide)))
  exact ⟨(h.conj_ihxPerm E.graph v w).trans e₁.symm,
    (h.conj_ihxPerm_sq hV E.graph hvw hE).trans (congrArg _ e₂.symm)⟩

end RespectsAS

section reads

variable {E : ListedDiagram (Site X Y)} {f : HalfEdge E.V E.L → JacobiDiagram.HalfEdge X Y}
  {D D' : JacobiDiagram X Y}

/-- A placement of the half-edges is one for each diagram with permuted half-edges. -/
theorem IsPlacement.conj (hf : IsPlacement E f) (σ : Equiv.Perm (HalfEdge E.V E.L)) :
    IsPlacement (E.conj σ) f :=
  ⟨hf.injective, hf.vertex, hf.leg⟩

/-- A straight placement with all half-edges at the vertices turned by `r` is a placement. -/
theorem IsStraight.turn (hf : IsStraight E f) (r : Fin 3) :
    IsPlacement E (f ∘ turnPerm E.L fun _ => r) where
  injective := hf.injective.comp (Equiv.injective _)
  vertex v := (hf.vertex v).imp fun _ hn => ⟨r, fun _ => hn _⟩
  leg := hf.isPlacement.leg

/-- A permutation of the half-edges of a diagram is, in the reading, a renaming. -/
theorem IsReading.isRelabel_conj (h : IsReading D E f) {σ : Equiv.Perm (HalfEdge E.V E.L)}
    (h' : IsReading D' (E.conj σ) f) {τ : Equiv.Perm (JacobiDiagram.HalfEdge X Y)}
    (hτ : ∀ x, f (σ x) = τ (f x)) : D.IsRelabel τ D' :=
  h.isRelabel (E' := E.conj σ) (σ := σ) h' hτ fun x => Diagram.map_pair_apply _ E.graph x

/-- A renaming that permutes the images of the half-edges is a permutation of the half-edges. -/
theorem IsReading.conj (h : IsReading D E f) {σ : Equiv.Perm (HalfEdge E.V E.L)}
    {τ : Equiv.Perm (JacobiDiagram.HalfEdge X Y)} (hD : D.IsRelabel τ D')
    (hτ : ∀ x, f (σ x) = τ (f x)) : IsReading D' (E.conj σ) f :=
  h.of_isRelabel (E' := E.conj σ) (σ := σ) hD hτ fun x => Diagram.map_pair_apply _ E.graph x

open Classical in
/-- Every relation AS between diagrams with lists of legs is one between readings. -/
theorem exists_isAS (E : ListedDiagram (Site X Y)) (v : E.V) {i j : Fin 3} (hij : i ≠ j) :
    ∃ D D' : JacobiDiagram X Y, D.IsAS D' ∧ Reads D E ∧ Reads D' (E.swapSlots v i j) := by
  obtain ⟨f, hf⟩ := exists_isStraight E
  obtain ⟨r, hr⟩ : ∃ r, i + r = 1 ∧ j + r = 2 ∨ i + r = 2 ∧ j + r = 1 := by
    revert i j
    decide
  have hfr := hf.turn r
  obtain ⟨D, hD, -⟩ := hfr.existsUnique_isReading
  have hfr' := hfr.conj (Equiv.swap (.inl (v, i)) (.inl (v, j)))
  obtain ⟨D', hD', -⟩ := hfr'.existsUnique_isReading
  obtain ⟨n, hn⟩ := hf.vertex v
  have hv (i) : (f ∘ turnPerm E.L fun _ => r) (.inl (v, i)) = .inner n (i + r) := hn _
  refine ⟨D, D', ⟨n, (hD.mem_ends _).2 ⟨.inl (v, -r), (hv _).trans (by rw [neg_add_cancel])⟩, ?_⟩,
    ⟨_, hfr, hD⟩, ⟨_, hfr', hD'⟩⟩
  have h := hD.isRelabel_conj hD' fun x => (hfr.injective.swap_apply _ _ x).symm
  rw [hv, hv] at h
  obtain ⟨hi, hj⟩ | ⟨hi, hj⟩ := hr <;> rw [hi, hj] at h
  · exact h
  · rwa [Equiv.swap_comm] at h

/-- A vertex in use is the image of a vertex. -/
theorem IsReading.exists_vertex (hf : IsStraight E f) (h : IsReading D E f) {n : ℕ} {k : Fin 3}
    (hn : .inner n k ∈ D.ends) : ∃ v, ∀ i, f (.inl (v, i)) = .inner n i := by
  obtain ⟨⟨v, i⟩ | a, hx⟩ := (h.mem_ends _).1 hn
  · obtain ⟨m, hm⟩ := hf.vertex v
    obtain ⟨rfl, -⟩ := JacobiDiagram.HalfEdge.inner.inj ((hm i).symm.trans hx)
    exact ⟨v, hm⟩
  · obtain ⟨s, hs⟩ := E.legs_cover a
    obtain ⟨t, ht⟩ := hf.isPlacement.exists_leg hs
    exact absurd (ht.symm.trans hx) (point_ne_inner _ _ _ _)

open Classical in
/-- Every relation AS between diagrams with numbered half-edges comes from one between diagrams with
lists of legs. -/
theorem exists_of_isAS (h : D.IsAS D') : ∃ (E : ListedDiagram (Site X Y)) (v : E.V),
    Reads D E ∧ Reads D' (E.swapSlots v 1 2) := by
  obtain ⟨n, hn, hD⟩ := h
  obtain ⟨E, f, hf, hR⟩ := exists_isReading D
  obtain ⟨v, hv⟩ := hR.exists_vertex hf hn
  refine ⟨E, v, ⟨f, hf.isPlacement, hR⟩, f, hf.isPlacement.conj _, hR.conj hD fun x => ?_⟩
  rw [← hv, ← hv, hf.injective.swap_apply]

open Classical in
/-- A placement carries the cyclic permutation next to an edge to a composite of two exchanges. -/
theorem ihxPerm_apply (hf : Function.Injective f) {v w : E.V} {n m : ℕ}
    (hn : ∀ i, f (.inl (v, i)) = .inner n i) (hm : ∀ i, f (.inl (w, i)) = .inner m i)
    (x : HalfEdge E.V E.L) : f (ihxPerm v w x) =
      (Equiv.swap (.inner n 1) (.inner n 2) * Equiv.swap (.inner n 2) (.inner m 1) :
        Equiv.Perm (JacobiDiagram.HalfEdge X Y)) (f x) := by
  rw [ihxPerm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hn, ← hn, ← hm, hf.swap_apply,
    hf.swap_apply]

open Classical in
/-- Every relation IHX between diagrams with lists of legs is one between readings. -/
theorem exists_isIHX (E : ListedDiagram (Site X Y)) {v w : E.V} (hvw : v ≠ w)
    (hE : E.graph.pair (.inl (v, 0)) = .inl (w, 0)) : ∃ D₁ D₂ D₃ : JacobiDiagram X Y,
      JacobiDiagram.IsIHX D₁ D₂ D₃ ∧ Reads D₁ E ∧ Reads D₂ (E.conj (ihxPerm v w)) ∧
        Reads D₃ ((E.conj (ihxPerm v w)).conj (ihxPerm v w)) := by
  obtain ⟨f, hf⟩ := exists_isStraight E
  have hf₁ := hf.isPlacement
  obtain ⟨D₁, h₁, -⟩ := hf₁.existsUnique_isReading
  have hf₂ := hf₁.conj (ihxPerm v w)
  obtain ⟨D₂, h₂, -⟩ := hf₂.existsUnique_isReading
  have hf₃ := hf₂.conj (ihxPerm v w)
  obtain ⟨D₃, h₃, -⟩ := hf₃.existsUnique_isReading
  obtain ⟨n, hn⟩ := hf.vertex v
  obtain ⟨m, hm⟩ := hf.vertex w
  refine ⟨D₁, D₂, D₃, ⟨n, m, ?_, ?_, ?_, ?_⟩, ⟨f, hf₁, h₁⟩, ⟨f, hf₂, h₂⟩, ⟨f, hf₃, h₃⟩⟩
  · rintro rfl
    exact hvw (congrArg Prod.fst (Sum.inl_injective (hf.injective ((hn 0).trans (hm 0).symm))))
  · rw [← hn, h₁.pair, hE, hm]
  · exact h₁.isRelabel_conj h₂ (ihxPerm_apply hf.injective hn hm)
  · exact IsReading.isRelabel_conj (E := E.conj _) h₂ h₃ (ihxPerm_apply hf.injective hn hm)

open Classical in
/-- Every relation IHX between diagrams with numbered half-edges comes from one between diagrams
with lists of legs. -/
theorem exists_of_isIHX {D₁ D₂ D₃ : JacobiDiagram X Y} (h : JacobiDiagram.IsIHX D₁ D₂ D₃) :
    ∃ (E : ListedDiagram (Site X Y)) (v w : E.V), v ≠ w ∧
      E.graph.pair (.inl (v, 0)) = .inl (w, 0) ∧ Reads D₁ E ∧ Reads D₂ (E.conj (ihxPerm v w)) ∧
        Reads D₃ ((E.conj (ihxPerm v w)).conj (ihxPerm v w)) := by
  obtain ⟨n, m, hnm, hp, h₁₂, h₂₃⟩ := h
  obtain ⟨E, f, hf, h₁⟩ := exists_isReading D₁
  have hn : .inner n 0 ∈ D₁.ends := by
    rw [← not_not (a := _ ∈ _), ← D₁.pair_eq_self, hp]
    simpa using hnm.symm
  obtain ⟨v, hv⟩ := h₁.exists_vertex hf hn
  obtain ⟨w, hw⟩ := h₁.exists_vertex hf (hp ▸ pair_mem_ends D₁ hn)
  have h₂ := h₁.conj h₁₂ (ihxPerm_apply hf.injective hv hw)
  have h₃ := IsReading.conj (E := E.conj _) h₂ h₂₃ (ihxPerm_apply hf.injective hv hw)
  refine ⟨E, v, w, ?_, hf.injective ?_, ⟨f, hf.isPlacement, h₁⟩, ⟨f, hf.isPlacement.conj _, h₂⟩,
    f, (hf.isPlacement.conj _).conj _, h₃⟩
  · rintro rfl
    exact hnm (JacobiDiagram.HalfEdge.inner.inj ((hv 0).symm.trans (hw 0))).1
  · rw [← h₁.pair, hv, hp, hw]

end reads

end SharedLemmasB.JacobiReading
