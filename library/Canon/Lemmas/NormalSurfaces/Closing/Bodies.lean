/-
How a body grows, and the classes of vertices in it.
-/
import Canon.Lemmas.NormalSurfaces.Closing.Plates
import Canon.Lemmas.NormalSurfaces.BallCells.Filling
import Canon.Lemmas.Topology.TetrahedralGluing.MaterialVertex

/-!
# Growing bodies

Adding an edge to a body adds its column, which meets the old body only in its two ends, and
adding a face adds its plate.  The vertices fall into classes by connection through the edges, one
fewer when an edge joins two classes.  A connected part of the body lies at one class.

## Main definitions and results

* `NormalSurfaces.grownBody_addEdge`, `NormalSurfaces.grownBody_inter_edgeColumn`,
  `NormalSurfaces.grownBody_insert_faces`: the growth.
* `NormalSurfaces.vertexClassCount`, `NormalSurfaces.vertexClassCount_addEdge`: the count of
  classes.
* `NormalSurfaces.edgesConnect_of_isConnected`: a connected part lies at one class.

This file contains lemmas and auxiliary definitions only.
-/

open Set TetrahedralGluing

namespace NormalSurfaces

variable {n : ℕ} {g : TetrahedralGluing (Fin n)} {K : Set g.EndPair}
  {F : Finset (Fin n × Fin 4)}

/-- **A new edge adds its column.** -/
theorem grownBody_addEdge (C : g.EndPair) :
    grownBody g (addEdge g K C) F = grownBody g K F ∪ edgeColumn g C := by
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨q, hq, rfl⟩
    rcases hq with h | ⟨i, j, hij, hm, hs⟩ | h
    · exact .inl ⟨q, .inl h, rfl⟩
    · by_cases hbig : 3 / 4 ≤ (q.2 : Fin 4 → ℝ) i ∨ 3 / 4 ≤ (q.2 : Fin 4 → ℝ) j
      · rcases hbig with h | h <;> exact .inl ⟨q, .inl ⟨_, h⟩, rfl⟩
      push Not at hbig
      rcases mem_addEdge.1 hm with rfl | h | h
      · exact .inr ⟨q, ⟨i, j, hij, rfl, hbig.1.le, hbig.2.le, hs⟩, rfl⟩
      · refine .inr ⟨q, ⟨j, i, hij.symm, ?_, hbig.2.le, hbig.1.le, by linarith⟩, rfl⟩
        rw [← reverse_reverse C, ← h]
        rfl
      · exact .inl ⟨q, .inr (.inl ⟨i, j, hij, h, hs⟩), rfl⟩
    · exact .inl ⟨q, .inr (.inr h), rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨q, hq.imp_right (Or.imp_left ?_), rfl⟩
    rintro ⟨i, j, hij, hK, hs⟩
    exact ⟨i, j, hij, mem_addEdge.2 (.inr (.inr hK)), hs⟩
  · rintro _ ⟨q, ⟨i, j, hij, hC, -, -, hs⟩, rfl⟩
    exact ⟨q, .inr (.inl ⟨i, j, hij, mem_addEdge.2 (.inl hC), hs⟩), rfl⟩

/-- **A new face adds its plate.** -/
theorem grownBody_insert_faces (f : Fin n × Fin 4) :
    grownBody g K (F ∪ {f, g.partner f}) = grownBody g K F ∪ facePlate g f := by
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨q, hq, rfl⟩
    rcases hq with h | h | ⟨a, ha, hy⟩
    · exact .inl ⟨q, .inl h, rfl⟩
    · exact .inl ⟨q, .inr (.inl h), rfl⟩
    · rcases Finset.mem_union.1 ha with ha | ha
      · exact .inl ⟨q, .inr (.inr ⟨a, ha, hy⟩), rfl⟩
      · exact .inr ⟨q, ⟨a, ha, hy⟩, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨q, hq.imp_right (Or.imp_right ?_), rfl⟩
    rintro ⟨a, ha, hy⟩
    exact ⟨a, Finset.mem_union_left _ ha, hy⟩
  · rintro _ ⟨q, ⟨a, ha, hy⟩, rfl⟩
    exact ⟨q, .inr (.inr ⟨a, Finset.mem_union_right _ ha, hy⟩), rfl⟩

/-- **A new column meets the body in its ends.** -/
theorem grownBody_inter_edgeColumn (hK : ∀ D ∈ K, g.reverse D ∈ K)
    (hF : ∀ f ∈ F, g.partner f ∈ F)
    (hFK : ∀ f ∈ F, ∀ i j, i ≠ f.2 → j ≠ f.2 → i ≠ j → g.endPair (f.1, i, j) ∈ K)
    {C : g.EndPair} (hC : C ∉ K) :
    grownBody g K F ∩ edgeColumn g C = columnEnd g C ∪ columnEnd g (g.reverse C) := by
  ext z
  obtain ⟨q, rfl⟩ := Quot.exists_rep z
  rw [mem_inter_iff, mem_union, grownBody, edgeColumn, columnEnd, columnEnd,
    mk_mem_glueImage_iff g (glued_mem_grownPart g hF),
    mk_mem_glueImage_iff g (glued_mem_columnPart g),
    mk_mem_glueImage_iff g (glued_mem_columnEndPart g),
    mk_mem_glueImage_iff g (glued_mem_columnEndPart g)]
  constructor
  · rintro ⟨hq, u, v, huv, hCe, hu, hv, hs⟩
    obtain ⟨c, d, huc, hud, hvc, hvd, hcd, hall⟩ := exists_others u v huv
    have htot := add_four_eq_one q.2 huv huc hud hvc hvd hcd
    have hc0 : (0 : ℝ) ≤ (q.2 : Fin 4 → ℝ) c := q.2.2.1 c
    have hd0 : (0 : ℝ) ≤ (q.2 : Fin 4 → ℝ) d := q.2.2.1 d
    rcases hq with ⟨w, hw⟩ | ⟨u', v', huv', hm, hs'⟩ | ⟨w, hw, hy⟩
    · rcases hall w with rfl | rfl | rfl | rfl
      · exact .inl ⟨w, v, huv, hCe, le_antisymm hu hw, hs⟩
      · exact .inr ⟨w, u, huv.symm, hCe ▸ rfl, le_antisymm hv hw, by linarith⟩
      · linarith
      · linarith
    · -- another pair that large has a coordinate above `3 / 4`
      by_cases hbig : 3 / 4 ≤ (q.2 : Fin 4 → ℝ) u'
      · rcases hall u' with rfl | rfl | rfl | rfl
        · exact .inl ⟨u', v, huv, hCe, le_antisymm hu hbig, hs⟩
        · exact .inr ⟨u', u, huv.symm, hCe ▸ rfl, le_antisymm hv hbig, by linarith⟩
        · linarith
        · linarith
      by_cases hbig' : 3 / 4 ≤ (q.2 : Fin 4 → ℝ) v'
      · rcases hall v' with rfl | rfl | rfl | rfl
        · exact .inl ⟨v', v, huv, hCe, le_antisymm hu hbig', hs⟩
        · exact .inr ⟨v', u, huv.symm, hCe ▸ rfl, le_antisymm hv hbig', by linarith⟩
        · linarith
        · linarith
      refine absurd ?_ hC
      rcases hall u' with rfl | rfl | rfl | rfl <;> rcases hall v' with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl huv'
          | exact hCe ▸ hm
          | exact hCe ▸ hK _ hm
          | linarith
    · obtain ⟨huw, hvw, -⟩ := eq_of_le_add_of_mem_plateHalf huv hy hs
      exact absurd (hCe ▸ hFK _ hw u v huw hvw huv) hC
  · have hle : ∀ {u v : Fin 4}, u ≠ v → (q.2 : Fin 4 → ℝ) u = 3 / 4 →
        (q.2 : Fin 4 → ℝ) v ≤ 3 / 4 := fun {u v} huv hu => by
      obtain ⟨c, d, huc, hud, hvc, hvd, hcd, -⟩ := exists_others u v huv
      have hc0 : (0 : ℝ) ≤ (q.2 : Fin 4 → ℝ) c := q.2.2.1 c
      have hd0 : (0 : ℝ) ≤ (q.2 : Fin 4 → ℝ) d := q.2.2.1 d
      linarith [add_four_eq_one q.2 huv huc hud hvc hvd hcd]
    rintro (⟨u, v, huv, hCe, hu, hs⟩ | ⟨u, v, huv, hCe, hu, hs⟩)
    · exact ⟨.inl ⟨u, hu.ge⟩, u, v, huv, hCe, hu.le, hle huv hu, hs⟩
    · exact ⟨.inl ⟨u, hu.ge⟩, v, u, huv.symm, by rw [← reverse_reverse C, ← hCe]; rfl,
        hle huv hu, hu.le, by linarith⟩

variable (g) in
/-- Connection of vertices through edges. -/
def connectSetoid (K : Set g.EndPair) : Setoid g.Vertices where
  r v w := EdgesConnect g K v.1 w.1
  iseqv := ⟨fun v => .refl v.1, fun h => .symm _ _ h, fun h h' => .trans _ _ _ h h'⟩

variable (g) in
/-- The number of classes of vertices. -/
noncomputable def vertexClassCount (K : Set g.EndPair) : ℕ :=
  Nat.card (Quotient (connectSetoid g K))

/-- Without edges each vertex is a class. -/
theorem vertexClassCount_empty :
    vertexClassCount g (∅ : Set g.EndPair) = Nat.card g.Vertices := by
  refine (Nat.card_congr (Equiv.ofBijective (Quotient.mk (connectSetoid g ∅))
    ⟨fun v w h => Subtype.ext ?_, Quotient.mk_surjective⟩)).symm
  have key : ∀ a b, EdgesConnect g (∅ : Set g.EndPair) a b → a = b := fun a b h => by
    induction h with
    | rel a b h => exact h.choose_spec.1.elim
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  exact key _ _ (Quotient.exact (s := connectSetoid g ∅) h)

/-- An edge inside a class keeps the classes. -/
theorem vertexClassCount_addEdge_of_connect {C : g.EndPair}
    (h : EdgesConnect g K (g.tail C) (g.tail (g.reverse C))) :
    vertexClassCount g (addEdge g K C) = vertexClassCount g K := by
  refine Nat.card_congr (Quotient.congrRight fun v w => ?_)
  show EdgesConnect g (addEdge g K C) v.1 w.1 ↔ EdgesConnect g K v.1 w.1
  rw [edgesConnect_addEdge_iff]
  refine ⟨?_, .inl⟩
  rintro (e | ⟨p, q⟩ | ⟨p, q⟩)
  · exact e
  · exact .trans _ _ _ p (.trans _ _ _ h q)
  · exact .trans _ _ _ p (.trans _ _ _ (.symm _ _ h) q)

/-- **An edge between two classes makes them one.** -/
theorem vertexClassCount_addEdge {C : g.EndPair}
    (h : ¬EdgesConnect g K (g.tail C) (g.tail (g.reverse C))) :
    vertexClassCount g (addEdge g K C) + 1 = vertexClassCount g K := by
  classical
  obtain ⟨x, rfl⟩ := g.exists_endPair C
  set a : Quotient (connectSetoid g K) :=
    Quotient.mk _ ⟨g.tail (g.endPair x), rfl⟩ with ha
  set b : Quotient (connectSetoid g K) :=
    Quotient.mk _ ⟨g.tail (g.reverse (g.endPair x)), rfl⟩ with hb
  let π : Quotient (connectSetoid g K) → Quotient (connectSetoid g (addEdge g K (g.endPair x))) :=
    Quotient.map id fun v w hvw => edgesConnect_addEdge_iff.2 (.inl hvw)
  have hbij : Function.Bijective fun p : {p // p ≠ b} => π p.1 := by
    constructor
    · rintro ⟨p, hp⟩ ⟨q, hq⟩ hpq
      induction p using Quotient.inductionOn
      induction q using Quotient.inductionOn
      refine Subtype.ext (Quotient.sound ?_)
      rcases edgesConnect_addEdge_iff.1 (Quotient.exact hpq) with e | ⟨-, e⟩ | ⟨e, -⟩
      · exact e
      · exact (hq (Quotient.sound (Relation.EqvGen.symm _ _ e))).elim
      · exact (hp (Quotient.sound e)).elim
    · intro p
      induction p using Quotient.inductionOn with
      | h v =>
        by_cases hv : (Quotient.mk (connectSetoid g K) v) = b
        · refine ⟨⟨a, fun e => h (Quotient.exact (s := connectSetoid g K) e)⟩, Quotient.sound ?_⟩
          exact edgesConnect_addEdge_iff.2 (.inr (.inl ⟨.refl _,
            .symm _ _ (Quotient.exact (s := connectSetoid g K) hv)⟩))
        · exact ⟨⟨_, hv⟩, rfl⟩
  rw [vertexClassCount, ← Nat.card_eq_of_bijective _ hbij, vertexClassCount]
  let := Fintype.ofFinite (Quotient (connectSetoid g K))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]
  have : 0 < Fintype.card (Quotient (connectSetoid g K)) := Fintype.card_pos_iff.2 ⟨b⟩
  omega

/-- Two corners with large coordinates in one point of a body are connected. -/
theorem edgesConnect_of_mem_grownPart
    (hFK : ∀ f ∈ F, ∀ i j, i ≠ f.2 → j ≠ f.2 → i ≠ j → g.endPair (f.1, i, j) ∈ K)
    {q : Σ _ : Fin n, stdSimplex ℝ (Fin 4)} (hq : q ∈ grownPart g K F) {a b : Fin 4}
    (ha : 5 / 16 ≤ (q.2 : Fin 4 → ℝ) a) (hb : 5 / 16 ≤ (q.2 : Fin 4 → ℝ) b) :
    EdgesConnect g K (g.endPair (q.1, a, a)) (g.endPair (q.1, b, b)) := by
  by_cases hab : a = b
  · exact hab ▸ .refl _
  obtain ⟨c, d, hac, had, hbc, hbd, hcd, hall⟩ := exists_others a b hab
  have htot := add_four_eq_one q.2 hab hac had hbc hbd hcd
  have hc0 : (0 : ℝ) ≤ (q.2 : Fin 4 → ℝ) c := q.2.2.1 c
  have hd0 : (0 : ℝ) ≤ (q.2 : Fin 4 → ℝ) d := q.2.2.1 d
  rcases hq with ⟨w, hw⟩ | ⟨u, v, huv, hm, hs⟩ | ⟨w, hw, hy⟩
  · rcases hall w with rfl | rfl | rfl | rfl <;> linarith
  · rcases hall u with rfl | rfl | rfl | rfl <;> rcases hall v with rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl huv
        | exact .rel _ _ ⟨_, hm, rfl, rfl⟩
        | exact .symm _ _ (.rel _ _ ⟨_, hm, rfl, rfl⟩)
        | linarith
  · have haw : a ≠ w := fun e => by
      rw [← e] at hy
      linarith [hy.2]
    have hbw : b ≠ w := fun e => by
      rw [← e] at hy
      linarith [hy.2]
    exact .rel _ _ ⟨_, hFK _ hw a b haw hbw hab, rfl, rfl⟩

/-- A point of a body has a large coordinate. -/
theorem exists_le_of_mem_grownPart {q : Σ _ : Fin n, stdSimplex ℝ (Fin 4)}
    (hq : q ∈ grownPart g K F) : ∃ a, 5 / 16 ≤ (q.2 : Fin 4 → ℝ) a := by
  rcases hq with ⟨a, ha⟩ | ⟨u, v, -, -, hs⟩ | ⟨w, -, hy⟩
  · exact ⟨a, by linarith⟩
  · rcases le_total ((q.2 : Fin 4 → ℝ) u) ((q.2 : Fin 4 → ℝ) v) with h | h
    · exact ⟨v, by linarith⟩
    · exact ⟨u, by linarith⟩
  · by_contra hall
    push Not at hall
    obtain ⟨v, hv⟩ : ∃ v, v ≠ w := exists_ne w
    obtain ⟨c, d, hwc, hwd, hvc, hvd, hcd, -⟩ := exists_others w v hv.symm
    linarith [add_four_eq_one q.2 hv.symm hwc hwd hvc hvd hcd, hall v, hall c, hall d, hy.2]

/-- The points of a body are those of a closed set of points of the tetrahedra. -/
theorem isClosed_grownPart : IsClosed (grownPart g K F) := by
  have hcoord : ∀ (s : Fin n) (a : Fin 4),
      Continuous fun y : stdSimplex ℝ (Fin 4) => (y : Fin 4 → ℝ) a := fun _ a =>
    (continuous_apply a).comp continuous_subtype_val
  refine isClosed_sigma_iff.2 fun s => ?_
  have h : Sigma.mk s ⁻¹' grownPart g K F =
      (⋃ a, {y : stdSimplex ℝ (Fin 4) | 3 / 4 ≤ (y : Fin 4 → ℝ) a}) ∪
      (⋃ p : {p : Fin 4 × Fin 4 // p.1 ≠ p.2 ∧ g.endPair (s, p.1, p.2) ∈ K},
        {y : stdSimplex ℝ (Fin 4) |
          15 / 16 ≤ (y : Fin 4 → ℝ) p.1.1 + (y : Fin 4 → ℝ) p.1.2}) ∪
      ⋃ a : {a : Fin 4 // (s, a) ∈ F}, plateHalf a.1 := by
    ext y
    simp only [mem_preimage, mem_union, mem_iUnion, mem_ofPred_eq, grownPart, platePart,
      Subtype.exists, Prod.exists, exists_prop, and_assoc, or_assoc]
  rw [h]
  refine ((isClosed_iUnion_of_finite fun a => isClosed_le continuous_const (hcoord s a)).union
    (isClosed_iUnion_of_finite fun p : {p : Fin 4 × Fin 4 // p.1 ≠ p.2 ∧
        g.endPair (s, p.1, p.2) ∈ K} => isClosed_le continuous_const
      ((hcoord s p.1.1).add (hcoord s p.1.2)))).union (isClosed_iUnion_of_finite fun a => ?_)
  exact (plateHalf_eq_boxBody a.1) ▸ (isBallPair_plateBox a.1).isClosed

variable (g) in
/-- The points of the tetrahedra in a body at the class of a vertex. -/
def classPart (K : Set g.EndPair) (F : Finset (Fin n × Fin 4)) (v : g.EndPair) :
    Set (Σ _ : Fin n, stdSimplex ℝ (Fin 4)) :=
  {q | q ∈ grownPart g K F ∧
    ∃ a, 5 / 16 ≤ (q.2 : Fin 4 → ℝ) a ∧ EdgesConnect g K (g.endPair (q.1, a, a)) v}

/-- Glued points share these parts. -/
theorem glued_mem_classPart (hF : ∀ f ∈ F, g.partner f ∈ F) {v : g.EndPair} :
    ∀ p ∈ classPart g K F v, ∀ q, g.Glued p q → q ∈ classPart g K F v := by
  rintro p ⟨hp, a, ha, hv⟩ q h
  refine ⟨glued_mem_grownPart g hF p hp q h, ?_⟩
  obtain ⟨b, hb, hq, -, hc⟩ := exists_face_of_glued g h
  have hba : b ≠ a := fun e => by
    subst e
    linarith
  refine ⟨g.vertexMap (p.1, b) a, (hc a).symm ▸ ha, ?_⟩
  rw [← hq, g.endPair_map hba hba]
  exact hv

/-- These parts are closed. -/
theorem isClosed_classPart (v : g.EndPair) : IsClosed (classPart g K F v) := by
  refine isClosed_sigma_iff.2 fun s => ?_
  have h : Sigma.mk s ⁻¹' classPart g K F v = Sigma.mk s ⁻¹' grownPart g K F ∩
      ⋃ a : {a : Fin 4 // EdgesConnect g K (g.endPair (s, a, a)) v},
        {y : stdSimplex ℝ (Fin 4) | 5 / 16 ≤ (y : Fin 4 → ℝ) a.1} := by
    ext y
    simp only [mem_preimage, mem_inter_iff, mem_iUnion, mem_ofPred_eq, classPart,
      Subtype.exists, exists_prop, and_comm]
  rw [h]
  exact (isClosed_sigma_iff.1 isClosed_grownPart s).inter (isClosed_iUnion_of_finite fun a =>
    isClosed_le continuous_const ((continuous_apply a.1).comp continuous_subtype_val))

/-- **A connected part of a body lies at one class of vertices.** -/
theorem edgesConnect_of_isConnected (hF : ∀ f ∈ F, g.partner f ∈ F)
    (hFK : ∀ f ∈ F, ∀ i j, i ≠ f.2 → j ≠ f.2 → i ≠ j → g.endPair (f.1, i, j) ∈ K)
    {S : Set g.space} (hS : IsConnected S) (hsub : S ⊆ grownBody g K F)
    {q q' : Σ _ : Fin n, stdSimplex ℝ (Fin 4)} (hq : Quot.mk g.Glued q ∈ S)
    (hq' : Quot.mk g.Glued q' ∈ S) {a a' : Fin 4} (ha : 5 / 16 ≤ (q.2 : Fin 4 → ℝ) a)
    (ha' : 5 / 16 ≤ (q'.2 : Fin 4 → ℝ) a') :
    EdgesConnect g K (g.endPair (q.1, a, a)) (g.endPair (q'.1, a', a')) := by
  have hmem : ∀ {p : Σ _ : Fin n, stdSimplex ℝ (Fin 4)}, Quot.mk g.Glued p ∈ S →
      p ∈ grownPart g K F := fun hp =>
    (mk_mem_glueImage_iff g (glued_mem_grownPart g hF)).1 (hsub hp)
  let P : Quotient (connectSetoid g K) → Set g.space := fun c =>
    glueImage g (classPart g K F c.out.1)
  have hP : ∀ {c} {p : Σ _ : Fin n, stdSimplex ℝ (Fin 4)}, Quot.mk g.Glued p ∈ P c →
      p ∈ classPart g K F c.out.1 := fun h =>
    (mk_mem_glueImage_iff g (glued_mem_classPart hF)).1 h
  have hcorner : ∀ {c} {p : Σ _ : Fin n, stdSimplex ℝ (Fin 4)}, Quot.mk g.Glued p ∈ P c →
      ∀ {a}, 5 / 16 ≤ (p.2 : Fin 4 → ℝ) a → EdgesConnect g K (g.endPair (p.1, a, a)) c.out.1 :=
    fun {c p} h a ha => by
      obtain ⟨hp, b, hb, hv⟩ := hP h
      exact .trans _ _ _ (edgesConnect_of_mem_grownPart hFK hp ha hb) hv
  have hdisj : Pairwise fun c d => Disjoint (P c) (P d) := fun c d hcd =>
    disjoint_left.2 fun z hc hd => by
      obtain ⟨p, rfl⟩ := Quot.exists_rep z
      obtain ⟨hp, b, hb, hv⟩ := hP hc
      refine hcd ?_
      rw [← Quotient.out_eq c, ← Quotient.out_eq d]
      exact Quotient.sound (Relation.EqvGen.trans _ _ _ (.symm _ _ hv) (hcorner hd hb))
  have hcover : S ⊆ ⋃ c, P c := fun z hz => by
    obtain ⟨p, rfl⟩ := Quot.exists_rep z
    obtain ⟨b, hb⟩ := exists_le_of_mem_grownPart (hmem hz)
    refine mem_iUnion.2 ⟨Quotient.mk _ ⟨g.endPair (p.1, b, b), rfl⟩, p, ⟨hmem hz, b, hb, ?_⟩, rfl⟩
    exact .symm _ _ (Quotient.mk_out (s := connectSetoid g K) ⟨g.endPair (p.1, b, b), rfl⟩)
  obtain ⟨c, hc⟩ := exists_subset_of_isConnected_of_subset_iUnion
    (fun c => isClosed_glueImage g (isClosed_classPart _)) hdisj hS hcover
  exact .trans _ _ _ (hcorner (hc hq) ha) (.symm _ _ (hcorner (hc hq') ha'))

end NormalSurfaces
