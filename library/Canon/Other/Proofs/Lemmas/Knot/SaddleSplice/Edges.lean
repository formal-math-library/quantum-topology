import Canon.Other.Proofs.Lemmas.Knot.Band.Face
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.Knot.SaddleSplice.Sides

/-!
# A saddle between two edges

If the arcs of a splice lie inside two different edges, the code with these edges rejoined
crosswise is drawn on the second link. Both codes are then planar, so the band between the edges
lies in a face, and the drawing is of the saddle along it.

## Main results

* `Link.IsSplice.exists_saddle_betweenEdges`.
-/

noncomputable section

open Set Function

namespace Canon.Link.IsSplice

open LinkDiagram

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {L K : Link} {centre : ℝ × ℝ} {radius : ℝ} {e₁ x₁ e₂ x₂ : R3} {A₁ A₂ B₁ B₂ : Set R3}

/-- Two outgoing edges rejoined crosswise give again the edges of an oriented code. -/
private theorem exists_rejoined {D : LinkDiagram} {x u : Fin D.numCrossings × Fin 4}
    (hxo : D.isOutgoing x = true) (huo : D.isOutgoing u = true) :
    ∀ e : Equiv.Perm (Fin D.numCrossings × Fin 4),
      e = Equiv.swap x u * Equiv.swap (D.edge x) (D.edge u) * D.edge →
      (∀ y, e (e y) = y) ∧ (∀ y, D.isOutgoing (e y) = !D.isOutgoing y) ∧ e x = D.edge u ∧
      e u = D.edge x ∧ ∀ y, y ≠ x → y ≠ u → y ≠ D.edge x → y ≠ D.edge u → e y = D.edge y := by
  rintro e rfl
  have hin : ∀ y, D.isOutgoing y = true → D.isOutgoing (D.edge y) = false := fun y hy =>
    (D.edge_outgoing y).trans (congrArg not hy)
  have hio : ∀ {p q}, D.isOutgoing p = true → D.isOutgoing q = false → q ≠ p := fun hp hq h => by
    rw [h, hp] at hq
    cases hq
  have hswap : ∀ a b y, D.isOutgoing a = D.isOutgoing b →
      D.isOutgoing (Equiv.swap a b y) = D.isOutgoing y := fun a b y hab => by
    rw [Equiv.swap_apply_def]
    split_ifs with h₁ h₂
    exacts [h₁ ▸ hab.symm, h₂ ▸ hab, rfl]
  refine ⟨fun y => ?_, fun y => ?_, ?_, ?_, fun y h₁ h₂ h₃ h₄ => ?_⟩ <;>
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      D.edge.injective.map_swap, D.edge_edge, Equiv.swap_apply_self]
  · rw [hswap _ _ _ (hxo.trans huo.symm), hswap _ _ _ ((hin x hxo).trans (hin u huo).symm)]
    exact D.edge_outgoing y
  · exact Equiv.swap_apply_of_ne_of_ne (hio hxo (hin u huo)) (hio huo (hin u huo))
  · exact Equiv.swap_apply_of_ne_of_ne (hio hxo (hin x hxo)) (hio huo (hin x hxo))
  · rw [Equiv.swap_apply_of_ne_of_ne (fun h' => h₁ (D.edge.injective h'))
        fun h' => h₂ (D.edge.injective h'),
      Equiv.swap_apply_of_ne_of_ne (fun h' => h₃ (by rw [← h', D.edge_edge]))
        fun h' => h₄ (by rw [← h', D.edge_edge])]

/-- The slot by which a strand leaves determines the strand. -/
private theorem eq_of_outSlot {D : LinkDiagram} {y z : Fin D.numCrossings × Bool}
    (h : ((y.1, D.outSlot y.1 y.2) : Fin D.numCrossings × Fin 4) = (z.1, D.outSlot z.1 z.2)) :
    y = z := by
  have hu := congrArg isUpper h
  rw [isUpper_outSlot, isUpper_outSlot] at hu
  exact Prod.ext (congrArg Prod.fst h :) hu

/-- A splice of two arcs inside different edges is a saddle between these edges. -/
theorem exists_saddle_betweenEdges (h : IsSplice L K centre radius e₁ x₁ e₂ x₂ A₁ A₂ B₁ B₂)
    (hK : K.IsGeneric) {D : LinkDiagram} (V : D.Drawing L)
    {z₁ z₁' z₂ z₂' : Fin D.numCrossings × Bool} {i₁ i₂ : Fin L.numComponents}
    {s₁ t₁ α₁ β₁ s₂ t₂ α₂ β₂ : ℝ} (hE₁ : V.IsEdge z₁ z₁' i₁ s₁ t₁)
    (hE₂ : V.IsEdge z₂ z₂' i₂ s₂ t₂) (hne : z₁ ≠ z₂) (hs₁ : s₁ < α₁) (hαβ₁ : α₁ < β₁)
    (ht₁ : β₁ < t₁) (he₁ : L.curve i₁ α₁ = e₁) (hx₁ : L.curve i₁ β₁ = x₁)
    (hA₁ : L.curve i₁ '' Icc α₁ β₁ = A₁) (hs₂ : s₂ < α₂) (hαβ₂ : α₂ < β₂) (ht₂ : β₂ < t₂)
    (he₂ : L.curve i₂ α₂ = e₂) (hx₂ : L.curve i₂ β₂ = x₂)
    (hA₂ : L.curve i₂ '' Icc α₂ β₂ = A₂) :
    ∃ (band : D.SaddleBand) (W : (D.saddle band).Drawing K),
      V.IsSaddleOver W centre radius := by
  classical
  let x : Fin D.numCrossings × Fin 4 := (z₁.1, D.outSlot z₁.1 z₁.2)
  let u : Fin D.numCrossings × Fin 4 := (z₂.1, D.outSlot z₂.1 z₂.2)
  have houts : ∀ z : Fin D.numCrossings × Bool,
      D.isOutgoing (z.1, D.outSlot z.1 z.2) = true := fun z => by
    obtain ⟨c, b⟩ := z
    cases b <;> cases hp : D.isPositive c <;> simp [isOutgoing, outSlot, hp]
  have hxo : D.isOutgoing x = true := houts z₁
  have huo : D.isOutgoing u = true := houts z₂
  have hxu : x ≠ u := fun e => hne (eq_of_outSlot e)
  -- the code with the two edges rejoined
  let e : Equiv.Perm (Fin D.numCrossings × Fin 4) :=
    Equiv.swap x u * Equiv.swap (D.edge x) (D.edge u) * D.edge
  obtain ⟨he_edge, he_out, hex, heu, heq⟩ := exists_rejoined hxo huo e rfl
  let D' : LinkDiagram :=
    { D with
      edge := e
      edge_edge := he_edge
      edge_ne := fun y hy => by
        have := he_out y
        rw [hy] at this
        cases h' : D.isOutgoing y <;> simp [h'] at this
      edge_outgoing := he_out }
  -- the runs of the second link along its edges
  choose nx tp hnx using fun z => V.exists_isEdge z
  let Q : Fin D.numCrossings × Bool → Set R3 := fun z =>
    if z = z₁ then L.curve i₁ '' Icc s₁ α₁ ∪ B₁ ∪ L.curve i₂ '' Icc β₂ t₂
    else if z = z₂ then L.curve i₂ '' Icc s₂ α₂ ∪ B₂ ∪ L.curve i₁ '' Icc β₁ t₁
    else L.curve (V.strand z).1 '' Icc (V.strand z).2 (tp z)
  obtain ⟨r1a, r1b, hc₁⟩ := h.exists_runs_of_edge hE₁ hs₁ hαβ₁ ht₁ he₁ hx₁ hA₁
    fun v hv hm => hE₂.not_mem_of_ne hs₂ ht₂ hE₁ hne hv (hA₂ ▸ hm)
  obtain ⟨r2a, r2b, hc₂⟩ := h.symm.exists_runs_of_edge hE₂ hs₂ hαβ₂ ht₂ he₂ hx₂ hA₂
    fun v hv hm => hE₁.not_mem_of_ne hs₁ ht₁ hE₂ hne.symm hv (hA₁ ▸ hm)
  have hB₁ := h.arcB₁.isRun
  have hB₂ := h.arcB₂.isRun
  have R₁ := (r1a.trans hB₁ fun _ _ => h.not_isDoublePoint_of_mem (.inl hB₁.left_mem.1)).trans r2b
    fun _ _ => h.not_isDoublePoint_of_mem (.inl hB₁.left_mem.2)
  have R₂ := (r2a.trans hB₂ fun _ _ => h.not_isDoublePoint_of_mem (.inr hB₂.left_mem.1)).trans r1b
    fun _ _ => h.not_isDoublePoint_of_mem (.inr hB₂.left_mem.2)
  have hQ₁ : Q z₁ = L.curve i₁ '' Icc s₁ α₁ ∪ B₁ ∪ L.curve i₂ '' Icc β₂ t₂ := if_pos rfl
  have hQ₂ : Q z₂ = L.curve i₂ '' Icc s₂ α₂ ∪ B₂ ∪ L.curve i₁ '' Icc β₁ t₁ :=
    (if_neg hne.symm).trans (if_pos rfl)
  have hQ : ∀ {z}, z ≠ z₁ → z ≠ z₂ →
      Q z = L.curve (V.strand z).1 '' Icc (V.strand z).2 (tp z) :=
    fun h₁ h₂ => (if_neg h₁).trans (if_neg h₂)
  have hrun : ∀ c b, ∃ c' b', D'.edge (c, D'.outSlot c b) = (c', D'.inSlot c' b') ∧
      K.IsRun (L.curve (V.strand (c, b)).1 (V.strand (c, b)).2)
        (L.curve (V.strand (c', b')).1 (V.strand (c', b')).2) (Q (c, b)) := by
    intro c b
    by_cases h₁ : ((c, b) : Fin D.numCrossings × Bool) = z₁
    · refine ⟨z₂'.1, z₂'.2, ?_, ?_⟩
      · show e (c, D.outSlot c b) = _
        have hc : ((c, D.outSlot c b) : Fin D.numCrossings × Fin 4) = x := by
          show _ = ((z₁.1, D.outSlot z₁.1 z₁.2) : Fin D.numCrossings × Fin 4)
          rw [← h₁]
        rw [hc, hex]
        exact hE₂.edge_eq
      · rw [h₁, hQ₁]
        exact R₁
    by_cases h₂ : ((c, b) : Fin D.numCrossings × Bool) = z₂
    · refine ⟨z₁'.1, z₁'.2, ?_, ?_⟩
      · show e (c, D.outSlot c b) = _
        have hc : ((c, D.outSlot c b) : Fin D.numCrossings × Fin 4) = u := by
          show _ = ((z₂.1, D.outSlot z₂.1 z₂.2) : Fin D.numCrossings × Fin 4)
          rw [← h₂]
        rw [hc, heu]
        exact hE₁.edge_eq
      · rw [h₂, hQ₂]
        exact R₂
    refine ⟨(nx (c, b)).1, (nx (c, b)).2, ?_, ?_⟩
    · show e (c, D.outSlot c b) = _
      have hne' : ∀ {y}, D.isOutgoing y = true →
          ((c, D.outSlot c b) : Fin D.numCrossings × Fin 4) ≠ D.edge y := fun {y} hy h' => by
        have := houts (c, b)
        rw [h', D.isOutgoing_edge, hy] at this
        cases this
      rw [heq _ (fun h' => h₁ (eq_of_outSlot h')) (fun h' => h₂ (eq_of_outSlot h'))
        (hne' hxo) (hne' huo)]
      exact (hnx (c, b)).edge_eq
    · rw [hQ h₁ h₂]
      refine h.exists_run_edge (hnx (c, b)) fun v hv => ?_
      rintro (hm | hm)
      exacts [hE₁.not_mem_of_ne hs₁ ht₁ (hnx _) h₁ hv (hA₁ ▸ hm),
        hE₂.not_mem_of_ne hs₂ ht₂ (hnx _) h₂ hv (hA₂ ▸ hm)]
  -- the free circles stay
  have havoid : ∀ k v, L.curve (V.freeCircle k).1 v ∉ A₁ ∪ A₂ := by
    intro k v hv
    rw [← hA₁, ← hA₂] at hv
    rcases hv with ⟨w, -, hw⟩ | ⟨w, -, hw⟩
    exacts [hE₁.not_mem_free w k ⟨v, hw.symm⟩, hE₂.not_mem_free w k ⟨v, hw.symm⟩]
  let g : Fin D.numFreeCircles → R3 := fun k => L.curve (V.freeCircle k).1 0
  let P : Fin D.numFreeCircles → Set R3 := fun k => range (L.curve (V.freeCircle k).1)
  have hcover : (L.image \ cylinderOver (openRoundDisc centre radius)) ∪ B₁ ∪ B₂ ⊆
      (⋃ z, Q z) ∪ ⋃ k, P k := by
    refine union_subset (union_subset ?_ ?_) ?_
    · refine V.diff_subset_of_pieces (fun z => .inl (mem_iUnion.2 ⟨z, ?_⟩)) ?_
        fun k v _ => .inr (mem_iUnion.2 ⟨k, v, rfl⟩)
      · obtain ⟨c', b', -, hr⟩ := hrun z.1 z.2
        exact hr.left_mem.1
      · intro z z' i s t hE v hv hout
        refine .inl ?_
        by_cases h₁ : z = z₁
        · rcases hc₁ z' i s t (h₁ ▸ hE) v hv hout with hm | hm
          exacts [mem_iUnion.2 ⟨z₁, hQ₁.symm ▸ .inl (.inl hm)⟩,
            mem_iUnion.2 ⟨z₂, hQ₂.symm ▸ .inr hm⟩]
        by_cases h₂ : z = z₂
        · rcases hc₂ z' i s t (h₂ ▸ hE) v hv hout with hm | hm
          exacts [mem_iUnion.2 ⟨z₂, hQ₂.symm ▸ .inl (.inl hm)⟩,
            mem_iUnion.2 ⟨z₁, hQ₁.symm ▸ .inr hm⟩]
        obtain ⟨rfl, -, k, rfl, rfl⟩ := (hnx z).exists_shift hE
        refine mem_iUnion.2 ⟨z, (hQ h₁ h₂).symm ▸ ⟨v - k, ⟨by linarith [hv.1],
          by linarith [hv.2]⟩, ?_⟩⟩
        rw [sub_eq_add_neg, ← Int.cast_neg, L.curve_add_int]
    · exact fun y hy => .inl (mem_iUnion.2 ⟨z₁, hQ₁.symm ▸ Or.inl (Or.inr hy)⟩)
    · exact fun y hy => .inl (mem_iUnion.2 ⟨z₂, hQ₂.symm ▸ Or.inl (Or.inr hy)⟩)
  obtain ⟨W, hW, hWfree⟩ := h.exists_drawing hK V D' (Equiv.refl _) (fun _ => rfl) Q hrun g P
    (fun k => (h.exists_loop V k (havoid k)).1) (fun k => (h.exists_loop V k (havoid k)).2.2)
    (fun k k' hk => V.freeCircle.injective
      (Subtype.ext (V.liesOn_free (k := k) (p := ((V.freeCircle k').1, 0)) hk)))
    hcover
  -- both codes are planar, so the band lies in a face
  have hplanar : D.IsPlanar := V.toVisits.isProjectionOf.isPlanar
  have hplanar' : D'.IsPlanar := W.toVisits.isProjectionOf.isPlanar
  have hband : D.CanBand x u := canBand_of_exists_potential hplanar hxo huo hex heu
    he_edge heq fun z hz hz' => hplanar'.exists_potential hz hz'
  let band : D.SaddleBand := .betweenEdges x u hxo huo hxu hband
  let W' : (D.saddle band).Drawing K := W
  refine ⟨band, W', h.isSaddleOver V W' (fun c b => hW (c, b)) (fun k => ?_) ?_ ?_⟩
  · obtain ⟨hr, hout, -⟩ := h.exists_loop V k (havoid k)
    obtain ⟨j, s, t, -, hs, -⟩ := hr
    exact ⟨0, hout, (j, s), hWfree k (j, s) (hs ▸ mem_range_self 0), hs⟩
  · refine V.hasTwoArcsOver_of_arcs h.interA h.disjA h.arcA₁ h.arcA₂ h.innerA₁ h.innerA₂
      (fun p hp => ?_) fun p hp => ?_
    · exact V.liesOn_of_isRun (c := z₁.1) (b := z₁.2)
        (q := L.curve i₁ t₁) (P := L.curve i₁ '' Icc s₁ t₁)
        ⟨i₁, s₁, t₁, hE₁.lt, hE₁.start, rfl, rfl, hE₁.clear⟩
        (image_mono (Icc_subset_Icc hs₁.le ht₁.le) (hA₁.symm ▸ hp))
        (h.arcA₁.not_isDoublePoint hp)
    · exact V.liesOn_of_isRun (c := z₂.1) (b := z₂.2)
        (q := L.curve i₂ t₂) (P := L.curve i₂ '' Icc s₂ t₂)
        ⟨i₂, s₂, t₂, hE₂.lt, hE₂.start, rfl, rfl, hE₂.clear⟩
        (image_mono (Icc_subset_Icc hs₂.le ht₂.le) (hA₂.symm ▸ hp))
        (h.arcA₂.not_isDoublePoint hp)
  · refine W.hasTwoArcsOver_of_arcs h.interB h.disjB h.arcB₁ h.arcB₂ h.innerB₁ h.innerB₂
      (fun p hp => ?_) fun p hp => ?_
    · refine W.liesOn_of_isRun (c := z₁.1) (b := z₁.2)
        (q := L.curve (V.strand z₂').1 (V.strand z₂').2) (P := Q z₁) ?_ (hQ₁.symm ▸ .inl (.inr hp))
        (h.arcB₁.not_isDoublePoint hp)
      rw [hQ₁, hW]
      exact R₁
    · refine W.liesOn_of_isRun (c := z₂.1) (b := z₂.2)
        (q := L.curve (V.strand z₁').1 (V.strand z₁').2) (P := Q z₂) ?_ (hQ₂.symm ▸ .inl (.inr hp))
        (h.arcB₂.not_isDoublePoint hp)
      rw [hQ₂, hW]
      exact R₂

end Canon.Link.IsSplice
