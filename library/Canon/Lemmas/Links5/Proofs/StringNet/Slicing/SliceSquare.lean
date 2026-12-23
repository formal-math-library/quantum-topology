/-
Slices drawn in a square.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.SliceDrawing
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.SliceGlue

/-!
# Slices drawn in a square

A slice drawn in a square with straight pieces, one event with all other pieces at it and straight
strands on both sides, has the value of its event.
-/

open CategoryTheory MonoidalCategory Autonomous Set
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet BordismPresentation.StringNets
open Canon.StringNet.SlicedNet (Segment endSegment)

universe s v u

variable {C : Type u}

/-- The legs of a slice with the other ends of their pieces: the strands `Pl` and `Pr` with their
legs below and above, and the legs `Eb` below and `Et` above, from left to right, of the event at
`p`. -/
def sliceLegs (Pl Pr : List (Leg C × Leg C)) (Eb Et : List (Leg C)) (p : ℂ) :
    List (Leg C × ℂ) :=
  Pl.map (fun x => (x.1, x.2.point)) ++ (Eb.map (fun x => (x, p)) ++
    (Pr.map (fun x => (x.1, x.2.point)) ++ ((Pr.map fun x => (x.2, x.1.point)).reverse ++
      ((Et.map fun x => (x, p)).reverse ++ (Pl.map fun x => (x.2, x.1.point)).reverse))))

variable {Pl Pr : List (Leg C × Leg C)} {Eb Et : List (Leg C)} {p : ℂ}

theorem mem_sliceLegs {x : Leg C × ℂ} : x ∈ sliceLegs Pl Pr Eb Et p ↔
    (∃ y ∈ Pl ++ Pr, x = (y.1, y.2.point) ∨ x = (y.2, y.1.point)) ∨
      x.1 ∈ Eb ++ Et ∧ x.2 = p := by
  obtain ⟨x, q⟩ := x
  simp only [sliceLegs, List.mem_append, List.mem_map, List.mem_reverse, Prod.mk.injEq]
  constructor
  · rintro (⟨y, hy, rfl, rfl⟩ | ⟨y, hy, rfl, rfl⟩ | ⟨y, hy, rfl, rfl⟩ | ⟨y, hy, rfl, rfl⟩ |
      ⟨y, hy, rfl, rfl⟩ | ⟨y, hy, rfl, rfl⟩)
    · exact .inl ⟨y, .inl hy, .inl ⟨rfl, rfl⟩⟩
    · exact .inr ⟨.inl hy, rfl⟩
    · exact .inl ⟨y, .inr hy, .inl ⟨rfl, rfl⟩⟩
    · exact .inl ⟨y, .inr hy, .inr ⟨rfl, rfl⟩⟩
    · exact .inr ⟨.inr hy, rfl⟩
    · exact .inl ⟨y, .inl hy, .inr ⟨rfl, rfl⟩⟩
  · rintro (⟨y, hy | hy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hx | hx, rfl⟩)
    · exact .inl ⟨y, hy, rfl, rfl⟩
    · exact .inr (.inr (.inr (.inr (.inr ⟨y, hy, rfl, rfl⟩))))
    · exact .inr (.inr (.inl ⟨y, hy, rfl, rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨y, hy, rfl, rfl⟩)))
    · exact .inr (.inl ⟨x, hx, rfl, rfl⟩)
    · exact .inr (.inr (.inr (.inr (.inl ⟨x, hx, rfl, rfl⟩))))

theorem map_fst_sliceLegs : (sliceLegs Pl Pr Eb Et p).map Prod.fst =
    Pl.map Prod.fst ++ (Eb ++ (Pr.map Prod.fst ++ ((Pr.map Prod.snd).reverse ++
      (Et.reverse ++ (Pl.map Prod.snd).reverse)))) := by
  simp [sliceLegs, Function.comp_def]

/-- A slice in a square. -/
structure IsSlice (Pl Pr : List (Leg C × Leg C)) (Eb Et : List (Leg C)) (p : ℂ) : Prop where
  /-- The legs are on the bottom and on the top, in their order. -/
  isSideLegs : IsSideLegs (Pl.map Prod.fst ++ (Eb ++ Pr.map Prod.fst)) []
    ((Pr.map Prod.snd).reverse ++ (Et.reverse ++ (Pl.map Prod.snd).reverse)) []
  /-- A strand has its colour at both ends. -/
  colour : ∀ x ∈ Pl ++ Pr, x.2.colour = opposite x.1.colour
  /-- The event is inside. -/
  mem_open : p ∈ openUnitSquare

/-- A point on the bottom or on the top, off the corners, or inside, seen from a point of the other
kind. -/
theorem combo_mem_open {z w : ℂ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hz : z.re ∈ Ioo (0 : ℝ) 1)
    (hw : w.re ∈ Ioo (0 : ℝ) 1) (h0 : 0 < (1 - t) * z.im + t * w.im)
    (h1 : (1 - t) * z.im + t * w.im < 1) : (1 - t : ℝ) * z + (t : ℝ) * w ∈ openUnitSquare := by
  have ht' := sub_pos.2 ht.2
  have e : ((1 - t : ℝ) * z + (t : ℝ) * w).re = (1 - t) * z.re + t * w.re := by simp
  have e' : ((1 - t : ℝ) * z + (t : ℝ) * w).im = (1 - t) * z.im + t * w.im := by simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [e]
    exact add_pos (mul_pos ht' hz.1) (mul_pos ht.1 hw.1)
  · rw [e]
    nlinarith [mul_lt_mul_of_pos_left hz.2 ht', mul_lt_mul_of_pos_left hw.2 ht.1]
  · rwa [e']
  · rwa [e']

/-- A slice is drawn with straight pieces. -/
theorem IsSlice.isDrawing (H : IsSlice Pl Pr Eb Et p) : IsDrawing (sliceLegs Pl Pr Eb Et p) := by
  have hb : ∀ x ∈ Pl.map Prod.fst ++ (Eb ++ Pr.map Prod.fst), x.point.im = 0 ∧
      x.point.re ∈ Ioo (0 : ℝ) 1 := H.isSideLegs.bottom
  have ht : ∀ x ∈ (Pr.map Prod.snd).reverse ++ (Et.reverse ++ (Pl.map Prod.snd).reverse),
      x.point.im = 1 ∧ x.point.re ∈ Ioo (0 : ℝ) 1 := H.isSideLegs.top
  simp only [List.mem_append, List.mem_reverse] at hb ht
  have hP : ∀ y ∈ Pl ++ Pr, (y.1.point.im = 0 ∧ y.1.point.re ∈ Ioo (0 : ℝ) 1) ∧
      y.2.point.im = 1 ∧ y.2.point.re ∈ Ioo (0 : ℝ) 1 := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact ⟨hb _ (.inl (List.mem_map_of_mem hy)), ht _ (.inr (.inr (List.mem_map_of_mem hy)))⟩
    · exact ⟨hb _ (.inr (.inr (List.mem_map_of_mem hy))), ht _ (.inl (List.mem_map_of_mem hy))⟩
  have hfr : ∀ {z : ℂ}, (z.im = 0 ∨ z.im = 1) → z.re ∈ Ioo (0 : ℝ) 1 →
      z ∈ frontier unitSquare := by
    intro z hz hr
    refine ⟨subset_closure ⟨Ioo_subset_Icc_self hr, ?_⟩, fun h => ?_⟩
    · rcases hz with hz | hz <;> simp [hz]
    · rw [interior_unitSquare] at h
      have := h.2
      rcases hz with hz | hz <;> simp [hz] at this
  have hp := H.mem_open
  refine ⟨?_, fun x hx => ?_, fun x hx t htI => ?_, fun x hx => ?_⟩
  · have := H.isSideLegs.isRimList
    simpa [map_fst_sliceLegs] using this
  · rcases mem_sliceLegs.1 hx with ⟨y, hy, rfl | rfl⟩ | ⟨hx, -⟩
    · exact hfr (.inl (hP y hy).1.1) (hP y hy).1.2
    · exact hfr (.inr (hP y hy).2.1) (hP y hy).2.2
    · rcases List.mem_append.1 hx with hx | hx
      · exact hfr (.inl (hb _ (.inr (.inl hx))).1) (hb _ (.inr (.inl hx))).2
      · exact hfr (.inr (ht _ (.inr (.inl hx))).1) (ht _ (.inr (.inl hx))).2
  · rcases mem_sliceLegs.1 hx with ⟨y, hy, rfl | rfl⟩ | ⟨hx, h2⟩
    · refine combo_mem_open htI (hP y hy).2.2 (hP y hy).1.2 ?_ ?_ <;>
        rw [(hP y hy).1.1, (hP y hy).2.1] <;> linarith [htI.1, htI.2]
    · refine combo_mem_open htI (hP y hy).1.2 (hP y hy).2.2 ?_ ?_ <;>
        rw [(hP y hy).1.1, (hP y hy).2.1] <;> linarith [htI.1, htI.2]
    · rw [h2]
      have h0 := mul_pos (sub_pos.2 htI.2) hp.2.1
      have h1 := mul_lt_mul_of_pos_left hp.2.2 (sub_pos.2 htI.2)
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨h3, h4⟩ := hb _ (.inr (.inl hx))
        refine combo_mem_open htI hp.1 h4 ?_ ?_ <;> rw [h3] <;> linarith [htI.1, htI.2]
      · obtain ⟨h3, h4⟩ := ht _ (.inr (.inl hx))
        refine combo_mem_open htI hp.1 h4 ?_ ?_ <;> rw [h3] <;> linarith [htI.1, htI.2]
  · rcases mem_sliceLegs.1 hx with ⟨y, hy, rfl | rfl⟩ | ⟨-, h2⟩
    · refine .inr (mem_sliceLegs.2 (.inl ⟨y, hy, .inr ?_⟩))
      rw [← H.colour y hy]
    · refine .inr (mem_sliceLegs.2 (.inl ⟨y, hy, .inl ?_⟩))
      rw [H.colour y hy, opposite_opposite]
    · exact .inl (h2 ▸ hp)

/-- The colours of strands above. -/
theorem map_colour_snd {P : List (Leg C × Leg C)} (hc : ∀ x ∈ P, x.2.colour = opposite x.1.colour) :
    (P.map Prod.snd).reverse.map Leg.colour =
      revFlip opposite ((P.map Prod.fst).map Leg.colour) := by
  rw [revFlip, List.map_reverse, List.map_map, List.map_map, List.map_map]
  exact congrArg List.reverse (List.map_congr_left fun x hx => hc x hx)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] {h : ℂ → S}

/-- The strands of a slice join their legs. -/
theorem IsMadeOf.forall₂_isJoined {G : GraphData C S}
    (hM : IsMadeOf G h ((sliceLegs Pl Pr Eb Et p).map legPiece))
    {P : List (Leg C × Leg C)} (hP : P ⊆ Pl ++ Pr)
    (hc : ∀ x ∈ Pl ++ Pr, x.2.colour = opposite x.1.colour) :
    List.Forall₂ (IsJoined G h unitSquare) (P.map Prod.fst) (P.map Prod.snd) := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro x hx
  have := hM.isJoined (x := x.1) (p := x.2.point)
    (List.mem_map_of_mem (mem_sliceLegs.2 (.inl ⟨x, hP hx, .inl rfl⟩)))
  rwa [← hc x (hP hx)] at this

omit [TopologicalSpace S] in
/-- The colours of the legs of half-edges. -/
theorem map_colour_of_germ {G : GraphData C S} {A : List (Fin G.numEdges × Bool)}
    {X : List (Leg C)} (hX : List.Forall₂ (IsGermLeg G h unitSquare) A X) :
    X.map Leg.colour = A.map fun a => (G.colour a.1, a.2) := by
  induction hX with
  | nil => rfl
  | cons h _ ih => exact congrArg₂ List.cons h.1 ih

variable [PivotalCategoryB C] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}

theorem revFlip_revFlip_append (T : List (C × Bool)) : revFlip opposite (revFlip opposite T) ++
    revFlip opposite T = T ++ revFlip opposite T := by
  rw [linePairing.revFlip_revFlip']

/-- **A slice with a vertex.** -/
theorem IsSlice.isSquareValue_vertex (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) (H : IsSlice Pl Pr Eb [] p)
    (hM : IsMadeOf G.toGraphData h ((sliceLegs Pl Pr Eb [] p).map legPiece))
    {v : Fin G.numVertices} (hvp : G.vertex v = h p)
    (hone : ∀ w, G.vertex w ∈ h '' unitSquare → w = v)
    (he : List.Forall₂ (IsGermLeg G.toGraphData h unitSquare) (G.halfEdges v) Eb)
    {l m r : List (C × Bool)} (hl : (Pl.map Prod.fst).map Leg.colour = l)
    (hr : (Pr.map Prod.fst).map Leg.colour = r) (hm : G.ends v = m) :
    IsSquareValue G.toGraphData h (l ++ (m ++ r)) [] (oppositeLine (l ++ r)) []
      (sliceValue (insertLine l r (G.vertexColour v ≫ castLine hm))) := by
  have hpQ : p ∈ unitSquare := interior_subset (interior_unitSquare.symm ▸ H.mem_open)
  have hfr : ∀ z ∈ frontier unitSquare, ∀ v, G.vertex v ≠ h z := by
    intro z hz w hw
    have hzQ := isPiece_unitSquare.frontier_subset hz
    obtain rfl := hone w ⟨z, hzQ, hw.symm⟩
    obtain rfl := hd.injOn hpQ hzQ (hvp.symm.trans hw)
    exact openUnitSquare_disjoint_frontier H.mem_open hz
  have hL := hM.hasLegs hd H.isDrawing hfr
  have hcl := map_colour_snd fun x hx => H.colour x (List.mem_append_left Pr hx)
  have hcr := map_colour_snd fun x hx => H.colour x (List.mem_append_right Pl hx)
  rw [hl] at hcl
  rw [hr] at hcr
  have hce := (map_colour_of_germ he).trans hm
  have hv := hasValue_vertexSlice hC G hd isPiece_unitSquare ⟨p, interior_unitSquare ▸ H.mem_open⟩
    ⟨p, hpQ, hvp.symm⟩ hone (hM.not_subset hL)
    (hM.forall₂_isJoined (List.subset_append_left Pl Pr) H.colour)
    (hM.forall₂_isJoined (List.subset_append_right Pl Pr) H.colour) he
    (by simp [map_fst_sliceLegs]) hL hl hr hm rfl
    (by rw [revFlip_revFlip_append]; simp) (by
      simp only [map_fst_sliceLegs, List.map_append, hl, hr, hce, hcl, hcr]
      simp)
  refine ⟨_, [], _, [], H.isSideLegs, ?_, rfl, ?_, rfl, ?_⟩
  · simp only [List.map_append, hl, hr, hce]
  · simp only [List.map_append, hcl, hcr]
    exact (revFlip_append opposite l r).symm
  · refine hasValue_congr hv (by simp [map_fst_sliceLegs]) _ _ ?_
    rw [insertLine_eq]
    exact (sliceValue_inWord _ _ _ _ _).symm

/-- **A slice with a turn below.** -/
theorem IsSlice.isSquareValue_birth (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) {x y : Leg C} (H : IsSlice Pl Pr [x, y] [] p)
    (hM : IsMadeOf G.toGraphData h ((sliceLegs Pl Pr [x, y] [] p).map legPiece))
    (hv : ∀ v, G.vertex v ∉ h '' unitSquare) (hxy : x.colour = opposite y.colour)
    {l r : List (C × Bool)} (hl : (Pl.map Prod.fst).map Leg.colour = l)
    (hr : (Pr.map Prod.fst).map Leg.colour = r) :
    IsSquareValue G.toGraphData h (l ++ ([opposite y.colour, y.colour] ++ r)) []
      (oppositeLine (l ++ r)) [] (sliceValue (insertLine l r (linePairing.unit y.colour))) := by
  have hp := H.mem_open
  have hpQ : p ∈ unitSquare := interior_subset (interior_unitSquare.symm ▸ hp)
  have hL := hM.hasLegs hd H.isDrawing fun z hz v hv' =>
    hv v ⟨z, isPiece_unitSquare.frontier_subset hz, hv'.symm⟩
  have hcl := map_colour_snd fun x hx => H.colour x (List.mem_append_left Pr hx)
  have hcr := map_colour_snd fun x hx => H.colour x (List.mem_append_right Pl hx)
  rw [hl] at hcl
  rw [hr] at hcr
  have hv := hasValue_birthSlice (x := x) (y := y) hC G hd isPiece_unitSquare
    ⟨p, interior_unitSquare ▸ hp⟩ hv (hM.not_subset hL)
    (hM.forall₂_isJoined (List.subset_append_left Pl Pr) H.colour)
    (hM.forall₂_isJoined (List.subset_append_right Pl Pr) H.colour)
    (hM.isJoined_of_bend (p := p) hxy
      (List.mem_map_of_mem (mem_sliceLegs.2 (.inr ⟨by simp, rfl⟩) : (y, p) ∈ _))
      (List.mem_map_of_mem (mem_sliceLegs.2 (.inr ⟨by simp, rfl⟩) : (x, p) ∈ _))
      fun v hv' => hv v ⟨p, hpQ, hv'.symm⟩)
    (by simp [map_fst_sliceLegs]) hL hl hr rfl
    (by rw [revFlip_revFlip_append]; simp) (by
      simp only [map_fst_sliceLegs, List.map_append, List.map_cons, hl, hr, hxy, hcl, hcr]
      simp)
  refine ⟨_, [], _, [], H.isSideLegs, ?_, rfl, ?_, rfl, ?_⟩
  · simp only [List.map_append, List.map_cons, List.map_nil, hl, hr, hxy]
  · simp only [List.map_append, hcl, hcr]
    exact (revFlip_append opposite l r).symm
  · refine hasValue_congr hv (by simp [map_fst_sliceLegs]) _ _ ?_
    rw [insertLine_eq]
    exact (sliceValue_inWord _ _ _ _ _).symm

/-- **A slice with a turn above.** -/
theorem IsSlice.isSquareValue_death (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) {x y : Leg C} (H : IsSlice Pl Pr [] [x, y] p)
    (hM : IsMadeOf G.toGraphData h ((sliceLegs Pl Pr [] [x, y] p).map legPiece))
    (hv : ∀ v, G.vertex v ∉ h '' unitSquare) (hxy : x.colour = opposite y.colour)
    {l r : List (C × Bool)} (hl : (Pl.map Prod.fst).map Leg.colour = l)
    (hr : (Pr.map Prod.fst).map Leg.colour = r) :
    IsSquareValue G.toGraphData h (l ++ r) []
      (oppositeLine (l ++ ([y.colour, opposite y.colour] ++ r))) []
      (sliceValue (removeLine l r (linePairing.counit y.colour))) := by
  have hp := H.mem_open
  have hpQ : p ∈ unitSquare := interior_subset (interior_unitSquare.symm ▸ hp)
  have hL := hM.hasLegs hd H.isDrawing fun z hz v hv' =>
    hv v ⟨z, isPiece_unitSquare.frontier_subset hz, hv'.symm⟩
  have hcl := map_colour_snd fun x hx => H.colour x (List.mem_append_left Pr hx)
  have hcr := map_colour_snd fun x hx => H.colour x (List.mem_append_right Pl hx)
  rw [hl] at hcl
  rw [hr] at hcr
  have hT : revFlip opposite (l ++ ([y.colour, opposite y.colour] ++ r)) =
      revFlip opposite r ++ (y.colour :: x.colour :: revFlip opposite l) := by
    rw [revFlip_append, revFlip_append, hxy]
    simp [revFlip, opposite]
  have hv := hasValue_deathSlice (x := y) (y := x) hC G hd isPiece_unitSquare
    ⟨p, interior_unitSquare ▸ hp⟩ hv (hM.not_subset hL)
    (hM.forall₂_isJoined (List.subset_append_left Pl Pr) H.colour)
    (hM.forall₂_isJoined (List.subset_append_right Pl Pr) H.colour)
    (hM.isJoined_of_bend (p := p) hxy
      (List.mem_map_of_mem (mem_sliceLegs.2 (.inr ⟨by simp, rfl⟩) : (y, p) ∈ _))
      (List.mem_map_of_mem (mem_sliceLegs.2 (.inr ⟨by simp, rfl⟩) : (x, p) ∈ _))
      fun v hv' => hv v ⟨p, hpQ, hv'.symm⟩)
    (by simp [map_fst_sliceLegs]) hL hl hr rfl
    (by rw [revFlip_revFlip_append]; simp) (by
      simp only [map_fst_sliceLegs, List.map_append, hl, hr, hcl, hcr, hT]
      simp)
  refine ⟨_, [], _, [], H.isSideLegs, ?_, rfl, ?_, rfl, ?_⟩
  · simp only [List.map_append, hl, hr]
    rfl
  · simp only [List.map_append, hcl, hcr]
    exact hT.symm
  · refine hasValue_congr hv (by simp [map_fst_sliceLegs]) _ _ ?_
    rw [removeLine_eq]
    exact (sliceValue_inWord _ _ _ _ _).symm

end Links5.StringNet
