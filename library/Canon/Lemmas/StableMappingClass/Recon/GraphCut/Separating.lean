/-
The cuts of a stable graph at a separating edge.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphCut.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Cuts at a separating edge

A separating edge determines the two sides, so the cuts there differ only in how the vertices and
edges of the sides are numbered.

## Main results

* `sum_sepCuts_eq_one`: the cuts at a separating edge, each counted with the inverse number of
  renumberings of its parts, count one.
-/

noncomputable section

namespace StableMappingClass.Recon.Cut

open Function Finset

variable {g n : ℕ} (Γ : StableGraph g n) (e : Fin Γ.numEdges)

/-- The vertices linked to an end of the edge. -/
abbrev Side (b : Bool) : Type :=
  {v : Fin Γ.numVertices // Linked Γ e (Γ.endVertex e b) v}

/-- The edges other than `e` linked to one of its ends. -/
abbrev SideEdge (b : Bool) : Type :=
  {i : Fin Γ.numEdges // i ≠ e ∧ Linked Γ e (Γ.endVertex e b) (Γ.endVertex i false)}

open scoped Classical in
/-- The labels linked to an end of the edge. -/
def sideLegs (b : Bool) : Finset (Fin n) :=
  univ.filter fun j => Linked Γ e (Γ.endVertex e b) (Γ.legVertex j)

open scoped Classical in
/-- The genus of the curves on one side of a separating edge. -/
def sideGenus (b : Bool) : ℕ :=
  ∑ v : Side Γ e b, Γ.genus v.1 + Fintype.card (SideEdge Γ e b) + 1 - Fintype.card (Side Γ e b)

variable {Γ e}

/-- The legs of a side are those at its vertices. -/
theorem mem_sideLegs {b : Bool} {j : Fin n} :
    j ∈ sideLegs Γ e b ↔ Linked Γ e (Γ.endVertex e b) (Γ.legVertex j) := by
  simp [sideLegs]

/-- Away from the edge the two ends of an edge are on one side. -/
theorem linked_end {b : Bool} {i : Fin Γ.numEdges} (hi : i ≠ e)
    (h : Linked Γ e (Γ.endVertex e b) (Γ.endVertex i false)) (c : Bool) :
    Linked Γ e (Γ.endVertex e b) (Γ.endVertex i c) := by
  cases c
  · exact h
  · exact Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.rel _ _ ⟨⟨i, hi⟩, rfl, rfl⟩)

/-- For a separating edge each vertex is on one side only. -/
theorem linked_true_iff (hs : IsSeparating Γ e) (v : Fin Γ.numVertices) :
    Linked Γ e (Γ.endVertex e true) v ↔ ¬ Linked Γ e (Γ.endVertex e false) v :=
  ⟨fun h h' => hs (Relation.EqvGen.trans _ _ _ h' (Relation.EqvGen.symm _ _ h)),
    fun h => (linked_or_linked Γ e v).resolve_left h⟩

/-- For a separating edge only one end is linked to itself. -/
theorem eq_of_linked (hs : IsSeparating Γ e) {b c : Bool}
    (h : Linked Γ e (Γ.endVertex e b) (Γ.endVertex e c)) : b = c := by
  cases b <;> cases c
  · rfl
  · exact (hs h).elim
  · exact (hs (Relation.EqvGen.symm _ _ h)).elim
  · rfl

open scoped Classical in
/-- One side is a connected graph. -/
theorem connected_side (b : Bool) (v w : Side Γ e b) :
    Relation.EqvGen (Adjacent fun (i : SideEdge Γ e b) c =>
      (⟨Γ.endVertex i.1 c, linked_end i.2.1 i.2.2 c⟩ : Side Γ e b)) v w := by
  suffices h : ∀ x y, Linked Γ e x y → (Linked Γ e (Γ.endVertex e b) x ↔
      Linked Γ e (Γ.endVertex e b) y) ∧ ∀ (hx : Linked Γ e (Γ.endVertex e b) x)
        (hy : Linked Γ e (Γ.endVertex e b) y),
      Relation.EqvGen (Adjacent fun (i : SideEdge Γ e b) c =>
        (⟨Γ.endVertex i.1 c, linked_end i.2.1 i.2.2 c⟩ : Side Γ e b)) ⟨x, hx⟩ ⟨y, hy⟩ from
    (h v.1 w.1 (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ v.2) w.2)).2 v.2 w.2
  intro x y hxy
  induction hxy with
  | rel x y hxy =>
    obtain ⟨⟨i, hi⟩, rfl, rfl⟩ := hxy
    have hl : Linked Γ e (Γ.endVertex i false) (Γ.endVertex i true) :=
      Relation.EqvGen.rel _ _ ⟨⟨i, hi⟩, rfl, rfl⟩
    exact ⟨⟨fun h => h.trans _ _ _ hl, fun h => h.trans _ _ _ hl.symm⟩,
      fun hx _ => Relation.EqvGen.rel _ _ ⟨⟨i, hi, hx⟩, rfl, rfl⟩⟩
  | refl x => exact ⟨Iff.rfl, fun _ _ => Relation.EqvGen.refl _⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun hx hy => Relation.EqvGen.symm _ _ (ih.2 hy hx)⟩
  | trans x y z _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hx hz =>
      Relation.EqvGen.trans _ _ _ (ih.2 hx (ih.1.1 hx)) (ih'.2 (ih.1.1 hx) hz)⟩

open scoped Classical in
/-- The genus of a side with the edges of its cycles. -/
theorem sideGenus_add_card (b : Bool) :
    sideGenus Γ e b + Fintype.card (Side Γ e b) =
      ∑ v : Side Γ e b, Γ.genus v.1 + Fintype.card (SideEdge Γ e b) + 1 := by
  have : Nonempty (Side Γ e b) := ⟨⟨_, Relation.EqvGen.refl _⟩⟩
  have h := card_vertices_le _ (connected_side (Γ := Γ) (e := e) b)
  rw [sideGenus, Nat.sub_add_cancel (by omega)]

open scoped Classical in
/-- The slots over a vertex of a side are those of the side. -/
theorem card_side_slots (hs : IsSeparating Γ e) (b : Bool) {p q : ℕ} (ν : Fin p ≃ Side Γ e b)
    (μ : Fin q ≃ SideEdge Γ e b) {T : Finset (Fin n)} (hT : T = sideLegs Γ e b) (v : Fin p) :
    Γ.valence (ν v).1 = Fintype.card {s : Fin (T.card + 1) ⊕ Fin q × Bool //
      Sum.elim (Fin.lastCases (motive := fun _ => Fin p)
          (ν.symm ⟨Γ.endVertex e b, Relation.EqvGen.refl _⟩)
          fun i => ν.symm ⟨Γ.legVertex (T.orderEmbOfFin rfl i),
            mem_sideLegs.1 (hT ▸ T.orderEmbOfFin_mem rfl i)⟩)
        (fun h => ν.symm ⟨Γ.endVertex (μ h.1).1 h.2, linked_end (μ h.1).2.1 (μ h.1).2.2 h.2⟩)
        s = v} := by
  set p' : Fin (T.card + 1) ⊕ Fin q × Bool → Fin p :=
    Sum.elim (Fin.lastCases (motive := fun _ => Fin p)
        (ν.symm ⟨Γ.endVertex e b, Relation.EqvGen.refl _⟩)
        fun i => ν.symm ⟨Γ.legVertex (T.orderEmbOfFin rfl i),
          mem_sideLegs.1 (hT ▸ T.orderEmbOfFin_mem rfl i)⟩)
      (fun h => ν.symm ⟨Γ.endVertex (μ h.1).1 h.2, linked_end (μ h.1).2.1 (μ h.1).2.2 h.2⟩) with hp'
  set f : Fin (T.card + 1) ⊕ Fin q × Bool → Γ.Slot :=
    Sum.elim (Fin.lastCases (motive := fun _ => Γ.Slot) (Sum.inr (e, b))
      fun i => Sum.inl (T.orderEmbOfFin rfl i)) (fun h => Sum.inr ((μ h.1).1, h.2)) with hf
  have hcompat : ∀ a, Γ.slotVertex (f a) = (ν (p' a)).1 := by
    rintro (j | ⟨k, c⟩)
    · induction j using Fin.lastCases <;> simp [hp', hf, StableGraph.slotVertex]
    · simp [hp', hf, StableGraph.slotVertex]
  have hinj : Injective f := by
    rintro (i | ⟨k, c⟩) (j | ⟨l, c'⟩) h
    · induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp_all
    · induction i using Fin.lastCases
      · simp [hf] at h
        exact absurd h.1.symm (μ l).2.1
      · simp [hf] at h
    · induction j using Fin.lastCases
      · simp [hf] at h
        exact absurd h.1 (μ k).2.1
      · simp [hf] at h
    · simp [hf] at h
      obtain ⟨h, rfl⟩ := h
      rw [μ.injective (Subtype.ext h)]
  rw [valence_eq_card]
  refine (Fintype.card_congr (Equiv.ofBijective
    (fun a : {a // p' a = v} => (⟨f a.1, by rw [hcompat, a.2]⟩ :
      {s : Γ.Slot // Γ.slotVertex s = (ν v).1})) ⟨fun a a' h => ?_, ?_⟩)).symm
  · exact Subtype.ext (hinj (congrArg (fun s => s.1) h))
  rintro ⟨s, hs'⟩
  suffices ∃ a, f a = s by
    obtain ⟨a, rfl⟩ := this
    rw [hcompat] at hs'
    exact ⟨⟨a, ν.injective (Subtype.ext hs')⟩, rfl⟩
  rcases s with j | ⟨i, c⟩
  · have hj : j ∈ T := hT ▸ mem_sideLegs.2 (by
      simp only [StableGraph.slotVertex, Sum.elim_inl] at hs'
      exact hs' ▸ (ν v).2)
    have : j ∈ Set.range (T.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨k, rfl⟩ := this
    exact ⟨.inl k.castSucc, by simp [hf]⟩
  · simp only [StableGraph.slotVertex, Sum.elim_inr] at hs'
    have hl : Linked Γ e (Γ.endVertex e b) (Γ.endVertex i c) := hs' ▸ (ν v).2
    by_cases hi : i = e
    · subst hi
      exact ⟨.inl (Fin.last _), by simp [hf, eq_of_linked hs hl]⟩
    · have hl' : Linked Γ e (Γ.endVertex e b) (Γ.endVertex i false) := by
        cases c
        · exact hl
        · exact Relation.EqvGen.trans _ _ _ hl
            (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨⟨i, hi⟩, rfl, rfl⟩))
      obtain ⟨k, hk⟩ := μ.surjective ⟨i, hi, hl'⟩
      exact ⟨.inr (k, c), by simp [hf, hk]⟩

section SideGraph

variable (hs : IsSeparating Γ e) (b : Bool) {p q h : ℕ} (ν : Fin p ≃ Side Γ e b)
  (μ : Fin q ≃ SideEdge Γ e b) (T : Finset (Fin n)) (hT : T = sideLegs Γ e b)
  (hh : h = sideGenus Γ e b)

/-- One side of a separating edge as a stable graph, with given numberings. -/
def sideGraph : StableGraph h (T.card + 1) :=
  ofIncidence p q (fun v => Γ.genus (ν v).1)
    (fun i c => ν.symm ⟨Γ.endVertex (μ i).1 c, linked_end (μ i).2.1 (μ i).2.2 c⟩)
    (Fin.lastCases (motive := fun _ => Fin p) (ν.symm ⟨Γ.endVertex e b, Relation.EqvGen.refl _⟩)
      fun i => ν.symm ⟨Γ.legVertex (T.orderEmbOfFin rfl i),
        mem_sideLegs.1 (hT ▸ T.orderEmbOfFin_mem rfl i)⟩)
    (Fin.pos_iff_nonempty.2 ⟨ν.symm ⟨_, Relation.EqvGen.refl _⟩⟩)
    (fun v w => by
      classical
      obtain ⟨v, rfl⟩ := ν.symm.surjective v
      obtain ⟨w, rfl⟩ := ν.symm.surjective w
      induction connected_side b v w with
      | rel a c hac =>
        obtain ⟨i, rfl, rfl⟩ := hac
        obtain ⟨k, rfl⟩ := μ.surjective i
        exact Relation.EqvGen.rel _ _ ⟨k, rfl, rfl⟩
      | refl a => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih')
    (by
      classical
      have h1 := sideGenus_add_card (Γ := Γ) (e := e) b
      rw [← Fintype.card_congr ν, ← Fintype.card_congr μ, Fintype.card_fin, Fintype.card_fin,
        ← Equiv.sum_comp ν] at h1
      omega)
    (fun v => by
      have := Γ.two_lt_valence (ν v).1
      rwa [card_side_slots hs b ν μ hT v] at this)

/-- One side in the graph. -/
def sidePart : Part Γ (sideGraph hs b ν μ T hT hh) where
  vertex v := (ν v).1
  edge i := (μ i).1
  leg := Fin.lastCases (Sum.inr (e, b)) fun i => Sum.inl (T.orderEmbOfFin rfl i)
  genus_vertex _ := rfl
  endVertex_edge i c := (congrArg Subtype.val (ν.apply_symm_apply
    ⟨Γ.endVertex (μ i).1 c, linked_end (μ i).2.1 (μ i).2.2 c⟩)).symm
  slotVertex_leg j := by
    induction j using Fin.lastCases <;> simp [sideGraph, StableGraph.slotVertex]

end SideGraph

variable (Γ e)

/-- The split of a separating edge. -/
def edgeSplit (hs : IsSeparating Γ e) : Split g n :=
  haveI hleg : (sideLegs Γ e false)ᶜ = sideLegs Γ e true := by
    ext j
    simp [mem_sideLegs, linked_true_iff hs]
  { genusFst := sideGenus Γ e false
    genusSnd := sideGenus Γ e true
    legs := sideLegs Γ e false
    genus_eq := by
      classical
      have h1 := sideGenus_add_card (Γ := Γ) (e := e) false
      have h2 := sideGenus_add_card (Γ := Γ) (e := e) true
      let ev : Side Γ e false ⊕ Side Γ e true ≃ Fin Γ.numVertices :=
        ((Equiv.refl _).sumCongr (Equiv.subtypeEquivRight (linked_true_iff hs))).trans
          (Equiv.sumCompl _)
      have hV := Fintype.card_congr ev
      have hsum := Equiv.sum_comp ev Γ.genus
      let ee : (SideEdge Γ e false ⊕ SideEdge Γ e true) ⊕ Unit ≃ Fin Γ.numEdges :=
        Equiv.ofBijective
          (Sum.elim (Sum.elim Subtype.val Subtype.val) fun _ => e) ⟨by
            rintro ((a | a) | a) ((c | c) | c) h <;>
              simp only [Sum.elim_inl, Sum.elim_inr] at h
            · exact congrArg _ (congrArg _ (Subtype.ext h))
            · exact absurd (h ▸ a.2.2) ((linked_true_iff hs _).1 c.2.2)
            · exact absurd h a.2.1
            · exact absurd (h ▸ c.2.2) ((linked_true_iff hs _).1 (h ▸ a.2.2))
            · exact congrArg _ (congrArg _ (Subtype.ext h))
            · exact absurd h a.2.1
            · exact absurd h.symm c.2.1
            · exact absurd h.symm c.2.1
            · rfl, fun i => by
            by_cases hi : i = e
            · exact ⟨.inr (), hi.symm⟩
            by_cases hl : Linked Γ e (Γ.endVertex e false) (Γ.endVertex i false)
            · exact ⟨.inl (.inl ⟨i, hi, hl⟩), rfl⟩
            · exact ⟨.inl (.inr ⟨i, hi, (linked_true_iff hs _).2 hl⟩), rfl⟩⟩
      have hE := Fintype.card_congr ee
      have hg := Γ.genus_eq
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hV hE
      rw [Fintype.sum_sum_type] at hsum
      simp only [ev, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        Equiv.refl_apply, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr] at hsum
      simp only [Equiv.subtypeEquivRight_apply] at hsum
      omega
    stable_fst := by
      classical
      let x := sideGraph (h := sideGenus Γ e false) hs false (Fintype.equivFin _).symm
        (Fintype.equivFin _).symm _ rfl rfl
      have := x.bounds.1
      have := x.numVertices_pos
      omega
    stable_snd := by
      classical
      let x := sideGraph (h := sideGenus Γ e true) hs true (Fintype.equivFin _).symm
        (Fintype.equivFin _).symm _ hleg rfl
      have := x.bounds.1
      have := x.numVertices_pos
      omega }

/-- The legs of the second side are the others. -/
theorem compl_sideLegs (hs : IsSeparating Γ e) :
    (edgeSplit Γ e hs).legsᶜ = sideLegs Γ e true := by
  ext j
  simp [edgeSplit, mem_sideLegs, linked_true_iff hs]

open scoped Classical in
/-- The numberings of the vertices and edges of the two sides. -/
abbrev SideNumberings : Type :=
  ((Fin (Fintype.card (Side Γ e false)) ≃ Side Γ e false) ×
      (Fin (Fintype.card (Side Γ e true)) ≃ Side Γ e true)) ×
    (Fin (Fintype.card (SideEdge Γ e false)) ≃ SideEdge Γ e false) ×
      (Fin (Fintype.card (SideEdge Γ e true)) ≃ SideEdge Γ e true)

/-- All separating cuts at the edge. -/
abbrev SepCuts : Type :=
  Σ (s : Split g n) (L : StableGraph s.genusFst (s.legs.card + 1))
    (R : StableGraph s.genusSnd (s.legsᶜ.card + 1)), SepCut Γ e s L R

/-- The cut with given numberings of the sides. -/
def cutOfNumberings (hs : IsSeparating Γ e) (ν : SideNumberings Γ e) : SepCuts Γ e :=
  ⟨edgeSplit Γ e hs,
    sideGraph (h := (edgeSplit Γ e hs).genusFst) hs false ν.1.1 ν.2.1 (edgeSplit Γ e hs).legs rfl
      rfl,
    sideGraph (h := (edgeSplit Γ e hs).genusSnd) hs true ν.1.2 ν.2.2 (edgeSplit Γ e hs).legsᶜ
      (compl_sideLegs Γ e hs) rfl,
    { fst := sidePart hs false ν.1.1 ν.2.1 _ rfl rfl
      snd := sidePart hs true ν.1.2 ν.2.2 _ (compl_sideLegs Γ e hs) rfl
      bijective_vertex := by
        refine ⟨?_, fun v => ?_⟩
        · rintro (a | a) (c | c) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
          · exact congrArg _ (ν.1.1.injective (Subtype.ext h))
          · exact absurd ((show (ν.1.1 a).1 = (ν.1.2 c).1 from h) ▸ (ν.1.1 a).2)
                ((linked_true_iff hs _).1 (ν.1.2 c).2)
          · exact absurd ((show (ν.1.2 a).1 = (ν.1.1 c).1 from h) ▸ (ν.1.1 c).2)
                ((linked_true_iff hs _).1 (ν.1.2 a).2)
          · exact congrArg _ (ν.1.2.injective (Subtype.ext h))
        · by_cases hv : Linked Γ e (Γ.endVertex e false) v
          · obtain ⟨a, ha⟩ := ν.1.1.surjective ⟨v, hv⟩
            exact ⟨.inl a, congrArg Subtype.val ha⟩
          · obtain ⟨a, ha⟩ := ν.1.2.surjective ⟨v, (linked_true_iff hs _).2 hv⟩
            exact ⟨.inr a, congrArg Subtype.val ha⟩
      bijective_edge := by
        refine ⟨?_, fun i => ?_⟩
        · rintro ((a | a) | a) ((c | c) | c) h <;>
            simp only [Sum.elim_inl, Sum.elim_inr] at h
          · exact congrArg _ (congrArg _ (ν.2.1.injective (Subtype.ext h)))
          · exact absurd ((show (ν.2.1 a).1 = (ν.2.2 c).1 from h) ▸ (ν.2.1 a).2.2)
                ((linked_true_iff hs _).1 (ν.2.2 c).2.2)
          · exact absurd h (ν.2.1 a).2.1
          · exact absurd ((show (ν.2.2 a).1 = (ν.2.1 c).1 from h) ▸ (ν.2.1 c).2.2)
                ((linked_true_iff hs _).1 (ν.2.2 a).2.2)
          · exact congrArg _ (congrArg _ (ν.2.2.injective (Subtype.ext h)))
          · exact absurd h (ν.2.2 a).2.1
          · exact absurd h.symm (ν.2.1 c).2.1
          · exact absurd h.symm (ν.2.2 c).2.1
          · rfl
        · by_cases hi : i = e
          · exact ⟨.inr (), hi.symm⟩
          by_cases hl : Linked Γ e (Γ.endVertex e false) (Γ.endVertex i false)
          · obtain ⟨a, ha⟩ := ν.2.1.surjective ⟨i, hi, hl⟩
            exact ⟨.inl (.inl a), congrArg Subtype.val ha⟩
          · obtain ⟨a, ha⟩ := ν.2.2.surjective ⟨i, hi, (linked_true_iff hs _).2 hl⟩
            exact ⟨.inl (.inr a), congrArg Subtype.val ha⟩
      leg_fst := rfl
      leg_snd := rfl }⟩

/-- The vertices linked to the second end are those of the second part of a cut. -/
theorem linked_snd_iff (hs : IsSeparating Γ e) {s : Split g n}
    {L : StableGraph s.genusFst (s.legs.card + 1)} {R : StableGraph s.genusSnd (s.legsᶜ.card + 1)}
    (d : SepCut Γ e s L R) (v : Fin Γ.numVertices) :
    Linked Γ e (Γ.endVertex e true) v ↔ v ∈ Set.range d.snd.vertex := by
  have hfst : ∀ v, Linked Γ e (Γ.endVertex e false) v ↔ v ∈ Set.range d.fst.vertex := d.linked_iff
  rw [linked_true_iff hs, hfst]
  obtain ⟨a | a, rfl⟩ := d.bijective_vertex.2 v
  · exact iff_of_false (fun h => h ⟨a, rfl⟩) fun ⟨c, hc⟩ =>
      Sum.inr_ne_inl (d.bijective_vertex.1 (a₁ := .inr c) (a₂ := .inl a) hc)
  · exact iff_of_true (fun ⟨c, hc⟩ =>
      Sum.inl_ne_inr (d.bijective_vertex.1 (a₁ := .inl c) (a₂ := .inr a) hc)) ⟨a, rfl⟩

/-- The legs of the first part of a cut are those linked to the first end. -/
theorem legs_eq_sideLegs {s : Split g n}
    {L : StableGraph s.genusFst (s.legs.card + 1)} {R : StableGraph s.genusSnd (s.legsᶜ.card + 1)}
    (d : SepCut Γ e s L R) : s.legs = sideLegs Γ e false := by
  obtain ⟨g₁, g₂, S, hg, hs₁, hs₂⟩ := s
  have hfst : ∀ v, Linked Γ e (Γ.endVertex e false) v ↔ v ∈ Set.range d.fst.vertex := d.linked_iff
  ext j
  rw [mem_sideLegs, hfst]
  obtain ⟨a | a, rfl⟩ := (Split.bijective_label (⟨g₁, g₂, S, hg, hs₁, hs₂⟩ : Split g n)).2 j
  · refine iff_of_true (Finset.orderEmbOfFin_mem _ rfl _) ⟨L.legVertex a.castSucc, ?_⟩
    have := d.fst.slotVertex_leg a.castSucc
    simpa [d.leg_fst, StableGraph.slotVertex] using this.symm
  · refine iff_of_false (fun hm => Finset.mem_compl.1 (Finset.orderEmbOfFin_mem _ rfl a) hm) ?_
    rintro ⟨c, hc⟩
    have := d.snd.slotVertex_leg a.castSucc
    simp [d.leg_snd, StableGraph.slotVertex] at this
    exact Sum.inl_ne_inr (d.bijective_vertex.1 (a₁ := .inl c) (a₂ := .inr _) (hc.trans this))

/-- Different numberings of the sides give different cuts. -/
theorem injective_cutOfNumberings (hs : IsSeparating Γ e) :
    Injective (cutOfNumberings Γ e hs) := fun ν ν' h => by
  have h1 := congrArg (fun x : SepCuts Γ e => List.ofFn x.2.2.2.fst.vertex) h
  have h2 := congrArg (fun x : SepCuts Γ e => List.ofFn x.2.2.2.snd.vertex) h
  have h3 := congrArg (fun x : SepCuts Γ e => List.ofFn x.2.2.2.fst.edge) h
  have h4 := congrArg (fun x : SepCuts Γ e => List.ofFn x.2.2.2.snd.edge) h
  replace h1 : (fun a => (ν.1.1 a).1) = fun a => (ν'.1.1 a).1 :=
    List.ofFn_injective h1
  replace h2 : (fun a => (ν.1.2 a).1) = fun a => (ν'.1.2 a).1 :=
    List.ofFn_injective h2
  replace h3 : (fun a => (ν.2.1 a).1) = fun a => (ν'.2.1 a).1 :=
    List.ofFn_injective h3
  replace h4 : (fun a => (ν.2.2 a).1) = fun a => (ν'.2.2 a).1 :=
    List.ofFn_injective h4
  exact Prod.ext (Prod.ext (Equiv.ext fun a => Subtype.ext (congrFun h1 a))
      (Equiv.ext fun a => Subtype.ext (congrFun h2 a)))
    (Prod.ext (Equiv.ext fun a => Subtype.ext (congrFun h3 a))
      (Equiv.ext fun a => Subtype.ext (congrFun h4 a)))

/-- The numberings of the sides give every cut exactly once. -/
theorem bijective_cutOfNumberings (hs : IsSeparating Γ e) :
    Bijective (cutOfNumberings Γ e hs) := by
  classical
  refine ⟨injective_cutOfNumberings Γ e hs, ?_⟩
  rintro ⟨⟨g₁, g₂, S, hg, hs₁, hs₂⟩, L, R, d⟩
  have hfst : ∀ v, Linked Γ e (Γ.endVertex e false) v ↔ v ∈ Set.range d.fst.vertex := d.linked_iff
  have hsnd : ∀ v, Linked Γ e (Γ.endVertex e true) v ↔ v ∈ Set.range d.snd.vertex :=
    linked_snd_iff Γ e hs d
  have hS : S = sideLegs Γ e false := legs_eq_sideLegs Γ e d
  let νL : Fin L.numVertices ≃ Side Γ e false := Equiv.ofBijective
    (fun a => ⟨d.fst.vertex a, (hfst _).2 ⟨a, rfl⟩⟩)
    ⟨fun a c h => Sum.inl.inj (d.bijective_vertex.1 (congrArg Subtype.val h)), fun v => by
      obtain ⟨a, ha⟩ := (hfst _).1 v.2
      exact ⟨a, Subtype.ext ha⟩⟩
  let νR : Fin R.numVertices ≃ Side Γ e true := Equiv.ofBijective
    (fun a => ⟨d.snd.vertex a, (hsnd _).2 ⟨a, rfl⟩⟩)
    ⟨fun a c h => Sum.inr.inj (d.bijective_vertex.1 (congrArg Subtype.val h)), fun v => by
      obtain ⟨a, ha⟩ := (hsnd _).1 v.2
      exact ⟨a, Subtype.ext ha⟩⟩
  let μL : Fin L.numEdges ≃ SideEdge Γ e false := Equiv.ofBijective
    (fun a => ⟨d.fst.edge a,
      fun h => Sum.inl_ne_inr (d.bijective_edge.1 (a₁ := .inl (.inl a)) (a₂ := .inr ()) h),
      (hfst _).2 ⟨_, (d.fst.endVertex_edge a false).symm⟩⟩)
    ⟨fun a c h => Sum.inl.inj (Sum.inl.inj (d.bijective_edge.1 (congrArg Subtype.val h))),
      fun i => by
      obtain ⟨(a | a) | a, ha⟩ := d.bijective_edge.2 i.1
      · exact ⟨a, Subtype.ext ha⟩
      · obtain ⟨c, hc⟩ := (hfst _).1 i.2.2
        rw [← ha] at hc
        simp only [Sum.elim_inl, Sum.elim_inr, d.snd.endVertex_edge] at hc
        exact (Sum.inl_ne_inr (d.bijective_vertex.1 (a₁ := .inl c) (a₂ := .inr _) hc)).elim
      · exact absurd ha.symm i.2.1⟩
  let μR : Fin R.numEdges ≃ SideEdge Γ e true := Equiv.ofBijective
    (fun a => ⟨d.snd.edge a,
      fun h => Sum.inl_ne_inr (d.bijective_edge.1 (a₁ := .inl (.inr a)) (a₂ := .inr ()) h),
      (hsnd _).2 ⟨_, (d.snd.endVertex_edge a false).symm⟩⟩)
    ⟨fun a c h => Sum.inr.inj (Sum.inl.inj (d.bijective_edge.1 (congrArg Subtype.val h))),
      fun i => by
      obtain ⟨(a | a) | a, ha⟩ := d.bijective_edge.2 i.1
      · obtain ⟨c, hc⟩ := (hsnd _).1 i.2.2
        rw [← ha] at hc
        simp only [Sum.elim_inl, d.fst.endVertex_edge] at hc
        exact (Sum.inr_ne_inl (d.bijective_vertex.1 (a₁ := .inr c) (a₂ := .inl _) hc)).elim
      · exact ⟨a, Subtype.ext ha⟩
      · exact absurd ha.symm i.2.1⟩
  obtain ⟨V₁, E₁, gL, evL, lvL, hposL, hconnL, hgenL, hstL⟩ := L
  obtain ⟨V₂, E₂, gR, evR, lvR, hposR, hconnR, hgenR, hstR⟩ := R
  dsimp only at *
  obtain rfl : V₁ = Fintype.card (Side Γ e false) := by
    simpa using Fintype.card_congr νL
  obtain rfl : V₂ = Fintype.card (Side Γ e true) := by
    simpa using Fintype.card_congr νR
  obtain rfl : E₁ = Fintype.card (SideEdge Γ e false) := by
    simpa using Fintype.card_congr μL
  obtain rfl : E₂ = Fintype.card (SideEdge Γ e true) := by
    simpa using Fintype.card_congr μR
  have hνL : ∀ a, (νL a).1 = d.fst.vertex a := fun _ => rfl
  have hνR : ∀ a, (νR a).1 = d.snd.vertex a := fun _ => rfl
  have hμL : ∀ a, (μL a).1 = d.fst.edge a := fun _ => rfl
  have hμR : ∀ a, (μR a).1 = d.snd.edge a := fun _ => rfl
  clear_value νL νR μL μR
  dsimp only at νL νR μL μR hνL hνR hμL hμR hgenL hgenR
  refine ⟨((νL, νR), μL, μR), ?_⟩
  have hgL : gL = fun a => Γ.genus (νL a).1 := funext fun a => by
    rw [hνL]; exact (d.fst.genus_vertex a).symm
  have hgR : gR = fun a => Γ.genus (νR a).1 := funext fun a => by
    rw [hνR]; exact (d.snd.genus_vertex a).symm
  obtain rfl : g₁ = sideGenus Γ e false := by
    have h1 := sideGenus_add_card (Γ := Γ) (e := e) false
    rw [← Equiv.sum_comp νL] at h1
    simp only [hgL] at hgenL
    omega
  obtain rfl : g₂ = sideGenus Γ e true := by
    have h1 := sideGenus_add_card (Γ := Γ) (e := e) true
    rw [← Equiv.sum_comp νR] at h1
    simp only [hgR] at hgenR
    omega
  subst hS
  have hevL : evL = fun i c => νL.symm ⟨Γ.endVertex (μL i).1 c,
      linked_end (μL i).2.1 (μL i).2.2 c⟩ := funext fun i => funext fun c => by
    rw [Equiv.eq_symm_apply]
    refine Subtype.ext ?_
    rw [hνL]
    simp only [hμL]
    exact (d.fst.endVertex_edge i c).symm
  have hevR : evR = fun i c => νR.symm ⟨Γ.endVertex (μR i).1 c,
      linked_end (μR i).2.1 (μR i).2.2 c⟩ := funext fun i => funext fun c => by
    rw [Equiv.eq_symm_apply]
    refine Subtype.ext ?_
    rw [hνR]
    simp only [hμR]
    exact (d.snd.endVertex_edge i c).symm
  have hlvL : lvL = Fin.lastCases (motive := fun _ => Fin (Fintype.card (Side Γ e false)))
      (νL.symm ⟨Γ.endVertex e false, Relation.EqvGen.refl _⟩)
      (fun i => νL.symm ⟨Γ.legVertex ((sideLegs Γ e false).orderEmbOfFin rfl i),
        mem_sideLegs.1 (Finset.orderEmbOfFin_mem _ rfl i)⟩) := funext fun j => by
    have := d.fst.slotVertex_leg j
    rw [d.leg_fst] at this
    induction j using Fin.lastCases <;>
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, StableGraph.slotVertex,
        Sum.elim_inl, Sum.elim_inr] at this ⊢
      rw [Equiv.eq_symm_apply]
      exact Subtype.ext ((hνL _).trans this.symm)
  have hT := compl_sideLegs Γ e hs
  have hlvR : lvR = Fin.lastCases (motive := fun _ => Fin (Fintype.card (Side Γ e true)))
      (νR.symm ⟨Γ.endVertex e true, Relation.EqvGen.refl _⟩)
      (fun i => νR.symm ⟨Γ.legVertex ((sideLegs Γ e false)ᶜ.orderEmbOfFin rfl i),
        mem_sideLegs.1 (hT ▸ Finset.orderEmbOfFin_mem _ rfl i)⟩) := funext fun j => by
    have := d.snd.slotVertex_leg j
    rw [d.leg_snd] at this
    induction j using Fin.lastCases <;>
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, StableGraph.slotVertex,
        Sum.elim_inl, Sum.elim_inr] at this ⊢
      rw [Equiv.eq_symm_apply]
      exact Subtype.ext ((hνR _).trans this.symm)
  subst hgL hgR hevL hevR hlvL hlvR
  refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))))
  obtain ⟨fst, snd, hbv, hbe, hl, hr⟩ := d
  exact SepCut.mk.injEq .. |>.mpr ⟨Part.ext' (funext fun a => hνL a) (funext fun a => hμL a)
      hl.symm,
    Part.ext' (funext fun a => hνR a) (funext fun a => hμR a) hr.symm⟩

open scoped Classical in
/-- The cuts at a separating edge, weighted by their renumberings, count one. -/
theorem sum_sepCuts_eq_one [Fintype (SepCuts Γ e)] (hs : IsSeparating Γ e) :
    ∑ x : SepCuts Γ e, (1 : ℂ) / (x.2.1.numVertices.factorial * x.2.2.1.numVertices.factorial *
      x.2.1.numEdges.factorial * x.2.2.1.numEdges.factorial : ℕ) = 1 := by
  let E := Equiv.ofBijective _ (bijective_cutOfNumberings Γ e hs)
  rw [← Equiv.sum_comp E]
  refine Eq.trans (Finset.sum_congr rfl fun ν _ => show _ = (1 : ℂ) /
    ((Fintype.card (Side Γ e false)).factorial * (Fintype.card (Side Γ e true)).factorial *
      (Fintype.card (SideEdge Γ e false)).factorial *
        (Fintype.card (SideEdge Γ e true)).factorial : ℕ) from rfl) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_equiv (Fintype.equivFin _).symm, Fintype.card_equiv (Fintype.equivFin _).symm,
    Fintype.card_equiv (Fintype.equivFin _).symm, Fintype.card_equiv (Fintype.equivFin _).symm]
  simp only [Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  rw [mul_one_div, ← mul_assoc, div_self]
  simp [Nat.factorial_ne_zero]

end StableMappingClass.Recon.Cut
