/-
Stable graphs grafted at a new edge.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphCut.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Grafting stable graphs

Two stable graphs with the sides of a split, or one with two more legs, are joined by a new edge
once the vertices and edges are given their places.  Every graph cut at an edge arises exactly
once in this way, so the graphs with given parts are counted by the places.

## Main results

* `card_sepCuts`, `card_loopCuts`: the number of cuts with given parts.
-/

noncomputable section

namespace StableMappingClass.Recon.Cut

open Function Finset

variable {g n : ℕ}

section Separating

variable (s : Split g n) (L : StableGraph s.genusFst (s.legs.card + 1))
  (R : StableGraph s.genusSnd (s.legsᶜ.card + 1))

/-- The places of the vertices and edges of two parts and of the new edge. -/
abbrev SepPlaces : Type :=
  (Fin L.numVertices ⊕ Fin R.numVertices ≃ Fin (L.numVertices + R.numVertices)) ×
    ((Fin L.numEdges ⊕ Fin R.numEdges) ⊕ Unit ≃ Fin (L.numEdges + R.numEdges + 1))

variable (p : SepPlaces s L R)

/-- The ends of the edges of a graft. -/
def sepEnds (i : Fin (L.numEdges + R.numEdges + 1)) (b : Bool) :
    Fin (L.numVertices + R.numVertices) :=
  Sum.elim (Sum.elim (fun k => p.1 (.inl (L.endVertex k b))) fun k => p.1 (.inr (R.endVertex k b)))
    (fun _ => p.1 (bif b then .inr (R.legVertex (Fin.last _)) else .inl (L.legVertex (Fin.last _))))
    (p.2.symm i)

/-- The vertices of the legs of a graft. -/
def sepLegs (j : Fin n) : Fin (L.numVertices + R.numVertices) :=
  p.1 (Sum.map (L.legVertex ∘ Fin.castSucc) (R.legVertex ∘ Fin.castSucc)
    ((Equiv.ofBijective s.label s.bijective_label).symm j))

/-- The ends of an edge of the first part. -/
theorem sepEnds_left (k : Fin L.numEdges) (b : Bool) :
    sepEnds s L R p (p.2 (.inl (.inl k))) b = p.1 (.inl (L.endVertex k b)) := by
  simp [sepEnds]

/-- The ends of an edge of the second part. -/
theorem sepEnds_right (k : Fin R.numEdges) (b : Bool) :
    sepEnds s L R p (p.2 (.inl (.inr k))) b = p.1 (.inr (R.endVertex k b)) := by
  simp [sepEnds]

/-- The vertex of a label is that of its part. -/
theorem sepLegs_label (a : Fin s.legs.card ⊕ Fin s.legsᶜ.card) :
    sepLegs s L R p (s.label a) =
      p.1 (Sum.map (L.legVertex ∘ Fin.castSucc) (R.legVertex ∘ Fin.castSucc) a) := by
  simp [sepLegs]

/-- The graph joined from two parts is connected. -/
theorem connected_sep (v w : Fin (L.numVertices + R.numVertices)) :
    Relation.EqvGen (Adjacent (sepEnds s L R p)) v w := by
  let r := Adjacent (sepEnds s L R p)
  have hl : ∀ a b, Relation.EqvGen r (p.1 (.inl a)) (p.1 (.inl b)) := fun a b => by
    refine eqvGen_map (fun a => p.1 (.inl a)) ?_ (L.connected a b)
    rintro a b ⟨i, rfl, rfl⟩
    exact Relation.EqvGen.rel _ _ ⟨p.2 (.inl (.inl i)), sepEnds_left .., sepEnds_left ..⟩
  have hr : ∀ a b, Relation.EqvGen r (p.1 (.inr a)) (p.1 (.inr b)) := fun a b => by
    refine eqvGen_map (fun a => p.1 (.inr a)) ?_ (R.connected a b)
    rintro a b ⟨i, rfl, rfl⟩
    exact Relation.EqvGen.rel _ _ ⟨p.2 (.inl (.inr i)), sepEnds_right .., sepEnds_right ..⟩
  have hc : Relation.EqvGen r (p.1 (.inl (L.legVertex (Fin.last _))))
      (p.1 (.inr (R.legVertex (Fin.last _)))) :=
    Relation.EqvGen.rel _ _ ⟨p.2 (.inr ()), by simp [sepEnds], by simp [sepEnds]⟩
  have key : ∀ a, Relation.EqvGen r (p.1 a) (p.1 (.inl (L.legVertex (Fin.last _)))) := by
    rintro (a | a)
    · exact hl _ _
    · exact Relation.EqvGen.trans _ _ _ (hr a _) (Relation.EqvGen.symm _ _ hc)
  obtain ⟨a, rfl⟩ := p.1.surjective v
  obtain ⟨b, rfl⟩ := p.1.surjective w
  exact Relation.EqvGen.trans _ _ _ (key a) (Relation.EqvGen.symm _ _ (key b))

/-- The **graft** of the two parts. -/
def sepGraft : StableGraph g n :=
  ofIncidence (L.numVertices + R.numVertices) (L.numEdges + R.numEdges + 1)
    (fun v => Sum.elim L.genus R.genus (p.1.symm v)) (sepEnds s L R p) (sepLegs s L R p)
    (Nat.lt_add_right _ L.numVertices_pos) (connected_sep s L R p)
    (by
      have hsum := Equiv.sum_comp p.1.symm (Sum.elim L.genus R.genus)
      have h1 := L.genus_eq
      have h2 := R.genus_eq
      have h3 := s.genus_eq
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hsum
      rw [hsum]
      omega)
    (by
      have hbij := bijective_sepSlot s.bijective_label p.2.bijective
      intro v
      obtain ⟨a, rfl⟩ := p.1.surjective v
      have h := card_fibre_eq hbij p.1.injective
        (pA := Sum.map L.slotVertex R.slotVertex)
        (pB := Sum.elim (sepLegs s L R p) fun x : Fin (L.numEdges + R.numEdges + 1) × Bool =>
          sepEnds s L R p x.1 x.2) (by
          rintro ((j | ⟨k, b⟩) | (j | ⟨k, b⟩))
          · induction j using Fin.lastCases <;>
              simp [StableGraph.slotVertex, sepEnds, sepLegs_label]
          · simp [StableGraph.slotVertex, sepEnds_left]
          · induction j using Fin.lastCases <;>
              simp [StableGraph.slotVertex, sepEnds, sepLegs_label]
          · simp [StableGraph.slotVertex, sepEnds_right]) a
      rw [← h, Equiv.symm_apply_apply]
      rcases a with a | a
      · have := L.two_lt_valence a
        rw [valence_eq_card] at this
        exact this.trans_le (le_of_eq (congrArg _ (card_fibre_inl ..).symm))
      · have := R.two_lt_valence a
        rw [valence_eq_card] at this
        exact this.trans_le (le_of_eq (congrArg _ (card_fibre_inr ..).symm)))

/-- The graft with its new edge and its cut there. -/
def sepGraftCut : Σ Γ : StableGraph g n, Σ e : Fin Γ.numEdges, SepCut Γ e s L R :=
  ⟨sepGraft s L R p, p.2 (.inr ()),
    { fst :=
        { vertex := fun v => p.1 (.inl v)
          edge := fun i => p.2 (.inl (.inl i))
          leg := Fin.lastCases (Sum.inr (p.2 (.inr ()), false))
            fun i => Sum.inl (s.label (.inl i))
          genus_vertex := fun v => by simp [sepGraft]
          endVertex_edge := fun i b => sepEnds_left s L R p i b
          slotVertex_leg := fun j => by
            induction j using Fin.lastCases <;>
              simp [sepGraft, StableGraph.slotVertex, sepEnds, sepLegs_label] <;> rfl }
      snd :=
        { vertex := fun v => p.1 (.inr v)
          edge := fun i => p.2 (.inl (.inr i))
          leg := Fin.lastCases (Sum.inr (p.2 (.inr ()), true))
            fun i => Sum.inl (s.label (.inr i))
          genus_vertex := fun v => by simp [sepGraft]
          endVertex_edge := fun i b => sepEnds_right s L R p i b
          slotVertex_leg := fun j => by
            induction j using Fin.lastCases <;>
              simp [sepGraft, StableGraph.slotVertex, sepEnds, sepLegs_label] <;> rfl }
      bijective_vertex := by
        have h : (Sum.elim (fun v => p.1 (.inl v)) fun v => p.1 (.inr v)) = ⇑p.1 :=
          funext fun a => by cases a <;> rfl
        exact h.symm ▸ p.1.bijective
      bijective_edge := by
        have h : (Sum.elim (Sum.elim (fun i => p.2 (.inl (.inl i))) fun i => p.2 (.inl (.inr i)))
            fun _ : Unit => p.2 (.inr ())) = ⇑p.2 :=
          funext fun a => by rcases a with (a | a) | a <;> rfl
        exact h.symm ▸ p.2.bijective
      leg_fst := rfl
      leg_snd := rfl }⟩

/-- Joining two parts gives every cut with these parts exactly once. -/
theorem bijective_sepGraftCut : Bijective (sepGraftCut s L R) := by
  refine ⟨fun p q h => ?_, ?_⟩
  · have hv := congrArg (fun x : Σ Γ : StableGraph g n, Σ e : Fin Γ.numEdges, SepCut Γ e s L R =>
      fun a => ((Sum.elim x.2.2.fst.vertex x.2.2.snd.vertex a : Fin x.1.numVertices) : ℕ)) h
    have he := congrArg (fun x : Σ Γ : StableGraph g n, Σ e : Fin Γ.numEdges, SepCut Γ e s L R =>
      fun a => ((Sum.elim (Sum.elim x.2.2.fst.edge x.2.2.snd.edge) (fun _ : Unit => x.2.1) a :
        Fin x.1.numEdges) : ℕ)) h
    refine Prod.ext (Equiv.ext fun a => Fin.ext ?_) (Equiv.ext fun a => Fin.ext ?_)
    · have := congrFun hv a
      cases a <;> exact this
    · have := congrFun he a
      rcases a with (a | a) | a <;> exact this
  · rintro ⟨Γ, e, d⟩
    have hV := Fintype.card_of_bijective d.bijective_vertex
    have hE := Fintype.card_of_bijective d.bijective_edge
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hV hE
    obtain ⟨V, E, genus, ev, lv, hpos, hconn, hgen, hst⟩ := Γ
    dsimp only at hV hE
    subst hV hE
    obtain ⟨fst, snd, hbv, hbe, hl, hr⟩ := d
    refine ⟨(Equiv.ofBijective _ hbv, Equiv.ofBijective _ hbe), ?_⟩
    set p : SepPlaces s L R := (Equiv.ofBijective _ hbv, Equiv.ofBijective _ hbe) with hp
    have hpv : ∀ a, p.1 a = Sum.elim fst.vertex snd.vertex a := fun _ => rfl
    have hpe : ∀ a, p.2 a = Sum.elim (Sum.elim fst.edge snd.edge) (fun _ => e) a := fun _ => rfl
    have hgenus : genus = fun v => Sum.elim L.genus R.genus (p.1.symm v) := funext fun v => by
      obtain ⟨a, rfl⟩ := p.1.surjective v
      rw [Equiv.symm_apply_apply, hpv]
      rcases a with a | a
      · exact fst.genus_vertex a
      · exact snd.genus_vertex a
    have hev : ev = sepEnds s L R p := funext fun i => funext fun b => by
      obtain ⟨(a | a) | ⟨⟩, rfl⟩ := p.2.surjective i
      · rw [sepEnds_left, hpv, hpe]
        exact fst.endVertex_edge a b
      · rw [sepEnds_right, hpv, hpe]
        exact snd.endVertex_edge a b
      · rw [sepEnds, Equiv.symm_apply_apply, Sum.elim_inr, hpv, hpe, Sum.elim_inr]
        cases b
        · have := fst.slotVertex_leg (Fin.last _)
          rw [hl] at this
          simpa [StableGraph.slotVertex] using this
        · have := snd.slotVertex_leg (Fin.last _)
          rw [hr] at this
          simpa [StableGraph.slotVertex] using this
    have hlv : lv = sepLegs s L R p := funext fun j => by
      obtain ⟨a, rfl⟩ := s.bijective_label.2 j
      rw [sepLegs_label, hpv]
      rcases a with a | a
      · have := fst.slotVertex_leg a.castSucc
        rw [hl] at this
        simpa [StableGraph.slotVertex] using this
      · have := snd.slotVertex_leg a.castSucc
        rw [hr] at this
        simpa [StableGraph.slotVertex] using this
    clear_value p
    subst hgenus hev hlv
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext (hpe (.inr ())) ?_))
    have he : p.2 (.inr ()) = e := hpe (.inr ())
    subst he
    have hfst : (sepGraftCut s L R p).2.2.fst = fst :=
      Part.ext' (funext fun v => hpv (.inl v)) (funext fun i => hpe (.inl (.inl i))) hl.symm
    have hsnd : (sepGraftCut s L R p).2.2.snd = snd :=
      Part.ext' (funext fun v => hpv (.inr v)) (funext fun i => hpe (.inl (.inr i))) hr.symm
    subst hfst hsnd
    exact HEq.rfl

/-- The cuts with given parts are as many as the places. -/
theorem card_sepCuts :
    Nat.card (Σ Γ : StableGraph g n, Σ e : Fin Γ.numEdges, SepCut Γ e s L R) =
      (L.numVertices + R.numVertices).factorial * (L.numEdges + R.numEdges + 1).factorial := by
  rw [← Nat.card_eq_of_bijective _ (bijective_sepGraftCut s L R), Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_equiv finSumFinEquiv,
    Fintype.card_equiv ((Equiv.sumCongr finSumFinEquiv (Equiv.equivPUnit (Fin 1)).symm).trans
      finSumFinEquiv)]
  simp

end Separating

section NonSeparating

variable (x : {g' : Fin g // (g' : ℕ) + 1 = g}) (L : StableGraph (x.1 : ℕ) (n + 2))

/-- The places of the vertices and edges of one part and of the new edge. -/
abbrev LoopPlaces : Type :=
  Equiv.Perm (Fin L.numVertices) × (Fin L.numEdges ⊕ Unit ≃ Fin (L.numEdges + 1))

variable (p : LoopPlaces x L)

/-- The ends of the edges of the graft of one part. -/
def loopEnds (i : Fin (L.numEdges + 1)) (b : Bool) : Fin L.numVertices :=
  p.1 (Sum.elim (fun k => L.endVertex k b)
    (fun _ => L.legVertex (bif b then Fin.last (n + 1) else (Fin.last n).castSucc)) (p.2.symm i))

/-- The ends of an edge of the part. -/
theorem loopEnds_inl (k : Fin L.numEdges) (b : Bool) :
    loopEnds x L p (p.2 (.inl k)) b = p.1 (L.endVertex k b) := by
  simp [loopEnds]

/-- The **graft** of one part to itself at its last two legs. -/
def loopGraft : StableGraph g n :=
  ofIncidence L.numVertices (L.numEdges + 1) (fun v => L.genus (p.1.symm v)) (loopEnds x L p)
    (fun j => p.1 (L.legVertex j.castSucc.castSucc)) L.numVertices_pos
    (fun v w => by
      obtain ⟨a, rfl⟩ := p.1.surjective v
      obtain ⟨b, rfl⟩ := p.1.surjective w
      refine eqvGen_map p.1 ?_ (L.connected a b)
      rintro a b ⟨i, rfl, rfl⟩
      exact Relation.EqvGen.rel _ _ ⟨p.2 (.inl i), loopEnds_inl .., loopEnds_inl ..⟩)
    (by
      have hsum := Equiv.sum_comp p.1.symm L.genus
      have h1 := L.genus_eq
      have h3 := x.2
      rw [hsum]
      omega)
    (by
      intro v
      obtain ⟨a, rfl⟩ := p.1.surjective v
      have h := card_fibre_eq (bijective_loopSlot (n := n) p.2.bijective) p.1.injective
        (pA := L.slotVertex)
        (pB := Sum.elim (fun j => p.1 (L.legVertex j.castSucc.castSucc))
          fun y : Fin (L.numEdges + 1) × Bool => loopEnds x L p y.1 y.2) (by
          rintro (j | ⟨k, b⟩)
          · induction j using Fin.lastCases with
            | last => simp [StableGraph.slotVertex, loopEnds]
            | cast j => induction j using Fin.lastCases <;>
                simp [StableGraph.slotVertex, loopEnds]
          · simp [StableGraph.slotVertex, loopEnds_inl]) a
      rw [← h, Equiv.symm_apply_apply, ← valence_eq_card]
      exact L.two_lt_valence a)

/-- The graft of one part with its new edge and its cut there. -/
def loopGraftCut : Σ Γ : StableGraph g n, Σ e : Fin Γ.numEdges, LoopCut Γ e x L :=
  ⟨loopGraft x L p, p.2 (.inr ()),
    { part :=
        { vertex := p.1
          edge := fun i => p.2 (.inl i)
          leg := Fin.lastCases (Sum.inr (p.2 (.inr ()), true))
            (Fin.lastCases (Sum.inr (p.2 (.inr ()), false)) Sum.inl)
          genus_vertex := fun v => by simp [loopGraft]
          endVertex_edge := fun i b => loopEnds_inl x L p i b
          slotVertex_leg := fun j => by
            induction j using Fin.lastCases with
            | last => simp [loopGraft, StableGraph.slotVertex, loopEnds]; rfl
            | cast j => induction j using Fin.lastCases <;>
                simp [loopGraft, StableGraph.slotVertex, loopEnds] <;> rfl }
      bijective_vertex := p.1.bijective
      bijective_edge := by
        have h : (Sum.elim (fun i => p.2 (.inl i)) fun _ : Unit => p.2 (.inr ())) = ⇑p.2 :=
          funext fun a => by rcases a with a | a <;> rfl
        exact h.symm ▸ p.2.bijective
      leg_eq := rfl }⟩

/-- Joining two legs gives every cut with this part exactly once. -/
theorem bijective_loopGraftCut : Bijective (loopGraftCut x L) := by
  refine ⟨fun p q h => ?_, ?_⟩
  · have hv := congrArg (fun y : Σ Γ : StableGraph g n, Σ e : Fin Γ.numEdges, LoopCut Γ e x L =>
      fun a => ((y.2.2.part.vertex a : Fin y.1.numVertices) : ℕ)) h
    have he := congrArg (fun y : Σ Γ : StableGraph g n, Σ e : Fin Γ.numEdges, LoopCut Γ e x L =>
      fun a => ((Sum.elim y.2.2.part.edge (fun _ : Unit => y.2.1) a : Fin y.1.numEdges) : ℕ)) h
    refine Prod.ext (Equiv.ext fun a => Fin.ext (congrFun hv a)) (Equiv.ext fun a => Fin.ext ?_)
    have := congrFun he a
    rcases a with a | a <;> exact this
  · rintro ⟨Γ, e, d⟩
    have hV := Fintype.card_of_bijective d.bijective_vertex
    have hE := Fintype.card_of_bijective d.bijective_edge
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hV hE
    obtain ⟨V, E, genus, ev, lv, hpos, hconn, hgen, hst⟩ := Γ
    dsimp only at hV hE
    subst hV hE
    obtain ⟨part, hbv, hbe, hl⟩ := d
    refine ⟨(Equiv.ofBijective _ hbv, Equiv.ofBijective _ hbe), ?_⟩
    set p : LoopPlaces x L := (Equiv.ofBijective _ hbv, Equiv.ofBijective _ hbe) with hp
    have hpv : ∀ a, p.1 a = part.vertex a := fun _ => rfl
    have hpe : ∀ a, p.2 a = Sum.elim part.edge (fun _ => e) a := fun _ => rfl
    have hgenus : genus = fun v => L.genus (p.1.symm v) := funext fun v => by
      obtain ⟨a, rfl⟩ := p.1.surjective v
      rw [Equiv.symm_apply_apply, hpv]
      exact part.genus_vertex a
    have hev : ev = loopEnds x L p := funext fun i => funext fun b => by
      obtain ⟨a | ⟨⟩, rfl⟩ := p.2.surjective i
      · rw [loopEnds_inl, hpv, hpe]
        exact part.endVertex_edge a b
      · rw [loopEnds, Equiv.symm_apply_apply, Sum.elim_inr, hpv, hpe, Sum.elim_inr]
        cases b
        · have := part.slotVertex_leg (Fin.last n).castSucc
          rw [hl] at this
          simpa [StableGraph.slotVertex] using this
        · have := part.slotVertex_leg (Fin.last (n + 1))
          rw [hl] at this
          simpa [StableGraph.slotVertex] using this
    have hlv : lv = fun j => p.1 (L.legVertex j.castSucc.castSucc) := funext fun j => by
      have := part.slotVertex_leg j.castSucc.castSucc
      rw [hl] at this
      simpa [StableGraph.slotVertex, hpv] using this
    clear_value p
    subst hgenus hev hlv
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext (hpe (.inr ())) ?_))
    have he : p.2 (.inr ()) = e := hpe (.inr ())
    subst he
    have hpart : (loopGraftCut x L p).2.2.part = part :=
      Part.ext' (funext fun v => hpv v) (funext fun i => hpe (.inl i)) hl.symm
    subst hpart
    exact HEq.rfl

/-- The non-separating cuts with a given part are as many as the places. -/
theorem card_loopCuts :
    Nat.card (Σ Γ : StableGraph g n, Σ e : Fin Γ.numEdges, LoopCut Γ e x L) =
      L.numVertices.factorial * (L.numEdges + 1).factorial := by
  rw [← Nat.card_eq_of_bijective _ (bijective_loopGraftCut x L), Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_equiv ((Equiv.sumCongr (Equiv.refl _) (Equiv.equivPUnit (Fin 1)).symm).trans
      finSumFinEquiv)]
  simp

end NonSeparating

end StableMappingClass.Recon.Cut
