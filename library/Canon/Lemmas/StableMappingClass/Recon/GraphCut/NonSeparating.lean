/-
The cuts of a stable graph at a non-separating edge.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphCut.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Cuts at a non-separating edge

Cutting a non-separating edge leaves one graph, determined up to the numbering of its vertices and
edges.

## Main results

* `sum_loopCuts_eq_one`: the cuts at a non-separating edge, each counted with the inverse number
  of renumberings of its part, count one.
-/

noncomputable section

namespace StableMappingClass.Recon.Cut

open Function Finset

variable {g n : ℕ} (Γ : StableGraph g n) (e : Fin Γ.numEdges)

/-- The numberings of the vertices and of the edges other than `e`. -/
abbrev RestNumberings : Type :=
  Equiv.Perm (Fin Γ.numVertices) ×
    (Fin (Fintype.card {i : Fin Γ.numEdges // i ≠ e}) ≃ {i : Fin Γ.numEdges // i ≠ e})

/-- All non-separating cuts at the edge. -/
abbrev LoopCuts : Type :=
  Σ (x : {g' : Fin g // (g' : ℕ) + 1 = g}) (L : StableGraph (x.1 : ℕ) (n + 2)), LoopCut Γ e x L

variable {Γ e}

/-- All vertices stay linked without a non-separating edge. -/
theorem connected_rest (hns : ¬ IsSeparating Γ e) (v w : Fin Γ.numVertices) : Linked Γ e v w := by
  have hft : Linked Γ e (Γ.endVertex e false) (Γ.endVertex e true) := not_not.1 hns
  have h : ∀ u, Linked Γ e (Γ.endVertex e false) u := fun u =>
    (linked_or_linked Γ e u).elim id fun h => Relation.EqvGen.trans _ _ _ hft h
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h v)) (h w)

/-- One edge is cut. -/
theorem card_rest : Fintype.card {i : Fin Γ.numEdges // i ≠ e} + 1 = Γ.numEdges := by
  have h := e.pos
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  omega

/-- A graph with a non-separating edge has positive genus. -/
theorem one_le_genus (hns : ¬ IsSeparating Γ e) : 1 ≤ g := by
  have : Nonempty (Fin Γ.numVertices) := ⟨Γ.endVertex e false⟩
  have h1 := card_vertices_le _ (connected_rest hns)
  have h2 := Γ.genus_eq
  have h3 := card_rest (Γ := Γ) (e := e)
  rw [Fintype.card_fin] at h1
  omega

/-- The vertices of the legs left by the cut. -/
def restLegs (ν : RestNumberings Γ e) : Fin (n + 2) → Fin Γ.numVertices :=
  Fin.lastCases (ν.1.symm (Γ.endVertex e true))
    (Fin.lastCases (ν.1.symm (Γ.endVertex e false)) fun j => ν.1.symm (Γ.legVertex j))

/-- The slots left by the cut go to those of the graph. -/
theorem slotVertex_loopSlot (ν : RestNumberings Γ e)
    (a : Fin (n + 2) ⊕ Fin (Fintype.card {i : Fin Γ.numEdges // i ≠ e}) × Bool) :
    Γ.slotVertex (Sum.elim (Fin.lastCases (Sum.inr (e, true))
        (Fin.lastCases (Sum.inr (e, false)) Sum.inl)) (fun x => Sum.inr ((ν.2 x.1).1, x.2)) a) =
      ν.1 (Sum.elim (restLegs ν) (fun x => ν.1.symm (Γ.endVertex (ν.2 x.1).1 x.2)) a) := by
  rcases a with j | ⟨k, c⟩
  · induction j using Fin.lastCases with
    | last => simp [restLegs, StableGraph.slotVertex]
    | cast j => induction j using Fin.lastCases <;> simp [restLegs, StableGraph.slotVertex]
  · simp [StableGraph.slotVertex]

/-- The numbering of the other edges is a bijection. -/
theorem bijective_restEdge (ν : RestNumberings Γ e) :
    Bijective (Sum.elim (fun i => (ν.2 i).1) fun _ : Unit => e) := by
  refine ⟨?_, fun i => ?_⟩
  · rintro (a | a) (c | c) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg _ (ν.2.injective (Subtype.ext h))
    · exact absurd h (ν.2 a).2
    · exact absurd h.symm (ν.2 c).2
    · rfl
  · by_cases hi : i = e
    · exact ⟨.inr (), hi.symm⟩
    · obtain ⟨a, ha⟩ := ν.2.surjective ⟨i, hi⟩
      exact ⟨.inl a, congrArg Subtype.val ha⟩

variable (Γ e)

/-- The genus left by the cut. -/
def restGenus (hns : ¬ IsSeparating Γ e) : {g' : Fin g // (g' : ℕ) + 1 = g} :=
  ⟨⟨g - 1, by have := one_le_genus hns; omega⟩, by have := one_le_genus hns; simp; omega⟩

/-- The graph left by the cut, with given numberings. -/
def restGraph (hns : ¬ IsSeparating Γ e) (ν : RestNumberings Γ e) :
    StableGraph ((restGenus Γ e hns).1 : ℕ) (n + 2) :=
  ofIncidence Γ.numVertices (Fintype.card {i : Fin Γ.numEdges // i ≠ e})
    (fun v => Γ.genus (ν.1 v)) (fun i c => ν.1.symm (Γ.endVertex (ν.2 i).1 c)) (restLegs ν)
    Γ.numVertices_pos
    (fun v w => by
      have h := eqvGen_map ν.1.symm (t := Adjacent fun i c => ν.1.symm (Γ.endVertex (ν.2 i).1 c))
        ?_ (connected_rest hns (ν.1 v) (ν.1 w))
      · simpa using h
      rintro a c ⟨i, rfl, rfl⟩
      obtain ⟨k, rfl⟩ := ν.2.surjective i
      exact Relation.EqvGen.rel _ _ ⟨k, rfl, rfl⟩)
    (by
      have h1 := Γ.genus_eq
      have h2 := card_rest (Γ := Γ) (e := e)
      have h3 := (restGenus Γ e hns).2
      rw [Equiv.sum_comp ν.1 Γ.genus]
      omega)
    (fun v => by
      have h := Γ.two_lt_valence (ν.1 v)
      rw [valence_eq_card] at h
      refine h.trans_le (le_of_eq (congrArg _ ?_))
      exact (card_fibre_eq (bijective_loopSlot (n := n) (bijective_restEdge ν)) ν.1.injective
        (slotVertex_loopSlot ν) v).symm)

/-- The cut with given numberings. -/
def loopCutOfNumberings (hns : ¬ IsSeparating Γ e) (ν : RestNumberings Γ e) : LoopCuts Γ e :=
  ⟨restGenus Γ e hns, restGraph Γ e hns ν,
    { part :=
        { vertex := ν.1
          edge := fun i => (ν.2 i).1
          leg := Fin.lastCases (motive := fun _ => Γ.Slot) (Sum.inr (e, true))
            (Fin.lastCases (motive := fun _ => Γ.Slot) (Sum.inr (e, false)) Sum.inl)
          genus_vertex := fun _ => rfl
          endVertex_edge := fun _ _ => (ν.1.apply_symm_apply _).symm
          slotVertex_leg := fun j => slotVertex_loopSlot ν (.inl j) }
      bijective_vertex := ν.1.bijective
      bijective_edge := bijective_restEdge ν
      leg_eq := rfl }⟩

/-- The numberings of the rest give every cut exactly once. -/
theorem bijective_loopCutOfNumberings (hns : ¬ IsSeparating Γ e) :
    Bijective (loopCutOfNumberings Γ e hns) := by
  refine ⟨fun ν ν' h => ?_, ?_⟩
  · have h1 := congrArg (fun x : LoopCuts Γ e => List.ofFn x.2.2.part.vertex) h
    have h2 := congrArg (fun x : LoopCuts Γ e => List.ofFn x.2.2.part.edge) h
    replace h1 : (ν.1 : Fin Γ.numVertices → Fin Γ.numVertices) = ν'.1 := List.ofFn_injective h1
    replace h2 : (fun a => (ν.2 a).1) = fun a => (ν'.2 a).1 := List.ofFn_injective h2
    exact Prod.ext (Equiv.ext (congrFun h1)) (Equiv.ext fun a => Subtype.ext (congrFun h2 a))
  rintro ⟨x, L, d⟩
  obtain rfl : x = restGenus Γ e hns := Subtype.ext (Fin.ext (by
    have := x.2
    simp [restGenus]
    omega))
  let μ : Fin L.numEdges ≃ {i : Fin Γ.numEdges // i ≠ e} := Equiv.ofBijective
    (fun a => ⟨d.part.edge a,
      fun h => Sum.inl_ne_inr (d.bijective_edge.1 (a₁ := .inl a) (a₂ := .inr ()) h)⟩)
    ⟨fun a c h => Sum.inl.inj (d.bijective_edge.1 (congrArg Subtype.val h)), fun i => by
      obtain ⟨a | a, ha⟩ := d.bijective_edge.2 i.1
      · exact ⟨a, Subtype.ext ha⟩
      · exact absurd ha.symm i.2⟩
  let ν : Fin L.numVertices ≃ Fin Γ.numVertices := Equiv.ofBijective _ d.bijective_vertex
  obtain ⟨V, E, gL, evL, lvL, hposL, hconnL, hgenL, hstL⟩ := L
  obtain rfl : V = Γ.numVertices := by simpa using Fintype.card_congr ν
  obtain rfl : E = Fintype.card {i : Fin Γ.numEdges // i ≠ e} := by
    simpa using Fintype.card_congr μ
  have hν : ∀ a, ν a = d.part.vertex a := fun _ => rfl
  have hμ : ∀ a, (μ a).1 = d.part.edge a := fun _ => rfl
  clear_value ν μ
  dsimp only at ν μ hν hμ
  refine ⟨(ν, μ), ?_⟩
  have hg : gL = fun v => Γ.genus (ν v) := funext fun a => by
    rw [hν]; exact (d.part.genus_vertex a).symm
  have hev : evL = fun i c => ν.symm (Γ.endVertex (μ i).1 c) := funext fun i => funext fun c => by
    rw [Equiv.eq_symm_apply, hν, hμ]
    exact (d.part.endVertex_edge i c).symm
  have hlv : lvL = restLegs (ν, μ) := funext fun j => by
    have := d.part.slotVertex_leg j
    rw [d.leg_eq] at this
    induction j using Fin.lastCases with
    | last =>
      simp [StableGraph.slotVertex] at this
      simp [restLegs, Equiv.eq_symm_apply, hν, this]
    | cast j =>
      induction j using Fin.lastCases <;>
      · simp [StableGraph.slotVertex] at this
        simp [restLegs, Equiv.eq_symm_apply, hν, this]
  subst hg hev hlv
  refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
  obtain ⟨part, hbv, hbe, hl⟩ := d
  exact LoopCut.mk.injEq .. |>.mpr (Part.ext' (funext fun a => hν a) (funext fun a => hμ a) hl.symm)

/-- The cuts at a non-separating edge, weighted by their renumberings, count one. -/
theorem sum_loopCuts_eq_one [Fintype (LoopCuts Γ e)] (hns : ¬ IsSeparating Γ e) :
    ∑ x : LoopCuts Γ e,
      (1 : ℂ) / (x.2.1.numVertices.factorial * x.2.1.numEdges.factorial : ℕ) = 1 := by
  let E := Equiv.ofBijective _ (bijective_loopCutOfNumberings Γ e hns)
  rw [← Equiv.sum_comp E]
  refine Eq.trans (Finset.sum_congr rfl fun ν _ => show _ = (1 : ℂ) /
    (Γ.numVertices.factorial *
      (Fintype.card {i : Fin Γ.numEdges // i ≠ e}).factorial : ℕ) from rfl) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_equiv (Fintype.equivFin _).symm]
  simp only [Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  rw [mul_one_div, div_self]
  simp [Nat.factorial_ne_zero]

end StableMappingClass.Recon.Cut
