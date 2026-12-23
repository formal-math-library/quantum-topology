import Canon.Lemmas.WFoam.CongParity
import Canon.Lemmas.WFoam.UnwenRelations

/-!
# Orientable foams that are equal by relations of w-tangled foams

Proposition 4.22 of Bar-Natan and Dancso, for sequences of relations, as in its proof: two
diagrams without wens on a skeleton in which every component has a tangle end, joined by a
sequence of the relations of w-tangled foams, are congruent as orientable w-tangled foams. A
potential that vanishes at the tangle ends is carried along the sequence; on such a skeleton it
vanishes everywhere on a diagram without wens.

## Main definitions

* `WFoamB.Diagram.IsAnchored`: every component has a tangle end.

## Main results

* `WFoamB.Cong.of_wenStep`, `WFoamB.Cong.of_eqvGen_wRel`.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type} {a b : Diagram Bool}

/-- Every component of the skeleton has a tangle end: there is no closed component, and every
end is joined to a tangle end by a path of edges. -/
def IsAnchored (d : Diagram σ) : Prop :=
  d.loops = [] ∧ ∀ ε ∈ d.skeletonEnds, ∃ i, d.Conn (End.tangle i) ε.root

/-- A potential gives an end the parity of the point of the skeleton at which it lies. -/
theorem IsPotential.root {d : Diagram σ} {p : End → Bool} (hp : IsPotential p d) (ε : End) :
    p ε.root = p ε := by
  induction ε using End.cases' with
  | tangle i => rfl
  | leg v l => exact (hp.leg v l).symm
  | cap k => rfl

/-- A potential changes along a path as many times as the path has wens. -/
theorem IsPotential.walk {d : Diagram σ} {p : End → Bool} (hp : IsPotential p d) {x y : End}
    {q : Bool} (h : d.Walk x y q) : p y = (p x != q) := by
  induction h with
  | nil a => simp
  | @fwd s hs c q _ ih =>
    rw [ih, hp.root, hp.root, hp.edge _ hs]
    cases p s.1 <;> cases p s.2.2 <;> cases q <;> rfl
  | @bwd s hs c q _ ih =>
    rw [ih, hp.root, hp.root, hp.edge _ hs]
    cases p s.1 <;> cases p s.2.2 <;> cases q <;> rfl

/-- The constant potential of a diagram without wens. -/
theorem isPotential_false {d : Diagram σ} (hw : Mark.wen ∉ d.marks) :
    IsPotential (fun _ => false) d :=
  ⟨fun _ _ => rfl, fun s hs => by
    have h : wenCount s.2.1 = 0 :=
      List.count_eq_zero.2 fun h => hw (mem_marks_of_mem_strand hs h)
    simp [h]⟩

/-- A diagram without wens is itself with the wens left out. -/
theorem unwen_eq_self {p : End → Bool} (hl : a.loops = []) (hw : Mark.wen ∉ a.marks)
    (hp : ∀ ε ∈ a.skeletonEnds, p ε = false) (hd : a.Valid) : a.unwen p = a := by
  have hflag : ∀ z, a.markFlag p z = false := fun z => by
    rw [markFlag, List.any_eq_false]
    intro s hs
    have h1 : p s.1 = false :=
      hp _ (hd.1.subset (List.mem_flatMap.2 ⟨s, hs, List.mem_cons_self⟩))
    have h2 : wenParityTo s.2.1 z = false := by
      have : wenCount (s.2.1.takeWhile fun y => decide (y ≠ z)) = 0 :=
        List.count_eq_zero.2 fun h =>
          hw (mem_marks_of_mem_strand hs ((List.takeWhile_sublist _).subset h))
      rw [wenParityTo, this]
      rfl
    simp [h1, h2]
  refine ext_of_loops rfl ?_ rfl ?_ (loops_unwen hl p) hl ?_
  · rw [vertices_unwen]
    refine List.ext_getElem (length_twistTypes _ _) fun i h1 h2 => ?_
    rw [getElem_twistTypes _ _ h2, hp _ (mem_skeletonEnds_leg h2 0), Bool.bne_false]
  · rw [strands_unwen]
    conv_rhs => rw [← List.map_id a.strands]
    refine List.map_congr_left fun s hs => Prod.ext rfl (Prod.ext ?_ rfl)
    change s.2.1.flatMap Mark.dropWen = s.2.1
    rw [flatMap_dropWen]
    exact List.filter_eq_self.2 fun x hx =>
      decide_eq_true fun e => hw (e ▸ mem_marks_of_mem_strand hs hx)
  · rw [chords_unwen]
    simp only [hflag, Bool.bne_false]
    exact List.zipIdx_map_fst 0 a.chords

/-- Connection of ends depends only on which ends the edges join. -/
theorem Conn.of_ends {σ τ : Type} {d : Diagram σ} {d' : Diagram τ}
    (h : ∀ s ∈ d.strands, ∃ t ∈ d'.strands, t.1 = s.1 ∧ t.2.2 = s.2.2) {x y : End}
    (hc : d.Conn x y) : d'.Conn x y := by
  obtain ⟨q, hc⟩ := hc
  induction hc with
  | nil a => exact ⟨false, Walk.nil a⟩
  | fwd hs _ ih =>
    obtain ⟨t, ht, h1, h2⟩ := h _ hs
    obtain ⟨r, hr⟩ := ih
    exact ⟨_, h1 ▸ Walk.fwd ht (h2.symm ▸ hr)⟩
  | bwd hs _ ih =>
    obtain ⟨t, ht, h1, h2⟩ := h _ hs
    obtain ⟨r, hr⟩ := ih
    exact ⟨_, h2 ▸ Walk.bwd ht (h1.symm ▸ hr)⟩

/-- Along a sequence of relations of w-tangled foams the closed components stay absent and
potentials are carried. -/
theorem wenStep_of_eqvGen (h : Relation.EqvGen WRel a b) :
    (a.loops = [] ↔ b.loops = []) ∧ (a.loops = [] → WenStep a b ∧ WenStep b a) := by
  induction h with
  | rel x y h =>
    exact ⟨by rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, h.length_loops],
      h.wenStep⟩
  | refl x =>
    have : WenStep x x := fun p hp => ⟨p, hp, fun _ => rfl, Cong.refl _ _ _⟩
    exact ⟨Iff.rfl, fun _ => ⟨this, this⟩⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun hy => (ih.2 (ih.1.2 hy)).symm⟩
  | trans x y z _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun hx => ?_⟩
    have comp : ∀ {u v w : Diagram Bool}, WenStep u v → WenStep v w → WenStep u w := by
      intro u v w h₁ h₂ p hp
      obtain ⟨q, hq, e1, c1⟩ := h₁ p hp
      obtain ⟨r, hr, e2, c2⟩ := h₂ q hq
      exact ⟨r, hr, fun i => (e2 i).trans (e1 i), c1.trans _ _ c2⟩
    have h₁ := ih.2 hx
    have h₂ := ih'.2 (ih.1.1 hx)
    exact ⟨comp h₁.1 h₂.1, comp h₂.2 h₁.2⟩

end Diagram

/-- Congruent diagrams without wens from one step: the potential that vanishes at the tangle
ends vanishes on a skeleton in which every component has a tangle end. -/
theorem Cong.of_wenStep {a b : Diagram Bool} (ha : a.Valid) (hb : b.Valid)
    (haw : Mark.wen ∉ a.marks) (hbw : Mark.wen ∉ b.marks) (hanc : a.IsAnchored)
    (hpar : ParityEq a b) (hlb : b.loops = []) (hstep : WenStep a b) :
    Cong ORel ofoamAux a b := by
  obtain ⟨q, hq, ht, hc⟩ := hstep (fun _ => false) (isPotential_false haw)
  have hperm : a.edgeParities.Perm b.edgeParities := hpar.2.2.2
  have hends : ∀ s ∈ a.strands, ∃ t ∈ b.strands, t.1 = s.1 ∧ t.2.2 = s.2.2 := by
    intro s hs
    obtain ⟨t, ht, e⟩ := List.mem_map.1 (hperm.subset
      (List.mem_map.2 ⟨s, hs, rfl⟩ : _ ∈ a.edgeParities))
    exact ⟨t, ht, congrArg (fun k : End × Bool × End => k.1) e,
      congrArg (fun k : End × Bool × End => k.2.2) e⟩
  have hq0 : ∀ ε ∈ b.skeletonEnds, q ε = false := by
    intro ε hε
    obtain ⟨t, ht', hte⟩ : ∃ t ∈ b.strands, t.1 = ε ∨ t.2.2 = ε := by
      obtain ⟨t, ht', hm⟩ := List.mem_flatMap.1 (hb.1.symm.subset hε)
      exact ⟨t, ht', by simpa [eq_comm] using hm⟩
    obtain ⟨s, hs, e⟩ := List.mem_map.1 (hperm.symm.subset
      (List.mem_map.2 ⟨t, ht', rfl⟩ : _ ∈ b.edgeParities))
    have hεa : ε ∈ a.skeletonEnds := ha.1.subset (List.mem_flatMap.2 ⟨s, hs, by
      have e1 : s.1 = t.1 := congrArg (fun k : End × Bool × End => k.1) e
      have e2 : s.2.2 = t.2.2 := congrArg (fun k : End × Bool × End => k.2.2) e
      rcases hte with h | h
      · simp [e1, h]
      · simp [e2, h]⟩)
    obtain ⟨i, hi⟩ := hanc.2 ε hεa
    obtain ⟨r, hr⟩ := Conn.of_ends hends hi
    have := hq.walk hr
    rw [hq.root, ht i] at this
    have hr0 : r = false := by
      have h0 := (isPotential_false hbw).walk hr
      simpa using h0.symm
    rw [this, hr0]
    rfl
  rwa [unwen_eq_self hanc.1 haw (fun _ _ => rfl) ha,
    unwen_eq_self hlb hbw hq0 hb] at hc


/-- **Proposition 4.22** (Bar-Natan and Dancso), for sequences of relations as in its proof:
two valid diagrams without wens that are joined by a sequence of relations of w-tangled foams,
on a skeleton in which every component has a tangle end, are congruent as orientable w-tangled
foams. -/
theorem Cong.of_eqvGen_wRel {a b : Diagram Bool} (ha : a.Valid) (hb : b.Valid)
    (haw : Mark.wen ∉ a.marks) (hbw : Mark.wen ∉ b.marks) (hanc : a.IsAnchored)
    (h : Relation.EqvGen WRel a b) : Cong ORel ofoamAux a b := by
  obtain ⟨hl, hstep⟩ := Diagram.wenStep_of_eqvGen h
  have hpar : ParityEq a b := by
    have hcnt : ∀ {x y : Diagram Bool}, Relation.EqvGen WRel x y → ParityEq x y := fun e =>
      Relation.EqvGen.rec (fun _ _ e => e.parityEq) (fun _ => ParityEq.refl _)
        (fun _ _ _ ih => ih.symm) (fun _ _ _ _ _ ih ih' => ih.trans ih') e
    exact hcnt h
  exact Cong.of_wenStep ha hb haw hbw hanc hpar (hl.1 hanc.1) (hstep hanc.1).1

end WFoamB
