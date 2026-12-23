/-
The vertices of a patterned complex with steady bridges and capped corners.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Curve
import Canon.Lemmas.NormalSurfaces.Knottedness.DiscLinks
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariants

/-!
# Vertices with steady bridges

When the bridges are steady and every corner of a cell is on a lake or a cap, a vertex of the
complex is one corner without glued region, two corners with one glued region each, or a cycle of
corners round one bridge.  So its link is a disc and it holds one point of the boundary.

## Main results

* `PatternedComplex.HasSteadyBridges.boundaryMate_eq_flip_glue_flip`.
* `PatternedComplex.HasSteadyBridges.hasSeparateCaps`.
* `PatternedComplex.HasSteadyBridges.hasRegularVertices`.
* `PatternedComplex.HasSteadyBridges.hasDiscLinks`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex} {d e : Fin C.size}

/-- Across an edge with both regions off the gluing the mate is the flipped dart. -/
theorem boundaryMate_eq_flip (hd : C.kind d ≠ .glued) (hf : C.kind (C.flip d) ≠ .glued) :
    C.boundaryMate d = C.flip d :=
  ((eq_or_eq_boundaryMate hd hf (Relation.EqvGen.rel _ _ (Or.inl rfl))).resolve_left
    (C.flip_ne d)).symm

/-- An edge at one glued region ends in the cell beyond it. -/
theorem boundaryMate_eq_flip_glue (hd : C.kind d ≠ .glued)
    (hf : C.kind (C.flip d) = .glued) (he : C.kind (C.flip (C.glue (C.flip d))) ≠ .glued) :
    C.boundaryMate d = C.flip (C.glue (C.flip d)) := by
  refine ((eq_or_eq_boundaryMate hd he ?_).resolve_left fun e => ?_).symm
  · exact Setoid.trans' _ (circleSetoid_left C.flip C.glue d)
      (Setoid.trans' _ (circleSetoid_right C.flip C.glue _) (circleSetoid_left C.flip C.glue _))
  · have h := congrArg C.flip e
    rw [C.flip_flip] at h
    exact (C.glue_ne_iff _).2 hf h

/-- Across an edge at a glued region the mate is found in the next cell. -/
theorem HasSteadyBridges.boundaryMate_eq_flip_glue_flip (hs : C.HasSteadyBridges)
    (hd : C.kind d ≠ .glued) (hf : C.kind (C.flip d) = .glued) :
    C.boundaryMate d = C.flip (C.glue (C.flip d)) :=
  boundaryMate_eq_flip_glue hd hf (by rwa [hs _ hf, C.flip_flip])

/-- **Caps are separate** when no lake meets a cap inside a cell. -/
theorem HasSteadyBridges.hasSeparateCaps (hs : C.HasSteadyBridges)
    (h : ∀ d, C.kind d = .lake → C.kind (C.flip d) ≠ .cap) : C.HasSeparateCaps := by
  intro d hd
  have hne : C.kind d ≠ .glued := by simp [hd]
  cases hf : C.kind (C.flip d) with
  | glued => rw [hs.boundaryMate_eq_flip_glue_flip hne hf, hs _ hf, C.flip_flip, hd]
  | lake => rw [boundaryMate_eq_flip hne (by simp [hf]), hf]
  | cap => exact absurd hf (h d hd)

/-- A corner has a region off the gluing. -/
theorem IsVertexCapped.exists_ne_glued (hc : C.IsVertexCapped) (d : Fin C.size) :
    ∃ a, C.rot.SameCycle d a ∧ C.kind a ≠ .glued := by
  rcases hc d with h | h | h
  exacts [⟨d, .refl _ _, h⟩, ⟨_, sameCycle_rot_iff.2 (.inr (.inl rfl)), h⟩,
    ⟨_, sameCycle_rot_iff.2 (.inr (.inr rfl)), h⟩]

/-- The flags of a tail at the darts of its corner off the gluing are of one point. -/
theorem circleSetoid_of_sameCycle_rot {a b : {d : Fin C.size // C.kind d ≠ .glued}}
    (h : C.rot.SameCycle a.1 b.1) : circleSetoid C.cornerPerm C.matePerm (a, false) (b, false) := by
  have step : ∀ x y : {d : Fin C.size // C.kind d ≠ .glued}, y.1 = C.rot x.1 →
      circleSetoid C.cornerPerm C.matePerm (x, false) (y, false) := by
    intro x y hy
    have hf : C.kind (C.flip x.1) ≠ .glued := by
      rw [← kind_rot, ← hy]
      exact y.2
    refine Setoid.trans' _ (Relation.EqvGen.rel _ (⟨C.flip x.1, hf⟩, true) (Or.inr ?_))
      (Relation.EqvGen.rel _ _ (Or.inl ?_))
    · exact Prod.ext (Subtype.ext (boundaryMate_eq_flip x.2 hf).symm) rfl
    · exact Prod.ext (Subtype.ext ((hy.trans (C.next_flip _).symm))) rfl
  rcases sameCycle_rot_iff.1 h with e | e | e
  · rw [Subtype.ext e]
  · exact step a b e
  · exact Setoid.symm' _ (step b a (by rw [e, C.rot_rot_rot]))

/-- A flag and the tail flag at its vertex. -/
theorem exists_tail_flag (φ : C.BoundaryFlag) : ∃ a : {d : Fin C.size // C.kind d ≠ .glued},
    a.1 = C.tailDart φ ∧ circleSetoid C.cornerPerm C.matePerm φ (a, false) := by
  obtain ⟨d, _ | _⟩ := φ
  · exact ⟨d, rfl, Setoid.refl' _ _⟩
  · exact ⟨⟨C.next d.1, (kind_next_ne_iff d.1).2 d.2⟩, rfl, Relation.EqvGen.rel _ _ (Or.inl rfl)⟩

/-- Across a glued region with both edges open a point of the boundary goes on. -/
theorem exists_point_next_glue (hd : C.kind d = .glued) (hf : C.kind (C.flip d) ≠ .glued)
    (hb : C.kind (C.flip (C.glue d)) ≠ .glued) :
    ∃ a b : {d : Fin C.size // C.kind d ≠ .glued},
      C.rot.SameCycle d a.1 ∧ C.rot.SameCycle (C.next (C.glue d)) b.1 ∧
        circleSetoid C.cornerPerm C.matePerm (a, false) (b, false) := by
  have hr : C.kind (C.rot d) ≠ .glued := (kind_rot d).trans_ne hf
  refine ⟨⟨_, hr⟩, ⟨_, hb⟩, sameCycle_rot_iff.2 (.inr (.inl rfl)),
    sameCycle_rot_iff.2 (.inr (.inr ?_)), ?_⟩
  · rw [next_apply, C.rot_rot_rot]
  · refine Setoid.trans' _ (Setoid.symm' _ (Relation.EqvGen.rel (⟨C.flip d, hf⟩, true) _
      (Or.inl ((show ((⟨_, hr⟩, false) : C.BoundaryFlag) = C.cornerPerm (⟨C.flip d, hf⟩, true) from
        Prod.ext (Subtype.ext (C.next_flip d).symm) rfl))))) ?_
    refine Relation.EqvGen.rel _ _ (Or.inr (Prod.ext (Subtype.ext ?_) rfl))
    refine (eq_or_eq_boundaryMate hf hb ?_).resolve_left fun e => ?_
    · exact Setoid.trans' _ (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))
        (Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
          (Relation.EqvGen.rel _ _ (Or.inl rfl)))
    · exact (C.glue_ne_iff d).2 hd (C.flip.injective e)

/-- With steady bridges and capped corners every glued region has open edges on one of the sides
where a point of the boundary passes it. -/
theorem HasSteadyBridges.exists_open_side (hs : C.HasSteadyBridges) (hc : C.IsVertexCapped)
    (hd : C.kind d = .glued) : ∃ x, (x = d ∨ x = C.next (C.glue d)) ∧
      C.kind (C.flip x) ≠ .glued ∧ C.kind (C.flip (C.glue x)) ≠ .glued := by
  by_cases hf : C.kind (C.flip d) = .glued
  · have hk : C.kind (C.next (C.glue d)) = .glued := kind_next_glue hd
    have hr : C.kind (C.rot (C.next (C.glue d))) ≠ .glued := by
      rcases hc (C.next (C.glue d)) with h | h | h
      · exact absurd hk h
      · exact h
      · refine absurd ?_ h
        rw [next_apply, C.rot_rot_rot, hs d hd, hf]
    have hf' := (kind_rot (C.next (C.glue d))).symm.trans_ne hr
    exact ⟨_, Or.inr rfl, hf', (hs _ hk).trans_ne hf'⟩
  · exact ⟨d, Or.inl rfl, hf, (hs d hd).trans_ne hf⟩

/-- **Capped corners with open sides at every glued region make every vertex one point of the
boundary.** -/
theorem IsVertexCapped.hasRegularVertices (hc : C.IsVertexCapped)
    (hopen : ∀ d, C.kind d = .glued → ∃ x, (x = d ∨ x = C.next (C.glue d)) ∧
      C.kind (C.flip x) ≠ .glued ∧ C.kind (C.flip (C.glue x)) ≠ .glued) :
    C.HasRegularVertices := by
  have hpoint : ∀ d, C.kind d = .glued → ∃ a b : {d : Fin C.size // C.kind d ≠ .glued},
      C.rot.SameCycle d a.1 ∧ C.rot.SameCycle (C.next (C.glue d)) b.1 ∧
        circleSetoid C.cornerPerm C.matePerm (a, false) (b, false) := by
    intro d hd
    obtain ⟨x, rfl | rfl, hf, hb⟩ := hopen d hd
    · exact exists_point_next_glue hd hf hb
    · obtain ⟨a, b, ha, hb, h⟩ := exists_point_next_glue (kind_next_glue hd) hf hb
      rw [next_glue_next_glue hd] at hb
      exact ⟨b, a, hb, ha, Setoid.symm' _ h⟩
  have key : ∀ {d e}, C.vertexSetoid d e → ∀ a b : {d : Fin C.size // C.kind d ≠ .glued},
      C.rot.SameCycle d a.1 → C.rot.SameCycle e b.1 →
        circleSetoid C.cornerPerm C.matePerm (a, false) (b, false) := fun h => by
    induction h with
    | rel x y hxy =>
      intro a b hxa hyb
      rcases hxy with rfl | ⟨hk, rfl⟩
      · exact circleSetoid_of_sameCycle_rot
          (hxa.symm.trans ((sameCycle_rot_iff.2 (.inr (.inl rfl))).trans hyb))
      · obtain ⟨a₀, b₀, ha₀, hb₀, h₀⟩ := hpoint _ hk
        exact Setoid.trans' _ (circleSetoid_of_sameCycle_rot (hxa.symm.trans ha₀))
          (Setoid.trans' _ h₀ (circleSetoid_of_sameCycle_rot (hb₀.symm.trans hyb)))
    | refl x => exact fun a b hxa hxb => circleSetoid_of_sameCycle_rot (hxa.symm.trans hxb)
    | symm _ _ _ ih => exact fun a b hxa hyb => Setoid.symm' _ (ih b a hyb hxa)
    | trans x y z _ _ ih ih' =>
      intro a b hxa hzb
      obtain ⟨m, hm, hmk⟩ := hc.exists_ne_glued y
      exact Setoid.trans' _ (ih a ⟨m, hmk⟩ hxa hm) (ih' ⟨m, hmk⟩ b hm hzb)
  intro φ ψ h
  obtain ⟨a, ha, hφ⟩ := exists_tail_flag φ
  obtain ⟨b, hb, hψ⟩ := exists_tail_flag ψ
  exact Setoid.trans' _ hφ (Setoid.trans' _ (key h a b (ha ▸ .refl _ _) (hb ▸ .refl _ _))
    (Setoid.symm' _ hψ))

/-- **With steady bridges and capped corners every vertex is one point of the boundary.** -/
theorem HasSteadyBridges.hasRegularVertices (hs : C.HasSteadyBridges) (hc : C.IsVertexCapped) :
    C.HasRegularVertices :=
  hc.hasRegularVertices fun _ hd => hs.exists_open_side hc hd

namespace SteadyLinks

variable (C)

/-- The dart is the only glued one at its corner. -/
def IsSingle (d : Fin C.size) : Prop :=
  C.kind d = .glued ∧ C.kind (C.rot d) ≠ .glued ∧ C.kind (C.rot (C.rot d)) ≠ .glued

/-- The darts off the gluing. -/
abbrev Free : Type := {d : Fin C.size // C.kind d ≠ .glued}

/-- Single darts before their mates. -/
abbrev Pair : Type := {d : Fin C.size // IsSingle C d ∧ d < C.next (C.glue d)}

/-- The bridge darts. -/
abbrev Bridge : Type := {d : Fin C.size // C.IsBridge d}

/-- The corners without glued region. -/
abbrev Lone : Type :=
  {q : Quotient (Perm.SameCycle.setoid C.rot) // ∀ d, ⟦d⟧ = q → C.kind d ≠ .glued}

/-- The ends of bridges. -/
abbrev BridgeEnd : Type :=
  Quotient (C.endSetoid.comap (Subtype.val : Bridge C → Fin C.size))

variable {C}

/-- A bridge is followed by a glued dart at its tail, and the third one is not glued. -/
theorem kinds_of_isBridge (hc : C.IsVertexCapped) (h : C.IsBridge d) :
    C.kind (C.rot d) = .glued ∧ C.kind (C.rot (C.rot d)) ≠ .glued := by
  have h' : C.kind (C.rot d) = .glued := (kind_rot d).trans h.2
  exact ⟨h', ((hc d).resolve_left (not_not.2 h.1)).resolve_left (not_not.2 h')⟩

/-- Over a steady bridge lies a bridge. -/
theorem isBridge_flip_glue (hs : C.HasSteadyBridges) (h : C.IsBridge d) :
    C.IsBridge (C.flip (C.glue d)) :=
  ⟨(hs d h.1).trans h.2, by rw [C.flip_flip, C.kind_glue, h.1]⟩

/-- The mate of a single dart is single. -/
theorem isSingle_next_glue (hs : C.HasSteadyBridges) (h : IsSingle C d) :
    IsSingle C (C.next (C.glue d)) := by
  have hk : C.kind (C.next (C.glue d)) = .glued := kind_next_glue h.1
  refine ⟨hk, fun h' => h.2.2 ?_, ?_⟩
  · rw [kind_rot] at h'
    have e := congrArg C.kind (flip_glue_next_glue h.1)
    rw [rot_inv_apply, hs _ hk, h'] at e
    exact e.symm
  · rw [next_apply, C.rot_rot_rot, hs d h.1, ← kind_rot]
    exact h.2.1

/-- A glued dart is single, a bridge, or follows a bridge, which is then across its mate. -/
theorem cases_of_glued (hs : C.HasSteadyBridges) (hd : C.kind d = .glued) :
    IsSingle C d ∨ C.IsBridge d ∨ (¬ C.IsBridge d ∧ C.IsBridge (C.rot (C.rot d)) ∧
      C.IsBridge (C.next (C.glue d)) ∧ C.flip (C.glue (C.next (C.glue d))) = C.rot (C.rot d)) := by
  by_cases h₂ : C.kind (C.rot d) = .glued
  · exact Or.inr (Or.inl ⟨hd, by rwa [← kind_rot]⟩)
  by_cases h₃ : C.kind (C.rot (C.rot d)) = .glued
  · have hk : C.kind (C.next (C.glue d)) = .glued := kind_next_glue hd
    have e : C.flip (C.glue (C.next (C.glue d))) = C.rot (C.rot d) :=
      (flip_glue_next_glue hd).trans (rot_inv_apply d)
    refine Or.inr (Or.inr ⟨fun hb => h₂ ((kind_rot d).trans hb.2),
      ⟨h₃, by rw [← kind_rot, C.rot_rot_rot]; exact hd⟩, ⟨hk, ?_⟩, e⟩)
    rw [← hs _ hk, e]
    exact h₃
  exact Or.inl ⟨hd, h₂, h₃⟩

/-- Ends of edges are ends of bridges or have one dart off the gluing. -/
theorem card_end (hs : C.HasSteadyBridges) :
    Nat.card (Quotient C.endSetoid) = Nat.card (Free C) + Nat.card (BridgeEnd C) := by
  classical
  let g : Fin C.size → Free C ⊕ BridgeEnd C := fun d =>
    if hd : C.kind d = .glued then
      if hb : C.kind (C.flip d) = .glued then Sum.inr ⟦⟨d, hd, hb⟩⟧
      else Sum.inl ⟨C.flip (C.glue d), (hs d hd).trans_ne hb⟩
    else Sum.inl ⟨d, hd⟩
  have hg : ∀ x y, C.endSetoid x y → g x = g y := fun x y h => by
    induction h with
    | rel a b hab =>
      obtain ⟨hk, rfl⟩ := hab
      by_cases hb : C.kind (C.flip a) = .glued
      · have hb' := isBridge_flip_glue hs ⟨hk, hb⟩
        simp only [g, dif_pos hk, dif_pos hb, dif_pos hb'.1, dif_pos hb'.2]
        exact congrArg Sum.inr (Quotient.sound (Relation.EqvGen.rel _ _ ⟨hk, rfl⟩))
      · have hb' : C.kind (C.flip (C.glue a)) ≠ .glued := (hs a hk).trans_ne hb
        simp only [g, dif_pos hk, dif_neg hb, dif_neg hb']
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  let G : Free C ⊕ BridgeEnd C → Quotient C.endSetoid :=
    Sum.elim (fun d => ⟦d.1⟧) (Quotient.lift (fun b => ⟦b.1⟧) fun a b h => Quotient.sound h)
  have left : ∀ d, G (g d) = ⟦d⟧ := fun d => by
    by_cases hd : C.kind d = .glued
    · by_cases hb : C.kind (C.flip d) = .glued
      · simp only [g, G, dif_pos hd, dif_pos hb]
        rfl
      · simp only [g, G, dif_pos hd, dif_neg hb]
        exact (Quotient.sound (Relation.EqvGen.rel _ _ ⟨hd, rfl⟩)).symm
    · simp only [g, G, dif_neg hd]
      rfl
  rw [← Nat.card_sum]
  refine Nat.card_congr ⟨Quotient.lift g hg, G, fun q => ?_, fun x => ?_⟩
  · induction q using Quotient.ind with
    | _ d => exact left d
  · rcases x with ⟨d, hd⟩ | q
    · simp [G, g, hd]
    · induction q using Quotient.ind with
      | _ b => simp [G, g, b.2.1, b.2.2]

/-- Corners of regions are free, pairs or at bridges. -/
theorem card_corner (hs : C.HasSteadyBridges) (hc : C.IsVertexCapped) :
    Nat.card (Quotient C.cornerSetoid) =
      Nat.card (Free C) + (Nat.card (Pair C) + Nat.card (Bridge C)) := by
  rw [← Nat.card_sum, ← Nat.card_sum]
  let G : Free C ⊕ (Pair C ⊕ Bridge C) → Fin C.size :=
    Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  have hinj : Function.Injective G := by
    rintro (⟨a, ha⟩ | ⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩ | ⟨b, hb⟩) (h : a = b) <;>
      subst h
    all_goals first
      | rfl
      | exact absurd hb.1.1 ha
      | exact absurd ha.1.1 hb
      | exact absurd hb.1 ha
      | exact absurd ha.1 hb
      | exact absurd ((kind_rot a).trans hb.2) ha.1.2.1
      | exact absurd ((kind_rot a).trans ha.2) hb.1.2.1
  have hmate : ∀ x, C.kind (G x) = .glued → ∀ y, G y ≠ C.next (C.glue (G x)) := by
    intro x hx y hy
    rcases x with ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨a, ha⟩
    · exact ha hx
    · rcases y with ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨b, hb⟩ <;> change b = C.next (C.glue a) at hy
      · exact hb (hy ▸ kind_next_glue ha.1.1)
      · have := hb.2
        rw [hy, next_glue_next_glue ha.1.1] at this
        exact absurd this (not_lt.2 ha.2.le)
      · exact (isSingle_next_glue hs ha.1).2.1 (hy ▸ (kinds_of_isBridge hc hb).1)
    · have h₂ : C.kind (C.rot (C.rot (C.next (C.glue a)))) = .glued := by
        rw [next_apply, C.rot_rot_rot, hs a ha.1, ha.2]
      rcases y with ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨b, hb⟩ <;> change b = C.next (C.glue a) at hy
      · exact hb (hy ▸ kind_next_glue ha.1)
      · exact hb.1.2.2 (hy ▸ h₂)
      · exact (kinds_of_isBridge hc hb).2 (hy ▸ h₂)
  refine (Nat.card_congr (Equiv.ofBijective (fun x => ⟦G x⟧) ⟨fun x y h => ?_, fun q => ?_⟩)).symm
  · rcases cornerSetoid_iff.1 (Quotient.exact h) with e | ⟨hk, e⟩
    · exact (hinj e).symm
    · exact absurd e (hmate x hk y)
  induction q using Quotient.ind with
  | _ d =>
    by_cases hd : C.kind d = .glued
    · rcases cases_of_glued hs hd with hS | hB | ⟨-, -, hB, -⟩
      · rcases lt_trichotomy d (C.next (C.glue d)) with hlt | heq | hlt
        · exact ⟨.inr (.inl ⟨d, hS, hlt⟩), rfl⟩
        · exact absurd heq.symm (next_glue_ne hd)
        · exact ⟨.inr (.inl ⟨_, isSingle_next_glue hs hS, by rwa [next_glue_next_glue hd]⟩),
            Quotient.sound (Setoid.symm' _ (cornerSetoid_iff.2 (.inr ⟨hd, rfl⟩)))⟩
      · exact ⟨.inr (.inr ⟨d, hB⟩), rfl⟩
      · exact ⟨.inr (.inr ⟨_, hB⟩),
          Quotient.sound (Setoid.symm' _ (cornerSetoid_iff.2 (.inr ⟨hd, rfl⟩)))⟩
    · exact ⟨.inl ⟨d, hd⟩, rfl⟩

/-- The corners: lone ones, both corners of pairs, and those at bridges. -/
def cornerOf : Lone C ⊕ ((Pair C ⊕ Pair C) ⊕ Bridge C) → Quotient (Perm.SameCycle.setoid C.rot) :=
  Sum.elim Subtype.val
    (Sum.elim (Sum.elim (fun d => ⟦d.1⟧) fun d => ⟦C.next (C.glue d.1)⟧) fun d => ⟦d.1⟧)

/-- Single darts at one corner are equal. -/
theorem eq_of_isSingle {a b : Fin C.size} (ha : IsSingle C a) (hb : C.kind b = .glued)
    (h : C.rot.SameCycle a b) : b = a := by
  rcases sameCycle_rot_iff.1 h with rfl | rfl | rfl
  exacts [rfl, absurd hb ha.2.1, absurd hb ha.2.2]

/-- Every corner is of one sort. -/
theorem bijective_cornerOf (hs : C.HasSteadyBridges) (hc : C.IsVertexCapped) :
    Function.Bijective (cornerOf (C := C)) := by
  refine ⟨?_, fun q => ?_⟩
  · have hbb : ∀ {a b : Fin C.size}, C.IsBridge a → C.IsBridge b → C.rot.SameCycle a b → b = a := by
      intro a b ha hb h
      rcases sameCycle_rot_iff.1 h with rfl | rfl | rfl
      · rfl
      · exact absurd (kinds_of_isBridge hc hb).1 (kinds_of_isBridge hc ha).2
      · exact absurd hb.1 (kinds_of_isBridge hc ha).2
    have hsb : ∀ {a b : Fin C.size}, IsSingle C a → C.IsBridge b → ¬ C.rot.SameCycle a b :=
      fun ha hb h => by
        obtain rfl := eq_of_isSingle ha hb.1 h
        exact ha.2.1 (kinds_of_isBridge hc hb).1
    have hmm : ∀ {a b : Pair C}, C.rot.SameCycle a.1 (C.next (C.glue b.1)) → False :=
      fun {a b} h => by
      have e := eq_of_isSingle a.2.1 (kind_next_glue b.2.1.1) h
      have := a.2.2
      rw [← e, next_glue_next_glue b.2.1.1] at this
      exact absurd this (not_lt.2 b.2.2.le)
    rintro (⟨p, hp⟩ | (a | a) | a) (⟨q, hq⟩ | (b | b) | b) h <;>
      simp only [cornerOf, Sum.elim_inl, Sum.elim_inr] at h
    all_goals first
      | exact congrArg Sum.inl (Subtype.ext h)
      | exact absurd b.2.1.1 (hp _ h.symm)
      | exact absurd (kind_next_glue b.2.1.1) (hp _ h.symm)
      | exact absurd b.2.1 (hp _ h.symm)
      | exact absurd a.2.1.1 (hq _ h)
      | exact absurd (kind_next_glue a.2.1.1) (hq _ h)
      | exact absurd a.2.1 (hq _ h)
      | skip
    · rw [Subtype.ext (eq_of_isSingle b.2.1 a.2.1.1 (Quotient.exact h.symm))]
    · exact (hmm (Quotient.exact h)).elim
    · exact (hsb a.2.1 b.2 (Quotient.exact h)).elim
    · exact (hmm (Quotient.exact h.symm)).elim
    · have e := eq_of_isSingle (isSingle_next_glue hs b.2.1) (kind_next_glue a.2.1.1)
        (Quotient.exact h.symm)
      rw [Subtype.ext (C.glue.injective (C.next.injective e))]
    · exact (hsb (isSingle_next_glue hs a.2.1) b.2 (Quotient.exact h)).elim
    · exact (hsb b.2.1 a.2 (Quotient.exact h.symm)).elim
    · exact (hsb (isSingle_next_glue hs b.2.1) a.2 (Quotient.exact h.symm)).elim
    · rw [Subtype.ext (hbb b.2 a.2 (Quotient.exact h.symm))]
  induction q using Quotient.ind with
  | _ d =>
    by_cases hA : ∀ x, (⟦x⟧ : Quotient (Perm.SameCycle.setoid C.rot)) = ⟦d⟧ → C.kind x ≠ .glued
    · exact ⟨.inl ⟨_, hA⟩, rfl⟩
    push Not at hA
    obtain ⟨x, hx, hk⟩ := hA
    rcases cases_of_glued hs hk with hS | hB | ⟨-, hB, -, -⟩
    · rcases lt_trichotomy x (C.next (C.glue x)) with hlt | heq | hlt
      · exact ⟨.inr (.inl (.inl ⟨x, hS, hlt⟩)), hx⟩
      · exact absurd heq.symm (next_glue_ne hk)
      · refine ⟨.inr (.inl (.inr ⟨_, isSingle_next_glue hs hS,
          by rwa [next_glue_next_glue hk]⟩)), ?_⟩
        simp only [cornerOf, Sum.elim_inl, Sum.elim_inr, next_glue_next_glue hk]
        exact hx
    · exact ⟨.inr (.inr ⟨x, hB⟩), hx⟩
    · exact ⟨.inr (.inr ⟨_, hB⟩),
        (Quotient.sound (Perm.SameCycle.symm (sameCycle_rot_iff.2 (.inr (.inr rfl))))).trans hx⟩

/-- The vertices: lone corners, pairs, and ends of bridges. -/
theorem card_vertex (hs : C.HasSteadyBridges) (hc : C.IsVertexCapped) :
    Nat.card (Quotient C.vertexSetoid) =
      Nat.card (Lone C) + (Nat.card (Pair C) + Nat.card (BridgeEnd C)) := by
  rw [← Nat.card_sum, ← Nat.card_sum]
  let e := Equiv.ofBijective cornerOf (bijective_cornerOf hs hc)
  let mkBr : Bridge C → BridgeEnd C := fun b => ⟦b⟧
  let c : Lone C ⊕ ((Pair C ⊕ Pair C) ⊕ Bridge C) → Lone C ⊕ (Pair C ⊕ BridgeEnd C) :=
    Sum.map id (Sum.map (Sum.elim id id) mkBr)
  let τ : Fin C.size → Lone C ⊕ (Pair C ⊕ BridgeEnd C) := fun d => c (e.symm ⟦d⟧)
  have hτx : ∀ x d, cornerOf x = ⟦d⟧ → τ d = c x := fun x d h => by
    simp only [τ]
    rw [← h]
    exact congrArg c (e.symm_apply_apply x)
  have hglue : ∀ d, C.kind d = .glued → τ (C.next (C.glue d)) = τ d := by
    intro d hd
    rcases cases_of_glued hs hd with hS | hB | ⟨-, hB, hB', he⟩
    · rcases lt_trichotomy d (C.next (C.glue d)) with hlt | heq | hlt
      · exact (hτx (.inr (.inl (.inr ⟨d, hS, hlt⟩))) (C.next (C.glue d)) rfl).trans
          (hτx (.inr (.inl (.inl ⟨d, hS, hlt⟩))) d rfl).symm
      · exact absurd heq.symm (next_glue_ne hd)
      · have hS' := isSingle_next_glue hs hS
        let p : Pair C := ⟨_, hS', by rwa [next_glue_next_glue hd]⟩
        refine (hτx (.inr (.inl (.inl p))) (C.next (C.glue d)) rfl).trans
          (hτx (.inr (.inl (.inr p))) d ?_).symm
        simp only [cornerOf, Sum.elim_inl, Sum.elim_inr, p, next_glue_next_glue hd]
    · have hB' := isBridge_flip_glue hs hB
      refine (hτx (.inr (.inr ⟨_, hB'⟩)) (C.next (C.glue d))
        (Quotient.sound (sameCycle_rot_iff.2 (.inr (.inl rfl))))).trans
          ((congrArg (fun q => Sum.inr (Sum.inr q)) ?_).trans
            (hτx (.inr (.inr ⟨d, hB⟩)) d rfl).symm)
      exact (Quotient.sound (Relation.EqvGen.rel _ _ ⟨hB.1, rfl⟩)).symm
    · refine (hτx (.inr (.inr ⟨_, hB'⟩)) (C.next (C.glue d)) rfl).trans
        ((congrArg (fun q => Sum.inr (Sum.inr q)) ?_).trans (hτx (.inr (.inr ⟨_, hB⟩)) d
          (Quotient.sound (Perm.SameCycle.symm (sameCycle_rot_iff.2 (.inr (.inr rfl)))))).symm)
      exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨hB'.1, he.symm⟩)
  have hτ : ∀ x y, C.vertexSetoid x y → τ x = τ y := fun x y h => by
    induction h with
    | rel a b hab =>
      rcases hab with rfl | ⟨hk, rfl⟩
      · simp only [τ]
        rw [show (⟦C.rot a⟧ : Quotient (Perm.SameCycle.setoid C.rot)) = ⟦a⟧ from
          (Quotient.sound (sameCycle_rot_iff.2 (.inr (.inl rfl)))).symm]
      · exact (hglue a hk).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hrot : ∀ {x y}, C.rot.SameCycle x y → C.vertexSetoid x y := fun {x y} h => by
    rcases sameCycle_rot_iff.1 h with rfl | rfl | rfl
    · exact Setoid.refl' _ _
    · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · exact Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
        (Relation.EqvGen.rel _ _ (Or.inl rfl))
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift τ hτ) ⟨fun p q h => ?_, fun y => ?_⟩)
  · induction p, q using Quotient.inductionOn₂ with
    | _ a b =>
      obtain ⟨x, hx⟩ := e.surjective ⟦a⟧
      obtain ⟨y, hy⟩ := e.surjective ⟦b⟧
      change τ a = τ b at h
      rw [hτx x a hx, hτx y b hy] at h
      let toV : Quotient (Perm.SameCycle.setoid C.rot) → Quotient C.vertexSetoid :=
        Quotient.map' id fun _ _ h => hrot h
      show toV ⟦a⟧ = toV ⟦b⟧
      rw [← hx, ← hy]
      have hpair : ∀ s : Pair C, C.vertexSetoid (C.next (C.glue s.1)) s.1 := fun s =>
        Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inr ⟨s.2.1.1, rfl⟩))
      rcases x with x | (x | x) | x <;> rcases y with y | (y | y) | y <;>
        simp only [c, mkBr, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, id_eq,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
      all_goals try subst h
      all_goals try rfl
      · exact Quotient.sound (Setoid.symm' _ (hpair x))
      · exact Quotient.sound (hpair x)
      · have hend : ∀ {u w}, C.endSetoid u w → C.vertexSetoid u w := fun h => by
          induction h with
          | rel u w huw =>
            obtain ⟨hk, rfl⟩ := huw
            exact Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inr ⟨hk, rfl⟩))
              (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))
          | refl => exact Setoid.refl' _ _
          | symm _ _ _ ih => exact Setoid.symm' _ ih
          | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
        exact Quotient.sound (hend (Quotient.exact (s := C.endSetoid.comap Subtype.val) h))
  rcases y with q | s | b
  · obtain ⟨q, hq⟩ := q
    induction q using Quotient.ind with
    | _ d => exact ⟨⟦d⟧, hτx (.inl ⟨_, hq⟩) d rfl⟩
  · exact ⟨⟦s.1⟧, hτx (.inr (.inl (.inl s))) s.1 rfl⟩
  · induction b using Quotient.ind with
    | _ b => exact ⟨⟦b.1⟧, hτx (.inr (.inr b)) b.1 rfl⟩

end SteadyLinks

open SteadyLinks in
/-- **With steady bridges and capped corners the links of the vertices are discs.** -/
theorem HasSteadyBridges.hasDiscLinks (hs : C.HasSteadyBridges) (hc : C.IsVertexCapped) :
    C.HasDiscLinks where
  exists_free d := by
    obtain ⟨a, hda, ha⟩ := hc.exists_ne_glued d
    refine ⟨a, ?_, ha⟩
    rcases sameCycle_rot_iff.1 hda with rfl | rfl | rfl
    · exact Setoid.refl' _ _
    · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · exact Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
        (Relation.EqvGen.rel _ _ (Or.inl rfl))
  card_eq := by
    rw [card_end hs, card_corner hs hc, card_vertex hs hc,
      ← Nat.card_congr (Equiv.ofBijective cornerOf (bijective_cornerOf hs hc)), Nat.card_sum,
      Nat.card_sum, Nat.card_sum]
    omega

end NormalSurfaces.Knottedness.PatternedComplex
