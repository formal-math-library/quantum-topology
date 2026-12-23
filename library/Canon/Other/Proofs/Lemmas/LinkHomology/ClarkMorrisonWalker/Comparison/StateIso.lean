import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.AlexanderNumbering
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.ColouredIso
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.ColouredReduction
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.ColouredStack
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.PairJoins
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.PairRemoval
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StateCircles

/-!
# Circles of a state and its disoriented smoothing

A numbering that rises across each mark has its greatest value on the same side of the two marks
of an interval, so a pair of marks can be capped; at last a coloured cylinder is left. So if
`ω ^ 2 = -1` the circles of each state are isomorphic, up to a unit, to its disoriented smoothing
by coloured surfaces of Euler characteristic zero. Without marks the first surface is the
coloured cylinder.

## Main results

* `ClarkMorrisonWalker.IsColouredIso.exists_unit_comp`;
* `ClarkMorrisonWalker.exists_isColouredIso_state`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan Sum DisorientedSurface Function

variable {S : DisorientedSmoothing} {R : Type} [CommRing R] {ω : Rˣ}
  {rels : Set (DisorientedPicture R)}

/-- A spanned surface from circles to themselves, coloured false, that joins each to itself and has
Euler characteristic zero is a unit times the identity. -/
theorem exists_unit_ofSurface_eq_id [IsEmpty S.Mark] (hω : (ω : R) ^ 2 = -1)
    (hrels : dottedNeckRelations R ω ⊆ rels) {f : DisorientedSurface S S} (hf : f.IsUndotted)
    (hsp : f.Spans) (hc : f.IsColouredBy (fun _ => false) fun _ => false)
    (hlab : ∀ a b, f.IsLabelledBy a b ↔ a = b) (hχ : f.eulerChar = 0) :
    ∃ u : Rˣ, (DisorientedLocalCob.ofSurface f :
      (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of S) =
      (u : R) • 𝟙 _ := by
  have hid := isHomeomorphic_plainSurface_id S
  have hu : (Cobordism.id (Smoothing.ofCircles S.Circle)).IsUndotted := by
    intro p hp
    simp only [Cobordism.id_components, Cobordism.idComponents, Multiset.mem_add,
      Multiset.mem_map] at hp
    rcases hp with ⟨k, -, rfl⟩ | ⟨i, -, rfl⟩ <;> rfl
  obtain ⟨u, e⟩ := exists_unit_ofSurface_eq_plainSurface hω hrels hf hsp hc
    (g := Cobordism.id (Smoothing.ofCircles S.Circle)) (fun p hp => by
      simp only [Cobordism.id_components, Cobordism.idComponents, Multiset.mem_add,
        Multiset.mem_map] at hp
      rcases hp with ⟨k, -, rfl⟩ | ⟨i, -, rfl⟩
      · refine ⟨Finset.insert_nonempty _ _, rfl, ?_⟩
        show (0 : ℤ) = 2 - (({inl k, inr (inl k)} :
          Finset (Atom (Smoothing.ofCircles S.Circle) (Smoothing.ofCircles S.Circle))).card : ℤ)
        rw [Finset.card_pair (by simp)]
        rfl
      · exact i.elim0)
    (fun a b => (hlab a b).trans (isLabelledBy_refl_iff.symm.trans
      ((⟨fun h => hid.symm.isLabelledBy h, fun h => hid.isLabelledBy h⟩ :
        (DisorientedSurface.refl S).IsLabelledBy a b ↔ _).trans isLabelledBy_plainSurface_iff)))
    (by rw [hχ, ← eulerChar_plainSurface (S := S) (T := S) hu, hid.eulerChar_eq, eulerChar_refl])
  exact ⟨u, e.trans (congrArg ((u : R) • ·)
    ((ofSurface_congr hid).trans ((CategoryTheory.Quotient.functor _).map_id _)))⟩

section IsColouredIso

variable {X : Type} [Fintype X] [DecidableEq X] {π : S.Circle ⊕ S.Mark → X}
  {c : S.Circle ⊕ S.Mark × Bool → Bool}
  {P : DisorientedSurface (DisorientedSmoothing.ofCircles X) S}
  {Q : DisorientedSurface S (DisorientedSmoothing.ofCircles X)}

/-- Going to the diagram and back is a unit times the identity. -/
theorem IsColouredIso.exists_unit_comp (h : IsColouredIso π c P Q) (hπ : Surjective π)
    (hω : (ω : R) ^ 2 = -1) (hrels : dottedNeckRelations R ω ⊆ rels) :
    ∃ u : Rˣ, (DisorientedLocalCob.ofSurface P : (DisorientedLocalCob.of _ :
        DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of S) ≫ DisorientedLocalCob.ofSurface Q =
      (u : R) • 𝟙 _ := by
  rw [DisorientedLocalCob.ofSurface_comp]
  refine exists_unit_ofSurface_eq_id hω hrels (h.isUndotted_hom.stack h.isUndotted_inv)
    ((spans_stack_iff h.spans_hom h.spans_inv).2 fun b hb _ =>
      funext fun x => (h.isLabelledBy_hom_iff _ b).1 hb x)
    (h.isColouredBy_hom.stack h.isColouredBy_inv) (fun a d => ?_) ?_
  · rw [isLabelledBy_stack_iff]
    constructor
    · rintro ⟨b, hb, hd⟩
      funext x
      rcases x with x | x
      · obtain ⟨y, rfl⟩ := hπ x
        exact ((h.isLabelledBy_hom_iff a b).1 hb y).symm.trans
          ((h.isLabelledBy_inv_iff d b).1 hd y)
      · exact x.elim
    · rintro rfl
      exact ⟨fun x => a (inl (π x)), (h.isLabelledBy_hom_iff _ _).2 fun _ => rfl,
        (h.isLabelledBy_inv_iff _ _).2 fun _ => rfl⟩
  · rw [eulerChar_stack, h.eulerChar_hom, h.eulerChar_inv]
    rfl

end IsColouredIso

namespace MarkPair

variable (p : MarkPair S)

/-- What is constant on intervals and alike on the outer sides of a pair is constant on the
intervals after removing it. -/
theorem map_next {γ : Type} {f : S.Mark × Bool → γ} (hf : ∀ y, f (S.interval y) = f y)
    (hout : f (p.mark false, !p.side) = f (p.mark true, !p.side)) {y : S.Mark × Bool}
    (hy : ∀ w, y.1 ≠ p.mark w) : f (p.next y) = f y := by
  unfold next
  split_ifs with h₁ h₂
  · rw [hf, hout, ← interval_eq_outer hy h₁, hf]
  · rw [hf, ← hout, ← interval_eq_outer hy h₂, hf]
  · exact hf y

end MarkPair

/-- A coloured diagram with a numbering that rises across marks is isomorphic to the classes of
its circles and marks, up to a unit, by the coloured cylinder if there are no marks. -/
theorem exists_isColouredIso (hω : (ω : R) ^ 2 = -1) (hrels : dottedNeckRelations R ω ⊆ rels)
    {X : Type} [Fintype X] [DecidableEq X] (π : S.Circle ⊕ S.Mark → X)
    (c : S.Circle ⊕ S.Mark × Bool → Bool) (α : S.Mark × Bool → ℤ) (hπ : Surjective π)
    (hπint : ∀ y, π (inr (S.interval y).1) = π (inr y.1))
    (hfib : ∀ d : S.Circle ⊕ S.Mark → Bool, (∀ y, d (inr (S.interval y).1) = d (inr y.1)) →
      ∀ x x', π x = π x' → d x = d x')
    (hcint : ∀ y, c (inr (S.interval y)) = c (inr y))
    (hcmark : ∀ m, c (inr (m, false)) = !c (inr (m, true)))
    (hαint : ∀ y, α (S.interval y) = α y) (hαmark : ∀ m, α (m, false) = α (m, true) + 1) :
    ∃ P Q, IsColouredIso π c P Q ∧
      (∀ [IsEmpty S.Mark] (e : S.Circle ≃ X), (∀ s, e s = π (inl s)) →
        P = colourCylinder e fun s => c (inl s)) ∧
      ∃ v : Rˣ, (DisorientedLocalCob.ofSurface Q : (DisorientedLocalCob.of S :
          DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of _) ≫
        DisorientedLocalCob.ofSurface P = (v : R) • 𝟙 _ := by
  induction hn : Fintype.card S.Mark using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  subst hn
  rcases isEmpty_or_nonempty S.Mark with hemp | hne
  · have hbij : Bijective fun s => π (inl s) := by
      refine ⟨fun s s' h => ?_, fun x => ?_⟩
      · have := hfib (fun z => decide (z = inl s)) (fun y => isEmptyElim y.1) _ _ h
        simpa [eq_comm] using this
      · obtain ⟨s | m, rfl⟩ := hπ x
        exacts [⟨s, rfl⟩, isEmptyElim m]
    let e : S.Circle ≃ X := Equiv.ofBijective _ hbij
    let col : S.Circle → Bool := fun s => c (inl s)
    have hc : c = Sum.elim col fun x => isEmptyElim x :=
      funext fun x => x.rec (fun _ => rfl) fun y => isEmptyElim y.1
    have h : IsColouredIso π c (colourCylinder e col) (colourCylinder e col).reverse := by
      have hlab : ∀ a b, (colourCylinder e col).IsLabelledBy a b ↔ ∀ x, b x = a (inl (π x)) :=
        fun a b => (isLabelledBy_colourCylinder_iff e col).trans ⟨fun h x => x.rec h
          fun m => isEmptyElim m, fun h s => h (inl s)⟩
      have hcol : (colourCylinder e col).IsColouredBy (fun _ => false) c :=
        hc ▸ isColouredBy_colourCylinder e col
      refine ⟨isUndotted_colourCylinder e col, fun q hq => ?_, eulerChar_colourCylinder e col, ?_,
        spans_colourCylinder e col, (spans_colourCylinder e col).reverse, hcol, hcol.reverse, hlab,
        fun a b => isLabelledBy_reverse_iff.trans (hlab a b)⟩
      · obtain ⟨q, hq', rfl⟩ := Multiset.mem_map.1 hq
        exact (isUndotted_colourCylinder e col q hq' :)
      · rw [← eulerChar_colourCylinder e col]
        simp [DisorientedSurface.eulerChar, DisorientedSurface.reverse, Function.comp_def]
    refine ⟨_, _, h, fun e' he' => ?_, ?_⟩
    · rw [show e' = e from Equiv.ext he']
    rw [DisorientedLocalCob.ofSurface_comp]
    have hlab : ∀ a b, ((colourCylinder e col).reverse.stack
        (colourCylinder e col)).IsLabelledBy a b ↔ a = b := fun a b => by
      rw [isLabelledBy_stack_iff]
      constructor
      · rintro ⟨d, hd, hd'⟩
        funext x
        rw [(h.isLabelledBy_inv_iff _ _).1 hd x, (h.isLabelledBy_hom_iff _ _).1 hd' x]
      · rintro rfl
        refine ⟨Sum.elim (fun x => a (inl (e.symm x))) Empty.elim, ?_, ?_⟩
        all_goals
          first | refine (h.isLabelledBy_inv_iff _ _).2 fun x => ?_
                | refine (h.isLabelledBy_hom_iff _ _).2 fun x => ?_
          rcases x with s | m
          · exact congrArg (fun t => a (inl t)) (e.symm_apply_apply s).symm
          · exact isEmptyElim m
    have hxor := (h.isColouredBy_inv.stack h.isColouredBy_hom).xor
      ((hlab (Sum.elim col fun m => isEmptyElim m) _).2 rfl)
    have hzero : (fun x : S.Circle ⊕ S.Mark × Bool =>
        c x ^^ Sum.elim col (fun m => isEmptyElim m) (x.map id Prod.fst)) = fun _ => false := by
      funext x
      rcases x with s | m
      · exact Bool.xor_self _
      · exact isEmptyElim m.1
    rw [hzero] at hxor
    refine exists_unit_ofSurface_eq_id hω hrels (h.isUndotted_inv.stack h.isUndotted_hom)
      ((spans_stack_iff h.spans_inv h.spans_hom).2 fun b hb _ => funext fun x => ?_) hxor hlab ?_
    · rcases x with x | x
      · obtain ⟨y, rfl⟩ := hπ x
        exact ((h.isLabelledBy_inv_iff b _).1 hb y).symm
      · exact x.elim
    · rw [eulerChar_stack, h.eulerChar_hom, h.eulerChar_inv]
      rfl
  · obtain ⟨⟨m, s⟩, hmax⟩ := Finite.exists_max α
    obtain rfl : s = false := by
      cases s
      · rfl
      · have := hmax (m, false)
        rw [hαmark] at this
        omega
    obtain ⟨m', hm'⟩ : ∃ m', S.interval (m, false) = (m', false) := by
      refine ⟨(S.interval (m, false)).1, Prod.ext rfl ?_⟩
      cases hs : (S.interval (m, false)).2
      · rfl
      · have h₁ := hαint (m, false)
        rw [show S.interval (m, false) = ((S.interval (m, false)).1, true) from Prod.ext rfl hs]
          at h₁
        have h₂ := hmax ((S.interval (m, false)).1, false)
        rw [hαmark] at h₂
        omega
    obtain ⟨p, hside, -, -⟩ := MarkPair.exists_eq hm'
    have hπmark : π (inr (p.mark false)) = π (inr (p.mark true)) := by
      have := hπint (p.mark true, p.side)
      rwa [p.interval_mark] at this
    have hcout : c (inr (p.mark false, !p.side)) = c (inr (p.mark true, !p.side)) := by
      have := hcint (p.mark true, p.side)
      rw [p.interval_mark] at this
      rw [hside, Bool.not_false]
      rw [hside, hcmark, hcmark] at this
      simpa using this
    have hαout : α (p.mark false, !p.side) = α (p.mark true, !p.side) := by
      have := hαint (p.mark true, p.side)
      rw [p.interval_mark] at this
      rw [hside, Bool.not_false]
      rw [hside, Bool.not_true, hαmark, hαmark] at this
      omega
    let π' : p.removed.Circle ⊕ p.Rest → X := Sum.elim
      (Sum.elim (fun k => π (inl k)) fun _ => π (inr (p.mark true))) fun x => π (inr x.1)
    have hπ' : ∀ x, π' (p.removedCell x) = π x := by
      rintro (k | x)
      · rfl
      by_cases hx : ∀ w, x ≠ p.mark w
      · rw [p.removedCell_rest ⟨x, hx⟩]
        rfl
      obtain ⟨w, rfl⟩ := not_forall_not.1 hx
      have hw : π (inr (p.mark w)) = π (inr (p.mark true)) := by
        cases w <;> first | exact hπmark | rfl
      rw [p.removedCell_mark, hw]
      split_ifs with hl
      · rfl
      · exact hπint (p.mark true, !p.side)
    let c' : p.removed.Circle ⊕ p.Rest × Bool → Bool := Sum.elim (Sum.elim (fun k => c (inl k))
      fun _ => c (inr (p.mark true, !p.side))) fun y => c (inr (y.1.1, y.2))
    have hlt : Fintype.card p.Rest < Fintype.card S.Mark :=
      Fintype.card_subtype_lt (x := p.mark true) fun h => h true rfl
    obtain ⟨P', Q', h', -, v, hv⟩ := ih _ hlt (S := p.removed) π' c' (fun y => α (y.1.1, y.2))
      (fun x => (hπ x).elim fun z hz => ⟨p.removedCell z, (hπ' z).trans hz⟩)
      (fun y => p.map_next (f := fun y => π (inr y.1)) hπint hπmark (y := (y.1.1, y.2)) y.1.2)
      (fun d hd x x' hxx => by
        obtain ⟨z, rfl⟩ := p.removedCell_surjective x
        obtain ⟨z', rfl⟩ := p.removedCell_surjective x'
        rw [hπ', hπ'] at hxx
        exact hfib (d ∘ p.removedCell) (p.label_interval_of_removed hd) z z' hxx)
      (fun y => p.map_next (f := fun y => c (inr y)) hcint hcout (y := (y.1.1, y.2)) y.1.2)
      (fun x => hcmark x.1)
      (fun y => p.map_next (f := α) hαint hαout (y := (y.1.1, y.2)) y.1.2)
      (fun x => hαmark x.1) rfl
    have hcap : p.capPair.IsColouredBy c c' := p.isColouredBy_capPair hcint hcmark
    have hcup : ∀ {a b}, p.cupPair.IsLabelledBy b a ↔ p.capPair.IsLabelledBy a b :=
      fun {a b} => isLabelledBy_reverse_iff
    refine ⟨P'.stack p.cupPair, p.capPair.stack Q', ?_, fun e _ => (hne.elim isEmptyElim :), ?_⟩
    · refine ⟨h'.isUndotted_hom.stack p.isUndotted_cupPair,
        p.isUndotted_capPair.stack h'.isUndotted_inv, ?_, ?_,
        (spans_stack_iff h'.spans_hom p.spans_capPair.reverse).2 fun b hb _ =>
          funext ((h'.isLabelledBy_hom_iff _ b).1 hb),
        (spans_stack_iff p.spans_capPair h'.spans_inv).2 fun b _ hb =>
          funext ((h'.isLabelledBy_inv_iff _ b).1 hb),
        h'.isColouredBy_hom.stack hcap.reverse, hcap.stack h'.isColouredBy_inv,
        fun a d => ?_, fun a d => ?_⟩
      · rw [eulerChar_stack, h'.eulerChar_hom, p.eulerChar_cupPair]
        rfl
      · rw [eulerChar_stack, h'.eulerChar_inv, p.eulerChar_capPair]
        rfl
      all_goals rw [isLabelledBy_stack_iff]; constructor
      · rintro ⟨b, hb, hd⟩ x
        rw [← ((p.isLabelledBy_capPair_iff).1 (hcup.1 hd)).2, (h'.isLabelledBy_hom_iff a b).1 hb,
          hπ']
      · intro hd
        exact ⟨fun x => a (inl (π' x)), (h'.isLabelledBy_hom_iff _ _).2 fun _ => rfl,
          hcup.2 (p.isLabelledBy_capPair_iff.2 ⟨fun y => by rw [hd, hd, hπint],
            fun x => by rw [hd, ← hπ']⟩)⟩
      · rintro ⟨b, hd, hb⟩ x
        rw [← ((p.isLabelledBy_capPair_iff).1 hd).2, (h'.isLabelledBy_inv_iff a b).1 hb, hπ']
      · intro hd
        exact ⟨fun x => a (inl (π' x)), p.isLabelledBy_capPair_iff.2
          ⟨fun y => by rw [hd, hd, hπint], fun x => by rw [hd, ← hπ']⟩,
          (h'.isLabelledBy_inv_iff _ _).2 fun _ => rfl⟩
    · refine ⟨v * cond p.side ω ω⁻¹, ?_⟩
      rw [← DisorientedLocalCob.ofSurface_comp, ← DisorientedLocalCob.ofSurface_comp,
        Category.assoc, ← Category.assoc (DisorientedLocalCob.ofSurface Q'), hv, Linear.smul_comp,
        Category.id_comp, Linear.comp_smul, p.ofSurface_capPair_comp_cupPair hrels, smul_smul,
        Units.val_mul]

open LinkHomology in
/-- **The circles of a state and its disoriented smoothing** are isomorphic, up to a unit, by
coloured surfaces; at a state without marks the first is the coloured cylinder. -/
theorem exists_isColouredIso_state {D : LinkDiagram}
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar) {k : PointColouring D}
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hω : (ω : R) ^ 2 = -1) (hrels : dottedNeckRelations R ω ⊆ rels)
    (B : Finset (Fin D.numCrossings)) :
    ∃ P Q, IsColouredIso (S := disorientedSmoothing D B)
        (fun x => stateCircle hD (x.map id fun m => (m, true))) (stateColour k B) P Q ∧
      (∀ [IsEmpty (disorientedSmoothing D B).Mark]
        (e : (disorientedSmoothing D B).Circle ≃
          (UnorientedVirtualTangleDiagram.stateSmoothing hD B).Circle),
        (∀ s, e s = stateCircle hD (inl s)) →
          P = colourCylinder e fun s => stateColour k B (inl s)) ∧
      ∃ u : Rˣ,
        (DisorientedLocalCob.ofSurface P : (DisorientedLocalCob.of _ : DisorientedLocalCob rels) ⟶
            DisorientedLocalCob.of (disorientedSmoothing D B)) ≫
          DisorientedLocalCob.ofSurface Q = (u : R) • 𝟙 _ ∧
        DisorientedLocalCob.ofSurface Q ≫ (DisorientedLocalCob.ofSurface P :
            (DisorientedLocalCob.of _ : DisorientedLocalCob rels) ⟶
              DisorientedLocalCob.of (disorientedSmoothing D B)) = (u : R) • 𝟙 _ := by
  obtain ⟨α, hα⟩ := exists_isAlexanderNumbering hD
  have hslot : ∀ {x y}, cutSetoid D (IsDisorientedAt D B) (inl x) (inl y) → α x = α y := by
    let A : MarkedPoint D.toUnorientedDiagram → ℤ := Sum.elim α fun _ => 0
    intro x y h
    refine Setoid.ker_def.1 ((cutSetoid_le_iff (s := Setoid.ker A)).2
      ⟨fun z => (hα.edge z).symm, fun z hz => ?_⟩ h)
    show α z = α _
    rw [← markStop_eq_orientedPartner hz, hα.markStop]
  set π := fun x : (disorientedSmoothing D B).Circle ⊕ StateMark D B =>
    stateCircle hD (x.map id fun m => (m, true))
  have hside : ∀ m s, stateCircle hD (inr (m, s)) = π (inr m) := fun m s => by
    cases s
    exacts [(stateCircle_mark_not m true :), rfl]
  have hπ : Surjective π := fun C => by
    obtain ⟨P, rfl⟩ := UnorientedVirtualTangleDiagram.closedCircleOf_surjective hD C
    obtain ⟨x, hx⟩ := exists_liesOn B P
    rcases x with s | ⟨m, s⟩
    exacts [⟨inl s, stateCircle_eq hx⟩, ⟨inr m, (hside m s).symm.trans (stateCircle_eq hx)⟩]
  obtain ⟨P, Q, h, hbase, v, hv⟩ := exists_isColouredIso (S := disorientedSmoothing D B) hω hrels π
    (stateColour k B) (fun y => α (markSlot D B y.1 y.2)) hπ
    (fun y => (hside (stateInterval y).1 (stateInterval y).2).symm.trans
      (((stateCircle_eq (hD := hD) (liesOn_markSlot (stateInterval y))).trans
        ((closedCircleOf_eq_of_cutSetoid (cutSetoid_interval y)).symm.trans
          (stateCircle_eq (hD := hD) (liesOn_markSlot y)).symm)).trans (hside y.1 y.2)))
    (fun d hd x x' hxx => by
      have := rel_of_stateCircle_eq (hD := hD) (Setoid.ker fun z => d (z.map id Prod.fst))
        (fun y => Setoid.ker_def.2 (hd y).symm) (fun m => rfl) hxx
      rcases x with x | x <;> rcases x' with x' | x' <;> exact this)
    (fun y => (stateColour_eq hk.toIsColoured (liesOn_markSlot (stateInterval y))).trans
      ((colour_eq_of_cutSetoid hk.toIsColoured (cutSetoid_interval y)).symm.trans
        (stateColour_eq hk.toIsColoured (liesOn_markSlot y)).symm))
    (fun m => stateColour_mark_not hk m true)
    (fun y => (hslot (cutSetoid_interval y)).symm) (fun m => hα.markSlot B m)
  obtain ⟨u, hu⟩ := h.exists_unit_comp hπ hω hrels
  refine ⟨P, Q, h, fun e he => hbase e he, u, hu, ?_⟩
  have hvu : ((v : R) * v) • 𝟙 (DisorientedLocalCob.of (disorientedSmoothing D B) :
      DisorientedLocalCob rels) = ((v : R) * u) • 𝟙 _ := by
    have e := congrArg (fun z => DisorientedLocalCob.ofSurface Q ≫ z ≫
      (DisorientedLocalCob.ofSurface P : (DisorientedLocalCob.of _ : DisorientedLocalCob rels) ⟶
        DisorientedLocalCob.of (disorientedSmoothing D B))) hu
    simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul, Category.id_comp] at e
    rw [hv, ← Category.assoc, hv, Linear.smul_comp, Category.id_comp, smul_smul, smul_smul] at e
    rw [e, mul_comm]
  rw [hv]
  have := congrArg (fun z => ((v⁻¹ : Rˣ) : R) • z) hvu
  simpa [smul_smul, ← mul_assoc] using this

end Canon.ClarkMorrisonWalker

end
