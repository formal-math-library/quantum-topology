import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.ExclusionMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.MadeBy
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.RenamedEquivalence

/-!
# Replacements that collapse onto one with fewer marks inside

A marking collapses onto another when its marks go onto those of the other, keeping edges, circles
and slots, and all its arcs but one for each arc of the other become loops. The order of the arcs
does not matter: merging one arc at a time, after turning circles, ends in a renaming. So where two
markings collapse inside the disc only, chain maps go from the finer replacement to the coarser.

## Main definitions

* `LinkMarking.Collapse`, `DiagramMatching.Collapse`.

## Main results

* `DiagramMatching.Collapse.exists_isChainMap_induces`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

namespace LinkMarking

variable {D : LinkDiagram}

/-- The marking `ν` collapses onto `μ`: its marks go onto those of `μ`, and then each arc of `μ`
is one of its arcs and the others are loops. -/
structure Collapse (μ ν : LinkMarking D) extends MarkProjection μ ν where
  /-- The arc that becomes an arc of the coarser marking. -/
  arc : Fin μ.arcs.length → Fin ν.arcs.length
  injective_arc : Function.Injective arc
  arc_retract : ∀ j,
    Prod.map (rename retract) (rename retract) (ν.arcs.get (arc j)) = μ.arcs.get j
  arc_retract_of_notMem : ∀ j, j ∉ Set.range arc →
    rename retract (ν.arcs.get j).1 = rename retract (ν.arcs.get j).2

/-- A marking refines itself. -/
def Refinement.refl (μ : LinkMarking D) : μ.Refinement μ where
  mark := id
  retract := id
  retract_mark _ := rfl
  toMark_retract _ := rfl
  arc := id
  strictMono_arc := strictMono_id
  slotVariable_retract _ := rename_id_apply _
  arc_retract _ := ⟨rename_id_apply _, rename_id_apply _⟩
  arc_retract_of_notMem j h := absurd ⟨j, rfl⟩ h
  arc_circleRow _ _ _ := rfl

namespace Collapse

variable {μ ν : LinkMarking D} (C : Collapse μ ν)

lemma mark_injective : Function.Injective C.mark :=
  C.toMarkProjection.mark_injective

/-- An arc that becomes a loop joins two marks, one of which is not an old one. -/
lemma exists_ends (hμ : ∀ k, 0 < μ.circleMarks k) {j : Fin ν.arcs.length}
    (hj : j ∉ Set.range C.arc) :
    ∃ a b d, ν.arcs.get j = (X b, X a) ∧ a ≠ b ∧ (d = a ∨ d = b) ∧
      C.retract a = C.retract b ∧ d ∉ Set.range C.mark := by
  obtain ⟨b, a, e, -⟩ := ν.exists_arc_eq j
  have h : C.retract a = C.retract b := by
    have h := C.arc_retract_of_notMem j hj
    simp only [e, rename_X] at h
    exact (X_injective h).symm
  have hne : a ≠ b := fun hab => by
    subst hab
    obtain ⟨l, hl, el⟩ := ν.mem_arcs.1 (List.get_mem ν.arcs j)
    rw [e] at el
    rcases l with ⟨x, k⟩ | ⟨f, k⟩
    · have h₁ := congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Sum.inl.inj ((X_injective
        (congrArg Prod.fst el).symm).trans (X_injective (congrArg Prod.snd el))))).2)
      have h₂ : (k : ℕ) ≠ 0 := hl
      simp only at h₁
      omega
    · have hk : ν.neighbour (.inr ⟨f, k⟩) = .inr ⟨f, k⟩ := (X_injective
        (congrArg Prod.fst el).symm).trans (X_injective (congrArg Prod.snd el))
      have hone : ν.circleMarks f = 1 := by
        have h₁ := congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Sum.inr.inj hk)).2)
        have h₂ := k.2
        simp only at h₁
        rcases Nat.lt_or_ge ((k : ℕ) + 1) (ν.circleMarks f) with h₃ | h₃
        · rw [Nat.mod_eq_of_lt h₃] at h₁
          omega
        · rw [show (k : ℕ) + 1 = ν.circleMarks f by omega, Nat.mod_self] at h₁
          omega
      -- the arc of the coarser marking at the first mark of the circle comes from this one
      obtain ⟨m, l', hc, -⟩ := ν.exists_arc_eq (C.arc (μ.circleRow hμ f))
      have ht := congrArg Prod.snd (C.arc_retract (μ.circleRow hμ f))
      rw [hc, μ.circleRow_get hμ f] at ht
      have ht' : ν.toMark l' = .inr f := by
        rw [← C.toMark_retract, X_injective ((rename_X C.retract l').symm.trans ht)]
        rfl
      rcases l' with ⟨⟨y | i, hy⟩, k'⟩ | ⟨f', k'⟩
      · exact absurd ht' Sum.inl_ne_inr
      · exact i.elim0
      · obtain rfl : f' = f := Sum.inr.inj ht'
        refine hj ⟨μ.circleRow hμ f', ν.arc_ext ?_⟩
        rw [hc, congrArg Prod.snd (e.trans el)]
        show (X (Sum.inr ⟨f', k'⟩) : ν.Ring) = X (Sum.inr ⟨f', k⟩)
        rw [show k' = k from Fin.ext (by have h₁ := k.2; have h₂ := k'.2; omega)]
  by_cases ha : a ∈ Set.range C.mark
  · refine ⟨a, b, b, e, hne, .inr rfl, h, fun ⟨m, hm⟩ => ?_⟩
    obtain ⟨m₀, rfl⟩ := ha
    subst hm
    rw [C.retract_mark, C.retract_mark] at h
    exact hne (congrArg C.mark h)
  · exact ⟨a, b, a, e, hne, .inl rfl, h, ha⟩

/-- The collapse followed by a renaming. -/
def renamed {ν' : LinkMarking D} (ρ : Marking.Relabelling ν ν')
    (hρ : Follows ρ D.identityRelabelling)
    (hslot : ∀ y, ν'.slotVariable y = rename ρ.mark (ν.slotVariable y)) : Collapse μ ν' where
  mark := ρ.mark ∘ C.mark
  retract := C.retract ∘ ρ.mark.symm
  retract_mark m := by simp [C.retract_mark]
  toMark_retract x := by
    obtain ⟨x, rfl⟩ := ρ.mark.surjective x
    rw [Function.comp_apply, Equiv.symm_apply_apply, C.toMark_retract]
    exact ((hρ.toMark x).trans (by rcases ν.toMark x with ⟨y, hy⟩ | f <;> rfl)).symm
  slotVariable_retract y := by
    rw [hslot, rename_rename, show (C.retract ∘ ρ.mark.symm) ∘ ρ.mark = C.retract from
      funext fun x => by simp, C.slotVariable_retract]
  arc := ρ.arc ∘ C.arc
  injective_arc := ρ.arc.injective.comp C.injective_arc
  arc_retract j := by
    rw [Function.comp_apply, ρ.get_arc, ← C.arc_retract]
    simp [Prod.map, rename_rename, Function.comp_def]
  arc_retract_of_notMem j hj := by
    obtain ⟨j, rfl⟩ := ρ.arc.surjective j
    have h := C.arc_retract_of_notMem j fun ⟨i, hi⟩ => hj ⟨i, congrArg ρ.arc hi⟩
    rw [ρ.get_arc]
    simp only [Prod.map_fst, Prod.map_snd, rename_rename]
    rwa [show (C.retract ∘ ρ.mark.symm) ∘ ρ.mark = C.retract from funext fun x => by simp]

/-- A collapse factors through the merge of the two marks of an arc that becomes a loop. -/
lemma exists_of_isMerge {ν₁ : LinkMarking D} {R : ν₁.Refinement ν} {j : Fin ν.arcs.length}
    {a b d : ν.InternalMark} (hj : j ∉ Set.range C.arc) (hne : a ≠ b) (hd : d = a ∨ d = b)
    (hab : C.retract a = C.retract b) (hd' : d ∉ Set.range C.mark)
    (hR : R.retract b = R.retract a) (hM : ν.IsMerge j d ν₁ R) :
    ∃ C₁ : Collapse μ ν₁, (∀ m, R.mark (C₁.mark m) = C.mark m) ∧
      (∀ i, R.arc (C₁.arc i) = C.arc i) ∧ ∀ x, C₁.retract (R.retract x) = C.retract x := by
  have hmark : ∀ m, R.mark (R.retract (C.mark m)) = C.mark m := fun m =>
    hM.mark_retract fun h => hd' ⟨m, h⟩
  have hfac : C.retract ∘ R.mark ∘ R.retract = C.retract := funext fun x => by
    show C.retract (R.mark (R.retract x)) = C.retract x
    by_cases hx : x = d
    · subst hx
      rcases hd with rfl | rfl
      · rw [← hR, hM.mark_retract hne.symm, hab]
      · rw [hR, hM.mark_retract hne, ← hab]
    · rw [hM.mark_retract hx]
  have harc : ∀ i, ∃ k, R.arc k = C.arc i := fun i =>
    (hM.range_arc _).2 fun h => hj ⟨i, h⟩
  choose arc harc using harc
  refine ⟨{ mark := fun m => R.retract (C.mark m)
            retract := C.retract ∘ R.mark
            retract_mark := fun m => by rw [Function.comp_apply, hmark, C.retract_mark]
            toMark_retract := fun x => by
              rw [Function.comp_apply, C.toMark_retract, ← R.toMark_retract, R.retract_mark]
            slotVariable_retract := fun y => by
              rw [← R.slotVariable_retract, rename_rename, Function.comp_assoc, hfac,
                C.slotVariable_retract]
            arc := arc
            injective_arc := fun i i' h => C.injective_arc (by rw [← harc, h, harc])
            arc_retract := fun i => ?_
            arc_retract_of_notMem := fun k hk => ?_ }, hmark, harc, congrFun hfac⟩
  · obtain ⟨h₁, h₂⟩ := R.arc_retract (arc i)
    rw [← C.arc_retract i, ← harc i]
    refine Prod.ext ?_ ?_
    · show rename (C.retract ∘ R.mark) (ν₁.arcs.get (arc i)).1 = rename C.retract _
      rw [← h₁, rename_rename, Function.comp_assoc, hfac]
    · show rename (C.retract ∘ R.mark) (ν₁.arcs.get (arc i)).2 = rename C.retract _
      rw [← h₂, rename_rename, Function.comp_assoc, hfac]
  · have h := C.arc_retract_of_notMem (R.arc k) fun ⟨i, hi⟩ =>
      hk ⟨i, R.strictMono_arc.injective ((harc i).trans hi)⟩
    obtain ⟨h₁, h₂⟩ := R.arc_retract k
    rw [← h₁, ← h₂, rename_rename, rename_rename, Function.comp_assoc, hfac]
    exact h

/-- A collapse under which no arc becomes a loop is a renaming. -/
lemma retract_bijective (h : Function.Surjective C.arc) : Function.Bijective C.retract := by
  classical
  exact (Fintype.bijective_iff_surjective_and_card C.retract).2
    ⟨fun m => ⟨_, C.retract_mark m⟩, by
      rw [card_internalMark_eq, card_internalMark_eq]
      exact congrArg _ (Fintype.card_fin μ.arcs.length ▸ Fintype.card_fin ν.arcs.length ▸
        (Fintype.card_of_bijective ⟨C.injective_arc, h⟩).symm)⟩

/-- The renaming of a collapse under which no arc becomes a loop. -/
def relabelling (hμ : ∀ k, 0 < μ.circleMarks k) (hν : ∀ k, 0 < ν.circleMarks k)
    (h : Function.Surjective C.arc) : Marking.Relabelling ν μ :=
  relabellingOfMarks hν hμ (Equiv.ofBijective C.retract (C.retract_bijective h))
    (fun y => (C.slotVariable_retract y).symm) fun a => by
      constructor
      · intro ha
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
        obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hq
        obtain ⟨i, rfl⟩ := h k
        exact List.mem_iff_get.2 ⟨i, (C.arc_retract i).symm⟩
      · intro ha
        obtain ⟨i, rfl⟩ := List.mem_iff_get.1 ha
        exact List.mem_map.2 ⟨_, List.get_mem _ _, C.arc_retract i⟩

lemma follows_relabelling (hμ : ∀ k, 0 < μ.circleMarks k) (hν : ∀ k, 0 < ν.circleMarks k)
    (h : Function.Surjective C.arc) :
    Follows (C.relabelling hμ hν h) D.identityRelabelling :=
  follows_relabellingOfMarks C.toMark_retract

lemma relabelling_arc_arc (hμ : ∀ k, 0 < μ.circleMarks k) (hν : ∀ k, 0 < ν.circleMarks k)
    (h : Function.Surjective C.arc) (i : Fin μ.arcs.length) :
    (C.relabelling hμ hν h).arc (C.arc i) = i :=
  μ.nodup_arcs.injective_get (((C.relabelling hμ hν h).get_arc _).trans (C.arc_retract i))

end Collapse

end LinkMarking

namespace DiagramMatching

variable {D D' : LinkDiagram}

/-- Marks added inside read backwards. -/
def InsideRefinement.symm {L₀ L : DiagramMatching D D'} (R : InsideRefinement L₀ L) :
    InsideRefinement L₀.symm L.symm where
  left := R.right
  right := R.left
  addsInside := R.addsInside'
  addsInside' := R.addsInside
  crossings_eq := congrArg PEquiv.symm R.crossings_eq
  marks_iff m m' :=
    (PEquiv.mem_iff_mem _).trans ((R.marks_iff m' m).trans (PEquiv.mem_iff_mem _).symm)
  arcs_iff j j' :=
    (PEquiv.mem_iff_mem _).trans ((R.arcs_iff j' j).trans (PEquiv.mem_iff_mem _).symm)

/-- The markings of `L` collapse onto those of `L₀` inside only, and outside they are the same. -/
structure Collapse (L₀ L : DiagramMatching D D') where
  /-- The collapse of the marking of the first diagram. -/
  left : LinkMarking.Collapse L₀.marking L.marking
  /-- The collapse of the marking of the second diagram. -/
  right : LinkMarking.Collapse L₀.marking' L.marking'
  crossings_eq : L₀.crossings = L.crossings
  mem_range_mark : ∀ x x', x' ∈ L.marks x →
    x ∈ Set.range left.mark ∧ x' ∈ Set.range right.mark
  mem_range_arc : ∀ j j', j' ∈ L.arcs j → j ∈ Set.range left.arc ∧ j' ∈ Set.range right.arc
  marks_iff : ∀ m m', right.mark m' ∈ L.marks (left.mark m) ↔ m' ∈ L₀.marks m
  arcs_iff : ∀ j j', right.arc j' ∈ L.arcs (left.arc j) ↔ j' ∈ L₀.arcs j

namespace Collapse

variable {L₀ L : DiagramMatching D D'}

/-- A collapse read backwards. -/
def symm (C : Collapse L₀ L) : Collapse L₀.symm L.symm where
  left := C.right
  right := C.left
  crossings_eq := congrArg PEquiv.symm C.crossings_eq
  mem_range_mark x x' h := (C.mem_range_mark x' x ((PEquiv.mem_iff_mem _).1 h)).symm
  mem_range_arc x x' h := (C.mem_range_arc x' x ((PEquiv.mem_iff_mem _).1 h)).symm
  marks_iff m m' :=
    (PEquiv.mem_iff_mem _).trans ((C.marks_iff m' m).trans (PEquiv.mem_iff_mem _).symm)
  arcs_iff j j' :=
    (PEquiv.mem_iff_mem _).trans ((C.arcs_iff j' j).trans (PEquiv.mem_iff_mem _).symm)

/-- A collapse onto a replacement of one that is renamed. -/
def renamed (C : Collapse L₀ L) {L' : DiagramMatching D D'} (Q : L.Renamed L') :
    Collapse L₀ L' where
  left := C.left.renamed Q.left Q.left_follows Q.slotVariable_left
  right := C.right.renamed Q.right Q.right_follows Q.slotVariable_right
  crossings_eq := C.crossings_eq.trans Q.crossings_eq.symm
  mem_range_mark x x' h := by
    obtain ⟨x, rfl⟩ := Q.left.mark.surjective x
    obtain ⟨x', rfl⟩ := Q.right.mark.surjective x'
    obtain ⟨⟨m, rfl⟩, ⟨m', rfl⟩⟩ := C.mem_range_mark x x' ((Q.mark_mem x x').1 h)
    exact ⟨⟨m, rfl⟩, ⟨m', rfl⟩⟩
  mem_range_arc x x' h := by
    obtain ⟨x, rfl⟩ := Q.left.arc.surjective x
    obtain ⟨x', rfl⟩ := Q.right.arc.surjective x'
    obtain ⟨⟨m, rfl⟩, ⟨m', rfl⟩⟩ := C.mem_range_arc x x' ((Q.arc_mem x x').1 h)
    exact ⟨⟨m, rfl⟩, ⟨m', rfl⟩⟩
  marks_iff m m' := (Q.mark_mem _ _).trans (C.marks_iff m m')
  arcs_iff j j' := (Q.arc_mem _ _).trans (C.arcs_iff j j')

/-- Turning circles and merging along one arc that becomes a loop brings the first marking closer
to the coarser, and the retractions of the steps compose to that of the collapse. -/
lemma exists_step (C : Collapse L₀ L) (h : ¬ Function.Surjective C.left.arc) :
    ∃ (L₁ L₂ : DiagramMatching D D') (Q : L.Renamed L₁) (R : InsideRefinement L₂ L₁)
      (C₂ : Collapse L₀ L₂),
      Nat.card L₂.marking.InternalMark + Nat.card L₂.marking'.InternalMark <
        Nat.card L.marking.InternalMark + Nat.card L.marking'.InternalMark ∧
      (∀ x, C₂.left.retract (R.left.retract (Q.left.mark x)) = C.left.retract x) ∧
        ∀ x, C₂.right.retract (R.right.retract (Q.right.mark x)) = C.right.retract x := by
  obtain ⟨j, hj⟩ := not_forall.1 h
  obtain ⟨a, b, d, e, hne, hd, hab, hdr⟩ := C.left.exists_ends L₀.circleMarks_pos hj
  obtain ⟨ρ, hρ, hrow⟩ := L.marking.exists_arc_ne_circleRow L.circleMarks_pos e hne
  let ρ' := L.marking'.rotation 0 L.circleMarks_pos'
  let L₁ := L.renamedTo L.circleMarks_pos L.circleMarks_pos' ρ ρ'
  let Q : L.Renamed L₁ := L.renamedToRenamed L.circleMarks_pos L.circleMarks_pos' ρ ρ' hρ
    (L.marking'.follows_rotation 0 L.circleMarks_pos')
  let C' := C.renamed Q
  have hj' : ρ.arc j ∉ Set.range C'.left.arc := fun ⟨i, hi⟩ => hj ⟨i, ρ.arc.injective hi⟩
  have e' : L₁.marking.arcs.get (ρ.arc j) = (X (ρ.mark b), X (ρ.mark a)) :=
    (ρ.get_arc j).trans (by rw [e, Prod.map_apply, rename_X, rename_X])
  obtain ⟨μ₁, R, hR, hM⟩ := L₁.marking.exists_merge L₁.circleMarks_pos e'
    (ρ.mark.injective.ne hne) hrow (hd.imp (congrArg ρ.mark) (congrArg ρ.mark))
  obtain ⟨C₁, hmark, harc, hret⟩ := C'.left.exists_of_isMerge hj' (ρ.mark.injective.ne hne)
    (hd.imp (congrArg ρ.mark) (congrArg ρ.mark))
    (show C.left.retract (ρ.mark.symm (ρ.mark a)) = C.left.retract (ρ.mark.symm (ρ.mark b)) by
      simpa using hab)
    (fun ⟨m, hm⟩ => hdr ⟨m, ρ.mark.injective hm⟩) hR hM
  have hA : L₁.AddsInside R := ⟨hM.circleMarks_pos,
    fun x x' hx => (hM.range_mark x).2 fun he =>
      hdr (by
        obtain ⟨m, hm⟩ := (C'.mem_range_mark x x' hx).1
        exact ⟨m, ρ.mark.injective (hm.trans he)⟩),
    fun k k' hk => (hM.range_arc k).2 fun he => hj' (he ▸ (C'.mem_range_arc k k' hk).1)⟩
  refine ⟨L₁, L₁.coarsen hA, Q,
    { left := R
      right := LinkMarking.Refinement.refl _
      addsInside := hA
      addsInside' := ⟨L₁.circleMarks_pos', fun x _ _ => ⟨x, rfl⟩, fun k _ _ => ⟨k, rfl⟩⟩
      crossings_eq := rfl
      marks_iff := fun _ _ => mem_coarsen_marks.symm
      arcs_iff := fun _ _ => mem_coarsen_arcs.symm },
    { left := C₁
      right := C'.right
      crossings_eq := C'.crossings_eq
      mem_range_mark := fun x x' hx => by
        obtain ⟨⟨m, hm⟩, h'⟩ := C'.mem_range_mark _ _ (mem_coarsen_marks.1 hx)
        exact ⟨⟨m, injective_mark R ((hmark m).trans hm)⟩, h'⟩
      mem_range_arc := fun k k' hk => by
        obtain ⟨⟨i, hi⟩, h'⟩ := C'.mem_range_arc _ _ (mem_coarsen_arcs.1 hk)
        exact ⟨⟨i, R.strictMono_arc.injective ((harc i).trans hi)⟩, h'⟩
      marks_iff := fun m m' =>
        mem_coarsen_marks.trans ((hmark m).symm ▸ C'.marks_iff m m')
      arcs_iff := fun i i' => mem_coarsen_arcs.trans ((harc i).symm ▸ C'.arcs_iff i i') },
    Nat.add_lt_add_right hM.card_lt _, fun x => (hret _).trans ?_, fun x => ?_⟩
  · exact congrArg C.left.retract (ρ.mark.symm_apply_apply x)
  · exact congrArg C.right.retract (ρ'.mark.symm_apply_apply x)

/-- What passes to renamed replacements and to ones with fewer marks inside, with maps into the
marks composed with the renamings and retractions, passes along a collapse, with these composed
with its retractions. -/
theorem induction_retract {A A' : Type*}
    (P : ∀ M : DiagramMatching D D', (A → M.marking.InternalMark) →
      (A' → M.marking'.InternalMark) → Prop)
    (hrenamed : ∀ (L₁ L₂ : DiagramMatching D D') (Q : L₁.Renamed L₂) (a : A → _) (a' : A' → _),
      P L₁ a a' → P L₂ (Q.left.mark ∘ a) (Q.right.mark ∘ a'))
    (hinside : ∀ (L₁ L₂ : DiagramMatching D D') (R : InsideRefinement L₁ L₂) (a : A → _)
      (a' : A' → _), P L₂ a a' → P L₁ (R.left.retract ∘ a) (R.right.retract ∘ a'))
    (C : Collapse L₀ L) (a : A → L.marking.InternalMark) (a' : A' → L.marking'.InternalMark)
    (hL : P L a a') : P L₀ (C.left.retract ∘ a) (C.right.retract ∘ a') := by
  induction hN : Nat.card L.marking.InternalMark + Nat.card L.marking'.InternalMark
    using Nat.strong_induction_on generalizing L a a' with
  | _ N ih =>
    by_cases hl : Function.Surjective C.left.arc
    · by_cases hr : Function.Surjective C.right.arc
      · have hmark : ∀ {D : LinkDiagram} {μ ν : LinkMarking D} (E : LinkMarking.Collapse μ ν),
            Function.Surjective E.arc → ∀ x, E.mark (E.retract x) = x := fun E hE x =>
          (E.retract_bijective hE).1 (E.retract_mark _)
        exact hrenamed L L₀
          { left := C.left.relabelling L₀.circleMarks_pos L.circleMarks_pos hl
            right := C.right.relabelling L₀.circleMarks_pos' L.circleMarks_pos' hr
            left_follows := C.left.follows_relabelling _ _ hl
            right_follows := C.right.follows_relabelling _ _ hr
            crossings_eq := C.crossings_eq
            mark_mem := fun m m' => by
              show C.right.retract m' ∈ L₀.marks (C.left.retract m) ↔ _
              rw [← C.marks_iff, hmark _ hl, hmark _ hr]
            arc_mem := fun k k' => by
              obtain ⟨i, rfl⟩ := hl k
              obtain ⟨i', rfl⟩ := hr k'
              rw [C.left.relabelling_arc_arc, C.right.relabelling_arc_arc, C.arcs_iff] } a a' hL
      · obtain ⟨L₁, L₂, Q, R, C₂, hlt, hr₁, hr₂⟩ := C.symm.exists_step hr
        have h := ih _ (lt_of_lt_of_eq ?_ hN) C₂.symm _ _
          (hinside _ L₁.symm R.symm _ _ (hrenamed _ _ Q.symm a a' hL)) rfl
        · exact (congrArg₂ (P L₀) (funext fun x => hr₂ (a x)) (funext fun x => hr₁ (a' x))).mp h
        exact lt_of_eq_of_lt (Nat.add_comm _ _) (lt_of_lt_of_eq hlt (Nat.add_comm _ _))
    · obtain ⟨L₁, L₂, Q, R, C₂, hlt, hr₁, hr₂⟩ := C.exists_step hl
      have h := ih _ (lt_of_lt_of_eq hlt hN) C₂ _ _
        (hinside _ L₁ R _ _ (hrenamed _ _ Q a a' hL)) rfl
      exact (congrArg₂ (P L₀) (funext fun x => hr₁ (a x)) (funext fun x => hr₂ (a' x))).mp h

/-- What passes to renamed replacements and to ones with fewer marks inside passes along a
collapse. -/
theorem induction (P : DiagramMatching D D' → Prop)
    (hrenamed : ∀ (L₁ L₂ : DiagramMatching D D') (_ : L₁.Renamed L₂), P L₁ → P L₂)
    (hinside : ∀ (L₁ L₂ : DiagramMatching D D') (_ : InsideRefinement L₁ L₂), P L₂ → P L₁)
    (C : Collapse L₀ L) (hL : P L) : P L₀ :=
  C.induction_retract (fun M _ _ => P M) (fun L₁ L₂ Q _ _ => hrenamed L₁ L₂ Q)
    (fun L₁ L₂ R _ _ => hinside L₁ L₂ R) id id hL

variable {n : ℕ} {p : ZMod 2} {q : ℤ} {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

/-- Every chain map on the finer markings gives one on the coarser that induces the same maps in
homology and is null-homotopic exactly when it is. -/
theorem exists_isChainMap_induces (C : Collapse L₀ L) (hf : L.IsChainMap n p q f)
    (hp : resolutionParity D + p = resolutionParity D') :
    ∃ g, L₀.IsChainMap n p q g ∧ (L₀.IsNullHomotopic n p q g ↔ L.IsNullHomotopic n p q f) ∧
      ∀ φ : GradedMap n D D', L₀.Induces n q g φ ↔ L.Induces n q f φ := by
  refine C.induction (fun M => ∃ g, M.IsChainMap n p q g ∧
    (M.IsNullHomotopic n p q g ↔ L.IsNullHomotopic n p q f) ∧
      ∀ φ : GradedMap n D D', M.Induces n q g φ ↔ L.Induces n q f φ) ?_ ?_
    ⟨f, hf, Iff.rfl, fun _ => Iff.rfl⟩
  · rintro L₁ L₂ Q ⟨g, hg, hnull, hind⟩
    obtain ⟨g', hg', hind', hnull'⟩ := Q.exists_push hg hp
    refine ⟨g', hg', hnull'.trans hnull, fun φ => ⟨fun hφ => ?_, fun hφ => hind' φ ((hind φ).2 hφ)⟩⟩
    obtain ⟨ψ, hψ⟩ := hg.exists_induces hp
    exact (hind φ).1 ((hind' ψ hψ).eq hφ hg' hp ▸ hψ)
  · rintro L₁ L₂ R ⟨g, hg, hnull, hind⟩
    obtain ⟨g', hg', hnull', hind'⟩ := R.exists_isChainMap_induces hg hp
    exact ⟨g', hg', hnull'.trans hnull, fun φ => (hind' φ).trans (hind φ)⟩

end Collapse

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky

end
