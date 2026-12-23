import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.Transfer
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Merge
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Renamed
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Rotation
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.NamedReplacement

/-!
# Least replacements

An arc outside a replacement between two marks, one of which has no end inside, can be taken away
on both diagrams together with that mark, if need be after turning circles. So what holds for a
replacement and passes along such steps holds for one in which every arc outside is a loop or
joins two marks with ends inside.

## Main definitions

* `DiagramMatching.IsLeast`.

## Main results

* `DiagramMatching.exists_isLeast`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

namespace LinkMarking.IsMerge

variable {D : LinkDiagram} {ν μ : LinkMarking D} {j : Fin ν.arcs.length} {d : ν.InternalMark}
  {R : μ.Refinement ν} (hM : ν.IsMerge j d μ R)
include hM

lemma mark_retract {x : ν.InternalMark} (hx : x ≠ d) : R.mark (R.retract x) = x := by
  obtain ⟨m, rfl⟩ := (hM.range_mark x).2 hx
  rw [R.retract_mark]

lemma mark_ne (m : μ.InternalMark) : R.mark m ≠ d := (hM.range_mark _).1 ⟨m, rfl⟩

lemma arc_ne (i : Fin μ.arcs.length) : R.arc i ≠ j := (hM.range_arc _).1 ⟨i, rfl⟩

lemma card_lt : Nat.card μ.InternalMark < Nat.card ν.InternalMark := by
  have hinj : Function.Injective R.mark := fun a b h => by
    rw [← R.retract_mark a, h, R.retract_mark]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem _ hinj (b := d) fun ⟨m, hm⟩ => hM.mark_ne m hm

end LinkMarking.IsMerge

namespace DiagramMatching

variable {D D' : LinkDiagram}

/-- The marks are as few as the boundary of the disc allows: every arc outside is a loop or joins
two marks with ends inside. -/
def IsLeast (L : DiagramMatching D D') : Prop :=
  ∀ j a b, L.arcs j ≠ none → L.marking.arcs.get j = (X b, X a) →
    a = b ∨ L.IsBoundary a ∧ L.IsBoundary b

variable (L : DiagramMatching D D')

/-- A mark without ends inside is taken away with an arc at it, and so is the one matched to it, by
merging the ends of that arc and of the one matched to it. -/
theorem exists_refinement {j : Fin L.marking.arcs.length} {j' : Fin L.marking'.arcs.length}
    {a b d : L.marking.InternalMark} (hj : j' ∈ L.arcs j)
    (hget : L.marking.arcs.get j = (X b, X a)) (hne : a ≠ b) (hd : d = a ∨ d = b)
    (hbd : ¬L.IsBoundary d) (hrow : ∀ k, j ≠ L.marking.circleRow L.circleMarks_pos k)
    (hrow' : ∀ k, j' ≠ L.marking'.circleRow L.circleMarks_pos' k) :
    ∃ (L₀ : DiagramMatching D D') (R : L₀.Refinement L),
      Nat.card L₀.marking.InternalMark < Nat.card L.marking.InternalMark ∧
      (R.left.retract b = R.left.retract a ∧ L.marking.IsMerge j d L₀.marking R.left) ∧
        ∃ a' b' d', L.marking'.arcs.get j' = (X b', X a') ∧ a' ≠ b' ∧ (d' = a' ∨ d' = b') ∧
          d' ∈ L.marks d ∧ R.right.retract b' = R.right.retract a' ∧
            L.marking'.IsMerge j' d' L₀.marking' R.right := by
  obtain ⟨b₁, b', a₁, a', hb, ha, e, e'⟩ := L.arc_eq j j' hj
  obtain rfl : b₁ = b := X_injective (congrArg Prod.fst (e.symm.trans hget))
  obtain rfl : a₁ = a := X_injective (congrArg Prod.snd (e.symm.trans hget))
  have hne' : a' ≠ b' := fun h => hne (PEquiv.inj L.marks ha (h ▸ hb))
  obtain ⟨d', hd'm, hd'⟩ : ∃ d', d' ∈ L.marks d ∧ (d' = a' ∨ d' = b') := by
    rcases hd with rfl | rfl
    exacts [⟨a', ha, .inl rfl⟩, ⟨b', hb, .inr rfl⟩]
  have hbd' : ¬L.symm.IsBoundary d' := fun h => hbd ((L.isBoundary_iff hd'm).1 h)
  obtain ⟨μ, R, hR, hM⟩ := L.marking.exists_merge L.circleMarks_pos e hne hrow hd
  obtain ⟨μ', R', hR', hM'⟩ := L.marking'.exists_merge L.circleMarks_pos' e' hne' hrow' hd'
  have hclosed : ∀ x x', x' ∈ L.marks x →
      R'.mark (R'.retract x') ∈ L.marks (R.mark (R.retract x)) := by
    intro x x' hx
    by_cases hxd : x = d
    · subst hxd
      obtain rfl : x' = d' := Option.some.inj (hx.symm.trans hd'm)
      obtain ⟨o, o', hox, ho, hr, hr'⟩ : ∃ o o', o ≠ x ∧ o' ∈ L.marks o ∧
          R.retract x = R.retract o ∧ R'.retract x' = R'.retract o' := by
        rcases hd with rfl | rfl
        · obtain rfl : x' = a' := Option.some.inj (hx.symm.trans ha)
          exact ⟨_, b', hne.symm, hb, hR.symm, hR'.symm⟩
        · obtain rfl : x' = b' := Option.some.inj (hx.symm.trans hb)
          exact ⟨_, a', hne, ha, hR, hR'⟩
      have hox' : o' ≠ x' := fun h => hox (PEquiv.inj L.marks ho (h ▸ hx))
      rw [hr, hr', hM.mark_retract hox, hM'.mark_retract hox']
      exact ho
    · have hxd' : x' ≠ d' := fun h => hxd (PEquiv.inj L.marks hx (h ▸ hd'm))
      rw [hM.mark_retract hxd, hM'.mark_retract hxd']
      exact hx
  have hinj : Function.Injective R.mark := fun p q h => by
    rw [← R.retract_mark p, h, R.retract_mark]
  have hinj' : Function.Injective R'.mark := fun p q h => by
    rw [← R'.retract_mark p, h, R'.retract_mark]
  let τ : μ.InternalMark ≃. μ'.InternalMark :=
    pequivOfRelation (fun m m' => R'.mark m' ∈ L.marks (R.mark m))
      (fun h h' => hinj' (Option.some.inj (h.symm.trans h')))
      (fun h h' => hinj (PEquiv.inj L.marks h h'))
  have hτ : ∀ {m m'}, m' ∈ τ m ↔ R'.mark m' ∈ L.marks (R.mark m) :=
    mem_pequivOfRelation _ _
  let α : Fin μ.arcs.length ≃. Fin μ'.arcs.length :=
    pequivOfRelation (fun i i' => R'.arc i' ∈ L.arcs (R.arc i))
      (fun h h' => R'.strictMono_arc.injective (Option.some.inj (h.symm.trans h')))
      (fun h h' => R.strictMono_arc.injective (PEquiv.inj L.arcs h h'))
  have hα : ∀ {i i'}, i' ∈ α i ↔ R'.arc i' ∈ L.arcs (R.arc i) :=
    mem_pequivOfRelation _ _
  let L₀ : DiagramMatching D D' :=
    { marking := μ
      marking' := μ'
      circleMarks_pos := hM.circleMarks_pos
      circleMarks_pos' := hM'.circleMarks_pos
      crossings := L.crossings
      marks := τ
      arcs := α
      isPositive_eq := L.isPositive_eq
      slot_eq := fun c c' hc k => by
        obtain ⟨x, x', hx, h₁, h₂⟩ := L.slot_eq c c' hc k
        refine ⟨R.retract x, R'.retract x',
          hτ.2 (hclosed x x' hx), ?_, ?_⟩
        · rw [← R.slotVariable_retract, h₁, rename_X]
        · rw [← R'.slotVariable_retract, h₂, rename_X]
      arc_eq := fun i i' hi => by
        obtain ⟨x, x', y, y', hx, hy, h₁, h₂⟩ :=
          L.arc_eq _ _ (hα.1 hi)
        refine ⟨R.retract x, R'.retract x', R.retract y, R'.retract y',
          hτ.2 (hclosed x x' hx),
          hτ.2 (hclosed y y' hy), ?_, ?_⟩
        · refine Prod.ext ?_ ?_
          · rw [← (R.arc_retract i).1, h₁, rename_X]
          · rw [← (R.arc_retract i).2, h₁, rename_X]
        · refine Prod.ext ?_ ?_
          · rw [← (R'.arc_retract i').1, h₂, rename_X]
          · rw [← (R'.arc_retract i').2, h₂, rename_X] }
  have harc : ∀ i, L₀.arcs i = none → L.arcs (R.arc i) = none := fun i hi => by
    by_contra h
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨i', rfl⟩ := (hM'.range_arc k).2 fun h =>
      hM.arc_ne i (PEquiv.inj L.arcs hk (h ▸ hj))
    have : i' ∈ L₀.arcs i := hα.2 hk
    rw [hi] at this
    cases this
  have harc' : ∀ i', L₀.arcs.symm i' = none → L.arcs.symm (R'.arc i') = none := by
    intro i' hi
    by_contra h
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 h
    have hk' : R'.arc i' ∈ L.arcs k := (PEquiv.eq_some_iff _).1 hk
    obtain ⟨i, rfl⟩ := (hM.range_arc k).2 fun h =>
      hM'.arc_ne i' (Option.some.inj (hk'.symm.trans (h ▸ hj)))
    have : i ∈ L₀.arcs.symm i' := (PEquiv.mem_iff_mem _).2 (hα.2 hk')
    rw [hi] at this
    cases this
  refine ⟨L₀,
    { left := R
      right := R'
      crossings_eq := rfl
      mark_mem := fun m m' h => hτ.1 h
      retract_mem := fun x x' hx => hτ.2 (hclosed x x' hx)
      mem_range_mark := fun x hx => (hM.range_mark x).2 fun h => by
        subst h
        rw [show L.marks x = some d' from hd'm] at hx
        cases hx
      mem_range_mark' := fun x hx => (hM'.range_mark x).2 fun h => by
        subst h
        rw [(PEquiv.eq_some_iff _).2 hd'm] at hx
        cases hx
      arc_mem := fun i i' h => hα.1 h
      arc_eq_none := harc
      arc_eq_none' := harc'
      exists_arc_mem := fun i hi =>
        ⟨j', fun ⟨k, hk⟩ => hM'.arc_ne k hk, by
          obtain rfl := not_not.1 (mt (hM.range_arc i).2 hi)
          exact hj⟩
      exists_arc_mem' := fun i hi =>
        ⟨j, fun ⟨k, hk⟩ => hM.arc_ne k hk, by
          obtain rfl := not_not.1 (mt (hM'.range_arc i).2 hi)
          exact hj⟩
      slotVariable_mark := fun c k hc => by
        obtain ⟨x, hx⟩ := L.marking.exists_endVariable_eq (.inl (c, k))
        have hxd : x ≠ d := fun h => hbd ⟨.inl (c, k), hc, h ▸ hx⟩
        show L.marking.slotVariable (c, k) = rename R.mark (μ.slotVariable (c, k))
        rw [← R.slotVariable_retract, show L.marking.slotVariable (c, k) = X x from hx,
          rename_X, rename_X, hM.mark_retract hxd]
      slotVariable_mark' := fun c k hc => by
        obtain ⟨x, hx⟩ := L.marking'.exists_endVariable_eq (.inl (c, k))
        have hxd : x ≠ d' := fun h => hbd' ⟨.inl (c, k), hc, h ▸ hx⟩
        show L.marking'.slotVariable (c, k) = rename R'.mark (μ'.slotVariable (c, k))
        rw [← R'.slotVariable_retract, show L.marking'.slotVariable (c, k) = X x from hx,
          rename_X, rename_X, hM'.mark_retract hxd]
      arcs_get_mark := fun i hi => by
        obtain ⟨x, y, hxy, -⟩ := L.marking.exists_arc_eq (R.arc i)
        have hx : x ≠ d := fun h =>
          hbd ⟨.inr (R.arc i, true), harc i hi, h ▸ congrArg Prod.fst hxy⟩
        have hy : y ≠ d := fun h =>
          hbd ⟨.inr (R.arc i, false), harc i hi, h ▸ congrArg Prod.snd hxy⟩
        show L.marking.arcs.get (R.arc i) =
          Prod.map (rename R.mark) (rename R.mark) (μ.arcs.get i)
        rw [hxy, Prod.map_apply', ← (R.arc_retract i).1, ← (R.arc_retract i).2, hxy, rename_X,
          rename_X, rename_X, rename_X, hM.mark_retract hx, hM.mark_retract hy]
      arcs_get_mark' := fun i hi => by
        obtain ⟨x, y, hxy, -⟩ := L.marking'.exists_arc_eq (R'.arc i)
        have hx : x ≠ d' := fun h =>
          hbd' ⟨.inr (R'.arc i, true), harc' i hi, h ▸ congrArg Prod.fst hxy⟩
        have hy : y ≠ d' := fun h =>
          hbd' ⟨.inr (R'.arc i, false), harc' i hi, h ▸ congrArg Prod.snd hxy⟩
        show L.marking'.arcs.get (R'.arc i) =
          Prod.map (rename R'.mark) (rename R'.mark) (μ'.arcs.get i)
        rw [hxy, Prod.map_apply', ← (R'.arc_retract i).1, ← (R'.arc_retract i).2, hxy, rename_X,
          rename_X, rename_X, rename_X, hM'.mark_retract hx, hM'.mark_retract hy] },
    hM.card_lt, ⟨hR, hM⟩, a', b', d', e', hne', hd', hd'm, hR', hM'⟩

/-- What holds for a replacement and passes to coarser and to renamed ones holds for one with as
few marks as the boundary allows. -/
theorem exists_isLeast (P : DiagramMatching D D' → Prop)
    (hcoarse : ∀ (L₁ L₂ : DiagramMatching D D') (_ : L₁.Refinement L₂), P L₂ → P L₁)
    (hrenamed : ∀ (L₁ L₂ : DiagramMatching D D') (_ : L₁.Renamed L₂), P L₁ → P L₂)
    (hL : P L) : ∃ L₀ : DiagramMatching D D', L₀.IsLeast ∧ P L₀ := by
  induction h : Nat.card L.marking.InternalMark using Nat.strong_induction_on generalizing L with
  | _ N ih =>
    by_cases hleast : L.IsLeast
    · exact ⟨L, hleast, hL⟩
    simp only [IsLeast, not_forall, not_or] at hleast
    obtain ⟨j, a, b, hj, hget, hne, hbd⟩ := hleast
    obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists'.1 hj
    obtain ⟨d, hd, hbd₀⟩ : ∃ d, (d = a ∨ d = b) ∧ ¬L.IsBoundary d := by
      by_cases ha : L.IsBoundary a
      · exact ⟨b, .inr rfl, fun hb => hbd ⟨ha, hb⟩⟩
      · exact ⟨a, .inl rfl, ha⟩
    obtain ⟨b₁, b', a₁, a', hb, ha, e, e'⟩ := L.arc_eq j j' hj'
    obtain rfl : b₁ = b := X_injective (congrArg Prod.fst (e.symm.trans hget))
    obtain rfl : a₁ = a := X_injective (congrArg Prod.snd (e.symm.trans hget))
    have hne' : a' ≠ b' := fun h => hne (PEquiv.inj L.marks ha (h ▸ hb))
    obtain ⟨ρ, hρ, hrow⟩ := L.marking.exists_arc_ne_circleRow L.circleMarks_pos e hne
    obtain ⟨ρ', hρ', hrow'⟩ := L.marking'.exists_arc_ne_circleRow L.circleMarks_pos' e' hne'
    let Q := L.renamedToRenamed L.circleMarks_pos L.circleMarks_pos' ρ ρ' hρ hρ'
    let L₁ := L.renamedTo L.circleMarks_pos L.circleMarks_pos' ρ ρ'
    obtain ⟨L₀, R₀, hlt, -⟩ := L₁.exists_refinement
      (j := ρ.arc j) (j' := ρ'.arc j') (a := ρ.mark a₁) (b := ρ.mark b₁) (d := ρ.mark d)
      ((Q.arc_mem j j').2 hj')
      ((ρ.get_arc j).trans (by rw [e, Prod.map_apply, rename_X, rename_X]; rfl))
      (fun h => hne (ρ.mark.injective h)) (hd.imp (congrArg _) (congrArg _))
      (fun hb => hbd₀ (Q.isBoundary_of_left hb)) hrow hrow'
    exact ih _ (lt_of_lt_of_eq hlt h) L₀ (hcoarse _ _ R₀ (hrenamed _ _ Q hL)) rfl

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky

end
