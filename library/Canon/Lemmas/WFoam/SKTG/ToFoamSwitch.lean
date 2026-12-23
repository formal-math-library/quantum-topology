import Canon.WFoam.Compatible
import Canon.Lemmas.WFoam.ToFoamMove
import Canon.Lemmas.WFoam.WenParityOps

/-!
# Orientation switches of knotted graphs read on foams

The orientation switch of a knotted graph changes the sign of a vertex exactly when it turns one
of its two undistinguished edges, so the foam types of the vertices do not change, and the map
`a` carries the switch to the orientation switch of foams at the corresponding end.

## Main results

* `WFoamB.SKTG.foamType_switchWith`, `WFoamB.SKTG.toFoam_switchWith`.
* `WFoamB.SKTG.toFoam_switchLoop`.
-/

namespace WFoamB

open Diagram
open IsFoamOf (toFoam foamType)

namespace SKTG

variable {σ : Type}

/-- The map `a` exchanges the legs by the foam types. -/
theorem toFoam_eq_relabel (d : Diagram σ) : toFoam d = relabel (foamType d) d :=
  rfl

/-- The foam of a valid diagram is valid. -/
theorem valid_toFoam {d : Diagram σ} (hd : d.Valid) : (toFoam d).Valid :=
  valid_relabel _ hd

/-- The foam of a diagram without wens has no wens. -/
theorem wenFree_toFoam {d : Diagram σ} (hw : d.WenFree) : (toFoam d).WenFree :=
  fun h => hw (by
    rw [toFoam_eq_relabel, show (relabel (foamType d) d).marks = d.marks from
      congrArg List.flatten (words_mapEnds _ d)] at h
    exact h)

/-- A move keeps the foam types of the vertices. -/
theorem foamType_eq_of_move {d d' : Diagram Bool} (h : Move d d') :
    foamType d' = foamType d := by
  funext v
  unfold foamType
  rw [(Move.starts_eq h).1, (Move.starts_eq h).2, (Move.starts_eq h).2]

/-- The sign of a vertex after a switch at the end `e` changes at the legs `1` and `2`. -/
theorem getD_flipAt (e : End) {vs : List Bool} {v : ℕ} (hv : v < vs.length) :
    (flipAt e vs).getD v true =
      xor (vs.getD v true) (decide (e = End.leg v 1) || decide (e = End.leg v 2)) :=
  match e with
  | End.tangle i => by
    have h : ∀ l, End.tangle i ≠ End.leg v l := fun l => tangle_ne_leg i v l
    simp [flipAt, h]
  | End.cap c => by
    have h : ∀ l, End.cap c ≠ End.leg v l := fun l e => leg_ne_cap v l c e.symm
    simp [flipAt, h]
  | End.leg v' l => by
    simp only [flipAt, leg_inj, List.getD_eq_getElem?_getD]
    fin_cases l <;> by_cases h : v' = v <;>
      simp [h, List.getElem?_eq_getElem hv]

/-- The sign rule keeps the type of a vertex under a switch. -/
theorem type_switch (b f₁ f₂ a₁ a₂ b₁ b₂ : Bool) (h₁ : a₁ → !a₂ && !b₁) (h₂ : b₁ → !b₂)
    (h₃ : a₂ → !b₂) :
    (xor (xor b (a₁ || a₂)) (b₁ || b₂) == (xor f₁ (a₁ || b₁) == xor f₂ (a₂ || b₂))) =
      (b == (f₁ == f₂)) := by
  revert h₁ h₂ h₃
  revert b f₁ f₂ a₁ a₂ b₁ b₂
  decide

/-- The edges start at the other end of a switched edge. -/
theorem isSome_strandFrom_switch {fl : σ → σ} {d : Diagram σ} (hd : d.strandEnds.Nodup)
    {ε : End} {s : Strand} (hs : d.strandAt ε = some s) (e : End) :
    ((d.switch fl ε).strandFrom e).isSome =
      xor (d.strandFrom e).isSome (decide (s.1 = e) || decide (s.2.2 = e)) := by
  have hm : s ∈ d.strands := List.mem_of_find?_eq_some hs
  have key : ∀ t ∈ d.strands, t ≠ s →
      t.1 ≠ s.1 ∧ t.1 ≠ s.2.2 ∧ t.2.2 ≠ s.1 ∧ t.2.2 ≠ s.2.2 := by
    intro t ht hne
    have hd' : (endsOf (s :: d.strands.erase s)).Nodup :=
      ((List.perm_cons_erase hm).flatMap_right _).nodup_iff.1 hd
    rw [endsOf_cons] at hd'
    have ht' : t.1 ∈ endsOf (d.strands.erase s) ∧ t.2.2 ∈ endsOf (d.strands.erase s) := by
      have := (List.mem_erase_of_ne hne).2 ht
      exact ⟨List.mem_flatMap.2 ⟨t, this, by simp⟩, List.mem_flatMap.2 ⟨t, this, by simp⟩⟩
    simp only [List.nodup_cons, List.mem_cons, not_or] at hd'
    exact ⟨fun e => hd'.1.2 (e ▸ ht'.1), fun e => hd'.2.1 (e ▸ ht'.1),
      fun e => hd'.1.2 (e ▸ ht'.2), fun e => hd'.2.1 (e ▸ ht'.2)⟩
  have hne : s.1 ≠ s.2.2 := by
    have hd' : (endsOf (s :: d.strands.erase s)).Nodup :=
      ((List.perm_cons_erase hm).flatMap_right _).nodup_iff.1 hd
    rw [endsOf_cons] at hd'
    simp only [List.nodup_cons, List.mem_cons, not_or] at hd'
    exact hd'.1.1
  have hL : ((d.switch fl ε).strandFrom e).isSome = true ↔
      ∃ t ∈ d.strands, (if t = s then s.2.2 else t.1) = e := by
    simp only [strandFrom, Diagram.switch, hs, List.find?_isSome, decide_eq_true_eq, strands_mk,
      setStrands, setChords, List.mem_map]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, he⟩
      exact ⟨t, ht, by by_cases h : t = s <;> simpa [h] using he⟩
    · rintro ⟨t, ht, he⟩
      exact ⟨_, ⟨t, ht, rfl⟩, by by_cases h : t = s <;> simpa [h] using he⟩
  have hR : (d.strandFrom e).isSome = true ↔ ∃ t ∈ d.strands, t.1 = e := by
    simp [strandFrom, List.find?_isSome]
  by_cases h1 : s.1 = e
  · have hF : ((d.switch fl ε).strandFrom e).isSome = false := Bool.eq_false_iff.2 fun h => by
      obtain ⟨t, ht, h'⟩ := hL.1 h
      by_cases e' : t = s
      · rw [if_pos e'] at h'
        exact hne (h1.trans h'.symm)
      · rw [if_neg e'] at h'
        exact (key t ht e').1 (h'.trans h1.symm)
    rw [hF, hR.2 ⟨s, hm, h1⟩, decide_eq_true h1, Bool.true_or, Bool.xor_self]
  by_cases h2 : s.2.2 = e
  · have hF : (d.strandFrom e).isSome = false := Bool.eq_false_iff.2 fun h => by
      obtain ⟨t, ht, h'⟩ := hR.1 h
      by_cases e' : t = s
      · exact h1 (e' ▸ h')
      · exact (key t ht e').2.1 (h'.trans h2.symm)
    rw [hF, hL.2 ⟨s, hm, by rw [if_pos rfl]; exact h2⟩]
    simp [h2]
  · have hT : (∃ t ∈ d.strands, (if t = s then s.2.2 else t.1) = e) ↔
        ∃ t ∈ d.strands, t.1 = e :=
      exists_congr fun t => and_congr_right fun _ => by
        by_cases e' : t = s
        · simp [e', h1, h2]
        · rw [if_neg e']
    simp only [h1, h2, decide_false, Bool.or_false, Bool.xor_false]
    exact Bool.eq_iff_iff.2 (hL.trans (hT.trans hR.symm))

/-- **The foam types do not change at a switch.** -/
theorem foamType_switchWith (fl : σ → σ) {ε : End} {d : Diagram σ} (hd : d.strandEnds.Nodup)
    {v : ℕ} (hv : v < d.vertices.length) :
    foamType (switchWith fl ε d) v = foamType d v := by
  unfold switchWith
  cases hs : d.strandAt ε with
  | none => rfl
  | some s =>
    have hm : s ∈ d.strands := List.mem_of_find?_eq_some hs
    have hne : s.1 ≠ s.2.2 := fun e => by
      have hd' : (endsOf (s :: d.strands.erase s)).Nodup :=
        ((List.perm_cons_erase hm).flatMap_right _).nodup_iff.1 hd
      rw [endsOf_cons, List.nodup_cons] at hd'
      exact hd'.1 (e ▸ List.mem_cons_self ..)
    have hf : ∀ e, (((d.switch fl ε).setVertices
        (flipAt s.2.2 (flipAt s.1 d.vertices))).strandFrom e).isSome = _ := fun e =>
      isSome_strandFrom_switch (fl := fl) hd hs e
    simp only [foamType, hf]
    rw [show ((d.switch fl ε).setVertices (flipAt s.2.2 (flipAt s.1 d.vertices))).vertices =
      flipAt s.2.2 (flipAt s.1 d.vertices) from rfl,
      getD_flipAt _ (by rwa [ChordRel.length_flipAt]), getD_flipAt _ hv]
    have h12 : End.leg v 1 ≠ End.leg v 2 := fun h => absurd (leg_inj.1 h).2 (by decide)
    have hc : (s.1 = End.leg v 1 → s.1 ≠ End.leg v 2 ∧ s.2.2 ≠ End.leg v 1) ∧
        (s.2.2 = End.leg v 1 → s.2.2 ≠ End.leg v 2) ∧
        (s.1 = End.leg v 2 → s.2.2 ≠ End.leg v 2) :=
      ⟨fun h => ⟨h ▸ h12, fun h' => hne (h.trans h'.symm)⟩, fun h => h ▸ h12,
        fun h h' => hne (h.trans h'.symm)⟩
    refine type_switch _ _ _ _ _ _ _ (fun h => ?_) (fun h => ?_) (fun h => ?_) <;>
      simp_all

/-- Exchanging the legs by two types that agree on the vertices of a diagram. -/
theorem relabel_congr {T T' : ℕ → Bool} {d : Diagram σ} (hd : d.HasSkeleton)
    (h : ∀ v < d.vertices.length, T v = T' v) : relabel T d = relabel T' d := by
  have he : ∀ e ∈ d.strandEnds, flipEnd T e = flipEnd T' e := fun e he => by
    rcases e with i | ⟨v, l⟩ | c
    · rfl
    · exact congrArg (fun b : Bool => End.leg v (if b then -l else l))
        (h v (lt_of_leg_mem_skeletonEnds (hd.subset he)))
    · rfl
  unfold relabel
  rw [List.map_congr_left fun v hv => h v (List.mem_range.1 hv)]
  refine congrArg (fun X : Diagram σ => X.setVertices _) ?_
  simp only [Diagram.mapEnds, setStrands]
  congr 1
  exact List.map_congr_left fun s hs => by
    rw [he _ (List.mem_flatMap.2 ⟨s, hs, by simp⟩), he _ (List.mem_flatMap.2 ⟨s, hs, by simp⟩)]

/-- **The map `a` carries an orientation switch to that of foams** at the corresponding end. -/
theorem toFoam_switchWith (fl : σ → σ) (ε : End) {d : Diagram σ} (hd : d.HasSkeleton) :
    toFoam (switchWith fl ε d) =
      (toFoam d).switch fl (flipEnd (foamType d) ε) := by
  have hn : d.strandEnds.Nodup := hd.nodup_iff.2 (nodup_skeletonEnds d)
  cases hs : d.strandAt ε with
  | none =>
    have h : (toFoam d).strandAt (flipEnd (foamType d) ε) = none := by
      show ((d.mapEnds (flipEnd (foamType d))).strandAt _) = none
      rw [strandAt_mapEnds (flipEnd_injective _), hs]
      rfl
    simp only [switchWith, Diagram.switch, hs, h]
  | some s =>
    have hsk : (switchWith fl ε d).HasSkeleton := by
      have hp : (switchWith fl ε d).strandEnds.Perm d.strandEnds := by
        simp only [switchWith, Diagram.switch, hs, strandEnds, setVertices, setStrands, setChords,
          strands_mk, List.flatMap_map]
        refine List.Perm.flatMap_left _ fun t _ => ?_
        by_cases h : t = s
        · rw [if_pos h, h]
          exact List.Perm.swap ..
        · rw [if_neg h]
      refine hp.trans (hd.trans (List.Perm.of_eq ?_))
      simp [skeletonEnds, switchWith, Diagram.switch, hs, ChordRel.length_flipAt]
    have hl : (switchWith fl ε d).vertices.length = d.vertices.length := by
      simp [switchWith, hs, ChordRel.length_flipAt]
    rw [toFoam_eq_relabel, relabel_congr (T' := foamType d) hsk fun v hv =>
      foamType_switchWith fl hn (hl ▸ hv)]
    have e : switchWith fl ε d =
        (d.switch fl ε).setVertices (flipAt s.2.2 (flipAt s.1 d.vertices)) := by
      simp [switchWith, hs]
    show relabel (foamType d) _ = Diagram.switch fl _
      ((d.mapEnds (flipEnd (foamType d))).setVertices _)
    rw [e]
    unfold Diagram.switch relabel
    rw [show ((d.mapEnds (flipEnd (foamType d))).setVertices
        ((List.range d.vertices.length).map (foamType d))).strandAt (flipEnd (foamType d) ε) =
        (d.mapEnds (flipEnd (foamType d))).strandAt (flipEnd (foamType d) ε) from rfl,
      strandAt_mapEnds (flipEnd_injective _), hs]
    simp only [Option.map_some, setVertices, mapEnds, setStrands, setChords, vertices_mk,
      ChordRel.length_flipAt, strands_mk, List.map_map, ends_mk, caps_mk, loops_mk, chords_mk]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    simp only [Function.comp_apply]
    by_cases h : t = s
    · subst h
      simp
    · rw [if_neg h, if_neg]
      intro e'
      refine h ?_
      simp only [Prod.mk.injEq] at e'
      exact Prod.ext (flipEnd_injective _ e'.1) (Prod.ext e'.2.1 (flipEnd_injective _ e'.2.2))

/-- **The map `a` carries the switch of a closed component to the same switch.** -/
theorem toFoam_switchLoop (fl : σ → σ) (k : ℕ) (d : Diagram σ) :
    toFoam (switchLoop fl k d) = switchLoop fl k (toFoam d) := by
  unfold switchLoop
  rw [show (toFoam d).loops = d.loops from rfl]
  cases d.loops[k]? <;> rfl

end SKTG

end WFoamB
