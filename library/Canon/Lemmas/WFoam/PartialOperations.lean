import Canon.Lemmas.WFoam.CongParity

/-!
# Where the partial operations on w-tangled foams are defined

The unzip, the disc unzip and the deletion of a long strand are defined on some diagrams only;
the total functions that carry them return their argument elsewhere. Diagrams that are congruent
in `wTF`, or in `wTFo`, have each of these operations defined at the same ends
(`WFoamB.Cong.unzipAt_eq_self_iff`, `WFoamB.Cong.delete_eq_self_iff`), so returning the argument
outside the domain identifies no two foams.
-/

namespace WFoamB

open Diagram

theorem discUnzipFrom_eq_or_lt {d : Diagram Bool} (hd : d.HasSkeleton) (v : ℕ) :
    discUnzipFrom v d = d ∨ d.caps < (discUnzipFrom v d).caps := by
  by_cases hu : ∃ c, DiscUnzippable v c d
  · obtain ⟨c, hu⟩ := hu
    obtain ⟨-, -, -, a4, -⟩ := discUnzipFrom_spec hd hu
    exact Or.inr (by omega)
  · exact Or.inl (discUnzipFrom_of_not fun c hc => hu ⟨c, hc⟩)

/-- The disc unzip either does nothing or adds a cap. -/
theorem discUnzip_eq_or_lt {d : Diagram Bool} (hd : d.Valid) (ε : End) :
    discUnzip ε d = d ∨ d.caps < (discUnzip ε d).caps := by
  by_cases hε : ∃ v, ε = End.leg v 0
  · obtain ⟨v, rfl⟩ := hε
    rcases hf : d.strandFrom (End.leg v 0) with _ | s
    · by_cases hi : ∃ c w e, d.strandInto (End.leg v 0) = some (End.cap c, w, e)
      · obtain ⟨c, w, e, hi⟩ := hi
        rw [discUnzip_of_into_cap hf hi]
        split_ifs with hu
        · right
          have hd' := (valid_switchEdge (End.leg v 2) _).2 ((valid_switchEdge (End.leg v 1) _).2
            ((valid_switchEdge (End.leg v 0) d).2 hd))
          obtain ⟨-, -, -, a4, -⟩ := discUnzipFrom_spec hd'.1 hu
          simp only [switchEdge, (counts_switch not _ _).2.2] at a4 ⊢
          omega
        · exact Or.inl rfl
      · refine Or.inl (discUnzip_of_into_not_cap hf fun t ht c hc => hi ⟨c, t.2.1, t.2.2, ?_⟩)
        obtain ⟨x, w, e⟩ := t
        rw [ht]
        cases hc
        rfl
    · rw [discUnzip_of_from hf]
      exact discUnzipFrom_eq_or_lt hd.1 v
  · exact Or.inl (discUnzip_of_ne (fun v hv => hε ⟨v, hv⟩) d)

/-- An unzip that is defined removes vertices or adds a cap. -/
theorem unzipAt_eq_or_ne_counts {d : Diagram Bool} (hd : d.Valid) (ε : End) :
    unzipAt ε d = d ∨ (unzipAt ε d).vertices.length < d.vertices.length ∨
      d.caps < (unzipAt ε d).caps := by
  unfold unzipAt
  split_ifs with h
  · exact (discUnzip_eq_or_lt hd ε).imp_right Or.inr
  · exact Or.inr (Or.inl ((unzip_eq_or_lt hd.1 ε).resolve_left h))

/-- The deletion of a long strand either does nothing or removes two tangle ends. -/
theorem delete_eq_or_lt {σ : Type} (d : Diagram σ) (ε : End) :
    Diagram.delete ε d = d ∨ (Diagram.delete ε d).ends < d.ends := by
  unfold Diagram.delete
  split
  · rename_i i w j _
    split_ifs with h
    · refine Or.inr ?_
      change d.ends - 2 < d.ends
      omega
    · exact Or.inl rfl
  all_goals exact Or.inl rfl

/-- Valid diagrams with the same edges and parities have the unzips defined at the same ends. -/
theorem Diagram.ParityEq.unzipAt_eq_self_iff {a b : Diagram Bool} (ha : a.Valid) (hb : b.Valid)
    (h : ParityEq a b) (ε : End) : unzipAt ε a = a ↔ unzipAt ε b = b := by
  obtain ⟨-, h2, h3, -⟩ := parityEq_unzipAt ha hb h ε
  obtain ⟨-, k2, k3, -⟩ := h
  constructor <;> intro e
  · refine (unzipAt_eq_or_ne_counts hb ε).resolve_right fun hn => ?_
    rw [e] at h2 h3
    omega
  · refine (unzipAt_eq_or_ne_counts ha ε).resolve_right fun hn => ?_
    rw [e] at h2 h3
    omega

/-- Valid diagrams with the same edges and parities have the deletions defined at the same
ends. -/
theorem Diagram.ParityEq.delete_eq_self_iff {a b : Diagram Bool} (ha : a.Valid) (hb : b.Valid)
    (h : ParityEq a b) (ε : End) :
    Diagram.delete ε a = a ↔ Diagram.delete ε b = b := by
  obtain ⟨h1, -, -, -⟩ := h.delete ha.1 hb.1 ε
  obtain ⟨k1, -, -, -⟩ := h
  constructor <;> intro e
  · refine (delete_eq_or_lt b ε).resolve_right fun hn => ?_
    rw [e] at h1
    omega
  · refine (delete_eq_or_lt a ε).resolve_right fun hn => ?_
    rw [e] at h1
    omega

/-- Congruent foam diagrams, for the relations of `wTF` or of `wTFo`, have the unzips defined at
the same ends. -/
theorem Cong.unzipAt_eq_self_iff {a b : Diagram Bool} (ha : a.Valid) (hb : b.Valid)
    (h : Cong WRel foamAux a b ∨ Cong ORel ofoamAux a b) (ε : End) :
    unzipAt ε a = a ↔ unzipAt ε b = b := by
  refine (?_ : ParityEq a b).unzipAt_eq_self_iff ha hb ε
  rcases h with h | h
  · rcases Cong.parityEq_of (fun x y hxy => ⟨(valid_of_wRel hxy).1, (valid_of_wRel hxy).2,
      hxy.parityEq⟩) (fun i x hx => valid_foamAux hx i)
      (fun i x y hx hy hxy => parityEq_foamAux hx hy hxy i) h with rfl | ⟨-, -, hp⟩
    · exact ParityEq.refl _
    · exact hp
  · exact Cong.parityEq_orientable (Or.inl h)

/-- Congruent foam diagrams, for the relations of `wTF` or of `wTFo`, have the deletions of
long strands defined at the same ends. -/
theorem Cong.delete_eq_self_iff {a b : Diagram Bool} (ha : a.Valid) (hb : b.Valid)
    (h : Cong WRel foamAux a b ∨ Cong ORel ofoamAux a b) (ε : End) :
    Diagram.delete ε a = a ↔ Diagram.delete ε b = b := by
  refine (?_ : ParityEq a b).delete_eq_self_iff ha hb ε
  rcases h with h | h
  · rcases Cong.parityEq_of (fun x y hxy => ⟨(valid_of_wRel hxy).1, (valid_of_wRel hxy).2,
      hxy.parityEq⟩) (fun i x hx => valid_foamAux hx i)
      (fun i x y hx hy hxy => parityEq_foamAux hx hy hxy i) h with rfl | ⟨-, -, hp⟩
    · exact ParityEq.refl _
    · exact hp
  · exact Cong.parityEq_orientable (Or.inl h)

end WFoamB
