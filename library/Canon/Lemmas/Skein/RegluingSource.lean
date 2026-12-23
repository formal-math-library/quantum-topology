/-
In a family of skein related graphs the vertex `w` is a source as soon as the vertex `v` is a sink
and one member of the family exists, so the clause `isSource` of `Skein.SkeinFamily` follows from
its other clauses.
-/
import Canon.Skein.Graph.SkeinAlgebra

universe u

namespace Skein

open SikoraGraph CellMap

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- If a graph `t` in `X` is obtained from a graph `b` in `X`, all of whose vertices are `n`-valent
sources or sinks, by removing two vertices `w`, `v` and inserting a coupon, and `v` is a sink, then
`w` is a source.  If `w` were a sink with an edge `e` into it, the coupon would join nothing, so
`e` would be alone on an edge of `t`, which ends at a vertex of `b` other than `w`. -/
theorem isSource_of_isRegluing (b t : GraphRep X n) {w v : b.graph.V} (hv : b.graph.IsSink n v)
    {τ : Equiv.Perm (Fin n)}
    (H : (ofMap b.graph b.map).IsRegluing {w, v} ((ofMap b.graph b.map).couponJoins n τ w v)
      t.graph t.map) :
    b.graph.IsSource n w := by
  rcases b.isGn w with hw | hw
  · exact hw
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : {e | b.graph.tgt e = w} = ∅ := (Set.ncard_eq_zero).1 hw.1
    refine ⟨?_, fun e he ↦ ?_⟩
    · have h1 : {e | b.graph.src e = w} = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ hw.2 e he
      rw [h1, Set.ncard_empty]
    · exact (Set.ext_iff.1 h0 e).1 he
  exfalso
  obtain ⟨vert, strand, _, _, -, -, -, -, -, h6, -, h8, h9, -⟩ := H
  have hinj : Function.Injective strand := fun e e' he ↦
    Relation.EqvGen.eqvGen_le (r' := Eq) (fun _ e₂ h ↦ absurd h.2.1 (hw.2 e₂)) _ _ (h6 e e' he)
  obtain ⟨e, he⟩ : {e | b.graph.tgt e = w}.Nonempty := by
    rw [← Set.ncard_pos, hw.1]
    exact hn
  have hsrc : b.graph.src e ∉ ({w, v} : Set b.graph.V) := by
    rintro (h | h)
    · exact hw.2 e h
    · exact hv.2 e h
  obtain ⟨a, ha, -⟩ := h8 e hsrc
  have hz' : t.graph.IsSink n (t.graph.tgt a) :=
    (t.isGn (t.graph.tgt a)).resolve_left fun h ↦ h.2 a rfl
  have hz : (vert (t.graph.tgt a)).1 ∉ ({w, v} : Set b.graph.V) := (vert (t.graph.tgt a)).2
  rcases b.isGn (vert (t.graph.tgt a)).1 with hzs | hzs
  · obtain ⟨e₂, he₂⟩ : {e | b.graph.src e = (vert (t.graph.tgt a)).1}.Nonempty := by
      rw [← Set.ncard_pos, hzs.1]
      exact hn
    obtain ⟨a₂, -, -, hva₂, -⟩ := h8 e₂ (fun h ↦ hz (he₂ ▸ h))
    exact hz'.2 a₂ (vert.injective (Subtype.ext (hva₂.trans he₂)))
  · have hmem : ∀ e₂ ∈ insert e {e₂ | b.graph.tgt e₂ = (vert (t.graph.tgt a)).1},
        ∃ a₂, strand e₂ = .inl a₂ ∧ t.graph.tgt a₂ = t.graph.tgt a := by
      rintro e₂ (rfl | he₂)
      · exact ⟨a, ha, rfl⟩
      · obtain ⟨a₂, hs, -, hva₂, -⟩ := h9 e₂ (fun h ↦ hz (he₂ ▸ h))
        exact ⟨a₂, hs, vert.injective (Subtype.ext (hva₂.trans he₂))⟩
    have hle := Set.ncard_le_ncard_of_injOn (s := insert e {e₂ | b.graph.tgt e₂ =
      (vert (t.graph.tgt a)).1}) (t := {a₂ | t.graph.tgt a₂ = t.graph.tgt a})
      (fun e₂ ↦ Sum.elim id (fun _ ↦ a) (strand e₂))
      (fun e₂ he₂ ↦ by
        obtain ⟨a₂, hs, ht⟩ := hmem e₂ he₂
        change t.graph.tgt (Sum.elim id (fun _ ↦ a) (strand e₂)) = t.graph.tgt a
        rw [hs]
        exact ht)
      (fun e₁ he₁ e₂ he₂ h ↦ by
        obtain ⟨a₁, hs₁, -⟩ := hmem e₁ he₁
        obtain ⟨a₂, hs₂, -⟩ := hmem e₂ he₂
        have h' : Sum.elim id (fun _ ↦ a) (strand e₁) = Sum.elim id (fun _ ↦ a) (strand e₂) := h
        rw [hs₁, hs₂] at h'
        exact hinj (hs₁.trans ((congrArg Sum.inl h').trans hs₂.symm)))
    have hnot : e ∉ {e₂ | b.graph.tgt e₂ = (vert (t.graph.tgt a)).1} :=
      fun h ↦ hz (Or.inl (h.symm.trans he))
    rw [Set.ncard_insert_of_notMem hnot, hzs.1, hz'.1] at hle
    exact Nat.not_succ_le_self n hle

end Skein
