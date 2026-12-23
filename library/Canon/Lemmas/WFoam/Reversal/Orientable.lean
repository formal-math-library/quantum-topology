import Canon.Lemmas.WFoam.EndWens
import Canon.Lemmas.WFoam.Reversal.EndWens

/-!
# The orientable w-tangled foams

The w-tangled foams are the classes of the valid foam diagrams (`WFoamB.isGenerated_mk_iff`), and
the orientable ones are the classes of the valid foam diagrams without wens
(`WFoamB.FoamClass.isOrientable_iff`). So they are closed under the circuit algebra operations,
the unzips and the deletions (`WFoamB.FoamClass.IsOrientable.aux`), and under the global adjoint,
which reverses everything and puts a wen next to every tangle end
(`WFoamB.FoamClass.isOrientable_adjoint`).
-/

namespace WFoamB

open WFoamB.Diagram

/-- The generators of the orientable foams are valid diagrams without wens. -/
theorem valid_orientableGen (g : (Bool ⊕ (Bool × Bool × Bool × Bool) ⊕ Unit) ⊕ Unit) :
    (orientableGen g).Valid ∧ (orientableGen g).WenFree := by
  revert g
  decide

/-- A diagram without wens, taken as a valid diagram, has no wens. -/
theorem Diagram.WenFree.proper {d : Diagram Bool} (hd : d.WenFree) : d.proper.WenFree := by
  unfold Diagram.proper
  split_ifs
  · exact hd
  · decide

/-- An operation that creates no wens, taken as an operation on valid diagrams, creates none. -/
theorem Diagram.WenFree.properOp {f : Diagram Bool → Diagram Bool}
    (hf : ∀ d : Diagram Bool, d.WenFree → (f d).WenFree) {d : Diagram Bool} (hd : d.WenFree) :
    (Diagram.properOp f d).WenFree := by
  unfold Diagram.properOp
  split_ifs
  · exact hf _ hd.proper
  · exact hd.proper

/-- Two equal classes of diagrams are classes of congruent diagrams. -/
theorem Cong.of_mk_eq {d d' : Diagram Bool}
    (h : (Quot.mk _ d : FoamClass WRel foamAux) = Quot.mk _ d') : Cong WRel foamAux d d' :=
  (Cong.equivalence _ _).eqvGen_iff.1 (Quot.eqvGen_exact h)

/-- **The w-tangled foams are the classes of the valid foam diagrams.** -/
theorem isGenerated_mk_iff {d : Diagram Bool} :
    IsGenerated WRel foamAux foamGen (Quot.mk _ d) ↔ d.Valid := by
  refine ⟨fun ⟨e, he, h⟩ => ?_, isGenerated_classOf_wTF⟩
  have hv : e.Valid := he.valid (by decide)
  rcases Cong.eq_or_valid (fun _ _ => valid_of_wRel) (Cong.of_mk_eq h) with rfl | h
  · exact hv
  · exact h.2

/-- The global adjoint of a w-tangled foam, with everything reversed and a wen at every tangle
end, is a w-tangled foam. -/
theorem isGenerated_adjoint {d : Diagram Bool}
    (h : IsGenerated WRel foamAux foamGen (Quot.mk _ d)) :
    IsGenerated WRel foamAux foamGen (Quot.mk _ d.reverseAll.wenAtEnds) :=
  isGenerated_mk_iff.2 (valid_wenAtEnds ((valid_reverseAll d).2 (isGenerated_mk_iff.1 h)))

namespace FoamClass

/-- **The orientable foams are the foams without wens**: a w-tangled foam is orientable exactly
when it is the class of a valid diagram without wens. -/
theorem isOrientable_iff {x : FoamClass WRel foamAux} :
    x.IsOrientable ↔ ∃ d : Diagram Bool, d.Valid ∧ d.WenFree ∧ Quot.mk _ d = x := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨d, hd.valid fun g => (valid_orientableGen g).1, ?_, rfl⟩
    exact hd (fun d => d.WenFree) (fun g => (valid_orientableGen g).2) (by decide)
      (fun a b ha hb => (wenFree_juxt _ _).2 ⟨ha.proper, hb.proper⟩)
      (fun _ _ D a ha => ha.properOp fun d => (wenFree_rewire D d).2) (fun i => i.elim)
  · rintro ⟨d, hd, hw, rfl⟩
    have hcl : ClosedUnderGluing fun d : Diagram Bool =>
        IsOrientable (Quot.mk _ d) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro d d' hd hd' h hP
        have e : (Quot.mk _ d' : FoamClass WRel foamAux) = Quot.mk _ d :=
          (Quot.sound (Cong.of _ _ (Or.inl ⟨hd, hd', Or.inl h⟩))).symm
        rwa [e]
      · rintro a b ha hb ⟨a', ha', ea⟩ ⟨b', hb', eb⟩
        refine ⟨_, ha'.juxt hb', ?_⟩
        change FoamClass.juxt (Quot.mk _ a') (Quot.mk _ b') = _
        rw [ea, eb]
        exact congrArg (Quot.mk _) (properJuxt_of_valid ha hb)
      · rintro ins out D d hd - ⟨d', hd', e⟩
        refine ⟨_, hd'.rewire D, ?_⟩
        change FoamClass.rewire D (Quot.mk _ d') = _
        rw [e]
        exact congrArg (Quot.mk _) (properOp_of_valid hd (hd.rewire D))
      · exact ⟨_, fun _ _ h _ _ _ => h, rfl⟩
      · exact fun s => ⟨_, Generated.gen (Sum.inl (Sum.inl s)), rfl⟩
      · exact fun t a b c => ⟨_, Generated.gen (Sum.inl (Sum.inr (Sum.inl (t, a, b, c)))), rfl⟩
      · exact ⟨_, Generated.gen (Sum.inl (Sum.inr (Sum.inr ()))), rfl⟩
      · exact ⟨_, Generated.gen (Sum.inr ()), congrArg (Quot.mk _) (by decide)⟩
    exact hcl.of_valid hd (Or.inr hw)

/-- The disjoint union of a list of orientable foams is orientable. -/
theorem IsOrientable.juxtAll (l : List (FoamClass WRel foamAux)) (h : ∀ x ∈ l, x.IsOrientable) :
    (FoamClass.juxtAll l).IsOrientable := by
  induction l with
  | nil => exact ⟨empty, fun _ _ he _ _ _ => he, rfl⟩
  | cons x l ih =>
    obtain ⟨a, ha, rfl⟩ := h x List.mem_cons_self
    obtain ⟨b, hb, hb'⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine ⟨properJuxt a b, ha.juxt hb, ?_⟩
    change _ = FoamClass.juxt (Quot.mk _ a) (FoamClass.juxtAll l)
    rw [← hb']
    rfl

/-- The orientable foams are closed under the wiring diagrams. -/
theorem IsOrientable.rewire {x : FoamClass WRel foamAux} (hx : x.IsOrientable)
    {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out) :
    (x.rewire D).IsOrientable := by
  obtain ⟨d, hd, rfl⟩ := hx
  exact ⟨_, hd.rewire D, rfl⟩

/-- **The orientable foams are closed under the operations on one edge**, among them the unzips
and the deletions. -/
theorem IsOrientable.aux {x : FoamClass WRel foamAux} (hx : x.IsOrientable)
    (i : End ⊕ End ⊕ End) : (x.aux i).IsOrientable := by
  obtain ⟨d, -, hw, rfl⟩ := isOrientable_iff.1 hx
  exact isOrientable_iff.2 ⟨_, valid_properOp _ _,
    hw.properOp fun _ h => wenFree_ofoamAux h (Sum.inl i), rfl⟩

/-- **The global adjoint of an orientable foam is orientable**: for a diagram of an orientable
foam, the diagram with everything reversed and with a wen at every tangle end is again a diagram
of an orientable foam. -/
theorem isOrientable_adjoint {d : Diagram Bool}
    (h : IsOrientable (Quot.mk _ d)) : IsOrientable (Quot.mk _ d.reverseAll.wenAtEnds) := by
  obtain ⟨e, he, hw, h⟩ := isOrientable_iff.1 h
  have hv := (valid_reverseAll e).2 he
  exact isOrientable_iff.2 ⟨wenjugate e.reverseAll, (valid_wenjugate _).2 hv,
    fun h => hw ((marks_reverseAll_perm e).mem_iff.1 h),
    Quot.sound (Cong.trans _ _ (Cong.symm _ _ (cong_wenAtEnds_wenjugate hv))
      (Cong.of_mk_eq h).reverseAll.wenAtEnds)⟩

end FoamClass

end WFoamB
