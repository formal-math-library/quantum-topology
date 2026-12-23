/-
Examples of parts of the boundary of a manifold.
-/
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Covers
import Canon.Lemmas.StatementNotions.PLFields.Pieces

/-!
# Parts of the boundary

The whole boundary of a manifold and the empty manifold are parts of the boundary, and so is each
end of a cylinder.

## Main definitions

* `PLBlob.BoundaryPart.whole M`, `PLBlob.BoundaryPart.none M`: the whole boundary, the empty part.

## Main results

* `PLBlob.Manifold.exists_endPart`: the ends of a cylinder.
-/

open Set Topology PLTopology

noncomputable section

namespace PLBlob

variable {k : ℕ}

/-- The empty manifold. -/
def Manifold.empty (k : ℕ) : Manifold k := ⟨0, ∅, isCompact_empty, fun _ h => h.elim⟩

instance : IsEmpty (Manifold.empty k) := ⟨fun x => x.2⟩

theorem isPL_of_isEmpty {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {P : Set V} {Q : Set W} [IsEmpty P] (f : P → Q) :
    IsPL f :=
  isPL_of_affine (continuous_of_const isEmptyElim) 0 isEmptyElim

/-- The **whole boundary** of a manifold, as a part of it. -/
def BoundaryPart.whole (M : Manifold (k + 1)) : BoundaryPart M M.boundary where
  incl := id
  isPL_incl := isPL_id
  incl_injective := Function.injective_id
  exists_rest := ⟨.empty k, isEmptyElim, isPL_of_isEmpty _, Function.injective_of_subsingleton _,
    by rw [range_id, compl_univ, closure_empty, range_eq_empty]⟩

instance (M : Manifold (k + 1)) : IsEmpty (BoundaryPart.whole M).rest :=
  range_eq_empty_iff.1 <| (BoundaryPart.whole M).range_restIncl.trans <| by
    rw [show range (BoundaryPart.whole M).incl = univ from range_id, compl_univ, closure_empty]

/-- The empty part of the boundary. -/
def BoundaryPart.none (M : Manifold (k + 1)) : BoundaryPart M (.empty k) where
  incl := isEmptyElim
  isPL_incl := isPL_of_isEmpty _
  incl_injective := Function.injective_of_subsingleton _
  exists_rest := ⟨M.boundary, id, isPL_id, Function.injective_id,
    by rw [range_id, range_eq_empty, compl_empty, closure_univ]⟩

namespace Manifold

variable (Y : Manifold k) (J : OneBall)

/-- The copy of `Y` at the height `t` in the cylinder. -/
def slice {J : OneBall} (t : J.carrier) (y : Y) : Y.cylinder J := ⟨Fin.cons t.1 y.1, t.2, y.2⟩

/-- One end of the cylinder together with the side. -/
theorem exists_side_union {m : J.carrier} (hm : m.1 = J.1.fst ∨ m.1 = J.1.snd) :
    ∃ (R : Manifold k) (r : R → Y.cylinder J), IsPL r ∧ Function.Injective r ∧
      range r = range (Y.slice m) ∪ range (Y.cylinderSide J) := by
  cases k with
  | zero =>
    refine ⟨Y, Y.slice m, isPL_cons (isPL_const m) isPL_id fun _ => rfl,
      Function.LeftInverse.injective (g := Y.cylinderProj J) fun _ => rfl, ?_⟩
    have : IsEmpty (Y.bdry.cylinder J) := ⟨fun q => q.2.2.elim fun _ h => h.1⟩
    rw [range_eq_empty (Y.cylinderSide J), union_empty]
  | succ k =>
    have h (q) (hq : q ∈ ((BoundaryPart.whole Y).collar J m.1 hm).carrier) :
        q ∈ (Y.cylinder J).carrier := by
      refine hq.elim (fun h => ⟨?_, h.2⟩) fun h => ⟨h.1, ?_⟩
      · exact h.1.symm ▸ m.2
      · obtain ⟨y, hy⟩ := h.2
        exact hy ▸ (Y.incl y).2
    refine ⟨(BoundaryPart.whole Y).collar J m.1 hm, inclusion h,
      isPL_inclusion (P := ((BoundaryPart.whole Y).collar J m.1 hm).carrier)
        (Q := (Y.cylinder J).carrier) h, inclusion_injective h, ?_⟩
    ext q
    constructor
    · rintro ⟨⟨q, hq | ⟨hq, y, hy⟩⟩, rfl⟩
      · exact .inl ⟨⟨Fin.tail q, hq.2⟩, Subtype.ext (cons_tail_eq hq.1)⟩
      · exact .inr ⟨⟨q, hq, Y.incl y, ⟨y, rfl⟩, hy⟩, rfl⟩
    · rintro (⟨y, rfl⟩ | ⟨⟨q, hq, -, ⟨y, rfl⟩, hy⟩, rfl⟩)
      · exact ⟨⟨(Y.slice m y).1, .inl ⟨rfl, y.2⟩⟩, rfl⟩
      · exact ⟨⟨q, .inr ⟨hq, y, hy⟩⟩, rfl⟩

/-- Each end of a cylinder is a part of its boundary. -/
theorem exists_endPart {m : J.carrier} (hm : m.1 = J.1.fst ∨ m.1 = J.1.snd) :
    ∃ p : BoundaryPart (Y.cylinder J) Y, (Y.cylinder J).incl ∘ p.incl = Y.slice m := by
  have hm' : J.1.fst + J.1.snd - m = J.1.fst ∨ J.1.fst + J.1.snd - m = J.1.snd := by
    rcases hm with h | h <;> rw [h] <;> simp
  let m' : J.carrier := ⟨J.1.fst + J.1.snd - m, by
    rcases hm' with h | h <;> rw [h]
    exacts [left_mem_Icc.2 J.2.le, right_mem_Icc.2 J.2.le]⟩
  have hb {q : Y.cylinder J} : q ∈ range (Y.cylinder J).incl ↔
      q ∈ range (Y.slice m) ∨ q ∈ range (Y.slice m') ∪ range (Y.cylinderSide J) := by
    rw [Y.mem_range_cylinder_incl, mem_union]
    rcases hm with h | h
    · rw [show m = ⟨J.1.fst, left_mem_Icc.2 J.2.le⟩ from Subtype.ext h,
        show m' = ⟨J.1.snd, right_mem_Icc.2 J.2.le⟩ from Subtype.ext (by simp [m', h])]
      rfl
    · rw [show m = ⟨J.1.snd, right_mem_Icc.2 J.2.le⟩ from Subtype.ext h,
        show m' = ⟨J.1.fst, left_mem_Icc.2 J.2.le⟩ from Subtype.ext (by simp [m', h])]
      exact or_left_comm
  obtain ⟨R, r, hr, hri, hrr⟩ := Y.exists_side_union J (m := m') hm'
  obtain ⟨i, hi, hiY⟩ := SystemOfFields.exists_incl_comp_eq (X := Y.cylinder J) (f := Y.slice m)
    (isPL_cons (isPL_const m) isPL_id fun _ => rfl) fun y => hb.2 (.inl ⟨y, rfl⟩)
  obtain ⟨s, hs, hsY⟩ := SystemOfFields.exists_incl_comp_eq hr fun y =>
    hb.2 (.inr (hrr.subset ⟨y, rfl⟩))
  have hslice : Function.Injective (Y.slice m) :=
    Function.LeftInverse.injective (g := Y.cylinderProj J) fun _ => rfl
  refine ⟨⟨i, hi, (hiY ▸ hslice : Function.Injective ((Y.cylinder J).incl ∘ i)).of_comp, R, s, hs,
    (hsY ▸ hri : Function.Injective ((Y.cylinder J).incl ∘ s)).of_comp, ?_⟩, hiY⟩
  have hB {b : (Y.cylinder J).boundary} : b ∈ range s ↔
      (Y.cylinder J).incl b ∈ range (Y.slice m') ∪ range (Y.cylinderSide J) := by
    rw [← hrr, ← hsY, range_comp, (Y.cylinder J).incl_injective.mem_set_image]
  have hI {b : (Y.cylinder J).boundary} : b ∈ range i ↔
      (Y.cylinder J).incl b ∈ range (Y.slice m) := by
    rw [← hiY, range_comp, (Y.cylinder J).incl_injective.mem_set_image]
  refine Subset.antisymm (fun b hb' => ?_) (closure_minimal (fun b h => ?_)
    (isCompact_range hs.continuous).isClosed)
  · rcases hB.1 hb' with ⟨y, hy⟩ | ⟨q, hq⟩
    · refine subset_closure fun h => ?_
      obtain ⟨z, hz⟩ := hI.1 h
      have : m = m' := congrArg (Y.cylinderHeight J) (hz.trans hy.symm)
      have := congrArg Subtype.val this
      have := J.2
      rcases hm with h | h <;> simp only [m', h] at * <;> linarith
    · have : PreconnectedSpace J.carrier := Subtype.preconnectedSpace isPreconnected_Icc
      have : Nontrivial J.carrier := ⟨_, _, fun h : (⟨J.1.fst, left_mem_Icc.2 J.2.le⟩ : J.carrier) =
        ⟨J.1.snd, right_mem_Icc.2 J.2.le⟩ => J.2.ne (congrArg Subtype.val h)⟩
      choose γ hγ using fun t : J.carrier => hb.2 (.inr (.inr
        ⟨Y.bdry.slice t (Y.bdry.cylinderProj J q), rfl⟩))
      have hc : Continuous γ := continuous_induced_rng.2 <| by
        have : Subtype.val ∘ γ = fun t => Fin.cons t.1 (Fin.tail q.1) :=
          funext fun t => congrArg Subtype.val (hγ t)
        rw [this]
        exact continuous_pi <| Fin.cases continuous_subtype_val fun _ => continuous_const
      have hq' : Y.bdry.slice (Y.bdry.cylinderHeight J q) (Y.bdry.cylinderProj J q) = q :=
        cylinder_ext rfl rfl
      rw [← (Y.cylinder J).incl_injective
        ((hγ _).trans ((congrArg (Y.cylinderSide J) hq').trans hq))]
      refine map_mem_closure hc (dense_compl_singleton m _) fun t ht h => ?_
      obtain ⟨z, hz⟩ := hI.1 h
      exact ht (congrArg (Y.cylinderHeight J) (hz.trans (hγ t))).symm
  · exact hB.2 ((hb.1 ⟨b, rfl⟩).resolve_left fun h' => h (hI.2 h'))

end Manifold

end PLBlob

end
