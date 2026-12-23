import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Compare

/-!
# Circles under bijections of marks

A bijection of the marks that keeps slots and arcs commutes with going on to the next mark, so it
takes the marks of a circle to those of some circle. Where the matching of two replacements sends
different circles to different places of the second diagram, this is the same circle.

## Main results

* `LinkMarking.exists_toMark_map_eq_inr`;
* `LinkMarking.toMark_of_slotVariable`: the edge of the mark at a slot;
* `DiagramMatching.RightComparison.Carries.nonempty_renamed_of_point`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

variable {D D' : LinkDiagram}

namespace LinkMarking

variable {μ ν : LinkMarking D}

/-- The next mark is on the same edge or circle. -/
lemma toMark_nextMark (m : μ.InternalMark) : μ.toMark (μ.nextMark m) = μ.toMark m := by
  rcases m with ⟨⟨y | i, hy⟩, k⟩ | ⟨f, k⟩
  · rfl
  · exact i.elim0
  · rfl

/-- The mark at a slot is on the edge at it. -/
lemma toMark_of_slotVariable {y : Fin D.numCrossings × Fin 4} {m : μ.InternalMark}
    (h : μ.slotVariable y = X m) : μ.toMark m = markAt D y := by
  by_cases hy : isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl y) = true
  · obtain rfl := X_injective ((μ.slotVariable_of_isSource hy).symm.trans h)
    exact (markAt_of_isOutgoing hy).symm
  · obtain ⟨hy', -⟩ := μ.exists_slotVariable_of_not_isSource hy
    obtain rfl := X_injective ((μ.slotVariable_of_not_isSource hy ⟨_, hy'⟩ rfl).symm.trans h)
    exact ((markAt_edge D y).symm.trans (markAt_of_isOutgoing hy')).symm

/-- A map of marks that keeps slots and arcs commutes with going on to the next mark. -/
lemma nextMark_map {σ : μ.InternalMark → ν.InternalMark} (hμ : ∀ k, 0 < μ.circleMarks k)
    (hslot : ∀ y, ν.slotVariable y = rename σ (μ.slotVariable y))
    (harc : ∀ a ∈ μ.arcs, Prod.map (rename σ) (rename σ) a ∈ ν.arcs) (a : μ.InternalMark) :
    ν.nextMark (σ a) = σ (μ.nextMark a) := by
  obtain ⟨(y | ⟨j, q⟩), ⟨hv, hin⟩, -⟩ := μ.existsUnique_end hμ a false
  · have hy : ¬isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl y) = true :=
      Bool.eq_false_iff.1 hin
    have hy' : ν.slotVariable y = X (σ a) :=
      (hslot y).trans ((congrArg (rename σ) hv).trans (rename_X _ _))
    refine X_injective ((ν.nextMark_of_slot hy hy').symm.trans ?_)
    exact (hslot _).trans ((congrArg (rename σ) (μ.nextMark_of_slot hy hv)).trans (rename_X _ _))
  · obtain rfl : q = false := hin
    obtain ⟨b, a', hj, -⟩ := μ.exists_arc_eq j
    obtain rfl : a' = a := X_injective ((congrArg Prod.snd hj).symm.trans hv)
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 (harc _ (List.get_mem μ.arcs j))
    rw [hj, Prod.map_apply, rename_X, rename_X] at hi
    rw [ν.nextMark_of_arc hi, μ.nextMark_of_arc hj]

/-- A bijection of the marks that keeps slots and arcs takes circles to circles. -/
lemma exists_toMark_map_eq_inr (σ : μ.InternalMark ≃ ν.InternalMark)
    (hμ : ∀ k, 0 < μ.circleMarks k) (hslot : ∀ y, ν.slotVariable y = rename σ (μ.slotVariable y))
    (harc : ∀ a ∈ μ.arcs, Prod.map (rename σ) (rename σ) a ∈ ν.arcs) {m : μ.InternalMark}
    {f : Fin D.numFreeCircles} (hm : μ.toMark m = .inr f) :
    ∃ g, ν.toMark (σ m) = .inr g := by
  have key : ∀ y (hy : isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl y) = true) k hk,
      μ.toMark (σ.symm (.inl ⟨⟨.inl y, hy⟩, ⟨k, hk⟩⟩)) = .inl ⟨y, hy⟩ := by
    intro y hy k
    induction k with
    | zero =>
      intro _
      have h := hslot y
      rw [μ.slotVariable_of_isSource hy, ν.slotVariable_of_isSource hy, rename_X] at h
      rw [X_injective h, Equiv.symm_apply_apply]
      rfl
    | succ k ih =>
      intro hk
      obtain ⟨j, hj⟩ := ν.exists_get_eq_arcOfMark
        (m := .inl ⟨⟨.inl y, hy⟩, ⟨k + 1, hk⟩⟩) (Nat.succ_ne_zero k)
      have h := ν.nextMark_of_arc hj
      have e : ν.neighbour (.inl ⟨⟨.inl y, hy⟩, ⟨k + 1, hk⟩⟩) =
          σ (σ.symm (.inl ⟨⟨.inl y, hy⟩, ⟨k, Nat.lt_of_succ_lt hk⟩⟩)) :=
        (σ.apply_symm_apply _).symm
      rw [e, nextMark_map hμ hslot harc] at h
      rw [← h, σ.symm_apply_apply, toMark_nextMark]
      exact ih _
  rcases e : σ m with ⟨⟨y | i, hy⟩, k, hk⟩ | ⟨g, k⟩
  · have h := key y hy k hk
    rw [← e, σ.symm_apply_apply, hm] at h
    cases h
  · exact i.elim0
  · exact ⟨g, rfl⟩

end LinkMarking

namespace DiagramMatching.RightComparison

variable {L M : DiagramMatching D D'} {C : L.RightComparison M}
  {σ : L.marking.InternalMark ≃ M.marking.InternalMark} (hσ : C.Carries σ)
include hσ

/-- The replacements differ by renaming marks if the matchings send different circles to different
places. -/
theorem Carries.nonempty_renamed_of_point
    (hslot : ∀ c k, L.crossings c = none →
      M.marking.slotVariable (c, k) = rename σ (L.marking.slotVariable (c, k)))
    (harc : ∀ j, L.arcs j = none →
      Prod.map (rename σ) (rename σ) (L.marking.arcs.get j) ∈ M.marking.arcs)
    (hcard : Nat.card {j // L.arcs j = none} = Nat.card {j // M.arcs j = none})
    (hmatched : ∀ m f, L.marking.toMark m = .inr f → L.marks m ≠ none)
    {point : Fin D.numFreeCircles → (Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles → Prop}
    (hL : ∀ i m m', L.marking.MarkLiesOn m (.inr i) → m' ∈ L.marks m →
      ∃ z, point i z ∧ L.marking'.MarkLiesOn m' z)
    (hM : ∀ i m m', M.marking.MarkLiesOn m (.inr i) → m' ∈ M.marks m →
      ∃ z, point i z ∧ M.marking'.MarkLiesOn m' z)
    (hinj : ∀ f g z w, point f z → point g w → pointMark D' z = pointMark D' w → f = g) :
    Nonempty (L.Renamed M) := by
  refine hσ.nonempty_renamed hslot harc hcard fun f => ?_
  have hf := L.marking.toMark_firstMark L.circleMarks_pos (.inr f)
  generalize L.marking.firstMark L.circleMarks_pos (.inr f) = m at hf
  refine ⟨m, hf, ?_⟩
  obtain ⟨g, hg⟩ := LinkMarking.exists_toMark_map_eq_inr σ L.circleMarks_pos (fun y => by
    by_cases hc : L.crossings y.1 = none
    · exact hslot y.1 y.2 hc
    · exact hσ.slotVariable hc y.2) (hσ.map_arc_mem harc) hf
  obtain ⟨m', hm'⟩ := Option.ne_none_iff_exists'.1 (hmatched m f hf)
  obtain ⟨z, hz, hmz⟩ := hL f m m' ((L.marking.markLiesOn_iff _ _).2 hf) hm'
  obtain ⟨w, hw, hmw⟩ := hM g _ _ ((M.marking.markLiesOn_iff _ _).2 hg) (hσ.mem m m' hm')
  rw [LinkMarking.markLiesOn_iff] at hmz hmw
  rw [C.toMark_right] at hmw
  obtain rfl := hinj _ _ _ _ hz hw (hmz.symm.trans hmw)
  exact hg

end DiagramMatching.RightComparison

end Canon.LinkHomology.KhovanovRozansky

end
