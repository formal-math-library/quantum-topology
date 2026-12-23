import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Labels
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Reversal
import Canon.Other.Proofs.Lemmas.Knot.Slots
import Canon.Other.Proofs.Lemmas.Knot.UnorientedRepresents
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Dihedral

/-!
# The two orientations of the code of a knot diagram

An unoriented code with one component carries two oriented codes only, each the reverse of the
other, so a knot with a given unoriented code or its reverse has each orientation of the code.

## Main results

* `Canon.LinkDiagram.isIso_or_isIso_reverse`
* `Canon.LinkDiagram.IsProjectionOf.reverse`
* `Canon.UnorientedDiagram.Represents.represents_or_represents_reverse`
-/

namespace Canon

namespace LinkDiagram

variable {D D' : LinkDiagram} {L : Link}

/-- Oriented knot diagrams with the same unoriented code agree up to reversal. -/
theorem isIso_or_isIso_reverse (hD : D.IsKnotDiagram)
    (h : D.toUnorientedDiagram.IsIso D'.toUnorientedDiagram) :
    D.IsIso D' ∨ D.IsIso D'.reverse := by
  obtain ⟨hfree, e, r, hedge⟩ := h
  let φ : Fin D.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4 :=
    fun x => (e x.1, x.2 + if r x.1 then 2 else 0)
  have hedge' : ∀ x, φ (D.edge x) = D'.edge (φ x) := hedge
  let δ : Fin D.numCrossings × Fin 4 → Bool := fun x => xor (D'.isOutgoing (φ x)) (D.isOutgoing x)
  have hopp : ∀ x, δ (D.opposite x) = δ x := by
    rintro ⟨c, s⟩
    simp only [δ, φ, UnorientedDiagram.opposite, isOutgoing]
    generalize D'.isPositive (e c) = p'
    generalize D.isPositive c = p
    generalize r c = b
    revert s p' p b
    decide
  have hconst : ∀ x y, δ x = δ y := fun x y => by
    induction (rel_of_isKnotDiagram hD x y).2 with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · simp only [δ, hedge', isOutgoing_edge, Bool.not_xor, Bool.xor_not, Bool.not_not]
      · exact (hopp a).symm
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  obtain ⟨b, hb⟩ : ∃ b, ∀ x, δ x = b := by
    rcases isEmpty_or_nonempty (Fin D.numCrossings) with he | ⟨⟨c⟩⟩
    · exact ⟨false, fun x => (he.false x.1).elim⟩
    · exact ⟨δ (c, 0), fun x => hconst x (c, 0)⟩
  have hs : ∀ c, r c = b ∧ D'.isPositive (e c) = D.isPositive c := fun c => by
    have h0 := hb (c, 0)
    have h1 := hb (c, 1)
    simp only [δ, φ, isOutgoing] at h0 h1
    revert h0 h1
    generalize D'.isPositive (e c) = p'
    generalize D.isPositive c = p
    generalize r c = u
    clear hb
    revert p' p u b
    decide
  cases b
  · refine Or.inl ⟨hfree, e, fun c => (hs c).2, fun x => ?_⟩
    have := hedge' x
    simp only [φ, (hs _).1, Bool.false_eq_true, if_false, add_zero] at this
    exact this
  · refine Or.inr ⟨hfree, e, fun c => (hs c).2, fun x => ?_⟩
    have := hedge' x
    simp only [φ, (hs _).1, if_true] at this
    erw [UnorientedDiagram.rotate_edge]
    show (e (D.edge x).1, (D.edge x).2) = ((D'.edge (e x.1, x.2 + 2)).1,
      (D'.edge (e x.1, x.2 + 2)).2 - 2)
    rw [← this, add_sub_cancel_right]

/-- The reversed code is the code of the reversed link. -/
theorem IsProjectionOf.reverse (hD : D.IsProjectionOf L) : D.reverse.IsProjectionOf L.reverse := by
  obtain ⟨C, _, P, hP⟩ := hD.1.exists_finite_crossingList
  obtain ⟨e₁, hv, hfree, hs⟩ := hD.exists_equiv hP
  obtain ⟨D', E, hD', hfree', hsign, hedge⟩ :=
    hD.exists_reverseComponents_slotEquiv hP hv hfree hs fun _ => true
  refine hD'.of_isIso ⟨hfree'.symm, E.symm, fun c => ?_, fun y => ?_⟩
  · have := hsign (E.symm c)
    simp only [Equiv.apply_symm_apply, Bool.xor_self, Bool.xor_false] at this
    exact this.symm
  · obtain ⟨c, s⟩ := y
    have h := hedge (E.symm c, s + 2)
    simp only [UnorientedDiagram.slotEquiv, Equiv.coe_fn_mk, if_true, Equiv.apply_symm_apply,
      show ∀ s : Fin 4, s + 2 + 2 = s by decide] at h
    show (E.symm (D'.edge (c, s)).1, (D'.edge (c, s)).2) =
      ((D.edge (E.symm c, s + 2)).1, (D.edge (E.symm c, s + 2)).2 - 2)
    rw [← h]
    simp [show ∀ u : Fin 4, u + 2 = u - 2 by decide]

/-- The reversed code represents the reversed link. -/
theorem Represents.reverse (hD : D.Represents L) : D.reverse.Represents L.reverse :=
  let ⟨M, hM, hDM⟩ := hD
  ⟨M.reverse, hM.reverse, hDM.reverse⟩

/-- Reversing a code twice gives it back. -/
theorem isIso_reverse_reverse (D : LinkDiagram) : D.reverse.reverse.IsIso D :=
  ⟨rfl, Equiv.refl _, fun _ => rfl, fun x => by
    erw [UnorientedDiagram.rotate_edge, UnorientedDiagram.rotate_edge]
    simp [sub_sub, add_assoc, show (2 : Fin 4) + 2 = 0 from rfl]
    rfl⟩

end LinkDiagram

/-- A knot or its reverse has each orientation of an unoriented code that represents it. -/
theorem UnorientedDiagram.Represents.represents_or_represents_reverse {D₀ : LinkDiagram}
    {D : UnorientedDiagram} {L : Link} (h : D.Represents L) (hL : L.IsKnot)
    (h₀ : D₀.toUnorientedDiagram.IsIso D) : D₀.Represents L ∨ D₀.Represents L.reverse := by
  obtain ⟨E, hE, r, hr⟩ := h
  have hK : E.IsKnotDiagram :=
    (hr.numComponents_eq.trans (hL : L.numComponents = 1) : E.numComponents = 1)
  have key : ∀ (L' : Link), E.Represents L' →
      D₀.Represents L' ∨ D₀.reverse.Represents L' := fun L' hL' =>
    (LinkDiagram.isIso_or_isIso_reverse hK (hE.trans h₀.symm)).imp hL'.of_isIso hL'.of_isIso
  have hi : Subsingleton (Fin L.numComponents) := by
    rw [show L.numComponents = 1 from hL]
    infer_instance
  obtain ⟨b, rfl⟩ : ∃ b, r = fun _ => b :=
    ⟨r ⟨0, by rw [show L.numComponents = 1 from hL]; exact one_pos⟩,
      funext fun i => congrArg r (Subsingleton.elim _ _)⟩
  cases b
  · rw [Link.reverseComponents_false] at hr
    refine (key L hr).imp id fun h => ?_
    exact h.reverse.of_isIso D₀.isIso_reverse_reverse
  · refine ((key L.reverse hr).imp id fun h => ?_).symm
    have := h.reverse.of_isIso D₀.isIso_reverse_reverse
    rwa [Link.reverse_reverse] at this

end Canon
