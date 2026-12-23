/-
The cobordism presented by one arc through one dotted unknot.
-/
import Canon.Lemmas.FiniteTypeFoundations.Examples.CapCobordism
import Canon.Lemmas.StatementNotions.EncircledArc.FrontBoundary
import Canon.Lemmas.StatementNotions.RelativeCobordism.DugUnique

/-!
# The cobordism presented by one arc through one dotted unknot

The diagram of one arc with its ends on the top, through one dotted unknot, presents the handlebody
`M_{0,1}` with its own boundary, on which the relative handlebodies from no ends to two ends are
built.

## Main results

* `StatementNotions.presentsCobordism_encircledArc`
-/

open FiniteTypeFoundations Metric Real Set
open StatementNotions.RelativeHandlebody

namespace StatementNotions

namespace EncircledArc

/-- Points far from the axis of the round solid torus are outside it. -/
theorem mem_outside_of_le {q : baseHandlebody 0 1}
    (h : 1 ≤ |(q : Space) 1| ∨ 1 ≤ |(q : Space) 0| ∨ (q : Space) 2 ≤ 0) : q ∈ outside := by
  change (1 / 12 : ℝ) ^ 2 ≤ coreDistSq 1 0 ((q : Space) - vertical)
  have e0 : ((q : Space) - vertical) 0 = (q : Space) 0 := by simp [vertical]
  have e1 : ((q : Space) - vertical) 1 = (q : Space) 1 := by simp [vertical]
  have e2 : ((q : Space) - vertical) 2 = (q : Space) 2 - 1 := by simp [vertical]
  rw [coreDistSq_one, e0, e1, e2]
  rcases h with h | h
  · have h1 : 1 ≤ (q : Space) 1 ^ 2 := (one_le_sq_iff_one_le_abs _).2 h
    linarith [sq_nonneg (√((q : Space) 0 ^ 2 + ((q : Space) 2 - 1) ^ 2) - 1 / 4)]
  · have h1 : 1 ≤ √((q : Space) 0 ^ 2 + ((q : Space) 2 - 1) ^ 2) := by
      rw [one_le_sqrt]
      rcases h with h | h
      · linarith [(one_le_sq_iff_one_le_abs _).2 h, sq_nonneg ((q : Space) 2 - 1)]
      · nlinarith [sq_nonneg ((q : Space) 0)]
    nlinarith [sq_nonneg ((q : Space) 1)]

theorem bottom_two (p : standardSurface 0) : (p : Space) 2 = 0 := by
  obtain ⟨-, -, -, ⟨h, -⟩ | ⟨i, -⟩⟩ := p.2
  exacts [h, i.elim0]

/-- The boundary of the handlebody is outside the round solid torus. -/
theorem mem_outside_of_boundary {q : baseHandlebody 0 1} (p : modelSurface 1 0)
    (h : (q : Space) = p) : q ∈ outside := by
  obtain ⟨x, (⟨p, hp, rfl⟩ | hp) | ⟨p, hp, rfl⟩⟩ := p
  · change (1 / 12 : ℝ) ^ 2 ≤ coreDistSq 1 0 ((q : Space) - vertical)
    rw [show (q : Space) = p + vertical from h, add_sub_cancel_right]
    obtain ⟨-, -, -, ⟨-, h⟩ | ⟨i, h⟩⟩ := hp
    · exact h 0
    · rw [Subsingleton.elim 0 i]
      exact h.ge
  · refine mem_outside_of_le ?_
    rw [h]
    rcases max_choice |x 0| |x 1| with e | e
    · exact Or.inr (Or.inl (hp.1.symm.trans e).le)
    · exact Or.inl (hp.1.symm.trans e).le
  · refine mem_outside_of_le (Or.inr (Or.inr ?_))
    have h2 : p 2 = 0 := bottom_two ⟨p, hp⟩
    rw [show (q : Space) = p - vertical from h]
    simp [vertical, h2]

/-- The handlebody with its own boundary is a front boundary of the relative handlebody of the two
components. -/
theorem isFrontBoundaryOf_tori {M : Cobordism 1 0} (e : M.carrier ≃ₜ baseHandlebody 0 1)
    (he : ∀ p, (e (M.param p) : Space) = p) : IsFrontBoundaryOf tori M := by
  obtain ⟨E, hE⟩ := exists_homeomorph_frontBoundary
  have key : ∀ (p : modelSurface 1 0) (q : baseHandlebody 0 1), (q : Space) = p →
      ((e.trans E.symm) (M.param p) : RelativeHandlebody tori) = front tori q := fun p q hq =>
    have ho := mem_outside_of_boundary p hq
    congrArg Subtype.val (E.symm_apply_eq.2 ((Subtype.ext ((he p).trans hq.symm)).trans
      (hE q ho (Or.inl ⟨q, (uncovered_iff q).2 (Or.inl ho), rfl⟩)).symm))
  refine ⟨e.trans E.symm, fun p => key (modelSide 1 0 p), fun p => key (modelTop 1 0 p),
    fun p q hq => key (modelBottom 1 0 p) q (hq.trans ?_)⟩
  refine congrArg (· - vertical) (PiLp.ext fun k => ?_)
  fin_cases k <;> simp [mirrored, bottom_two p]

end EncircledArc

open EncircledArc

/-- **One arc through one dotted unknot presents the handlebody** `M_{0,1}` with its boundary. -/
theorem presentsCobordism_encircledArc {M : Cobordism 1 0} :
    PresentsCobordism (s := 0) (t := 1) encircledArc (CobordismClass.mk M) ↔
      ∃ e : M.carrier ≃ₜ baseHandlebody 0 1, ∀ p, (e (M.param p) : Space) = p := by
  have h : ∀ {N : Cobordism 1 0} (e : N.carrier ≃ₜ baseHandlebody 0 1),
      (∀ p, (e (N.param p) : Space) = p) →
        PresentsCobordism (s := 0) (t := 1) encircledArc (CobordismClass.mk N) := fun {N} e he =>
    ⟨0, 1, archTangle diskRadius_mem 0, undottedTangle, tori, N, draws_archTangle diskRadius_mem,
      freeEndIsotopic_archTangle diskRadius_mem, areAttachingMaps_tori,
      isFrontBoundaryOf_tori e he, rfl⟩
  refine ⟨fun hM => ?_, fun ⟨e, he⟩ => h e he⟩
  obtain ⟨N, e, he⟩ := exists_capCobordism 1
  let t : standardHandlebody 1 ≃ₜ baseHandlebody 0 1 :=
    ((Homeomorph.addRight vertical).image _).trans (.setCongr baseHandlebody_eq.symm)
  have ht : ∀ p, ((e.trans t) (N.param p) : Space) = p := fun p => by
    change (e (N.param p) : Space) + vertical = p
    rw [he, sub_add_cancel]
  obtain ⟨F, hF, -⟩ := Cobordism.equivalent_of_mk_eq (hM.unique (h _ ht))
  exact ⟨F.trans (e.trans t), fun p => (congrArg (fun x => ((e.trans t) x : Space)) (hF p)).trans
    (ht p)⟩

end StatementNotions
