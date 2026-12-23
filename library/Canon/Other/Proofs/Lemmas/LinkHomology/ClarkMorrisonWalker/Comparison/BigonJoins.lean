import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.BigonChains
import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.ReidemeisterTwo
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.BigonCorners

/-!
# The points joined by the surfaces of a second move

The surfaces of a second move join a point to the points off the bigon on the circle of its copy
in the resolution where the strands pass through, and their seams lead along that circle.

## Main results

* `ClarkMorrisonWalker.bigonJoin_spec`, `ClarkMorrisonWalker.exists_bigonJoin`;
* `ClarkMorrisonWalker.rel_bigonMate`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open LinkHomology Sum UnorientedDiagram

variable {D D' : LinkDiagram} (M : ReidemeisterTwoData D D')

/-- Two points share a circle where the strands pass through in every state or in none. -/
theorem markedCircle_freeCircle_eq {k : Fin D.numFreeCircles}
    {q : MarkedPoint D'.toUnorientedDiagram}
    (h : markedCircle q {M.crossingB} = markedCircle (M.freeCircle k) {M.crossingB})
    (B : Finset (Fin D.numCrossings)) :
    markedCircle (M.identify (inr k)) (M.liftState B) = markedCircle q (M.liftState B) := by
  show markedCircle (M.freeCircle k) _ = _
  rcases hf : M.freeCircle k with x | i <;> rcases q with y | j <;> rw [hf] at h
  · have hl := M.isLost_freeCircle hf
    rw [markedCircle_inl_eq_iff] at h ⊢
    rw [M.stateSetoid_of_isLost (M.crossingA_not_mem_liftState B) (M.crossingB_mem_liftState B) hl]
    exact (M.stateSetoid_of_isLost (by simp [M.crossingA_ne_crossingB])
      (Finset.mem_singleton_self _) hl).1 (.symm _ _ h)
  · exact absurd h (markedCircle_inr_ne_inl _ _ _)
  · exact absurd h.symm (markedCircle_inr_ne_inl _ _ _)
  · exact congrArg (fun p => markedCircle p (M.liftState B)) ((markedCircle_inr_eq_iff _).1 h)

variable {M}

/-- Steps along the strands through the bigon stay on one circle where they pass through. -/
theorem stateSetoid_of_bigonStep {x y : Fin D'.numCrossings × Fin 4}
    (h : Relation.EqvGen (BigonStep M) x y) (B : Finset (Fin D.numCrossings)) :
    D'.stateSetoid (M.liftState B) x y := by
  refine Setoid.eqvGen_le (s := D'.stateSetoid (M.liftState B)) ?_ h
  rintro u v (rfl | ⟨hu, rfl⟩)
  · exact .rel _ _ (.inl rfl)
  · refine .rel _ _ (.inr ?_)
    rcases hu with hu | hu <;>
      simp [smoothPartner, hu, M.crossingA_ne_crossingB, M.crossingA_not_mem_liftState B,
        M.crossingB_mem_liftState B]

/-- Joined points lie on one circle where the strands pass through, the upper one off the
bigon. -/
theorem bigonJoin_spec {z z' : EndPoint D D'} (h : bigonJoin M z z') :
    ∃ P Q, z = inl P ∧ z' = inr Q ∧ ¬M.IsInnerPoint Q ∧ ∀ B,
      markedCircle (M.identify P) (M.liftState B) = markedCircle Q (M.liftState B) := by
  rcases z with (x | k) | _
  · rcases z' with _ | q
    · exact h.elim
    refine ⟨_, _, rfl, rfl, ?_⟩
    rcases h with rfl | ⟨y, rfl, -, hout, hy⟩
    · exact ⟨fun ⟨w, e, hw⟩ => M.not_isInner_old x.1 x.2 (inl_injective e ▸ hw),
        fun _ => rfl⟩
    · exact ⟨(isOuterPoint_bigon_iff M _).1 hout, fun B =>
        (markedCircle_inl_eq_iff _).2 (stateSetoid_of_bigonStep hy B)⟩
  · rcases z' with _ | q
    · exact h.elim
    exact ⟨_, _, rfl, rfl, (isOuterPoint_bigon_iff M _).1 h.1,
      markedCircle_freeCircle_eq M h.2⟩
  · rcases z' with _ | q <;> exact h.elim

/-- A point off the bigon is joined to a point on the same circle where the strands pass
through. -/
theorem exists_bigonJoin {Q : MarkedPoint D'.toUnorientedDiagram} (hQ : ¬M.IsInnerPoint Q) :
    ∃ P, bigonJoin M (inl P) (inr Q) := by
  by_cases hold : ∃ x : Fin D.numCrossings × Fin 4, Q = inl (M.old x.1, x.2)
  · exact hold.imp' inl fun x hx => .inl hx
  by_cases hz : ∃ y z, Q = inl y ∧
      generatedSetoid D'.edge M.runStep (Prod.map M.old id z) y
  · obtain ⟨y, z, rfl, hyz⟩ := hz
    refine ⟨inl z, .inr ⟨y, rfl, ?_, (isOuterPoint_bigon_iff M _).2 hQ, ?_⟩⟩
    · rcases eq_old_or_new M y.1 with ⟨d, hd⟩ | hn
      · exact absurd ⟨(d, y.2), congrArg inl (Prod.ext hd.symm rfl)⟩ hold
      · exact hn
    · exact (eqvGen_bigonStep_iff M _ _).2 hyz
  · obtain ⟨k, hk⟩ := (M.freeCircle_range (markedCircle Q {M.crossingB})).2 fun c u h => by
      rcases Q with y | i
      · change _ = D'.circleThrough _ y at h
        refine hz ⟨y, (c, u), rfl, ?_⟩
        have hst := (D'.circleThrough_eq_iff _).1 h
        by_contra hne
        have hl : M.IsLost y := fun z hz' => hz ⟨y, z, rfl, .symm _ _ hz'⟩
        exact hne (.symm _ _ ((M.stateSetoid_of_isLost (by simp [M.crossingA_ne_crossingB])
          (Finset.mem_singleton_self _) hl).1 (.symm _ _ hst)))
      · exact markedCircle_inr_ne_inl _ _ _ h.symm
    exact ⟨inr k, (isOuterPoint_bigon_iff M _).2 hQ, hk.symm⟩

/-- The seams join a slot to its copy, or two slots of the new crossings, on the two sides of the
bigon or on the two strands through it. -/
theorem rel_bigonMate {B : Finset (Fin D.numCrossings)} {x : Fin D'.numCrossings}
    (hx : x = M.crossingA ∨ x = M.crossingB) {r : Setoid (EndPoint D D')}
    (hold : ∀ c u, r (inl (inl (c, u))) (inr (inl (M.old c, u))))
    (h₀ : r (inr (inl (M.crossingA, M.s))) (inr (inl (M.crossingB, M.t))))
    (h₃ : r (inr (inl (M.crossingA, M.s + 3))) (inr (inl (M.crossingB, M.t + 1))))
    (h₁ : r (inr (inl (M.crossingA, M.s + 1))) (inr (inl (M.crossingB, M.t + 3))))
    (h₂ : r (inr (inl (M.crossingA, M.s + 2))) (inr (inl (M.crossingB, M.t + 2))))
    (z : BoundarySide (disorientedSmoothing D B)
      (disorientedSmoothing D' (insert x (B.image M.old)))) :
    r (sidePoint z) (sidePoint (bigonMate M B (insert x (B.image M.old)) z.1, z.2)) := by
  have hcopy : ∀ c (hc : IsDisorientedAt D B c)
      (hc' : IsDisorientedAt D' (insert x (B.image M.old)) (M.old c)) (t b : Bool),
      markSlot D' (insert x (B.image M.old)) (⟨M.old c, hc'⟩, t) b =
        (M.old c, (markSlot D B (⟨c, hc⟩, t) b).2) := fun c hc hc' t b => by
    simp [markSlot, show D'.isPositive (M.old c) = D.isPositive c from (M.isPositive_eq c).symm]
  obtain ⟨⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩, b⟩ := z
  all_goals dsimp only
  · have hc' := (isDisorientedAt_bigonState_old M hx c).2 hc
    erw [show bigonMate M B _ (inl (⟨c, hc⟩, t)) = inr (⟨M.old c, hc'⟩, t) from dif_pos hc']
    show r (inl (inl (markSlot D B (⟨c, hc⟩, t) b))) (inr (inl _))
    rw [hcopy c hc hc' t b]
    exact hold c _
  rcases eq_old_or_new M c with ⟨d, rfl⟩ | hn
  · have hd := (isDisorientedAt_bigonState_old M hx d).1 hc
    erw [bigonMate_inr_old hc, dif_pos hd]
    show r (inr (inl (markSlot D' _ (⟨M.old d, hc⟩, t) b))) (inl (inl _))
    rw [hcopy d hd hc t b]
    exact r.symm (hold d _)
  have hab : ∀ {y}, y = M.crossingA ∨ y = M.crossingB →
      IsDisorientedAt D' (insert x (B.image M.old)) y := fun hy =>
    (isDisorientedAt_bigonState_new M hx hy).2 ((isDisorientedAt_bigonState_new M hx hn).1 hc)
  have key : ∀ t b, r (inr (inl (markSlot D' _ (⟨M.crossingA, hab (.inl rfl)⟩, t) b)))
      (inr (inl (markSlot D' _ (⟨M.crossingB, hab (.inr rfl)⟩, !t) b))) := by
    intro t b
    have hs := M.s_even
    simp only [markSlot, isPositive_crossingB M, t_eq_s_add_two M] at h₀ h₁ h₂ h₃ ⊢
    revert h₀ h₁ h₂ h₃ hs
    generalize M.s = u
    cases D'.isPositive M.crossingA <;> cases t <;> cases b <;> fin_cases u <;>
      simp +contextual
  have hne := M.crossingA_ne_crossingB
  rcases hn with rfl | rfl
  · erw [bigonMate_inr_new hc (.inl rfl),
      dif_pos (by simpa only [Equiv.swap_apply_left] using hab (.inr rfl))]
    simp only [Equiv.swap_apply_left]
    exact key t b
  · erw [bigonMate_inr_new hc (.inr rfl),
      dif_pos (by simpa only [Equiv.swap_apply_right] using hab (.inl rfl))]
    simp only [Equiv.swap_apply_right]
    have := r.symm (key (!t) b)
    rwa [Bool.not_not] at this

/-- The slots at the two ends of a seam between the new crossings share their circle where the
strands pass through. -/
theorem stateSetoid_bigonPairs (B : Finset (Fin D.numCrossings)) :
    D'.stateSetoid (M.liftState B) (M.crossingA, M.s) (M.crossingB, M.t) ∧
    D'.stateSetoid (M.liftState B) (M.crossingA, M.s + 3) (M.crossingB, M.t + 1) ∧
    D'.stateSetoid (M.liftState B) (M.crossingA, M.s + 1) (M.crossingB, M.t + 3) ∧
    D'.stateSetoid (M.liftState B) (M.crossingA, M.s + 2) (M.crossingB, M.t + 2) := by
  have pa := (ReidemeisterTwoData.smoothPartner_even (M.liftState B) M.crossingA M.s_even).2
    (M.crossingA_not_mem_liftState B)
  have pb := (ReidemeisterTwoData.smoothPartner_even (M.liftState B) M.crossingB M.t_even).1
    (M.crossingB_mem_liftState B)
  have h₀ : D'.stateSetoid (M.liftState B) (M.crossingA, M.s) (M.crossingB, M.t) :=
    .rel _ _ (.inl M.edge_s)
  have h₃ : D'.stateSetoid (M.liftState B) (M.crossingA, M.s + 3) (M.crossingB, M.t + 1) :=
    .rel _ _ (.inl M.edge_s_add_three)
  exact ⟨h₀, h₃,
    .trans _ _ _ (.rel _ _ (.inr pa.2.1)) (.trans _ _ _ h₀
      (.symm _ _ (.rel _ _ (.inr pb.2.2.2)))),
    .trans _ _ _ (.rel _ _ (.inr pa.2.2.1)) (.trans _ _ _ h₃
      (.symm _ _ (.rel _ _ (.inr pb.2.2.1))))⟩

end Canon.ClarkMorrisonWalker

end
