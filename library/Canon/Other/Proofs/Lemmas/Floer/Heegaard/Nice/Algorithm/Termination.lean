import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Algorithm.Slide

/-!
# Every unmarked region can be made a bigon or a square

In a class of square maps closed under fingers and slides, in which the parts off the beta circles
are planar and every face is reached from a marked one without crossing alpha circles, some map
reachable from each has at most four darts in every unmarked face. This is the combinatorial part
of the algorithm of Sarkar and Wang.
-/

noncomputable section

namespace Canon.Floer.Heegaard.SquareMap

/-- With a bad face there is a finite sequence of moves that lowers the complexity. -/
theorem exists_reflTransGen_complexity_lt {M : SquareMap} (hpl : M.IsPlanar)
    (hcov : M.IsCovered) (hbad : ∃ x, M.IsBad x) :
    ∃ N, Relation.ReflTransGen Step M N ∧ N.complexity < M.complexity := by
  obtain ⟨t, ht⟩ := exists_isPivot hcov hbad
  rcases exists_finger_or_slide hpl ht.isBad (M.dist t) with
    ⟨j, N, hj, hjn, hN, hne⟩ | ⟨j, N, hjn, hN, hret⟩
  · have ha : M.CanPush t (M.pushEdges t j N) :=
      hN.canPush (not_isPassable_corner ht.isBad j) le_rfl (parity_corner t j)
        (fun hm => ht.isBad.1 ((sameFace_corner t j).marked_iff.2 hm)) ht.isBad.1
    exact ⟨_, ht.reflTransGen_push hN hne ha,
      IsPivot.complexity_push_lt ht hN ha hne hj hjn hcov⟩
  · have hs := ht.canSlide hN hret hjn
    exact ⟨M.slide t _ hs, .single (Or.inr ⟨t, _, hs,
      ⟨⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => .rfl⟩⟩⟩),
      IsPivot.complexity_slide_lt ht hN hret hjn hs hcov⟩

/-- From every map of a class closed under the two moves, in which the parts off the beta circles
are planar and every face is covered, moves lead to a map of the class whose unmarked faces have
at most four darts. -/
theorem exists_reflTransGen_half_le_two (P : SquareMap → Prop)
    (hstep : ∀ M N, P M → M.Step N → P N) (hreg : ∀ M, P M → M.IsPlanar ∧ M.IsCovered)
    (M : SquareMap) (hM : P M) :
    ∃ N, P N ∧ Relation.ReflTransGen Step M N ∧ ∀ x, ¬ N.marked x → N.half x ≤ 2 := by
  have hclosed : ∀ {A B}, Relation.ReflTransGen Step A B → P A → P B := fun h hA => by
    induction h with
    | refl => exact hA
    | tail _ h ih => exact hstep _ _ ih h
  suffices key : ∀ c, ∀ M, P M → M.complexity = c →
      ∃ N, P N ∧ Relation.ReflTransGen Step M N ∧ ∀ x, ¬ N.marked x → N.half x ≤ 2 from
    key _ M hM rfl
  intro c
  induction c using WellFoundedLT.induction with
  | _ c ih =>
    intro M hM hc
    by_cases hbad : ∃ x, M.IsBad x
    · obtain ⟨N, hMN, hlt⟩ := exists_reflTransGen_complexity_lt (hreg M hM).1 (hreg M hM).2 hbad
      obtain ⟨N', hN', hNN', hnice⟩ := ih _ (hc ▸ hlt) N (hclosed hMN hM) rfl
      exact ⟨N', hN', hMN.trans hNN', hnice⟩
    · push Not at hbad
      exact ⟨M, hM, .refl, fun x hx => not_lt.1 fun h => hbad x ⟨hx, h⟩⟩

end Canon.Floer.Heegaard.SquareMap

end
