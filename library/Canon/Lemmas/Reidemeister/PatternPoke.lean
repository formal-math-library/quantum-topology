/-
Pushing a corner of a polygon across an edge is a bigon move of the signed Gauss code.
-/
import Canon.Lemmas.Reidemeister.CyclicPolygon
import Canon.Lemmas.Reidemeister.PatternCode

/-!
# The poke and the bigon move

When the corner between two consecutive edges of a polygonal configuration is pushed across a
third edge, the crossing pattern changes by `Reidemeister.Pattern.Poke`: two crossings appear.
Here this change is read on the signed Gauss codes of the two patterns
(`Reidemeister.PatternCode`): the two new crossings bound a bigon of the second code, and the
first code is the second one with these two crossings removed.

* `Reidemeister.PatternCode.poke_passages`: the two new crossings, whichever strand is the upper
  one.
* `Reidemeister.PatternCode.exists_isBigon_of_poke`: the main result.
-/

namespace Reidemeister

namespace PatternCode

variable {K : Type*} {m : ℕ} {C C' : Type*} {P Q : Pattern (K × ZMod m)}
  {θ θ' : K × ZMod m → K × ZMod m → ℝ} {G : GaussCode C} {G' : GaussCode C'}
  {edge : C → Bool → K × ZMod m} {edge' : C' → Bool → K × ZMod m}

/-- **The two crossings of a poke.**  Let the pattern `Q` arise from the pattern `P` by pushing
the corner between the edges `a` and the next one across the edge `b`, and let `X` and `Y` be the
crossings of the code of `Q` at which the passages `(X, β)` and `(Y, β)` are the visits of the two
edges of the corner to `b`.  Then `X` and `Y` are different crossings of opposite signs, the
passage `(Y, β)` follows `(X, β)`, the other two passages follow each other, and the code of `P`
is the code of `Q` with `X` and `Y` removed, read on the remaining crossings. -/
theorem poke_passages [Finite K] [NeZero m] [DecidableEq C'] (hP : PatternCode P θ G edge)
    (hQ : PatternCode Q θ' G' edge') (hPv : P.IsValid (cyclicNext K m))
    (hQv : Q.IsValid (cyclicNext K m)) {a b : K × ZMod m} (hK : P.Poke (cyclicNext K m) Q a b)
    {X Y : C'} {β : Bool} (hX1 : edge' X β = a) (hX2 : edge' X (!β) = b)
    (hY1 : edge' Y β = cyclicNext K m a) (hY2 : edge' Y (!β) = b) :
    X ≠ Y ∧ G'.sgn X ≠ G'.sgn Y ∧ G'.nxt (X, β) = (Y, β) ∧
      (G'.nxt (X, !β) = (Y, !β) ∨ G'.nxt (Y, !β) = (X, !β)) ∧
      ∃ f : C → C', G.Embeds ((G'.kill Y).kill X) f ∧ (∀ c, (c = X ∨ c = Y) ↔ ∀ c₀, f c₀ ≠ c) ∧
        ∀ c d, edge' (f c) d = edge c d := by
  obtain ⟨hba, hbn, han⟩ := hK.ne
  obtain ⟨hqa, hqn⟩ := hK.cross_new
  have hqa' := hQv.cross_symm _ _ hqa
  have hqn' := hQv.cross_symm _ _ hqn
  have hXY : X ≠ Y := by
    rintro rfl
    exact han (hX1.symm.trans hY1)
  -- the crossings of the three edges in the second pattern, apart from the new ones, are old
  have hold_a : ∀ d, Q.cross a d → d ≠ b → P.cross a d := by
    intro d hd hdb
    rcases hK.cross_old a d hd with h | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h hdb
    · exact absurd h.symm hba
    · exact absurd h han
    · exact absurd h.symm hba
  have hold_n : ∀ d, Q.cross (cyclicNext K m a) d → d ≠ b → P.cross (cyclicNext K m a) d := by
    intro d hd hdb
    rcases hK.cross_old _ d hd with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h.symm han
    · exact absurd h.symm hbn
    · exact absurd h hdb
    · exact absurd h.symm hbn
  have hold_b : ∀ d, Q.cross b d → d ≠ a → d ≠ cyclicNext K m a → P.cross b d := by
    intro d hd hda hdn
    rcases hK.cross_old b d hd with h | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd h hba
    · exact absurd h hda
    · exact absurd h hbn
    · exact absurd h hdn
  -- the polygons have at least two edges
  have hm : 2 ≤ m := by
    have h1 : m ≠ 1 := by
      intro h1
      have h0 : (1 : ZMod m) = 0 := ZMod.one_eq_zero_iff.2 h1
      apply han
      show a = (a.1, a.2 + 1)
      rw [h0, add_zero]
    have := NeZero.pos m
    omega
  -- the two visits of the corner follow each other
  have hcorner : G'.nxt (X, β) = (Y, β) := by
    refine hQ.nxt_eq_of_last_first hm hQv (q := (X, β)) (q' := (Y, β)) ?_ ?_ ?_
    · show edge' Y β = ((edge' X β).1, (edge' X β).2 + 1)
      rw [hY1, hX1]
      rfl
    · intro d hd
      have hd' : Q.cross a d := by
        rw [← hX1]
        exact hd
      show ¬ Q.before (edge' X β) (edge' X (!β)) d
      rw [hX1, hX2]
      by_cases hdb : d = b
      · subst hdb
        exact hQv.before_irrefl a d
      · exact hQv.before_asymm hd' hqa (hK.last d (hold_a d hd' hdb))
    · intro d hd
      have hd' : Q.cross (cyclicNext K m a) d := by
        rw [← hY1]
        exact hd
      show ¬ Q.before (edge' Y β) d (edge' Y (!β))
      rw [hY1, hY2]
      by_cases hdb : d = b
      · subst hdb
        exact hQv.before_irrefl _ d
      · exact hQv.before_asymm hqn hd' (hK.first d (hold_n d hd' hdb))
  -- the two visits of the third edge follow each other
  have hadj : ∀ d, Q.cross b d → d ≠ a → d ≠ cyclicNext K m a →
      (Q.before b d a ↔ Q.before b d (cyclicNext K m a)) :=
    fun d hd hda hdn => hK.adj d (hold_b d hd hda hdn)
  have hX3 : edge' X (!(!β)) = a := by
    rw [Bool.not_not]
    exact hX1
  have hY3 : edge' Y (!(!β)) = cyclicNext K m a := by
    rw [Bool.not_not]
    exact hY1
  have hstrand : G'.nxt (X, !β) = (Y, !β) ∨ G'.nxt (Y, !β) = (X, !β) := by
    rcases hQv.before_total b a _ hqa' hqn' han with h | h
    · exact Or.inl (hQ.nxt_eq_of_adj hQv hX2 hX3 hY2 hY3 hadj h)
    · exact Or.inr (hQ.nxt_eq_of_adj hQv hY2 hY3 hX2 hX3
        (fun d hd h1 h2 => (hadj d hd h2 h1).symm) h)
  -- the two crossings have opposite signs
  have hsgn : G'.sgn X ≠ G'.sgn Y := by
    have sX := hQ.sgn_iff X
    have sY := hQ.sgn_iff Y
    have hl := hK.left_new
    intro heq
    rw [heq] at sX
    cases β
    · rw [Bool.not_false] at hX2 hY2
      rw [hX2, hX1] at sX
      rw [hY2, hY1] at sY
      have l1 := hQv.left_iff a b hqa
      have l2 := hQv.left_iff _ b hqn
      tauto
    · rw [Bool.not_true] at hX2 hY2
      rw [hX1, hX2] at sX
      rw [hY1, hY2] at sY
      tauto
  -- the old crossings
  obtain ⟨f, hf⟩ := hP.exists_map hQ fun c d h1 h2 => ⟨hK.cross c d h1, (hK.over c d h1).1 h2⟩
  have hnotX : ∀ c₀, f c₀ ≠ X := by
    intro c₀ h
    have e1 : edge c₀ β = a := by rw [← hf, h, hX1]
    have e2 : edge c₀ (!β) = b := by rw [← hf, h, hX2]
    have hc : P.cross (edge c₀ β) (edge c₀ (!β)) := hP.cross_passage hPv (c₀, β)
    rw [e1, e2] at hc
    exact hK.not_cross.1 hc
  have hnotY : ∀ c₀, f c₀ ≠ Y := by
    intro c₀ h
    have e1 : edge c₀ β = cyclicNext K m a := by rw [← hf, h, hY1]
    have e2 : edge c₀ (!β) = b := by rw [← hf, h, hY2]
    have hc : P.cross (edge c₀ β) (edge c₀ (!β)) := hP.cross_passage hPv (c₀, β)
    rw [e1, e2] at hc
    exact hK.not_cross.2 hc
  have hrange : ∀ c, c ≠ X → c ≠ Y → ∃ c₀, f c₀ = c := by
    intro c hcX hcY
    rcases hK.cross_old _ _ (hQ.cross c) with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨c₀, e1, e2⟩ := hP.exists_crossing _ _ h ((hK.over _ _ h).2 (hQ.over c))
      exact ⟨c₀, hQ.injective _ _ (by rw [hf, e1]) (by rw [hf, e2])⟩
    · have := hQ.passage_ext hQv (q := (c, true)) (q' := (X, β)) (h1.trans hX1.symm)
        (h2.trans hX2.symm)
      exact absurd (congrArg Prod.fst this) hcX
    · have := hQ.passage_ext hQv (q := (c, false)) (q' := (X, β)) (h2.trans hX1.symm)
        (h1.trans hX2.symm)
      exact absurd (congrArg Prod.fst this) hcX
    · have := hQ.passage_ext hQv (q := (c, true)) (q' := (Y, β)) (h1.trans hY1.symm)
        (h2.trans hY2.symm)
      exact absurd (congrArg Prod.fst this) hcY
    · have := hQ.passage_ext hQv (q := (c, false)) (q' := (Y, β)) (h2.trans hY1.symm)
        (h1.trans hY2.symm)
      exact absurd (congrArg Prod.fst this) hcY
  -- the first code is the second one with the two new crossings removed
  have hcs : [X, Y].Nodup := by simp [hXY]
  obtain ⟨e1, e2⟩ := killList_nxt_map hP hQ hPv hQv hcs (fun q => (f q.1, q.2))
    (fun q => by simp [hnotX, hnotY])
    (fun c hc => by
      have h1 : c.1 ≠ X := fun h => hc (by simp [h])
      have h2 : c.1 ≠ Y := fun h => hc (by simp [h])
      obtain ⟨c₀, hc₀⟩ := hrange c.1 h1 h2
      exact ⟨(c₀, c.2), by simp [hc₀]⟩)
    (fun _ d => d) (fun q => hf _ _) (fun q => hf _ _) hK.before
  refine ⟨hXY, hsgn, hcorner, hstrand, f, ⟨hP.map_injective hf, e1, fun c => ?_, e2⟩,
    fun c => ⟨?_, fun h => ?_⟩, hf⟩
  · exact hP.sgn_eq_of_left_iff hQ (fun d => hf c d) (hK.left _ _ (hP.cross c))
  · rintro (rfl | rfl)
    · exact hnotX
    · exact hnotY
  · by_contra hcon
    obtain ⟨c₀, hc₀⟩ := hrange c (fun e => hcon (Or.inl e)) (fun e => hcon (Or.inr e))
    exact h c₀ hc₀

/-- **The poke is a bigon move.**  Let `G` and `G'` be the codes of two valid patterns, the
second arising from the first by pushing the corner between the edge `a` and the next edge across
the edge `b`.  Then the two new crossings bound a bigon of `G'`, and `G` is the code `G'` with
these two crossings removed, read on the remaining crossings. -/
theorem exists_isBigon_of_poke [Finite K] [NeZero m] [DecidableEq C']
    (hP : PatternCode P θ G edge) (hQ : PatternCode Q θ' G' edge')
    (hPv : P.IsValid (cyclicNext K m)) (hQv : Q.IsValid (cyclicNext K m)) {a b : K × ZMod m}
    (hK : P.Poke (cyclicNext K m) Q a b) :
    ∃ (x y : C') (f : C → C'), G'.IsBigon x y ∧ G.Embeds ((G'.kill y).kill x) f ∧
      (∀ c, (c = x ∨ c = y) ↔ ∀ c₀, f c₀ ≠ c) ∧ ∀ c d, edge' (f c) d = edge c d := by
  obtain ⟨hqa, hqn⟩ := hK.cross_new
  by_cases ho : Q.over a b
  · -- the corner passes over the edge
    obtain ⟨X, hX1, hX2⟩ := hQ.exists_crossing a b hqa ho
    obtain ⟨Y, hY1, hY2⟩ := hQ.exists_crossing _ b hqn (hK.over_new.1 ho)
    obtain ⟨hXY, hsgn, h1, h2, f, hf, hr, he⟩ :=
      poke_passages hP hQ hPv hQv hK (β := true) hX1 hX2 hY1 hY2
    exact ⟨X, Y, f, ⟨hXY, hsgn, h1, h2⟩, hf, hr, he⟩
  · -- the corner passes under the edge
    have ho' : Q.over b a := (hQv.over_iff a b hqa).2 ho
    have hon : Q.over b (cyclicNext K m a) :=
      (hQv.over_iff _ b hqn).2 fun h => ho (hK.over_new.2 h)
    obtain ⟨X, hX1, hX2⟩ := hQ.exists_crossing b a (hQv.cross_symm _ _ hqa) ho'
    obtain ⟨Y, hY1, hY2⟩ := hQ.exists_crossing b _ (hQv.cross_symm _ _ hqn) hon
    obtain ⟨hXY, hsgn, h1, h2, f, hf, hr, he⟩ :=
      poke_passages hP hQ hPv hQv hK (β := false) hX2 hX1 hY2 hY1
    rcases h2 with h2 | h2
    · exact ⟨X, Y, f, ⟨hXY, hsgn, h2, Or.inl h1⟩, hf, hr, he⟩
    · refine ⟨Y, X, f, ⟨hXY.symm, hsgn.symm, h2, Or.inr h1⟩, ?_, fun c => ?_, he⟩
      · rw [GaussCode.kill_comm G' hXY]
        exact hf
      · rw [or_comm]
        exact hr c

end PatternCode

end Reidemeister
