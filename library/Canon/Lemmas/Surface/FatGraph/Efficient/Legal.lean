/-
A fat map all of whose iterates are immersed never degenerates a turn of an image.
-/
import Canon.Lemmas.Surface.FatGraph.BlowUpComp
import Canon.Lemmas.Surface.FatGraph.Efficient.Weights

/-!
# Legality from immersed iterates

* `Surface.FatGraph.FatMap.pinched_of_turnKey_eq_zero`: a degenerate turn is pinched.
* `Surface.FatGraph.FatMap.turnKey_lift`: the image of a turn is a turn of the composite.
* `Surface.FatGraph.FatMap.isLegal_of_isImmersed_iter`: if all iterates are immersed, the map is
  legal.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G H K : FatGraph}

namespace FatMap

/-- A degenerate turn is pinched. -/
theorem pinched_of_turnKey_eq_zero (g : FatMap G H) {x y : g.Strands} (hxy : x.SameVertex y)
    (hx : ¬ x.IsMarked) (hne : x ≠ y) (h0 : g.turnKey x y = 0) :
    g.Pinched x y ∨ g.Pinched y x := by
  have hv := g.sameVertex_over hxy
  have hyx := g.strandSameVertex_symm hxy
  -- a free arc without darts is a bundle without marked strands
  have free : ∀ {a b : g.Strands}, a.SameVertex b → g.IsFree a b → g.lt a b → g.Pinched a b :=
    fun hab hf hl => ⟨hab, hl, fun u hu h₁ h₂ => hf u hu (cycBtw_of_lt_of_lt h₁ h₂)⟩
  by_cases hm : x.over ∈ H.marked
  · by_cases hf : g.IsFree x y
    · rw [g.turnKey_of_isFree hm hf, g.arcLen_eq_zero_iff hv] at h0
      exact Or.inl (free hxy hf h0)
    · have hf' : g.IsFree y x :=
        not_not.1 fun h => hf ((g.isFree_iff_not_isFree hxy hx hne hm).2 h)
      rw [g.turnKey_of_not_isFree hm hf] at h0
      split_ifs at h0 with h1
      · exact Or.inr (free hyx hf' ((g.arcLen_eq_zero_iff hv.symm).1 h1))
      · have := g.arcLen_le_valence hv.symm
        rw [valence_eq_of_sameVertex hv] at this
        have := keyBound_of_mem hm
        omega
  · rw [g.turnKey_of_notMem hm] at h0
    split_ifs at h0 with ho
    · have hfree : ∀ a b : g.Strands, H.SameVertex a.over x.over → g.IsFree a b :=
        fun a b ha u hu hb => hm (ha.mem_marked.1
          ((g.sameVertex_over_of_cycBtw hb).1.mem_marked.2 (g.over_mem_marked hu)))
      rcases g.lt_total x y ho hne with hl | hl
      · exact Or.inl (free hxy (hfree x y (SameVertex.refl H _)) hl)
      · exact Or.inr (free hyx (hfree y x hv.symm) hl)
    · exact absurd h0 (steps_pos hv).ne'

variable {f : FatMap G H} {g : FatMap H K} {p : FatMap G K}

/-- The turn over a turn has the image of its key. -/
theorem turnKey_lift (hp : p.IsLexComp g f) {x y : f.Strands} (hxy : x.SameVertex y)
    (hx : ¬ x.IsMarked) (hne : x ≠ y) (h0 : f.turnKey x y ≠ 0) :
    p.turnKey (hp.lift x (g.first x.over) rfl) (hp.lift y (g.first y.over) rfl) =
      g.imageKey (x.over, f.turnKey x y) := by
  obtain ⟨hc, hm⟩ := (f.turnKey_mate hxy hx hne).2 h0
  have hb : H.mateDart (x.over, f.turnKey x y) = y.over := congrArg Prod.fst hm
  set X := hp.lift x (g.first x.over) rfl with hX
  set Y := hp.lift y (g.first y.over) rfl with hY
  have hXY : X.SameVertex Y := IsLexComp.sameVertex_lift hxy rfl rfl
  have hXu : ¬ X.IsMarked := fun h => hx (IsLexComp.isMarked_lift.1 h).1
  have hyu : ¬ y.IsMarked := fun h => hx ((f.isMarked_iff_of_sameVertex hxy).2 h)
  have hYu : ¬ Y.IsMarked := fun h => hyu (IsLexComp.isMarked_lift.1 h).1
  have hXo : X.over = (g.first x.over).over := IsLexComp.over_lift
  have hYo : Y.over = (g.first y.over).over := IsLexComp.over_lift
  by_cases hmx : x.over ∈ H.marked
  · have hv := f.sameVertex_over hxy
    have hK : X.over ∈ K.marked := hXo ▸ g.over_mem_marked (g.isMarked_first hmx)
    obtain ⟨m, hmm, hmv⟩ := f.exists_isMarked_over hmx
    have hM : (hp.lift m (g.first m.over) rfl).IsMarked := IsLexComp.isMarked_lift.2 ⟨hmm, rfl⟩
    by_cases hle : f.turnKey x y ≤ H.valence x.over
    · obtain ⟨he, hf⟩ := f.turnKey_eq_arcLen hxy h0 hle
      have hbtw : CycBtw f.lt m x y :=
        (f.cycBtw_or_cycBtw_of_isMarked hxy hx hne hmm hmv).resolve_right
          fun h => f.not_isFree_of_cycBtw hmm h hf
      rw [p.turnKey_of_isFree hK (show p.IsFree X Y from p.isFree_of_cycBtw hXY hXu hM
          (IsLexComp.cycBtw_lift_first _ _ _ hbtw)),
        g.imageKey_of_le hmx hle, hb]
      refine IsLexComp.arcLen_lift fun ⟨e, hl⟩ => h0 ?_
      rw [he, f.arcLen_of_lt hl]
    · have hf : ¬ f.IsFree x y := fun hf => hle (by
        rw [f.turnKey_of_isFree hmx hf]
        exact f.arcLen_le_valence hv)
      have hbtw : CycBtw f.lt m y x :=
        (f.cycBtw_or_cycBtw_of_isMarked hxy hx hne hmm hmv).resolve_left
          fun h => hf (f.isFree_of_cycBtw hxy hx hmm h)
      rw [p.turnKey_of_not_isFree hK (show ¬ p.IsFree X Y from p.not_isFree_of_cycBtw hM
          (IsLexComp.cycBtw_lift_first _ _ _ hbtw)),
        g.imageKey_of_lt hmx (not_le.1 hle), hb, hXo]
      have : p.arcLen Y X = g.arcLen (g.first y.over) (g.first x.over) := by
        refine IsLexComp.arcLen_lift fun ⟨e, hl⟩ => h0 ?_
        rw [f.turnKey_of_not_isFree hmx hf, if_pos (f.arcLen_of_lt hl)]
      rw [this]
  · have hbu : H.mateDart (x.over, f.turnKey x y) ∉ H.marked :=
      fun h => hmx ((sameVertex_mateDart (x.over, f.turnKey x y)).mem_marked.2 h)
    have hoy : x.over ≠ y.over := fun e => h0 (by rw [f.turnKey_of_notMem hmx, if_pos e])
    rw [g.imageKey_of_notMem hmx, hb]
    have hne' : g.first x.over ≠ g.first y.over := fun e => hoy (g.first_injective e)
    have hsv : (g.first x.over).SameVertex (g.first y.over) :=
      g.first_sameVertex (hb ▸ sameVertex_mateDart (x.over, f.turnKey x y))
    have hgu : ¬ (g.first x.over).IsMarked := fun h => hmx h.2
    by_cases hK : (g.first x.over).over ∈ K.marked
    swap
    · rw [g.turnKey_of_notMem hK, p.turnKey_of_notMem (hXo ▸ hK), hXo, hYo]
    obtain ⟨M, hM, hMv⟩ := p.exists_isMarked_over (hXo ▸ hK : X.over ∈ K.marked)
    -- a marked strand of the composite lies over a marked strand
    obtain ⟨sm, tm, htm, rfl⟩ : ∃ (sm : f.Strands) (tm : g.Strands) (htm : tm.1 = sm.over),
        hp.lift sm tm htm = M := by
      refine ⟨f.first M.1, g.first (f.base M.1), (f.over_first M.1).symm, ?_⟩
      refine strand_ext rfl ?_
      show 0 + 0 = (M.2 : ℕ)
      rw [hM.1]
    obtain ⟨hsm, htm0⟩ := IsLexComp.isMarked_lift.1 hM
    have htmm : tm.IsMarked := ⟨htm0, htm ▸ f.over_mem_marked hsm⟩
    rw [IsLexComp.over_lift, hXo] at hMv
    rcases g.cycBtw_or_cycBtw_of_isMarked hsv hgu hne' htmm hMv with h | h
    · rw [g.turnKey_of_isFree hK (g.isFree_of_cycBtw hsv hgu htmm h),
        p.turnKey_of_isFree (hXo ▸ hK)
          (show p.IsFree X Y from p.isFree_of_cycBtw hXY hXu hM (IsLexComp.cycBtw_lift h))]
      exact IsLexComp.arcLen_lift fun e => hne' e.1
    · rw [g.turnKey_of_not_isFree hK (g.not_isFree_of_cycBtw htmm h),
        p.turnKey_of_not_isFree (hXo ▸ hK)
          (show ¬ p.IsFree X Y from p.not_isFree_of_cycBtw hM (IsLexComp.cycBtw_lift h)),
        hXo, show p.arcLen Y X = g.arcLen (g.first y.over) (g.first x.over) from
          IsLexComp.arcLen_lift fun e => hne' e.1.symm]

/-- **If all iterates are immersed, no turn of an image ever degenerates.** -/
theorem isLegal_of_isImmersed_iter {g : FatMap G G} (h : ∀ k, (g.iter k).IsImmersed) :
    g.IsLegal := by
  intro s hs k
  have nondeg : ∀ (p : FatMap G G) (x y : p.Strands), p.IsImmersed → x.SameVertex y →
      (x.2 : ℕ) ≠ 0 → (y.2 : ℕ) ≠ 0 → x ≠ y → p.turnKey x y ≠ 0 := by
    intro p x y hp hxy hx hy hne h0
    rcases p.pinched_of_turnKey_eq_zero hxy (fun hm => hx hm.1) hne h0 with h | h
    exacts [hp x y hx h, hp y x hy h]
  suffices ∃ x y : (g.iter (k + 1)).Strands, x.SameVertex y ∧ (x.2 : ℕ) ≠ 0 ∧ (y.2 : ℕ) ≠ 0 ∧
      x ≠ y ∧ g.endImage^[k] (g.turnEnd s) = (x.over, (g.iter (k + 1)).turnKey x y) by
    obtain ⟨x, y, hxy, hx, hy, hne, e⟩ := this
    rw [e]
    exact nondeg _ x y (h _) hxy hx hy hne
  induction k with
  | zero =>
    obtain ⟨h₁, h₂, h₃, -⟩ := g.nextStrand_spec hs
    have e : g.iter (0 + 1) = g := g.iter_one
    rw [e]
    exact ⟨s, g.nextStrand s, h₁, hs, h₃, h₂, rfl⟩
  | succ k ih =>
    obtain ⟨x, y, hxy, hx, hy, hne, e⟩ := ih
    have hp : (g.iter (k + 1 + 1)).IsLexComp g (g.iter (k + 1)) := by
      rw [iter_succ g (k + 1)]
      exact isLexComp_comp _ _
    refine ⟨hp.lift x (g.first x.over) rfl, hp.lift y (g.first y.over) rfl,
      IsLexComp.sameVertex_lift hxy rfl rfl, ?_, ?_, ?_, ?_⟩
    · have := offset_pos (f := g.iter (k + 1)) (g := g) (Nat.pos_of_ne_zero hx) x.2.2.le
      show g.offset (g.iter (k + 1)) x.1 x.2 + 0 ≠ 0
      omega
    · have := offset_pos (f := g.iter (k + 1)) (g := g) (Nat.pos_of_ne_zero hy) y.2.2.le
      show g.offset (g.iter (k + 1)) y.1 y.2 + 0 ≠ 0
      omega
    · intro hl
      rcases hxy with ⟨h0, -⟩ | ⟨-, hxy | ⟨hτ, -⟩⟩
      · exact hx h0
      · exact hne hxy
      · exact G.τ_ne x.1 (hτ.symm.trans (congrArg Sigma.fst hl).symm)
    · rw [Function.iterate_succ_apply', e,
        turnKey_lift hp hxy (fun hm => hx hm.1) hne (nondeg _ x y (h _) hxy hx hy hne),
        show (hp.lift x (g.first x.over) rfl).over = (g.first x.over).over from
          IsLexComp.over_lift]
      rfl

end FatMap

end FatGraph

end Surface

end
