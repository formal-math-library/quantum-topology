/-
Cochains of a complex with plates as cochains of the complex with the parts.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.BridgeChain
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CollapseTurn

/-!
# Cochains over plates

A cochain of the complex with plates gives one of the complex with the parts: nothing is crossed
inside a part, an edge of a part has the potential of its end beside the chain, and a corner the
potential of the first visible one after it round its vertex.

## Main definitions

* `PatternedComplex.CollapseSetting.pullCochain`.

## Main results

* `PatternedComplex.CollapseSetting.crossing_pullCorner`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting

open Equiv StateCircles PlateData

variable {C : PatternedComplex} {D : C.PlateData} (S : C.CollapseSetting D) {k : Fin S.count}
  {H : Type*} [Group H] (c : (C.plated D).Cochain H)

open scoped Classical in
/-- The value of crossing a region: one inside the parts. -/
noncomputable def pullCross (d : Fin C.size) : H :=
  if d ∈ D.kept then c.cross (S.old d)
  else if C.glue d ∈ D.kept then (c.cross (S.old (C.glue d)))⁻¹ else 1

open scoped Classical in
/-- The potential at an end of an edge of a part. -/
noncomputable def endValue (k : Fin S.count) (z : Fin (S.part k).size) : H :=
  if z ∈ (S.part k).quadDarts (S.out k) then c.edge (S.across (S.emb k z))
  else if (S.part k).boundaryMate z ∈ (S.part k).quadDarts (S.out k) then
    c.edge (S.exitImage k z)
  else 1

open scoped Classical in
/-- The potential along an edge of a part. -/
noncomputable def partEdgeValue (k : Fin S.count) (x : Fin (S.part k).size) : H :=
  if (S.part k).ReachesBoundary x then S.endValue c k ((S.part k).chainLast x) else 1

/-- The potential along an edge. -/
noncomputable def pullEdge : Fin C.size → H :=
  S.byPart (fun d => c.edge (S.old d)) (S.partEdgeValue c)

open scoped Classical in
/-- The potential at a corner: that of the first visible one after it round its vertex. -/
noncomputable def pullCorner (d : Fin C.size) : H :=
  if h : ∃ n : ℕ, S.IsVisible ((C.turn ^ n) d) then
    c.corner (S.outside ((C.turn ^ Nat.find h) d))
  else 1

/-- The potential of an end is at the end. -/
theorem partEdgeValue_of_ne {z : Fin (S.part k).size} (h : (S.part k).kind z ≠ .glued) :
    S.partEdgeValue c k z = S.endValue c k z := by
  rw [partEdgeValue, if_pos (reachesBoundary_of_ne h), chainLast_of_ne h]

/-- From the flipped dart of an end the edge runs to the other end. -/
theorem partEdgeValue_flip {z : Fin (S.part k).size} (h : (S.part k).kind z ≠ .glued) :
    S.partEdgeValue c k ((S.part k).flip z) = S.endValue c k ((S.part k).boundaryMate z) := by
  rw [partEdgeValue, if_pos (reachesBoundary_flip_iff.2 (reachesBoundary_of_ne h)),
    ← boundaryMate_eq_chainLast h]

/-- The potentials of an edge change by the regions crossed. -/
theorem pullEdge_step {d : Fin C.size} (hg : C.kind d = .glued) :
    S.pullEdge c d = S.pullCross c d * S.pullEdge c (C.flip (C.glue d)) := by
  by_cases hd : d ∈ D.kept
  · have h := c.edge_step (S.old d) ((S.kind_old hd).trans hg)
    rw [pullCross, if_pos hd, pullEdge, S.byPart_of_mem _ _ hd, h]
    congr 1
    by_cases hd' : C.glue d ∈ D.kept
    · rw [S.byPart_of_mem _ _ (D.flip_mem _ hd'), S.glue_old hd hd', S.flip_old hd']
    obtain ⟨k, x, hx, e⟩ := S.exists_quad_of_glue hd hd'
    have hk : (S.part k).kind x ≠ .glued := by rw [(S.chain_dart k hx).2.2.2]; exact nofun
    have ha : (C.plated D).glue (S.old d) = S.across (S.emb k x) := by
      rw [across, e, C.glue_glue]
    rw [← e, ← S.emb_flip, byPart_emb, S.partEdgeValue_flip c hk, ha, endValue]
    split_ifs with hm hm'
    · rw [S.across_boundaryMate k hx hm]
    · rw [exitImage, boundaryMate_boundaryMate]
    · exact absurd (by rwa [boundaryMate_boundaryMate]) hm'
  · obtain ⟨k, x, rfl⟩ := S.exists_emb hd
    rw [pullCross, if_neg hd, pullEdge, byPart_emb]
    by_cases hx : x ∈ (S.part k).quadDarts (S.out k)
    · obtain ⟨hk, hgk, -, hl⟩ := S.chain_dart k hx
      have hgl : (C.plated D).kind (S.old (C.glue (S.emb k x))) = .glued := by
        rw [S.kind_old hgk, C.kind_glue, hk]
      have hag : (C.plated D).glue (S.across (S.emb k x)) = S.old (C.glue (S.emb k x)) :=
        (C.plated D).glue_glue _
      rw [if_pos hgk, S.byPart_of_mem _ _ (D.flip_mem _ hgk),
        S.partEdgeValue_of_ne c (by rw [hl]; exact nofun), endValue, if_pos hx,
        c.edge_step _ (by rw [across, (C.plated D).kind_glue, hgl]), hag, ← S.flip_old hgk]
      congr 1
      exact eq_inv_of_mul_eq_one_left (c.cross_glue _ hgl)
    · rw [if_neg (S.glue_emb_notMem k hx), one_mul, ← S.emb_glue k x hx, ← S.emb_flip, byPart_emb]
      have hk : (S.part k).kind x = .glued := (S.kind_emb k x hx).trans hg
      change _ = S.partEdgeValue c k ((S.part k).edgeStep x)
      rw [partEdgeValue, partEdgeValue]
      by_cases hr : (S.part k).ReachesBoundary x
      · rw [if_pos hr, if_pos (reachesBoundary_edgeStep_iff.2 hr), chainLast_edgeStep hk hr]
      · rw [if_neg hr, if_neg fun h => hr (reachesBoundary_edgeStep_iff.1 h)]

/-- At a visible dart the potentials are those outside. -/
theorem pullEdge_of_isVisible {d : Fin C.size} (h : S.IsVisible d) :
    S.pullEdge c d = c.edge (S.outside d) ∧
      S.pullEdge c (C.flip d) = c.edge ((C.plated D).flip (S.outside d)) := by
  rcases h with ⟨-, hd | ⟨k, x, hx, rfl⟩⟩
  · rw [pullEdge, S.byPart_of_mem _ _ hd, S.byPart_of_mem _ _ (D.flip_mem _ hd),
      S.outside_of_mem hd, S.flip_old hd]
    exact ⟨rfl, rfl⟩
  · have hk : (S.part k).kind x ≠ .glued := by rw [hx.1.1]; exact nofun
    rw [pullEdge, ← S.emb_flip, byPart_emb, byPart_emb, outside_emb, S.partEdgeValue_of_ne c hk,
      S.partEdgeValue_flip c hk, endValue, endValue, if_neg hx.1.2, if_pos hx.2, if_pos hx.2,
      exitImage, (C.plated D).flip_flip]
    exact ⟨rfl, rfl⟩

/-- Away from the chains the potentials at the ends are one. -/
theorem pullEdge_of_not_isVisible {d : Fin C.size} (hk : C.kind d ≠ .glued)
    (h : ¬ S.IsVisible d) :
    S.pullEdge c (C.flip d) = 1 ∧ S.pullEdge c (C.boundaryMate d) = 1 := by
  have hd : d ∉ D.kept := fun hd => h ⟨hk, .inl hd⟩
  obtain ⟨k, x, rfl⟩ := S.exists_emb hd
  have hq : x ∉ (S.part k).quadDarts (S.out k) := fun hq => hk (S.chain_dart k hq).1
  have hxk : (S.part k).kind x ≠ .glued := by rwa [S.kind_emb k x hq]
  have hm : (S.part k).boundaryMate x ∉ (S.part k).quadDarts (S.out k) := fun hm => by
    have hl := (S.shape k).kind_mate _ (S.chain_dart k hm).2.2.2
    rw [boundaryMate_boundaryMate] at hl
    exact h ⟨hk, .inr ⟨k, x, ⟨⟨hl, hq⟩, hm⟩, rfl⟩⟩
  have hend : S.endValue c k ((S.part k).boundaryMate x) = 1 := by
    rw [endValue, if_neg hm, if_neg (by rwa [boundaryMate_boundaryMate])]
  rw [pullEdge, ← S.emb_flip, S.boundaryMate_emb hq hxk hm, byPart_emb, byPart_emb,
    S.partEdgeValue_flip c hxk, S.partEdgeValue_of_ne c (kind_boundaryMate_ne hxk)]
  exact ⟨hend, hend⟩

/-- A visible corner has the potential outside. -/
theorem pullCorner_of_isVisible {d : Fin C.size} (h : S.IsVisible d) :
    S.pullCorner c d = c.corner (S.outside d) := by
  classical
  have hex : ∃ n : ℕ, S.IsVisible ((C.turn ^ n) d) := ⟨0, h⟩
  rw [pullCorner, dif_pos hex, show Nat.find hex = 0 from (Nat.find_eq_zero hex).2 h]
  rfl

/-- The potential is kept by a turn from a corner that is not visible. -/
theorem pullCorner_turn {d : Fin C.size} (h : ¬ S.IsVisible d) :
    S.pullCorner c (C.turn d) = S.pullCorner c d := by
  classical
  have hs : ∀ n : ℕ, (C.turn ^ (n + 1)) d = (C.turn ^ n) (C.turn d) := fun n => by
    rw [pow_succ, Perm.mul_apply]
  by_cases hex : ∃ n : ℕ, S.IsVisible ((C.turn ^ n) d)
  · have hex' : ∃ n : ℕ, S.IsVisible ((C.turn ^ (n + 1)) d) := by
      obtain ⟨_ | n, hn⟩ := hex
      exacts [absurd hn h, ⟨n, hn⟩]
    have hex'' : ∃ n : ℕ, S.IsVisible ((C.turn ^ n) (C.turn d)) := by simpa [hs] using hex'
    rw [pullCorner, dif_pos hex'', pullCorner, dif_pos hex,
      Nat.find_comp_succ hex hex' h, hs]
    congr 4
  · rw [pullCorner, pullCorner, dif_neg hex, dif_neg]
    rintro ⟨n, hn⟩
    exact hex ⟨n + 1, by rwa [hs]⟩

/-- The potential at the end of turns from a corner through corners that are not visible. -/
theorem pullCorner_pow {d : Fin C.size} {n : ℕ} (hn : 0 < n)
    (h : ∀ i, 0 < i → i < n → ¬ S.IsVisible ((C.turn ^ i) d)) :
    S.pullCorner c ((C.turn ^ n) d) = S.pullCorner c (C.turn d) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [zero_add, pow_one]
    · rw [pow_succ', Perm.mul_apply, S.pullCorner_turn c (h n hpos (Nat.lt_succ_self n)),
        ih hpos fun i h₁ h₂ => h i h₁ (by omega)]

/-- One turn with plates keeps the potential over it. -/
theorem pullCorner_liftDart_turn {e : Fin (C.plated D).size}
    (he : (C.plated D).kind e ≠ .glued) :
    S.pullCorner c (S.liftDart ((C.plated D).turn e)) =
      S.pullCorner c (C.turn (S.liftDart e)) := by
  obtain ⟨n, hn, e', h⟩ := S.turn_liftDart he
  rw [← e', S.pullCorner_pow c hn fun i h₁ h₂ => S.not_isVisible_of_isInner (h i h₁ h₂).1]

/-- A line of a plate is crossed at no value. -/
theorem crossing_lineDart {A B : Fin 4} (h : IsPlateLine (S.lakes k) A B) :
    (C.plated D).crossing c.corner (S.lineDart k A B) = 1 := by
  obtain ⟨hk, -, hf⟩ := S.lineDart_spec k h
  rw [← c.edge_corner _ (by rw [hk]; exact nofun), S.boundaryMate_lineDart k h, hf,
    mul_inv_cancel]

/-- Round a vertex seen from outside the potentials over it are those of the plates. -/
theorem pullCorner_liftDart (m : ℕ) {f : Fin (C.plated D).size}
    (hf : (C.plated D).kind f ≠ .glued)
    (h : S.IsVisible (S.liftDart (((C.plated D).turn ^ m) f))) :
    S.pullCorner c (S.liftDart f) = c.corner f := by
  induction m generalizing f with
  | zero =>
    rcases S.liftDart_cases hf with ⟨hv, ho⟩ | ⟨k, A, B, hl, -, e⟩
    · rw [S.pullCorner_of_isVisible c hv, ho]
    · exact absurd (show S.IsVisible (S.emb k (S.seg k A B)) from e ▸ h)
        (S.not_isVisible_of_isInner (S.seg_inner hl).1)
  | succ m ih =>
    rcases S.liftDart_cases hf with ⟨hv, ho⟩ | ⟨k, A, B, hl, el, e⟩
    · rw [S.pullCorner_of_isVisible c hv, ho]
    · rw [pow_succ, Perm.mul_apply] at h
      rw [← S.pullCorner_turn c (e ▸ S.not_isVisible_of_isInner (S.seg_inner hl).1),
        ← S.pullCorner_liftDart_turn c hf, ih ((kind_turn_ne_iff f).2 hf) h, ← el]
      exact (mul_inv_eq_one.1 (S.crossing_lineDart c hl)).symm

/-- The crossing at a visible dart is that outside. -/
theorem crossing_pullCorner {d : Fin C.size} (h : S.IsVisible d) :
    C.crossing (S.pullCorner c) d = (C.plated D).crossing c.corner (S.outside d) := by
  have he := S.kind_outside_ne h
  obtain ⟨m, hm⟩ := (show (C.plated D).turn.SameCycle ((C.plated D).turn (S.outside d))
    (S.outside d) from ⟨-1, by simp⟩).exists_nat_pow_eq
  rw [crossing, crossing, S.pullCorner_of_isVisible c h]
  congr 2
  have := S.pullCorner_liftDart_turn c he
  rw [S.liftDart_outside h] at this
  rw [← this]
  exact S.pullCorner_liftDart c m ((kind_turn_ne_iff _).2 he)
    (by rwa [hm, S.liftDart_outside h])

/-- A crossing away from the chains has no value. -/
theorem crossing_pullCorner_eq_one {d : Fin C.size} (h : ¬ S.IsVisible d) :
    C.crossing (S.pullCorner c) d = 1 := by
  rw [crossing, S.pullCorner_turn c h, mul_inv_cancel]

/-- **A cochain with plates as one with the parts.** -/
noncomputable def pullCochain : C.Cochain H where
  cross := S.pullCross c
  edge := S.pullEdge c
  corner := S.pullCorner c
  cross_next d := by
    by_cases hd : d ∈ D.kept
    · rw [pullCross, pullCross, if_pos hd, if_pos (D.next_mem hd), ← S.next_old hd, c.cross_next]
    obtain ⟨k, x, rfl⟩ := S.exists_emb hd
    rw [pullCross, pullCross, if_neg hd, ← S.emb_next, if_neg (S.emb_notMem k _)]
    have hiff := (S.shape k).chain.next_mem_quadDarts_iff (x := x)
    by_cases hx : x ∈ (S.part k).quadDarts (S.out k)
    · obtain ⟨hk, hg, -, -⟩ := S.chain_dart k hx
      obtain ⟨-, hg', -, -⟩ := S.chain_dart k (hiff.2 hx)
      rw [if_pos hg, if_pos hg', S.emb_next]
      have e : C.next (C.glue (C.next (S.emb k x))) = C.glue (S.emb k x) :=
        C.next_glue_next _ hk
      rw [S.emb_next] at hg'
      rw [← e, ← S.next_old hg', c.cross_next]
    · rw [if_neg (S.glue_emb_notMem k hx), if_neg (S.glue_emb_notMem k (hiff.not.2 hx))]
  cross_glue d hg := by
    by_cases hd : d ∈ D.kept <;> by_cases hd' : C.glue d ∈ D.kept <;>
      simp only [pullCross, C.glue_glue, if_pos, if_neg, hd, hd', not_false_eq_true, mul_one,
        inv_mul_cancel, mul_inv_cancel]
    rw [← S.glue_old hd hd']
    exact c.cross_glue _ ((S.kind_old hd).trans hg)
  edge_step _ hg := S.pullEdge_step c hg
  edge_corner d hk := by
    by_cases h : S.IsVisible d
    · obtain ⟨hv, ho⟩ := S.boundaryMate_outside h
      rw [S.crossing_pullCorner c h, (S.pullEdge_of_isVisible c h).2,
        (S.pullEdge_of_isVisible c hv).1, ← ho]
      exact c.edge_corner _ (S.kind_outside_ne h)
    · obtain ⟨e₁, e₂⟩ := S.pullEdge_of_not_isVisible c hk h
      rw [S.crossing_pullCorner_eq_one c h, e₁, e₂, mul_inv_cancel]

end NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting
