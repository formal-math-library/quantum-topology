import Canon.Lemmas.SharedLemmasB.Proofs.PlaneDiagram.Moves

/-!
# The third Reidemeister move, read with period one

In a third Reidemeister move three layered arcs cross each other once, and the two crossings on
each arc change their order.  The two definitions of this move agree, and so do all Reidemeister
moves, up to a renumbering of the components.

## Main results

* `SharedLemmasB.PlaneDiagram.isOmega3_toPeriodOne_iff`, `isReidemeisterMove_toPeriodOne_iff`.
-/

noncomputable section

open Set Real

namespace SharedLemmasB.PlaneDiagram

variable {n k : ℕ} {D D' : Diagram.PlaneDiagram n} {α : Fin k → Canon.DiagramArc n}

/-- Every pair of parameters is `2 π` times another pair. -/
theorem scale_surjective : Function.Surjective scale := fun p =>
  ⟨(p.1 / (2 * π), p.2 / (2 * π)), Prod.ext (mul_div_cancel₀ _ (by positivity))
    (mul_div_cancel₀ _ (by positivity))⟩

/-- The crossings of two arcs, in the other order. -/
theorem mutualCrossings_swap {D : Canon.PlaneDiagram} {β γ : Canon.DiagramArc D.numComponents}
    {x : ℝ × ℝ} (h : D.mutualCrossings β γ = {x}) : D.mutualCrossings γ β = {x.swap} := by
  ext p
  rw [mem_singleton_iff, ← Prod.swap_inj, Prod.swap_swap, ← mem_singleton_iff, ← h]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩⟩

/-- The parameters of the crossing of the arcs `l` and `m`, for three arcs that cross each other
once, with parameters `x` on the first two, `y` on the first and third, and `z` on the last two. -/
def crossingAt (x y z : ℝ × ℝ) : Fin 3 → Fin 3 → ℝ × ℝ :=
  ![![x, x, y], ![x.swap, x, z], ![y.swap, z.swap, x]]

/-- Two different arcs of the three cross exactly once, at the parameters `crossingAt`. -/
theorem mutualCrossings_eq_crossingAt {D : Canon.PlaneDiagram}
    {α : Fin 3 → Canon.DiagramArc D.numComponents} {x y z : ℝ × ℝ}
    (hx : D.mutualCrossings (α 0) (α 1) = {x}) (hy : D.mutualCrossings (α 0) (α 2) = {y})
    (hz : D.mutualCrossings (α 1) (α 2) = {z}) {l m : Fin 3} (h : l ≠ m) :
    D.mutualCrossings (α l) (α m) = {crossingAt x y z l m} := by
  fin_cases l <;> fin_cases m
  exacts [(h rfl).elim, hx, hy, mutualCrossings_swap hx, (h rfl).elim, hz, mutualCrossings_swap hy,
    mutualCrossings_swap hz, (h rfl).elim]

/-- A property of the first arc at its two crossings and of the second arc at its crossing with the
third is a property of every arc at its crossings with the later arcs. -/
theorem isOver_crossingAt {P : Fin 3 → ℝ → Prop} {x y z : ℝ × ℝ} (hx : P 0 x.1) (hy : P 0 y.1)
    (hz : P 1 z.1) {l m : Fin 3} (h : l < m) : P l (crossingAt x y z l m).1 := by
  fin_cases l <;> fin_cases m <;> first | exact absurd h (by decide) | assumption

/-- Two crossings of an arc with two others are at different parameters. -/
theorem fst_ne_of_mutualCrossings {c : ℝ × ℝ} {r : ℝ} (h : (toPeriodOne D).MeetsDiscIn c r α)
    {l m m' : Fin k} (hlm : l ≠ m) (hlm' : l ≠ m') (hmm' : m ≠ m') {x y : ℝ × ℝ}
    (hx : (toPeriodOne D).mutualCrossings (α l) (α m) = {x})
    (hy : (toPeriodOne D).mutualCrossings (α l) (α m') = {y}) : x.1 ≠ y.1 := by
  intro hxy
  have key {a b : Fin k} {s t : ℝ} (hs : s ∈ Ioo (α a).start (α a).finish)
      (ht : t ∈ Ioo (α b).start (α b).finish)
      (hst : Canon.SameParam ((α a).component, s) ((α b).component, t)) : a = b := by
    obtain ⟨h1, l, hl⟩ := hst
    refine h.2.2.1 a b ((α a).component, s) ⟨rfl, 0, by simpa using Ioo_subset_Icc_self hs⟩
      ⟨h1, l, ?_⟩
    exact hl ▸ Ioo_subset_Icc_self ht
  obtain ⟨hx1, hx2, hx3⟩ := hx.ge rfl
  obtain ⟨hy1, hy2, hy3⟩ := hy.ge rfl
  rcases (toPeriodOne D).no_triple ((α l).component, x.1) ((α m).component, x.2)
    ((α m').component, y.2) hx3 (hxy ▸ hy3) with h1 | h1 | h1
  · exact hlm (key hx1 hx2 h1)
  · exact hlm' (key hx1 hy2 h1)
  · exact hmm' (key hx2 hy2 h1)

/-- The orders of two crossings along an arc, before and after a slide. -/
theorem lt_and_lt_or_iff {s t s' t' : ℝ} :
    (2 * π * s < 2 * π * t ∧ 2 * π * t' < 2 * π * s' ∨
      2 * π * t < 2 * π * s ∧ 2 * π * s' < 2 * π * t') ↔
      s ≠ t ∧ (s < t ↔ t' < s') ∧ (t < s ↔ s' < t') := by
  simp only [mul_lt_mul_iff_right₀ (show (0 : ℝ) < 2 * π by positivity)]
  grind

variable {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {x y z : ℝ × ℝ}

/-- Triangles of three layered arcs agree. -/
theorem isTriangle_iff {α : Fin 3 → Canon.DiagramArc n}
    (h : (toPeriodOne D).MeetsDiscIn (coordPair c) r α) :
    D.IsTriangle c r (α 0).component (α 1).component (α 2).component (2 * π * (α 0).start)
        (2 * π * (α 0).finish) (2 * π * (α 1).start) (2 * π * (α 1).finish) (2 * π * (α 2).start)
        (2 * π * (α 2).finish) (scale x) (scale y) (scale z) ↔
      (∀ l, (toPeriodOne D).selfCrossings (α l) = ∅) ∧
        (toPeriodOne D).mutualCrossings (α 0) (α 1) = {x} ∧
        (toPeriodOne D).mutualCrossings (α 0) (α 2) = {y} ∧
        (toPeriodOne D).mutualCrossings (α 1) (α 2) = {z} ∧
        (toPeriodOne D).IsOver (α 0).component x.1 ∧ (toPeriodOne D).IsOver (α 0).component y.1 ∧
          (toPeriodOne D).IsOver (α 1).component z.1 := by
  have hm := (meetsDiscIn_toPeriodOne.1 h).2.1
  simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false] at hm
  have hs (l : Fin 3) : D.arcSelfMeet (α l).component (2 * π * (α l).start)
      (2 * π * (α l).finish) = ∅ ↔ (toPeriodOne D).selfCrossings (α l) = ∅ := by
    rw [arcSelfMeet_eq_image h l, image_eq_empty]
  have ha {l m : Fin 3} (hlm : l ≠ m) {x : ℝ × ℝ} : D.arcMeet (α l).component (2 * π * (α l).start)
      (2 * π * (α l).finish) (α m).component (2 * π * (α m).start) (2 * π * (α m).finish) =
        {scale x} ↔ (toPeriodOne D).mutualCrossings (α l) (α m) = {x} := by
    rw [arcMeet_eq_image h hlm, ← image_singleton, scale_injective.image_injective.eq_iff]
  have hall : (∀ l, (toPeriodOne D).selfCrossings (α l) = ∅) ↔
      (toPeriodOne D).selfCrossings (α 0) = ∅ ∧ (toPeriodOne D).selfCrossings (α 1) = ∅ ∧
        (toPeriodOne D).selfCrossings (α 2) = ∅ := by
    simp [Fin.forall_fin_succ]
  unfold Diagram.PlaneDiagram.IsTriangle
  rw [hs, hs, hs, ha (by decide), ha (by decide), ha (by decide), hall, and_assoc, and_assoc]
  exact and_iff_right hm

/-- **The third Reidemeister moves agree**, up to a renumbering of the components. -/
theorem isOmega3_toPeriodOne_iff :
    (toPeriodOne D).IsOmega3 (toPeriodOne D') ↔ ∃ σ, D.IsOmega3 (D'.reindex σ) := by
  constructor
  · rintro ⟨e, α, hloc, hself, h1, hover, hord⟩
    obtain ⟨c, r, h, h', hch⟩ := isLocalChange_toPeriodOne_iff.1 hloc
    replace hch := hch.1
    simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false, not_or, and_imp] at hch
    obtain ⟨x, hx⟩ := encard_eq_one.1 (h1 0 1 (by decide)).1
    obtain ⟨y, hy⟩ := encard_eq_one.1 (h1 0 2 (by decide)).1
    obtain ⟨z, hz⟩ := encard_eq_one.1 (h1 1 2 (by decide)).1
    obtain ⟨x', hx'⟩ := encard_eq_one.1 (h1 0 1 (by decide)).2
    obtain ⟨y', hy'⟩ := encard_eq_one.1 (h1 0 2 (by decide)).2
    obtain ⟨z', hz'⟩ := encard_eq_one.1 (h1 1 2 (by decide)).2
    have key {l m m' : Fin 3} (hlm : l ≠ m) (hlm' : l ≠ m') (hmm' : m ≠ m') {s t s' t' : ℝ × ℝ}
        (hs : (toPeriodOne D).mutualCrossings (α l) (α m) = {s})
        (ht : (toPeriodOne D).mutualCrossings (α l) (α m') = {t})
        (hs' : (toPeriodOne D').mutualCrossings ((α l).map e) ((α m).map e) = {s'})
        (ht' : (toPeriodOne D').mutualCrossings ((α l).map e) ((α m').map e) = {t'}) :=
      lt_and_lt_or_iff.2 ⟨fst_ne_of_mutualCrossings h hlm hlm' hmm' hs ht,
        hord l m m' hlm hlm' hmm' _ (hs.ge rfl) _ (ht.ge rfl) _ (hs'.ge rfl) _ (ht'.ge rfl),
        hord l m' m hlm' hlm hmm'.symm _ (ht.ge rfl) _ (hs.ge rfl) _ (ht'.ge rfl) _ (hs'.ge rfl)⟩
    refine ⟨e, c, r, (α 0).component, (α 1).component, (α 2).component, _, _, _, _, _, _,
      scale x, scale y, scale z, scale x', scale y', scale z', hch,
      (isTriangle_iff h).2 ⟨fun l => (hself l).1, hx, hy, hz, ?_⟩,
      (isTriangle_iff h').2 ⟨fun l => (hself l).2, hx', hy', hz', ?_⟩,
      key (by decide) (by decide) (by decide) hx hy hx' hy',
      key (by decide) (by decide) (by decide) (mutualCrossings_swap hx) hz
        (mutualCrossings_swap hx') hz',
      key (by decide) (by decide) (by decide) (mutualCrossings_swap hy) (mutualCrossings_swap hz)
        (mutualCrossings_swap hy') (mutualCrossings_swap hz')⟩
    · exact ⟨(hover 0 1 (by decide)).1 x (hx.ge rfl), (hover 0 2 (by decide)).1 y (hy.ge rfl),
        (hover 1 2 (by decide)).1 z (hz.ge rfl)⟩
    · exact ⟨(hover 0 1 (by decide)).2 x' (hx'.ge rfl), (hover 0 2 (by decide)).2 y' (hy'.ge rfl),
        (hover 1 2 (by decide)).2 z' (hz'.ge rfl)⟩
  · rintro ⟨e, c, r, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩
    obtain ⟨⟨hx, hy⟩, ⟨hx', hz⟩, hy', hz'⟩ := h.mem_Ioo
    have hi := hx.1.trans hx.2
    have hj := hx'.1.trans hx'.2
    have hk := hy'.1.trans hy'.2
    obtain ⟨β, rfl, rfl, rfl⟩ := exists_arc i hi h.top_lt_add_two_pi
    obtain ⟨γ, rfl, rfl, rfl⟩ := exists_arc j hj h.middle_lt_add_two_pi
    obtain ⟨δ, rfl, rfl, rfl⟩ := exists_arc k hk h.bottom_lt_add_two_pi
    obtain ⟨x, rfl⟩ := scale_surjective x
    obtain ⟨y, rfl⟩ := scale_surjective y
    obtain ⟨z, rfl⟩ := scale_surjective z
    obtain ⟨x', rfl⟩ := scale_surjective x'
    obtain ⟨y', rfl⟩ := scale_surjective y'
    obtain ⟨z', rfl⟩ := scale_surjective z'
    have h01 {l : Fin n} {u : ℝ} (h1 : OnClosed β l u) (h2 : OnClosed γ l u) : False :=
      not_onClosed_of_not_sameParam h.not_sameParam_of_mem_top_middle h1 h2
    have h02 {l : Fin n} {u : ℝ} (h1 : OnClosed β l u) (h2 : OnClosed δ l u) : False :=
      not_onClosed_of_not_sameParam h.not_sameParam_of_mem_top_bottom h1 h2
    have h12 {l : Fin n} {u : ℝ} (h1 : OnClosed γ l u) (h2 : OnClosed δ l u) : False :=
      not_onClosed_of_not_sameParam h.not_sameParam_of_mem_middle_bottom h1 h2
    obtain ⟨hloc, h1, h2⟩ := isLocalChange_of_changedInDisc (α := ![β, γ, δ]) h.radius_pos
      (by simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]; exact h.changedInDisc)
      (fun m m' l u hm hm' => by
        fin_cases m <;> fin_cases m'
        exacts [rfl, (h01 hm hm').elim, (h02 hm hm').elim, (h01 hm' hm).elim, rfl,
          (h12 hm hm').elim, (h02 hm' hm).elim, (h12 hm' hm).elim, rfl])
      (fun m => by
        fin_cases m
        · exact ⟨h.notMem_crossings_top ⟨le_rfl, hi.le⟩ hx.1.ne hy.1.ne,
            h.notMem_crossings_top ⟨hi.le, le_rfl⟩ hx.2.ne' hy.2.ne'⟩
        · exact ⟨h.notMem_crossings_middle ⟨le_rfl, hj.le⟩ hx'.1.ne hz.1.ne,
            h.notMem_crossings_middle ⟨hj.le, le_rfl⟩ hx'.2.ne' hz.2.ne'⟩
        · exact ⟨h.notMem_crossings_bottom ⟨le_rfl, hk.le⟩ hy'.1.ne hz'.1.ne,
            h.notMem_crossings_bottom ⟨hk.le, le_rfl⟩ hy'.2.ne' hz'.2.ne'⟩)
    obtain ⟨hs, hx, hy, hz, ox, oy, oz⟩ := (isTriangle_iff h1).1 h.2.1
    obtain ⟨hs', hx', hy', hz', ox', oy', oz'⟩ := (isTriangle_iff h2).1 h.2.2.1
    have hm {l m : Fin 3} (hlm : l ≠ m) := mutualCrossings_eq_crossingAt hx hy hz hlm
    have hm' {l m : Fin 3} (hlm : l ≠ m) := mutualCrossings_eq_crossingAt hx' hy' hz' hlm
    obtain ⟨-, h01, h01'⟩ := lt_and_lt_or_iff.1 h.2.2.2.1
    obtain ⟨-, h02, h02'⟩ := lt_and_lt_or_iff.1 h.2.2.2.2.1
    obtain ⟨-, h12, h12'⟩ := lt_and_lt_or_iff.1 h.2.2.2.2.2
    refine ⟨e, _, hloc, fun l => ⟨hs l, hs' l⟩, fun l m hlm => ⟨?_, ?_⟩,
      fun l m hlm => ⟨?_, ?_⟩, ?_⟩
    · exact (congrArg encard (hm hlm)).trans (encard_singleton _)
    · exact (congrArg encard (hm' hlm)).trans (encard_singleton _)
    · intro s hs
      obtain rfl := (hm hlm.ne).le hs
      exact isOver_crossingAt (P := fun l => (toPeriodOne D).IsOver (![β, γ, δ] l).component)
        ox oy oz hlm
    · intro s hs
      obtain rfl := (hm' hlm.ne).le hs
      exact isOver_crossingAt (P := fun l => (toPeriodOne D').IsOver (e (![β, γ, δ] l).component))
        ox' oy' oz' hlm
    · intro l m m' hlm hlm' hmm' s hs t ht s' hs' t' ht'
      obtain rfl := (hm hlm).le hs
      obtain rfl := (hm hlm').le ht
      obtain rfl := (hm' hlm).le hs'
      obtain rfl := (hm' hlm').le ht'
      fin_cases l <;> fin_cases m <;> fin_cases m' <;>
        first
        | contradiction
        | assumption

/-- **Reidemeister moves agree**, up to a renumbering of the components. -/
theorem isReidemeisterMove_toPeriodOne_iff :
    (toPeriodOne D).IsReidemeisterMove (toPeriodOne D') ↔
      ∃ σ, D.IsReidemeisterMove (D'.reindex σ) := by
  simp only [Canon.PlaneDiagram.IsReidemeisterMove, Diagram.PlaneDiagram.IsReidemeisterMove,
    isOmega1_toPeriodOne_iff, isOmega2_toPeriodOne_iff, isOmega3_toPeriodOne_iff, exists_or]

end SharedLemmasB.PlaneDiagram
