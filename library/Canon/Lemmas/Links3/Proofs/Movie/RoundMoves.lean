import Canon.Lemmas.Links3.Proofs.DiscMove.MoveInRoundDisc
import Canon.Lemmas.Links3.Proofs.Knot.LocalIsotopyPiece
import Canon.Published3.LinkCobordism.ElementaryPiece

/-!
# Reidemeister moves in a movie over a round disc

A link cobordism that is one Reidemeister move in a closed round disc
(`Published3.LinkCobordism.IsReidemeisterPiece`) is swept out by a Reidemeister move or by the
inverse of one, in the sense of the proofs (`Canon.LinkHomology.MovieStep.IsSweptOut`).  The proofs
know only round discs, and they ask for less: what happens between the two times is free, and so
are arcs in the disc that take no part in the move.

## Main results

* `Published3.Links.RoundMoves.isReidemeisterPiece_iff`: the conditions that turn the notion of the
  proofs into the other one.

That the links may have no diagram at only one time is a real addition: a kink that is made, undone
and made again is swept out, by
`Published3.Links.ElementaryPiece.exists_isSweptOut_not_isElementaryPiece`.
-/

noncomputable section

open Knot Set Real
open Canon (openRoundDisc)
open Canon.LinkHomology (MovieStep ReidemeisterMove)
open Diagram (PlaneDiagram SameParam coordPairL vertProj)
open Diagram.PlaneDiagram (AddsKink AddsBigon SlidesTriangle)
open Published3.Links.DiscMove (DifferByMove MovesArcs)
open scoped Manifold ContDiff

namespace Published3.Links.RoundMoves

/-- If two links have the same points off a part of the plane, and their diagrams agree there, then
the links agree there as parametrized links. -/
theorem apply_eq_of_notMem {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {E E' : PlaneDiagram n} {Δ : Set (EuclideanSpace ℝ (Fin 2))} (hE : E.IsProjectionOf L)
    (hE' : E'.IsProjectionOf L') (hL : ∀ x ∉ vertCylinder Δ, x ∈ L'.carrier ↔ x ∈ L.carrier)
    (hsame : ∀ j u, E j u ∉ Δ ∨ E' j u ∉ Δ → E' j u = E j u ∧ (E'.IsOver j u ↔ E.IsOver j u))
    {j : Fin n} {u : ℝ} (hu : E j u ∉ Δ) : L' j u = L j u := by
  have key (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {i v w} (h : SameParam i j v w) :
      K i v = K j w := by
    obtain ⟨rfl, m, hm⟩ := h
    rw [sub_eq_iff_eq_add'.1 hm]
    exact (K.periodic i).int_mul m w
  have e := (hsame j u (.inl hu)).1
  obtain ⟨i, v, hx⟩ : ∃ i v, L i v = L' j u := by
    have := (hL (L' j u) fun h => hu (by rwa [← e, hE'.1])).1 (mem_iUnion.2 ⟨j, u, rfl⟩)
    simpa [Link.carrier] using this
  obtain ⟨k, w, hy⟩ : ∃ k w, L' k w = L j u := by
    have := (hL (L j u) fun h => hu (by rwa [hE.1])).2 (mem_iUnion.2 ⟨j, u, rfl⟩)
    simpa [Link.carrier] using this
  have hi : E i v = E j u := by rw [hE.1, hx, ← hE'.1, e]
  have hk : E' k w = E' j u := by rw [hE'.1, hy, ← hE.1, e]
  by_cases h : SameParam i j v u
  · rw [← hx, key L h]
  by_cases h' : SameParam k j w u
  · rw [← hy, key L' h']
  have h2 := hE.2 j i u v hi.symm fun h'' => h h''.symm
  have h2' := hE'.2 j k u w hk.symm fun h'' => h' h''.symm
  rw [hx] at h2
  rw [hy, (hsame j u (.inl hu)).2, h2] at h2'
  have : L' j u 2 = L j u 2 := by
    rcases lt_trichotomy (L' j u 2) (L j u 2) with h | h | h
    · exact absurd (h2'.1 h) h.not_gt
    · exact h
    · exact absurd (h2'.2 h) h.not_gt
  have h01 : vertProj (L' j u) = vertProj (L j u) := by rw [← hE'.1, ← hE.1, e]
  ext m
  fin_cases m
  exacts [congrArg (· 0) h01, congrArg (· 1) h01, this]

/-- Where a diagram crosses the boundary of a part of the plane transversally, it has points outside
nearby. -/
theorem mem_closure_of_isTransversalToBoundary {n : ℕ} {E : PlaneDiagram n}
    {Δ : Set (EuclideanSpace ℝ (Fin 2))} (h : E.IsTransversalToBoundary Δ) {j : Fin n} {u : ℝ}
    (hu : E j u ∈ frontier Δ) : u ∈ closure {v | E j v ∉ Δ} := by
  obtain ⟨f, hf, hΔ, hd⟩ := h j u hu
  by_contra hcl
  refine hd (IsLocalMax.deriv_eq_zero ?_)
  have h0 : 0 ≤ f (E j u) := by
    by_contra! h0
    refine hu.2 (mem_interior_iff_mem_nhds.2 ?_)
    filter_upwards [hΔ, hf.continuous.continuousAt.eventually_lt continuousAt_const h0]
      with x hx hx' using hx.2 hx'.le
  filter_upwards [(E.contDiff j).continuous.continuousAt.eventually hΔ,
    isClosed_closure.isOpen_compl.mem_nhds hcl] with v hv hv'
  exact (hv.1 (not_not.1 fun hn => hv' (subset_closure hn))).trans h0

variable {n₀ n₁ n : ℕ} {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁} {S : Knot.LinkCobordism L₀ L₁}
  {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {E E' : PlaneDiagram n}
  {a b r : ℝ} {c : EuclideanSpace ℝ (Fin 2)}

/-- Two links that have the same points off a round disc, and whose diagrams differ by a move in the
disc, have drawings that differ by a move over its interior. -/
theorem differByMove (hE : E.IsProjectionOf L) (hE' : E'.IsProjectionOf L') (hr : 0 < r)
    (hL : ∀ x ∉ vertCylinder (Metric.closedBall c r), x ∈ L'.carrier ↔ x ∈ L.carrier)
    (ht : E.IsTransversalToBoundary (Metric.closedBall c r))
    (h : (∃ i a b s t, AddsKink E E' c r i a b s t) ∨
      (∃ i j a b a' b' p q, AddsBigon E E' c r i j a b a' b' p q) ∨
      ∃ i j k a b a' b' a'' b'' x y z x' y' z',
        SlidesTriangle E E' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    (∃ (q : ℕ) (A : Fin q → Fin n × ℝ × ℝ), MovesArcs E E' c r A) ∧ DifferByMove L L' c r := by
  have hsame {C O : Fin n → ℝ → Prop} (hch : E.ChangedInDisc E' c r C O) (j : Fin n) (u : ℝ)
      (hu : E j u ∉ Metric.ball c r) : L' j u = L j u := by
    have hcl : u ∈ closure {v | E j v ∉ Metric.closedBall c r} := by
      by_cases h : E j u ∈ Metric.closedBall c r
      · refine mem_closure_of_isTransversalToBoundary ht ?_
        rw [frontier_closedBall _ hr.ne']
        exact le_antisymm h (not_lt.1 hu)
      · exact subset_closure h
    have hoff {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∉ Metric.closedBall c r) :
        y ∉ Metric.ball c r := fun h => hy (Metric.ball_subset_closedBall h)
    refine (isClosed_eq (L'.contMDiff j).continuous (L.contMDiff j).continuous).closure_subset_iff.2
      (fun v hv => apply_eq_of_notMem hE hE' hL (fun i u hu => hch.1 i u fun hO => hu.elim
        (fun hu => hoff hu ((hch.2.1.2 i u).2 hO)) fun hu => hoff hu ((hch.2.2.2 i u).2 hO)) hv) hcl
  rcases h with ⟨i, a, b, s, t, h⟩ | ⟨i, j, a, b, a', b', p, q, h⟩ |
    ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩
  · obtain ⟨q, A, hA, -⟩ := DiscMove.exists_movesArcs_of_addsKink h
    exact ⟨⟨q, A, hA⟩, DiscMove.differByMove_of_addsKink hE hE' (hsame h.1) h⟩
  · obtain ⟨q, A, hA, -⟩ := DiscMove.exists_movesArcs_of_addsBigon h
    exact ⟨⟨q, A, hA⟩, DiscMove.differByMove_of_addsBigon hE hE' (hsame h.1) h⟩
  · obtain ⟨q, A, hA, -⟩ := DiscMove.exists_movesArcs_of_slidesTriangle h
    exact ⟨⟨q, A, hA⟩, DiscMove.differByMove_of_slidesTriangle hE hE' (hsame h.changedInDisc) h⟩

/-- Links that move only over a closed round disc move only over every larger open disc. -/
theorem isLocalIsotopyPiece {r' : ℝ} {Φ : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (ha : 0 ≤ a)
    (hb : b ≤ 1) (hr : 0 < r)
    (h : LinkCobordism.IsLocalIsotopyPiece S a b Φ (Metric.closedBall c r))
    (hsub : Canon.roundDisc (coordPairL c) r ⊆ openRoundDisc (coordPairL c) r')
    (hout : ∀ i, ∃ t, (Φ a).toPeriodOne.shadow i t ∉ closure (openRoundDisc (coordPairL c) r')) :
    S.toSlab.IsLocalIsotopyPiece a b (Φ a).toPeriodOne (Φ b).toPeriodOne
      (openRoundDisc (coordPairL c) r') := by
  obtain ⟨U, hU⟩ : ∃ U, LocalIsotopyPiece.coords '' U = openRoundDisc (coordPairL c) r' :=
    ⟨_, image_preimage_eq _ LocalIsotopyPiece.coords.surjective⟩
  rw [← hU] at hout ⊢
  refine (LocalIsotopyPiece.isLocalIsotopyPiece_toSlab_iff S ha hb _ _ U).2 ⟨hout, Φ,
    ⟨h.1, fun t ht x hx => h.2 t ht x fun hx' => hx ?_⟩,
    (Link.ofPeriodOne_toPeriodOne _).symm, Equiv.refl _,
    fun i => ⟨Canon.CircleReparam.id, fun s => rfl⟩⟩
  exact LocalIsotopyPiece.mem_coords_image_iff.1
    (hU ▸ hsub ((Canon.CurveFamily.mem_roundDisc_iff hr.le (y := vertProj x)).2 hx'))

/-- **Reidemeister moves over a round disc.**  A cobordism is one Reidemeister move in a closed
round disc between two times exactly if it is swept out by a Reidemeister move or by the inverse of
one, in the sense of the proofs, with these additions: the move is drawn over the interior of this
disc, outside of the disc nothing moves, all arcs in the disc take part in the move, the boundary
circle crosses the diagrams transversally, and the links have no diagram at exactly one time. -/
theorem isReidemeisterPiece_iff (ha : 0 ≤ a) (hb : b ≤ 1) (hr : 0 < r) :
    LinkCobordism.IsReidemeisterPiece S a b (Metric.closedBall c r) ↔
      ∃ (n : ℕ) (Φ : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (E E' : PlaneDiagram n),
        (LinkCobordism.IsLocalIsotopyPiece S a b Φ (Metric.closedBall c r) ∧
          ∃! t, t ∈ Icc a b ∧ ∀ F : PlaneDiagram n, ¬ F.IsProjectionOf (Φ t)) ∧
        (E.IsProjectionOf (Φ a) ∧ E'.IsProjectionOf (Φ b)) ∧
        (E.IsTransversalToBoundary (Metric.closedBall c r) ∧
          E'.IsTransversalToBoundary (Metric.closedBall c r)) ∧
        ∃ (D D' : Canon.LinkDiagram) (V : D.Drawing (Φ a).toPeriodOne)
          (V' : D'.Drawing (Φ b).toPeriodOne),
          ((∃ (q : ℕ) (A : Fin q → Fin n × ℝ × ℝ), MovesArcs E E' c r A) ∧
            ∃ m : ReidemeisterMove D D', m.IsDrawnOver V V' (openRoundDisc (coordPairL c) r) ∧
              (MovieStep.move m).IsSweptOut S.toSlab a b V V') ∨
          (∃ (q : ℕ) (A : Fin q → Fin n × ℝ × ℝ), MovesArcs E' E c r A) ∧
            ∃ m : ReidemeisterMove D' D, m.IsDrawnOver V' V (openRoundDisc (coordPairL c) r) ∧
              (MovieStep.unmove m).IsSweptOut S.toSlab a b V V' := by
  refine exists₄_congr fun n Φ E E' => ⟨fun ⟨hΦ, hE, hE', hm, he⟩ => ?_,
    fun ⟨⟨hΦ, he⟩, ⟨hE, hE'⟩, ht, D, D', V, V', h⟩ =>
      ⟨hΦ, hE, hE', (DiscMove.isReidemeisterMoveIn_iff hr).2 ⟨ht, ?_⟩, he⟩⟩
  · obtain ⟨ht, h⟩ := (DiscMove.isReidemeisterMoveIn_closedBall hr).1 hm
    have hL : ∀ x ∉ vertCylinder (Metric.closedBall c r),
        x ∈ (Φ b).carrier ↔ x ∈ (Φ a).carrier := fun x hx => by
      rw [← (hΦ.1.2.2 a ⟨le_rfl, hΦ.1.1⟩).1, ← (hΦ.1.2.2 b ⟨hΦ.1.1, le_rfl⟩).1,
        hΦ.2 b ⟨hΦ.1.1, le_rfl⟩ x hx]
    have key : ((∃ (q : ℕ) (A : Fin q → Fin n × ℝ × ℝ), MovesArcs E E' c r A) ∧
          DifferByMove (Φ a) (Φ b) c r) ∨
        (∃ (q : ℕ) (A : Fin q → Fin n × ℝ × ℝ), MovesArcs E' E c r A) ∧
          DifferByMove (Φ b) (Φ a) c r := by
      have h1 := differByMove hE hE' hr hL ht.1
      have h2 := differByMove hE' hE hr (fun x hx => (hL x hx).symm) ht.2
      rcases h with ⟨i, p, q, s, t, h | h⟩ | ⟨i, j, p, q, p', q', s, t, h | h⟩ | h
      exacts [.inl (h1 (.inl ⟨i, p, q, s, t, h⟩)), .inr (h2 (.inl ⟨i, p, q, s, t, h⟩)),
        .inl (h1 (.inr (.inl ⟨i, j, p, q, p', q', s, t, h⟩))),
        .inr (h2 (.inr (.inl ⟨i, j, p, q, p', q', s, t, h⟩))), .inl (h1 (.inr (.inr h)))]
    refine ⟨⟨hΦ, he⟩, ⟨hE, hE'⟩, ht, ?_⟩
    rcases key with ⟨hA, D, D', V, V', m, r', hm, hm', hsub, hout⟩ |
      ⟨hA, D, D', V, V', m, r', hm, hm', hsub, hout⟩
    · exact ⟨D, D', V, V', .inl ⟨hA, m, hm, _, r',
        isLocalIsotopyPiece ha hb hr hΦ hsub fun i => (hout i).imp fun _ => And.left, hm'⟩⟩
    · exact ⟨D', D, V', V, .inr ⟨hA, m, hm, _, r',
        isLocalIsotopyPiece ha hb hr hΦ hsub fun i => (hout i).imp fun _ => And.right, hm'⟩⟩
  · rcases h with ⟨hA, m, hm, -⟩ | ⟨hA, m, hm, -⟩
    · exact ⟨E, E', .inl ⟨rfl, rfl⟩, hA, _, _, D, D', V, V', m, hE, hE', hm⟩
    · exact ⟨E', E, .inr ⟨rfl, rfl⟩, hA, _, _, D', D, V', V, m, hE', hE, hm⟩

end Published3.Links.RoundMoves
