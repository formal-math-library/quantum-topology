/-
A component on gaps of one edge added to the coloured side.
-/
import Canon.NormalSurfaces.BallJoins.Proofs.Absorb
import Canon.NormalSurfaces.Filling.Proofs.VanishingBlocks

/-!
# A vanishing step keeps unions of balls

A vanishing step colours a component that runs along one edge of the gluing.  In each tetrahedron
the balls over it are joined to their only neighbours, which gives fillings of the new state.  The
other side loses one ball that meets nothing of the rest, so it was a union of balls if it is one
afterwards.

## Main results

* `NormalSurfaces.State.IsVanishing.hasBallSide`: **the step undone keeps unions of balls.**
-/

open Set Topology NormalSurface BallCut TetrahedralGluing

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

/-- Deleting a union of regions keeps the other regions. -/
theorem faceRegion_restrict {R : State g N} {P : τ → Set (Point N)} (hP : IsGlueInvariant g P)
    {f : τ × Fin 4} {p : Point N} (hp : p ∉ P f.1) (hclosed : ∀ q, R.rel f p q → q ∉ P f.1) :
    (R.restrict P hP).faceRegion f p = R.faceRegion f p := by
  simp only [faceRegion]
  rw [show {q | (R.restrict P hP).rel f p q} = {q | R.rel f p q} from
    Set.ext fun q => ⟨fun hq => hq.1, fun hq => ⟨hq, hp, hclosed q hq⟩⟩]

/-- The sides of the fillings that join the balls over a component to others are the sides after
the component is coloured. -/
private theorem IsSpan.iUnion_part_eq_fill {Q : State g N} {P : τ → Set (Point N)} {e : g.EndPair}
    {i j : ℕ} (h : Q.IsSpan P e i j) (hP : IsGlueInvariant g P)
    {F : ∀ t, BallFilling simplexBoundary (Q.faceSides t)}
    {n : ∀ t, (F t).index → (F t).index}
    (hn : ∀ t k, (F t).colour (n t k) = false ↔ (F t).colour k = false ∧
      ¬ ((F t).colour k = false ∧ ∃ p ∈ P t, (F t).part k = Q.dual.boundaryPart t p)) :
    (fun t b => ⋃ k : {k // (F t).colour (n t k) = b}, (F t).part k) =
      (Q.fill P hP).faceSides := by
  have hfalse : ∀ t, (⋃ k : {k // (F t).colour (n t k) = false}, (F t).part k) =
      (Q.fill P hP).faceSides t false := by
    intro t
    show _ = ⋃ a, ⋃ q, (Q.fill P hP).dual.faceRegion (t, a) q
    rw [dual_fill]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨⟨k, hk₀⟩, hx⟩
      obtain ⟨hc, hk⟩ := (hn t k).1 hk₀
      have hpart := exists_part_eq_boundaryPart (F t) k
      rw [hc] at hpart
      obtain ⟨p, -, hp⟩ := hpart
      change (F t).part k = Q.dual.boundaryPart t p at hp
      rw [hp] at hx
      simp only [boundaryPart, mem_iUnion, mem_ofPred_eq] at hx
      obtain ⟨q, hq, a, hxq⟩ := hx
      have hqP : q ∉ P t := fun hqP => hk ⟨hc, q, hqP, hp.trans (boundaryPart_congr hq)⟩
      refine ⟨a, q, ?_⟩
      rwa [faceRegion_restrict hP hqP fun r hr hrP =>
        hqP (h.mem_of_conn hrP (Q.dual.conn_of_rel hr).symm)]
    · rintro ⟨a, q, hx⟩
      obtain ⟨hself, hqP, -⟩ := rel_self_of_mem_faceRegion hx
      rw [faceRegion_restrict hP hqP fun r hr hrP =>
        hqP (h.mem_of_conn hrP (Q.dual.conn_of_rel hr).symm)] at hx
      have hqX := (Q.dual.rel_mem' hself).2.2.1
      obtain ⟨k, hc, hk⟩ := exists_index_boundaryPart (F t) (b := false) hqX
      change (F t).part k = Q.dual.boundaryPart t q at hk
      refine ⟨⟨k, (hn t k).2 ⟨hc, fun ⟨_, p, hp, hp'⟩ => hqP (h.mem_of_conn hp ?_)⟩⟩, hk.superset
        (mem_biUnion (show q ∈ {r | Q.dual.Conn t q r} from Q.dual.conn_refl hqX)
          (mem_iUnion.2 ⟨a, hx⟩))⟩
      by_contra hne
      obtain ⟨z, hz⟩ := ((F t).isConnected_part k).nonempty
      exact disjoint_left.1 (disjoint_boundaryPart hne) (hp' ▸ hz) (hk ▸ hz)
  funext t b
  cases b
  · exact hfalse t
  have := (F t).finite
  have hall : ∀ z ∈ simplexBoundary, z ∉ (Q.fill P hP).faceSides t false →
      z ∈ ⋃ k : {k // (F t).colour (n t k) = true}, (F t).part k := fun z hz hzn => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 ((F t).iUnion_part_eq.superset hz)
    cases hc : (F t).colour (n t k)
    · exact absurd (hfalse t ▸ mem_iUnion.2 ⟨⟨k, hc⟩, hk⟩) hzn
    · exact mem_iUnion.2 ⟨⟨k, hc⟩, hk⟩
  refine subset_antisymm (iUnion_subset fun ⟨k, hc⟩ x hx => ?_) fun x hx => ?_
  · cases hk : (F t).colour k
    · by_contra hxY
      have hxX := ((Q.fill P hP).faceSides_union t).superset ((F t).part_subset k hx)
      rw [← hfalse t] at hxX
      obtain ⟨⟨m, hm⟩, hxm⟩ := mem_iUnion.1 (hxX.resolve_left hxY)
      refine disjoint_left.1 ((F t).disjoint_part k m (fun e' => ?_)
        (hk.trans ((hn t m).1 hm).1.symm)) hx hxm
      subst e'
      exact Bool.false_ne_true (hm.symm.trans hc)
    · obtain ⟨a, p, hp⟩ := mem_iUnion₂.1
        (((F t).iUnion_part true).subset (mem_iUnion.2 ⟨⟨k, hk⟩, hx⟩))
      exact mem_iUnion₂.2 ⟨a, p, faceRegion_mono (Q.le_fill hP) _ _ hp⟩
  · obtain ⟨p, hp⟩ := mem_iUnion.1 ((Q.fill P hP).iUnion_boundaryPart t ▸ hx)
    have hcl : _root_.IsClosed (⋃ k : {k // (F t).colour (n t k) = true}, (F t).part k) :=
      isClosed_iUnion_of_finite fun k => (F t).isClosed_part k
    refine hcl.closure_subset_iff.2 ?_ ((Q.fill P hP).boundaryPart_subset_closure t p hp)
    exact fun z hz => hall z (((Q.fill P hP).faceSides_union t).subset
      (.inl ((Q.fill P hP).boundaryPart_subset t p hz.1))) hz.2

/-- The balls over a vanishing component are absorbed by their one neighbours. -/
theorem IsSpan.exists_absorbs {Q : State g N} {P : τ → Set (Point N)} {e : g.EndPair} {i j : ℕ}
    (h : Q.IsSpan P e i j) (F : ∀ t, BallFilling simplexBoundary (Q.faceSides t)) :
    ∃ n : ∀ t, (F t).index → (F t).index,
      (∀ t k, (F t).colour (n t k) = false ↔ (F t).colour k = false ∧
        ¬ ((F t).colour k = false ∧ ∃ p ∈ P t, (F t).part k = Q.dual.boundaryPart t p)) ∧
      ∀ t, (F t).Absorbs (n t) := by
  classical
  let InP : ∀ t, (F t).index → Prop := fun t k =>
    (F t).colour k = false ∧ ∃ p ∈ P t, (F t).part k = Q.dual.boundaryPart t p
  have hneigh : ∀ t k, InP t k → ∃ l, (F t).colour l = true ∧ l ≠ k ∧
      ((F t).part k ∩ (F t).part l).Nonempty ∧
      ∀ m, m ≠ k → ((F t).part k ∩ (F t).part m).Nonempty → m = l := by
    rintro t k ⟨hc, p, hp, hpart⟩
    obtain ⟨a, b, he, hp'⟩ := h.exists_mem t p hp
    exact h.exists_only_neighbour he hp' hc hpart
  choose l hl using hneigh
  let n : ∀ t, (F t).index → (F t).index := fun t k => if hk : InP t k then l t k hk else k
  have hn : ∀ t k, (F t).colour (n t k) = false ↔ (F t).colour k = false ∧ ¬ InP t k := by
    intro t k
    by_cases hk : InP t k
    · simp only [n, dif_pos hk, (hl t k hk).1, hk, not_true, and_false, Bool.true_eq_false]
    · simp only [n, dif_neg hk, hk, not_false_eq_true, and_true]
  refine ⟨n, hn, fun t => ⟨fun k => ?_, fun k hk => ?_, fun k hk m hmk hmn => ?_⟩⟩
  · by_cases hk : InP t k
    · simp only [n, dif_pos hk]
      exact dif_neg fun hl' => Bool.false_ne_true (hl'.1.symm.trans (hl t k hk).1)
    · simp only [n, dif_neg hk]
  · have hk' : InP t k := by_contra fun e' => hk (dif_neg e')
    simpa only [n, dif_pos hk'] using (hl t k hk').2.2.1
  · have hk' : InP t k := by_contra fun e' => hk (dif_neg e')
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne
    refine hmn (((hl t k hk').2.2.2 m hmk (nonempty_iff_ne_empty.2 hne)).trans ?_)
    exact (dif_pos hk').symm

/-- A place of a ball over the component is glued only to places of such balls. -/
theorem IsSpan.exists_mem_block_of_glued {Q : State g N} {P : τ → Set (Point N)} {e : g.EndPair}
    {i j : ℕ} (h : Q.IsSpan P e i j) (hP : IsGlueInvariant g P)
    {F : ∀ t, BallFilling simplexBoundary (Q.faceSides t)} {q q' : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (hq : ∃ m', ((F q.1).colour m' = false ∧
      ∃ p ∈ P q.1, (F q.1).part m' = Q.dual.boundaryPart q.1 p) ∧ q.2 ∈ (F q.1).block m')
    (hqq : g.Glued q q') :
    ∃ m', ((F q'.1).colour m' = false ∧
      ∃ p ∈ P q'.1, (F q'.1).part m' = Q.dual.boundaryPart q'.1 p) ∧
        q'.2 ∈ (F q'.1).block m' := by
  obtain ⟨m', ⟨-, p, hp, hpart⟩, hqm⟩ := hq
  obtain ⟨f, hf, he1, he2⟩ := (g.glued_iff _ _).1 hqq
  obtain ⟨s, w⟩ := q'
  obtain rfl : (g.partner (q.1, f)).1 = s := he1
  obtain rfl : w = permPoint (g.vertexMap (q.1, f)) q.2 := he2
  have hq2 := ((F q.1).block_inter m').subset ⟨hqm, ⟨f, hf⟩⟩
  rw [hpart] at hq2
  simp only [boundaryPart, mem_iUnion, mem_ofPred_eq] at hq2
  obtain ⟨p₁, hc₁, a₁, hq₁⟩ := hq2
  obtain ⟨p₂, hrel, hq₂⟩ := exists_mem_faceRegion_of_mem hq₁ (show q.2 ∈ faceSet f from hf)
  have hp₂ : p₂ ∈ P q.1 := h.mem_of_conn hp (hc₁.trans (Q.dual.conn_of_rel hrel))
  have hon : p₂.OnFace f := (Q.dual.rel_mem' (rel_self_of_mem_faceRegion hq₂)).1
  have hp₂' := (hP (q.1, f) p₂ hon).1 hp₂
  have himg := (Q.dual.image_permPoint_faceRegion (q.1, f) p₂).subset ⟨q.2, hq₂, rfl⟩
  have hX := (Q.dual.rel_mem' (rel_self_of_mem_faceRegion himg)).2.2.1
  obtain ⟨m'', hc'', hm''⟩ := exists_index_boundaryPart (F (g.partner (q.1, f)).1) (b := false) hX
  exact ⟨m'', ⟨hc'', _, hp₂', hm''⟩, (F _).part_subset_block m'' (hm''.superset
    (mem_biUnion (show p₂.map (g.vertexMap (q.1, f)) ∈ {r | Q.dual.Conn _ _ r} from
      Q.dual.conn_refl hX) (mem_iUnion.2 ⟨(g.partner (q.1, f)).2, himg⟩)))⟩

/-- **Colouring a component along one edge, undone, keeps unions of balls.** -/
theorem IsSpan.hasBallSide [Finite τ] (hM : TopManifold.IsClosedManifold 3 g.space)
    {Q : State g N} {P : τ → Set (Point N)} {e : g.EndPair} {i j : ℕ} (h : Q.IsSpan P e i j)
    (hP : IsGlueInvariant g P) (hb : HasBallSide g (Q.fill P hP).faceSides false) :
    HasBallSide g Q.faceSides false := by
  classical
  have : T2Space g.space := hM.2.1
  obtain ⟨F⟩ := Q.exists_fillings
  refine hasBallSide_of_exists F ?_
  let mk : τ → (stdSimplex ℝ (Fin 4)) → g.space := fun s y => Quot.mk g.Glued ⟨s, y⟩
  let InP : ∀ t, (F t).index → Prop := fun t k =>
    (F t).colour k = false ∧ ∃ p ∈ P t, (F t).part k = Q.dual.boundaryPart t p
  -- the parts of one colour are known by any of their points
  have huniq : ∀ {t} {k l : (F t).index}, (F t).colour k = (F t).colour l →
      (F t).part k = (F t).part l → k = l := fun {t k l} hc he => by
    by_contra hne
    obtain ⟨z, hz⟩ := ((F t).isConnected_part k).nonempty
    exact disjoint_left.1 ((F t).disjoint_part k l hne hc) hz (he ▸ hz)
  obtain ⟨n, hn, habs⟩ := h.exists_absorbs F
  have hsides := h.iUnion_part_eq_fill hP hn
  -- the component is one ball
  have hex : ∀ x : {x : τ × Fin 4 × Fin 4 // g.endPair x = e}, ∃ k, (F x.1.1).colour k = false ∧
      ∀ p ∈ Point.edgeSpan N x.1.2.1 x.1.2.2 i j,
        (F x.1.1).part k = Q.dual.boundaryPart x.1.1 p := by
    rintro ⟨⟨t, a, b⟩, he⟩
    obtain ⟨p, hp, -⟩ := h.exists_mem_edgeSpan he
    obtain ⟨k, hc, hk⟩ := exists_index_boundaryPart (F t) (b := false)
      (show p ∈ Q.dual.pts t from h.notMem t p (h.subset t a b he hp))
    refine ⟨k, hc, fun q hq => hk.trans (boundaryPart_congr ?_)⟩
    obtain ⟨c, hca, hcb⟩ := (by decide : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b) a b
    exact Q.dual.conn_of_rel ((h.dual_rel_iff he hca hcb hp).2 hq)
  choose k hkc hk using hex
  obtain ⟨R, hball⟩ := h.exists_isBallPair_blocks hM k hkc hk
  have hkP : ∀ x, InP x.1.1 (k x) := fun ⟨⟨t, a, b⟩, he⟩ => by
    obtain ⟨p, hp, -⟩ := h.exists_mem_edgeSpan he
    exact ⟨hkc _, p, h.subset t a b he hp, hk _ p hp⟩
  let F' : ∀ t, BallFilling simplexBoundary
      (fun b => ⋃ k : {k // (F t).colour (n t k) = b}, (F t).part k) :=
    fun t => (F t).absorb (habs t)
  have hb' : HasBallSide g (fun t b => ⋃ k : {k // (F t).colour (n t k) = b}, (F t).part k) false :=
    hsides ▸ hb
  have hsolid : gluedSolid g F false =
      gluedSolid g F' false ∪ ⋃ x, mk x.1.1 '' (F x.1.1).block (k x) := by
    refine subset_antisymm (iUnion_subset fun t => ?_) (union_subset (iUnion_mono fun t => ?_)
      (iUnion_subset fun x => subset_iUnion_of_subset x.1.1
        (image_mono (subset_iUnion_of_subset ⟨k x, hkc x⟩ subset_rfl))))
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨⟨m, hm⟩, hym⟩ := mem_iUnion.1 hy
      by_cases hm' : InP t m
      · obtain ⟨-, p, hp, hpart⟩ := hm'
        obtain ⟨a, b, he, hp'⟩ := h.exists_mem t p hp
        refine .inr (mem_iUnion.2 ⟨⟨(t, a, b), he⟩, y, ?_, rfl⟩)
        rwa [huniq ((hkc ⟨(t, a, b), he⟩).trans hm.symm) ((hk _ p hp').trans hpart.symm)]
      · refine .inl (mem_iUnion.2 ⟨t, y, ?_, rfl⟩)
        rw [BallFilling.solid_absorb]
        exact mem_iUnion.2 ⟨⟨m, (hn t m).2 ⟨hm, hm'⟩⟩, hym⟩
    · refine image_mono ?_
      rw [BallFilling.solid_absorb]
      exact iUnion_subset fun m =>
        subset_iUnion_of_subset ⟨m.1, ((hn t m.1).1 m.2).1⟩ subset_rfl
  rw [hsolid]
  refine (hb' F').union_disjoint hball (disjoint_left.2 fun z hz hz' => ?_)
  obtain ⟨u, y, hy, rfl⟩ := mem_iUnion.1 hz
  obtain ⟨x, y', hy', hyy⟩ := mem_iUnion.1 hz'
  rw [BallFilling.solid_absorb] at hy
  obtain ⟨⟨m, hm⟩, hym⟩ := mem_iUnion.1 hy
  obtain ⟨m', hm'P, hym'⟩ : ∃ m', InP u m' ∧ y ∈ (F u).block m' := by
    refine mem_of_mk_eq (S := {q : Σ _ : τ, stdSimplex ℝ (Fin 4) |
      ∃ m', InP q.1 m' ∧ q.2 ∈ (F q.1).block m'})
      (fun q hq q' hqq => h.exists_mem_block_of_glued hP hq hqq) ⟨k x, hkP x, hy'⟩ hyy
  obtain rfl : m = m' := by
    by_contra hne
    exact disjoint_left.1 ((F u).disjoint_block_of_colour hne
      (((hn u m).1 hm).1.trans hm'P.1.symm)) hym hym'
  exact ((hn u m).1 hm).2 hm'P

/-- **A vanishing step, undone, keeps the other side a union of balls.** -/
theorem IsVanishing.hasBallSide [Finite τ] (hM : TopManifold.IsClosedManifold 3 g.space)
    {Q Q' : State g N} (h : Q.IsVanishing Q') (hb : HasBallSide g Q'.faceSides false) :
    HasBallSide g Q.faceSides false := by
  obtain ⟨P, hP, e, i, j, hspan, rfl⟩ := h.exists_span
  exact hspan.hasBallSide hM hP hb

end NormalSurfaces.State
