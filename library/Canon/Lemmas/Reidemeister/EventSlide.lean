/-
The events of a slide in general position and the change of the crossing pattern.
-/
import Canon.Lemmas.Reidemeister.EventFold
import Canon.Lemmas.Reidemeister.EventFoldBack
import Canon.Lemmas.Reidemeister.EventVertexPattern
import Canon.Lemmas.Reidemeister.IncidenceRegular
import Canon.Lemmas.Reidemeister.VertexIncidence

/-!
# The events of a slide in general position

At an exceptional time of a slide in general position (`Reidemeister.NiceSlide`) the projected
configuration has exactly one elementary incidence (`Reidemeister.SingleEvent`).  The main theorem
of this file, `Reidemeister.exists_event_step`, says how the crossing pattern changes across such
a time.  Its cases are treated one by one.

* A projected vertex passes through a projected edge that is adjacent to neither of the two edges
  at the vertex.  Then no two crossings lie at the same place of an edge
  (`Reidemeister.IsVertexEvent.xParam_ne`), and the crossing pattern changes by
  `Reidemeister.Pattern.Poke` or by `Reidemeister.Pattern.Migrate`
  (`Reidemeister.IsVertexEvent.exists_poke_or_migrate`).
* A projected vertex passes through a projected edge that is adjacent to one of the two edges at
  the vertex.  Then two consecutive projected edges overlap, and the crossing pattern changes by
  `Reidemeister.Pattern.Fold` (`Reidemeister.IsVertexEvent.exists_fold`: the edge arriving at the
  vertex starts at the end of the edge on which the vertex lies) or by
  `Reidemeister.Pattern.FoldBack` (`Reidemeister.IsVertexEvent.exists_foldBack`: the edge leaving
  the vertex ends at the start of that edge).  Components with only three edges are excluded.
* Three projected edges pass through one point.  Along a slide the concurrency determinant of the
  three edges is an affine function of the time
  (`Reidemeister.exists_edgeTripleDet_slideAt_eq`), because at most one of three pairwise crossing
  edges has the moving vertex as an end point.  It vanishes at the time of the event and not at
  all nearby times, so that it changes sign, and the crossing pattern changes by
  `Reidemeister.Pattern.TripleFlip` (`Reidemeister.exists_tripleFlip_of_triplePoint`).
-/

open Set Filter Topology Diagram

namespace Reidemeister

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)} {next : ι → ι}

/-! ### A vertex through an edge that is not adjacent -/

/-- At a vertex event whose edge is adjacent to neither of the two edges at the vertex, no two
crossings lie at the same place of an edge. -/
theorem IsVertexEvent.xParam_ne [Finite ι] {v : ι → E} {u h : ι}
    (hnext : Function.Injective next) (hev : IsVertexEvent π next v u h) (hin : next h ≠ u)
    (hout : h ≠ next (next u)) (a b c : ι) (hb : Crosses π next v a b)
    (hc : Crosses π next v a c) (hbc : b ≠ c) :
    xParam π next v a b ≠ xParam π next v a c := by
  obtain ⟨s, hs, hm⟩ := hev.exists_param hnext
  have hu := hev.lineSide_ne_zero_in hnext hin
  have hw := hev.lineSide_ne_zero_out hnext hout
  obtain ⟨dIn, pIn1, -⟩ := xParam_of_end v hm hu
  obtain ⟨dOut, pOut1, -⟩ := xParam_of_start v hm hw
  have hdIn : planeDet (pdir π next v u) (pdir π next v h) ≠ 0 := by
    rw [dIn]; exact hu
  have hdOut : planeDet (pdir π next v (next u)) (pdir π next v h) ≠ 0 := by
    rw [dOut]; exact neg_ne_zero.mpr hw
  -- an interior point of one of the two edges at the vertex does not project onto `h`
  have K : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t', π (edgePoint next v u t) ≠ π (edgePoint next v h t') := by
    intro t ht t' e
    have := (xParam_of_map_edgePoint_eq hdIn e).1
    rw [pIn1] at this
    exact ht.2.ne this
  have K' : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t',
      π (edgePoint next v (next u) t) ≠ π (edgePoint next v h t') := by
    intro t ht t' e
    have := (xParam_of_map_edgePoint_eq hdOut e).1
    rw [pOut1] at this
    exact ht.1.ne' this
  have N1 : ¬ Crosses π next v u h := fun hc => K _ hc.2.1 _ hc.map_edgePoint_eq
  have N2 : ¬ Crosses π next v (next u) h := fun hc => K' _ hc.2.1 _ hc.map_edgePoint_eq
  intro heq
  have e_b := hb.map_edgePoint_eq
  have e_c := hc.map_edgePoint_eq
  rw [← heq] at e_c
  have e_bc : π (edgePoint next v b (xParam π next v b a)) =
      π (edgePoint next v c (xParam π next v c a)) := e_b.symm.trans e_c
  obtain ⟨hh, hcu⟩ := hev.of_xParam_eq hnext hb hc hbc heq
  have hc1 : next u ≠ h := hev.inc.1
  have hhu : h ≠ u := fun e => hev.inc.2.1 (congrArg next e).symm
  rcases hh with e | e | e
  · -- the edge `a` is `h`
    rw [e] at hb hc
    rcases hcu with e' | e' | e' | e' | e' | e'
    · exact hhu (e ▸ e')
    · exact hc1 (e ▸ e'.symm)
    · exact N1 (e' ▸ hb).symm
    · exact N2 (e' ▸ hb).symm
    · exact N1 (e' ▸ hc).symm
    · exact N2 (e' ▸ hc).symm
  · -- the edge `b` is `h`
    rw [e] at hb e_bc
    rcases hcu with e' | e' | e' | e' | e' | e'
    · exact N1 (e' ▸ hb)
    · exact N2 (e' ▸ hb)
    · exact hhu (e ▸ e')
    · exact hc1 (e ▸ e'.symm)
    · rw [e'] at hc e_bc
      exact K _ hc.2.2 _ e_bc.symm
    · rw [e'] at hc e_bc
      exact K' _ hc.2.2 _ e_bc.symm
  · -- the edge `c` is `h`
    rw [e] at hc e_bc
    rcases hcu with e' | e' | e' | e' | e' | e'
    · exact N1 (e' ▸ hc)
    · exact N2 (e' ▸ hc)
    · rw [e'] at hb e_bc
      exact K _ hb.2.2 _ e_bc
    · rw [e'] at hb e_bc
      exact K' _ hb.2.2 _ e_bc
    · exact hhu (e ▸ e')
    · exact hc1 (e ▸ e'.symm)

/-- **The vertex event of a slide.**  Suppose that at the time `τ₀` of a slide of a polygonal
configuration in `ℝ³` the configuration is at a vertex event, the vertex `next u` projecting
onto the edge `h`, which is adjacent to neither of the two edges at this vertex, and that at
times arbitrarily close to `τ₀` this vertex does not project onto that edge.  Then for all times
`s < τ₀ < t` close to `τ₀` the crossing patterns at the times `s` and `t` differ by pushing the
corner at the vertex across `h` (two crossings appear or disappear) or by passing one crossing
with `h` from one of the two edges at the vertex to the other. -/
theorem IsVertexEvent.exists_poke_or_migrate [DecidableEq ι] [Finite ι]
    (hnext : Function.Injective next) (v : ι → EuclideanSpace ℝ (Fin 3)) (m : ι)
    (p : EuclideanSpace ℝ (Fin 3)) {τ₀ : ℝ} {u h : ι}
    (hev : IsVertexEvent shadowL next (slideAt v m p τ₀) u h) (hin : next h ≠ u)
    (hout : h ≠ next (next u))
    (hfree : ∃ᶠ τ in 𝓝 τ₀,
      ¬ VertexOnEdge next (fun a => shadowL (slideAt v m p τ a)) (next u) h) :
    ∃ δ > 0, ∀ s t, τ₀ - δ < s → s < τ₀ → τ₀ < t → t < τ₀ + δ →
      Pattern.Poke next (pattern next (slideAt v m p s)) (pattern next (slideAt v m p t)) u h ∨
      Pattern.Poke next (pattern next (slideAt v m p t)) (pattern next (slideAt v m p s)) u h ∨
      Pattern.Migrate next (pattern next (slideAt v m p s)) (pattern next (slideAt v m p t))
        u h ∨
      Pattern.Migrate next (pattern next (slideAt v m p t)) (pattern next (slideAt v m p s))
        u h := by
  obtain ⟨s₀, hs₀, hm⟩ := hev.exists_param hnext
  have hu := hev.lineSide_ne_zero_in hnext hin
  have hw := hev.lineSide_ne_zero_out hnext hout
  have hv : ∀ a, ContinuousAt (fun τ => slideAt v m p τ a) τ₀ := fun a =>
    (continuous_slideAt v m p a).continuousAt
  have hchange : ∃ δ₀ > 0, ∀ s' t, τ₀ - δ₀ < s' → s' < τ₀ → τ₀ < t → t < τ₀ + δ₀ →
      lineSide shadowL next (slideAt v m p s') h (next u) *
        lineSide shadowL next (slideAt v m p t) h (next u) < 0 :=
    ⟨1, one_pos, fun s' t _ hs' ht _ => hev.lineSide_mul_neg hnext v m p hfree hs' ht⟩
  have hst : ∀ a b, ¬ VertexExc next u h a b →
      PairStable shadowL next (slideAt v m p τ₀) a b := fun a b hE => hev.pairStable hnext hE
  have htr := hev.xParam_ne hnext hin hout
  rcases lt_or_gt_of_ne (mul_ne_zero hu hw) with hneg | hpos
  · obtain ⟨δ, hδ, H⟩ := exists_migrate_of_vertex_event hv hev.emb hs₀ hm hneg hst htr hchange
    exact ⟨δ, hδ, fun s t h1 h2 h3 h4 => (H s t h1 h2 h3 h4).elim
      (fun x => Or.inr (Or.inr (Or.inl x))) (fun x => Or.inr (Or.inr (Or.inr x)))⟩
  · obtain ⟨δ, hδ, H⟩ := exists_poke_of_vertex_event hv hev.emb hs₀ hm hpos hst htr hchange
    exact ⟨δ, hδ, fun s t h1 h2 h3 h4 => (H s t h1 h2 h3 h4).elim Or.inl
      (fun x => Or.inr (Or.inl x))⟩

/-! ### Folds -/

/-- **The fold event of a slide.**  Suppose that at the time `τ₀` of a slide of a polygonal
configuration in `ℝ³` the configuration is at a vertex event, the end of the edge `next g`
projecting onto the edge `g`, that the component of `g` has more than three edges, and that at
times arbitrarily close to `τ₀` this vertex does not project onto that edge.  Then for all times
`s < τ₀ < t` close to `τ₀` the configurations are in regular position and their crossing
patterns differ by a fold at the common vertex of the edges `g` and `next g`. -/
theorem IsVertexEvent.exists_fold [DecidableEq ι] [Finite ι] (hnext : Function.Injective next)
    (v : ι → EuclideanSpace ℝ (Fin 3)) (m : ι) (p : EuclideanSpace ℝ (Fin 3)) {τ₀ : ℝ} {g : ι}
    (hev : IsVertexEvent shadowL next (slideAt v m p τ₀) (next g) g)
    (h3 : g ≠ next (next (next g)))
    (hfree : ∃ᶠ τ in 𝓝 τ₀,
      ¬ VertexOnEdge next (fun a => shadowL (slideAt v m p τ a)) (next (next g)) g) :
    ∃ δ > 0, ∀ s t, τ₀ - δ < s → s < τ₀ → τ₀ < t → t < τ₀ + δ →
      Regular next (slideAt v m p s) ∧ Regular next (slideAt v m p t) ∧
        ((pattern next (slideAt v m p s)).Fold next (pattern next (slideAt v m p t)) g ∨
          (pattern next (slideAt v m p t)).Fold next (pattern next (slideAt v m p s)) g) := by
  obtain ⟨s₀, hs₀, hm⟩ := hev.exists_param hnext
  have hv : ∀ a, ContinuousAt (fun τ => slideAt v m p τ a) τ₀ := fun a =>
    (continuous_slideAt v m p a).continuousAt
  refine fold_of_sign_change hv hev.emb hs₀ hm (hev.lineSide_ne_zero_out hnext h3)
    (fun a b hE => hev.pairStable hnext fun hx => hE ?_)
    (fun a b c hb hc hbc heq => hev.of_xParam_eq hnext hb hc hbc heq)
    ⟨1, one_pos, fun s t _ hs ht _ => hev.lineSide_mul_neg hnext v m p hfree hs ht⟩
  rcases hx with hx | hx | hx | hx
  · exact Or.inr (Or.inl hx)
  · exact Or.inl hx
  · exact Or.inr (Or.inr (Or.inl hx))
  · exact Or.inr (Or.inr (Or.inr hx))

/-- **The backward fold event of a slide.**  Suppose that at the time `τ₀` of a slide of a
polygonal configuration in `ℝ³` the configuration is at a vertex event, the start of the edge
`next f` projecting onto the edge `next (next f)`, that the component of `f` has more than three
edges, and that at times arbitrarily close to `τ₀` this vertex does not project onto that edge.
Then for all times `s < τ₀ < t` close to `τ₀` the configurations are in regular position and
their crossing patterns differ by a backward fold at the common vertex of the edges `next f` and
`next (next f)`. -/
theorem IsVertexEvent.exists_foldBack [DecidableEq ι] [Finite ι]
    (hnext : Function.Injective next) (v : ι → EuclideanSpace ℝ (Fin 3)) (m : ι)
    (p : EuclideanSpace ℝ (Fin 3)) {τ₀ : ℝ} {f : ι}
    (hev : IsVertexEvent shadowL next (slideAt v m p τ₀) f (next (next f)))
    (h3 : next (next (next f)) ≠ f)
    (hfree : ∃ᶠ τ in 𝓝 τ₀,
      ¬ VertexOnEdge next (fun a => shadowL (slideAt v m p τ a)) (next f) (next (next f))) :
    ∃ δ > 0, ∀ s t, τ₀ - δ < s → s < τ₀ → τ₀ < t → t < τ₀ + δ →
      Regular next (slideAt v m p s) ∧ Regular next (slideAt v m p t) ∧
        ((pattern next (slideAt v m p s)).FoldBack next (pattern next (slideAt v m p t)) f ∨
          (pattern next (slideAt v m p t)).FoldBack next (pattern next (slideAt v m p s)) f) := by
  obtain ⟨s₀, hs₀, hm⟩ := hev.exists_param hnext
  have hv : ∀ a, ContinuousAt (fun τ => slideAt v m p τ a) τ₀ := fun a =>
    (continuous_slideAt v m p a).continuousAt
  refine foldBack_of_sign_change hv hev.emb hs₀ hm (hev.lineSide_ne_zero_in hnext h3)
    (fun a b hE => hev.pairStable hnext fun hx => hE ?_)
    (fun a b c hb hc hbc heq => hev.of_xParam_eq hnext hb hc hbc heq)
    ⟨1, one_pos, fun s t _ hs ht _ => hev.lineSide_mul_neg hnext v m p hfree hs ht⟩
  rcases hx with hx | hx | hx | hx
  · exact Or.inr (Or.inr (Or.inl hx))
  · exact Or.inr (Or.inr (Or.inr hx))
  · exact Or.inl hx
  · exact Or.inr (Or.inl hx)

/-! ### Three edges through one point -/

/-- Along a slide the concurrency determinant of three edges, the last two of which do not have
the moving vertex as an end point, is an affine function of the time. -/
theorem exists_edgeTripleDet_slideAt_eq [DecidableEq ι] (v : ι → E) (m : ι) (p : E) (e : ι)
    {f g : ι} (hf : f ≠ m) (hf' : next f ≠ m) (hg : g ≠ m) (hg' : next g ≠ m) :
    ∃ α β : ℝ, ∀ τ, edgeTripleDet π next (slideAt v m p τ) e f g = α + β * τ := by
  set D := π p - π (v m) with hD
  set b : ι → ℝ := fun a => if a = m then 1 else 0 with hb
  refine ⟨edgeTripleDet π next v e f g,
    ((b (next e) - b e) * planeDet (π (v e)) D + b e * planeDet D (pdir π next v e)) *
        planeDet (pdir π next v f) (pdir π next v g) +
      planeDet (π (v f)) (pdir π next v f) *
        ((b (next e) - b e) * planeDet (pdir π next v g) D) +
      planeDet (π (v g)) (pdir π next v g) *
        ((b (next e) - b e) * planeDet D (pdir π next v f)), fun τ => ?_⟩
  have e0 : π (slideAt v m p τ e) = π (v e) + (τ * b e) • D := map_slideAt v m p τ e
  have e1 : pdir π next (slideAt v m p τ) e =
      pdir π next v e + (τ * (b (next e) - b e)) • D := by
    rw [pdir, map_slideAt, map_slideAt, pdir, mul_sub, sub_smul]
    abel
  have f0 : π (slideAt v m p τ f) = π (v f) := by rw [slideAt_of_ne v hf]
  have f1 : pdir π next (slideAt v m p τ) f = pdir π next v f := by
    rw [pdir, slideAt_of_ne v hf, slideAt_of_ne v hf', pdir]
  have g0 : π (slideAt v m p τ g) = π (v g) := by rw [slideAt_of_ne v hg]
  have g1 : pdir π next (slideAt v m p τ) g = pdir π next v g := by
    rw [pdir, slideAt_of_ne v hg, slideAt_of_ne v hg', pdir]
  rw [edgeTripleDet, tripleDet, e0, e1, f0, f1, g0, g1, edgeTripleDet, tripleDet]
  simp only [planeDet_add_left, planeDet_add_right, planeDet_smul_left, planeDet_smul_right,
    planeDet_self]
  ring

/-- **The triple-point event of a slide.**  Suppose that at the time `τ₀` of a slide of a
polygonal configuration in `ℝ³` the configuration is embedded, no projected vertex lies on a
projected edge of which it is not an end point, the projected edges `e`, `f`, `g` have a common
point, and no other three projected edges have one; suppose also that at times arbitrarily close
to `τ₀` the three projected edges have no common point.  Then for all times `s < τ₀ < t` close to
`τ₀` the configurations are in regular position and their crossing patterns differ by the triple
flip of `e`, `f`, `g`. -/
theorem exists_tripleFlip_of_triplePoint [DecidableEq ι] [Finite ι]
    (hnext : Function.Injective next) (v : ι → EuclideanSpace ℝ (Fin 3)) (m : ι)
    (p : EuclideanSpace ℝ (Fin 3)) {τ₀ : ℝ} (hemb : IsEmbedded next (slideAt v m p τ₀))
    (hno : ∀ c e, ¬ VertexOnEdge next (fun a => shadowL (slideAt v m p τ₀ a)) c e) {e f g : ι}
    (hT : TriplePoint next (fun a => shadowL (slideAt v m p τ₀ a)) e f g)
    (huniq : ∀ a b d, TriplePoint next (fun a => shadowL (slideAt v m p τ₀ a)) a b d →
      (a = e ∨ a = f ∨ a = g) ∧ (b = e ∨ b = f ∨ b = g) ∧ (d = e ∨ d = f ∨ d = g))
    (hfree : ∃ᶠ τ in 𝓝 τ₀,
      ¬ TriplePoint next (fun a => shadowL (slideAt v m p τ a)) e f g) :
    ∃ δ > 0, ∀ s t, τ₀ - δ < s → s < τ₀ → τ₀ < t → t < τ₀ + δ →
      Regular next (slideAt v m p s) ∧ Regular next (slideAt v m p t) ∧
        (pattern next (slideAt v m p s)).TripleFlip (pattern next (slideAt v m p t)) e f g := by
  have hv : ∀ a, ContinuousAt (fun τ => slideAt v m p τ a) τ₀ := fun a =>
    (continuous_slideAt v m p a).continuousAt
  have h1 : ∀ a, next a ≠ a := fun a e =>
    hemb.ne_next a (congrArg (slideAt v m p τ₀) e.symm)
  have hpair : ∀ a b, PairRegular shadowL next (slideAt v m p τ₀) a b := fun a b =>
    (pairStable_of_forall_not_vertexOnEdge hnext h1 hemb.next_next_ne hno a b).pairRegular
  obtain ⟨hef, heg, hfg, hx⟩ := hT.crosses hnext hno hpair
  have hT0 : edgeTripleDet shadowL next (slideAt v m p τ₀) e f g = 0 :=
    (xParam_eq_iff hef.1 heg.1).1 hx
  -- an edge crossing an edge at the moving vertex is not at the moving vertex
  have hmoved : ∀ a b, Crosses shadowL next (slideAt v m p τ₀) a b → (a = m ∨ next a = m) →
      b ≠ m ∧ next b ≠ m := by
    intro a b hc ha
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · rcases ha with ha | ha
      · have hab : a = b := ha.trans hb.symm
        subst hab
        exact not_crosses_self _ _ hc
      · have hab : next a = b := ha.trans hb.symm
        subst hab
        exact not_crosses_next _ _ hc
    · rcases ha with ha | ha
      · have hab : next b = a := hb.trans ha.symm
        subst hab
        exact not_crosses_next _ _ hc.symm
      · have hab : a = b := hnext (ha.trans hb.symm)
        subst hab
        exact not_crosses_self _ _ hc
  -- the concurrency determinant is affine in the time
  obtain ⟨α, β, hF⟩ : ∃ α β : ℝ, ∀ τ,
      edgeTripleDet shadowL next (slideAt v m p τ) e f g = α + β * τ := by
    by_cases he : e = m ∨ next e = m
    · obtain ⟨hf1, hf2⟩ := hmoved e f hef he
      obtain ⟨hg1, hg2⟩ := hmoved e g heg he
      exact exists_edgeTripleDet_slideAt_eq v m p e hf1 hf2 hg1 hg2
    · obtain ⟨he1, he2⟩ := not_or.mp he
      by_cases hf : f = m ∨ next f = m
      · obtain ⟨hg1, hg2⟩ := hmoved f g hfg hf
        obtain ⟨α, β, h⟩ := exists_edgeTripleDet_slideAt_eq (π := shadowL) (next := next)
          v m p f hg1 hg2 he1 he2
        exact ⟨α, β, fun τ => (edgeTripleDet_rotate _ e f g).symm.trans (h τ)⟩
      · obtain ⟨hf1, hf2⟩ := not_or.mp hf
        obtain ⟨α, β, h⟩ := exists_edgeTripleDet_slideAt_eq (π := shadowL) (next := next)
          v m p g he1 he2 hf1 hf2
        exact ⟨α, β, fun τ => (edgeTripleDet_rotate' _ e f g).symm.trans (h τ)⟩
  -- it does not vanish identically
  obtain ⟨τ₁, hτ₁, hτ₁ef, hτ₁eg⟩ :=
    (hfree.and_eventually ((hef.eventually hv).and (heg.eventually hv))).exists
  have hne : edgeTripleDet shadowL next (slideAt v m p τ₁) e f g ≠ 0 := fun h0 =>
    hτ₁ (triplePoint_of_xParam_eq hτ₁ef hτ₁eg hT.2.2.1
      ((xParam_eq_iff hτ₁ef.1 hτ₁eg.1).2 h0))
  have hβ : β ≠ 0 := by
    rintro rfl
    rw [hF] at hT0 hne
    apply hne
    linarith
  have hT0' : α + β * τ₀ = 0 := by rw [← hF]; exact hT0
  refine tripleFlip_of_sign_change hnext hv hemb hpair hef heg hfg hT0
    (fun a b c hb hc hbc heq => huniq a b c (triplePoint_of_xParam_eq hb hc hbc heq))
    ⟨1, one_pos, fun s t _ hs ht _ => ?_⟩
  rw [hF, hF]
  exact affine_mul_neg hT0' hβ hs ht

/-! ### The events of a slide -/

/-- **The events of a slide in general position.**  Consider a slide of a polygonal
configuration in `ℝ³` through embedded configurations, all of whose components have more than
three edges, whose shadow is free of incidences at all times of the unit interval outside a
finite set.  If at an interior time `τ₀` the shadow has exactly one elementary incidence, then
for all times `s < τ₀ < t` close to `τ₀` the crossing patterns at the times `s` and `t` differ by
a triple flip, by a poke or a migration (in one of the two directions), by a fold or by a
backward fold (in one of the two directions). -/
theorem exists_event_step [DecidableEq ι] [Finite ι] (hnext : Function.Injective next)
    (h4 : ∀ a, next (next (next a)) ≠ a) (v : ι → EuclideanSpace ℝ (Fin 3)) (m : ι)
    (p : EuclideanSpace ℝ (Fin 3)) (T : Finset ℝ)
    (hemb : ∀ τ ∈ Icc (0 : ℝ) 1, IsEmbedded next (slideAt v m p τ))
    (hfree : ∀ τ ∈ Icc (0 : ℝ) 1, τ ∉ T →
      IncidenceFree next fun a => shadowL (slideAt v m p τ a))
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1)
    (hev : SingleEvent next fun a => shadowL (slideAt v m p τ₀ a)) :
    ∃ δ > 0, ∀ s t, τ₀ - δ < s → s < τ₀ → τ₀ < t → t < τ₀ + δ →
      (∃ e f g, (pattern next (slideAt v m p s)).TripleFlip
        (pattern next (slideAt v m p t)) e f g) ∨
      (∃ u h,
        Pattern.Poke next (pattern next (slideAt v m p s)) (pattern next (slideAt v m p t))
          u h ∨
        Pattern.Poke next (pattern next (slideAt v m p t)) (pattern next (slideAt v m p s))
          u h ∨
        Pattern.Migrate next (pattern next (slideAt v m p s)) (pattern next (slideAt v m p t))
          u h ∨
        Pattern.Migrate next (pattern next (slideAt v m p t)) (pattern next (slideAt v m p s))
          u h) ∨
      (∃ g, (pattern next (slideAt v m p s)).Fold next (pattern next (slideAt v m p t)) g ∨
        (pattern next (slideAt v m p t)).Fold next (pattern next (slideAt v m p s)) g) ∨
      ∃ f, (pattern next (slideAt v m p s)).FoldBack next (pattern next (slideAt v m p t)) f ∨
        (pattern next (slideAt v m p t)).FoldBack next (pattern next (slideAt v m p s)) f := by
  have hembτ := hemb τ₀ ⟨hτ₀.1.le, hτ₀.2.le⟩
  rcases hev with ⟨c, h, hinc, huniq, htriple⟩ | ⟨hno, e, f, g, hT, huniq⟩
  · -- a projected vertex on a projected edge
    obtain ⟨u, rfl⟩ := (Finite.injective_iff_surjective.mp hnext) c
    have hev : IsVertexEvent shadowL next (slideAt v m p τ₀) u h :=
      ⟨hembτ, hinc, huniq, htriple⟩
    have hfr : ∃ᶠ τ in 𝓝 τ₀,
        ¬ VertexOnEdge next (fun a => shadowL (slideAt v m p τ a)) (next u) h :=
      (frequently_of_forall_notMem_finset T hτ₀ hfree).mono fun _ hτ => hτ.1 _ _
    by_cases hin : next h = u
    · subst hin
      obtain ⟨δ, hδ, H⟩ := hev.exists_fold hnext v m p (fun e => h4 h e.symm) hfr
      exact ⟨δ, hδ, fun s t h1 h2 h3 h4' =>
        Or.inr (Or.inr (Or.inl ⟨h, (H s t h1 h2 h3 h4').2.2⟩))⟩
    · by_cases hout : h = next (next u)
      · subst hout
        obtain ⟨δ, hδ, H⟩ := hev.exists_foldBack hnext v m p (h4 u) hfr
        exact ⟨δ, hδ, fun s t h1 h2 h3 h4' =>
          Or.inr (Or.inr (Or.inr ⟨u, (H s t h1 h2 h3 h4').2.2⟩))⟩
      · obtain ⟨δ, hδ, H⟩ := hev.exists_poke_or_migrate hnext v m p hin hout hfr
        exact ⟨δ, hδ, fun s t h1 h2 h3 h4' => Or.inr (Or.inl ⟨u, h, H s t h1 h2 h3 h4'⟩)⟩
  · -- three projected edges through one point
    have hfr : ∃ᶠ τ in 𝓝 τ₀,
        ¬ TriplePoint next (fun a => shadowL (slideAt v m p τ a)) e f g :=
      (frequently_of_forall_notMem_finset T hτ₀ hfree).mono fun _ hτ => hτ.2 _ _ _
    obtain ⟨δ, hδ, H⟩ := exists_tripleFlip_of_triplePoint hnext v m p hembτ hno hT huniq hfr
    exact ⟨δ, hδ, fun s t h1 h2 h3 h4' => Or.inl ⟨e, f, g, (H s t h1 h2 h3 h4').2.2⟩⟩

end Reidemeister
