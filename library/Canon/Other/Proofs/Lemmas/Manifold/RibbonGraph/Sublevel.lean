import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Compact
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.GlueSides
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Union
import Canon.Other.Proofs.Manifold.RibbonGraphCover
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The part of a closed ribbon graph in a sublevel set

A closed ribbon graph that crosses the zero level of a smooth function at finitely many points,
transversally and outside its coupons, is cut by the level: the part in the sublevel set is a
ribbon graph whose free ends are exactly the crossing points, an initial end where the graph runs
downwards and a final one where it runs upwards.

## Main results

* `Canon.EmbeddedRibbonGraph.exists_sublevel_of_ends`: free ends off the level, transverse to
  walls, are allowed;
* `Canon.EmbeddedRibbonGraph.exists_sublevel`: the case of a closed graph.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.EmbeddedRibbonGraph

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (T : EmbeddedRibbonGraph κ Coupon I M)

omit [FiniteDimensional ℝ E] in
/-- The derivative along a strand of a function differentiable at the point is its differential
there at the velocity. -/
lemma hasDerivWithinAt_comp_curve_of_mdifferentiableAt {f : M → ℝ} (e : T.Strand) {t : ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ) f (T.curve e t)) (ht : t ∈ T.domain e) :
    HasDerivWithinAt (fun u => f (T.curve e u))
      (differential I 𝓘(ℝ) f (T.curve e t) (T.velocity e t)) (T.domain e) t := by
  have h := hf.hasMFDerivAt.comp_hasMFDerivWithinAt t
    (((T.contMDiffOn_curve e) t ht).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  let L : ℝ →L[ℝ] ℝ := (differential I 𝓘(ℝ) f (T.curve e t)).comp
    (mfderivWithin 𝓘(ℝ) I (T.curve e) (T.domain e) t : ℝ →L[ℝ] E)
  have h' : HasFDerivWithinAt (fun u => f (T.curve e u)) L (T.domain e) t :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h
  exact h'.hasDerivWithinAt

omit [FiniteDimensional ℝ E] in
/-- The derivative along a strand of a smooth function is its differential at the velocity. -/
lemma hasDerivWithinAt_comp_curve {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (e : T.Strand) {t : ℝ}
    (ht : t ∈ T.domain e) :
    HasDerivWithinAt (fun u => f (T.curve e u))
      (differential I 𝓘(ℝ) f (T.curve e t) (T.velocity e t)) (T.domain e) t :=
  T.hasDerivWithinAt_comp_curve_of_mdifferentiableAt e ((hf _).mdifferentiableAt (by simp)) ht

omit [FiniteDimensional ℝ E] in
/-- A function which is least at an end of an arc increases into the arc. -/
lemma eq_zero_iff_of_isLocalMin {h : M → ℝ} (i : Fin T.numEdges) (b : Fin 2)
    (hd : MDifferentiableAt I 𝓘(ℝ) h (T.curve (Sum.inr i) ((b : ℕ) : ℝ)))
    (hmin : IsLocalMin h (T.curve (Sum.inr i) ((b : ℕ) : ℝ)))
    (hne : differential I 𝓘(ℝ) h (T.curve (Sum.inr i) ((b : ℕ) : ℝ))
      (T.velocity (Sum.inr i) ((b : ℕ) : ℝ)) ≠ (0 : ℝ)) :
    b = 0 ↔ (0 : ℝ) < differential I 𝓘(ℝ) h (T.curve (Sum.inr i) ((b : ℕ) : ℝ))
      (T.velocity (Sum.inr i) ((b : ℕ) : ℝ)) := by
  have hm : IsLocalMinOn (fun u => h (T.curve (Sum.inr i) u)) (Icc 0 1) ((b : ℕ) : ℝ) :=
    ((T.contMDiffOn_curve (Sum.inr i)).continuousOn _ (arcEnd_mem_Icc b)).tendsto.eventually hmin
  have hcone : ∀ y ∈ Icc (0 : ℝ) 1, (0 : ℝ) ≤ (y - ((b : ℕ) : ℝ)) *
      differential I 𝓘(ℝ) h (T.curve (Sum.inr i) ((b : ℕ) : ℝ))
        (T.velocity (Sum.inr i) ((b : ℕ) : ℝ)) := fun y hy => by
    simpa [mul_comm] using hm.hasFDerivWithinAt_nonneg
      (T.hasDerivWithinAt_comp_curve_of_mdifferentiableAt (Sum.inr i) hd
        (arcEnd_mem_Icc b)).hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset
        ((convex_Icc 0 1).segment_subset (arcEnd_mem_Icc b) hy))
  rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
  · have := hcone 1 (right_mem_Icc.2 zero_le_one)
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero, one_mul] at this hne
    exact ⟨fun _ => lt_of_le_of_ne (by simpa using this) (Ne.symm (by simpa using hne)),
      fun _ => rfl⟩
  · have := hcone 0 (left_mem_Icc.2 zero_le_one)
    simp only [Fin.val_one, Nat.cast_one, zero_sub, neg_mul, one_mul, Left.nonneg_neg_iff] at this
    exact ⟨fun h0 => absurd h0 (by decide), fun hp => absurd this (not_le.2 (by simpa using hp))⟩

omit [FiniteDimensional ℝ E] in
/-- What the strands cover along the identity. -/
lemma mem_strandsAlong_id {U : Set M} {q : κ × TangentBundle I M × Set E} :
    q ∈ T.strandsAlong I id U ↔ ∃ e, ∃ t ∈ T.domain e, T.curve e t ∈ U ∧
      q = (T.strandColour e, T.band e t, (fun a : ℝ => a • (T.velocity e t : E)) '' Ioi 0) := by
  refine exists_congr fun e => exists_congr fun t => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  have h : differential I I (id : M → M) (T.curve e t) = ContinuousLinearMap.id ℝ E := mfderiv_id
  rw [h]
  rfl

omit [FiniteDimensional ℝ E] in
/-- Points of the picture of a graph at one point have one colour and one framing, and directions
that differ by positive factors. -/
lemma exists_of_mem_ofGraph {b : TangentBundle I M} {w : E} {c : κ}
    (h : ((b, ⟨b.proj, w⟩, c) : Skein.RibbonPoint κ I M) ∈ (Skein.RibbonPicture.ofGraph T).ribbons)
    {e : T.Strand} {t : ℝ} (ht : t ∈ T.domain e) (he : T.curve e t = b.proj) :
    T.band e t = b ∧ T.strandColour e = c ∧ ∃ r : ℝ, 0 < r ∧ w = r • (T.velocity e t : E) := by
  obtain ⟨e', t', ht', r, hr, hd⟩ := h
  obtain ⟨hb, hd⟩ := Prod.mk.inj hd
  obtain ⟨hw, hc⟩ := Prod.mk.inj hd
  have hp : T.curve e' t' = T.curve e t := by rw [he, hb]; rfl
  obtain ⟨rfl, -⟩ := T.exists_shift_of_curve_eq ht' ht hp
  refine ⟨(T.band_eq_of_curve_eq ht' ht hp).symm.trans hb.symm, hc.symm, r, hr, ?_⟩
  rw [← T.velocity_eq_of_curve_eq ht' ht hp]
  exact congrArg (fun z : TangentBundle I M => (z.2 : E)) hw

omit [FiniteDimensional ℝ E] in
/-- At a point off the coupons where the strands are transverse to a wall an arc has a free end. -/
lemma exists_freeEnd_of_isLocalMin {h : M → ℝ} {x : M} (hx : x ∈ T.image)
    (hc : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.coupon c p ≠ x) (hd : MDifferentiableAt I 𝓘(ℝ) h x)
    (hmin : IsLocalMin h x)
    (hne : ∀ e, ∀ s ∈ T.domain e, T.curve e s = x →
      differential I 𝓘(ℝ) h (T.curve e s) (T.velocity e s) ≠ (0 : ℝ)) :
    ∃ i b k, T.endpoint (i, b) = Sum.inr k ∧ (T.edge i ((b : ℕ) : ℝ)).proj = x := by
  rcases hx with hm | hm
  swap
  · obtain ⟨c, p, hp, hcp⟩ := mem_iUnion.1 hm
    exact absurd hcp (hc c p hp)
  obtain ⟨e, s, hs, rfl⟩ := mem_iUnion.1 hm
  have hint : T.domain e ∈ 𝓝 s → False := fun hn => hne e s hs rfl (IsLocalMin.hasDerivAt_eq_zero
    (f := fun u => h (T.curve e u))
    (((T.contMDiffOn_curve e).continuousOn.continuousAt hn).tendsto.eventually hmin)
    ((T.hasDerivWithinAt_comp_curve_of_mdifferentiableAt e hd hs).hasDerivAt hn))
  rcases e with i | i
  · exact (hint univ_mem).elim
  obtain ⟨b, rfl⟩ : ∃ b : Fin 2, s = ((b : ℕ) : ℝ) := by
    rcases eq_or_lt_of_le (hs : s ∈ Icc (0 : ℝ) 1).1 with h0 | h0
    · exact ⟨0, by simp [h0]⟩
    rcases eq_or_lt_of_le (hs : s ∈ Icc (0 : ℝ) 1).2 with h1 | h1
    · exact ⟨1, by simp [h1]⟩
    exact (hint (Icc_mem_nhds h0 h1)).elim
  rcases hk : T.endpoint (i, b) with ⟨c, port⟩ | k
  · exact absurd (T.attached i b c port hk).2.2.1.symm (hc c _ ((T.label c).portPoint_mem port))
  exact ⟨i, b, k, hk, rfl⟩

variable {T} in
omit [FiniteDimensional ℝ E] in
/-- Two arcs ending at one point on a wall, with the same direction there, end at the same end. -/
lemma eq_of_isLocalMin {G : EmbeddedRibbonGraph κ Coupon I M} (i : Fin G.numEdges) (b : Fin 2)
    (j : Fin T.numEdges) (c : Fin 2)
    (he : T.curve (Sum.inr j) ((c : ℕ) : ℝ) = G.curve (Sum.inr i) ((b : ℕ) : ℝ)) {a : ℝ}
    (ha : 0 < a) (hv : (G.velocity (Sum.inr i) ((b : ℕ) : ℝ) : E) =
      a • (T.velocity (Sum.inr j) ((c : ℕ) : ℝ) : E))
    {h : M → ℝ} (hd : MDifferentiableAt I 𝓘(ℝ) h (T.curve (Sum.inr j) ((c : ℕ) : ℝ)))
    (hmin : IsLocalMin h (T.curve (Sum.inr j) ((c : ℕ) : ℝ)))
    (hne : differential I 𝓘(ℝ) h (T.curve (Sum.inr j) ((c : ℕ) : ℝ))
      (T.velocity (Sum.inr j) ((c : ℕ) : ℝ)) ≠ (0 : ℝ)) :
    b = c := by
  have hT := T.eq_zero_iff_of_isLocalMin j c hd hmin hne
  have hG := G.eq_zero_iff_of_isLocalMin i b (he ▸ hd) (he ▸ hmin) (by
    rw [hv, map_smul, ← he]
    exact smul_ne_zero ha.ne' hne)
  rw [hv, map_smul, ← he, smul_eq_mul, mul_pos_iff_of_pos_left ha, ← hT] at hG
  fin_cases b <;> fin_cases c <;> simp_all

variable [T2Space M]

omit [FiniteDimensional ℝ E] in
/-- A graph crossing the zero level of a function transversally at finitely many points outside
its coupons, with its free ends off the level and, below it, transverse to a wall, has as part
below the level a graph whose free ends are the crossings and the old ends below. -/
theorem exists_sublevel_of_ends {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hend : ∀ i b k, T.endpoint (i, b) = Sum.inr k → f (T.edge i ((b : ℕ) : ℝ)).proj ≠ 0)
    (hwall : ∀ i b k, T.endpoint (i, b) = Sum.inr k → f (T.edge i ((b : ℕ) : ℝ)).proj < 0 →
      ∃ h : M → ℝ, MDifferentiableAt I 𝓘(ℝ) h (T.curve (Sum.inr i) ((b : ℕ) : ℝ)) ∧
        IsLocalMin h (T.curve (Sum.inr i) ((b : ℕ) : ℝ)) ∧
        differential I 𝓘(ℝ) h (T.curve (Sum.inr i) ((b : ℕ) : ℝ))
          (T.velocity (Sum.inr i) ((b : ℕ) : ℝ)) ≠ (0 : ℝ))
    (X : Finset M) (hX : T.image ∩ f ⁻¹' {0} = X)
    (hcoupon : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, f (T.coupon c p) ≠ 0)
    (hcross : ∀ e, ∀ t ∈ T.domain e, f (T.curve e t) = 0 →
      differential I 𝓘(ℝ) f (T.curve e t) (T.velocity e t) ≠ (0 : ℝ)) :
    ∃ G : EmbeddedRibbonGraph κ Coupon I M,
      G.image = T.image ∩ {x | f x ≤ 0} ∧
      (∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, f (G.coupon c p) < 0) ∧
      G.couponsAlong id = {q ∈ T.couponsAlong id | range q.2 ⊆ {x | f x ≤ 0}} ∧
      G.strandsAlong I id univ = T.strandsAlong I id {x | f x ≤ 0} ∧
      ∃ σ : Fin G.numEnds ≃ {x : M // x ∈ X ∨ ∃ i b k, T.endpoint (i, b) = Sum.inr k ∧
          f x < 0 ∧ (T.edge i ((b : ℕ) : ℝ)).proj = x},
        ∀ i b k, G.endpoint (i, b) = Sum.inr k →
        (G.edge i ((b : ℕ) : ℝ)).proj = (σ k : M) ∧
        ∀ e, ∀ t ∈ T.domain e, T.curve e t = σ k →
          T.strandColour e = G.edgeColour i ∧ T.band e t = G.edge i ((b : ℕ) : ℝ) ∧
          (∃ a : ℝ, 0 < a ∧
            (G.velocity (Sum.inr i) ((b : ℕ) : ℝ) : E) = a • (T.velocity e t : E)) ∧
          (f (σ k) = 0 →
            (b = 0 ↔ differential I 𝓘(ℝ) f (T.curve e t) (T.velocity e t) < (0 : ℝ))) ∧
          ∀ j c l, T.endpoint (j, c) = Sum.inr l → e = Sum.inr j → t = ((c : ℕ) : ℝ) →
            f (σ k) < 0 → b = c := by
  classical
  set U : Set M := {x | f x < 0}
  have hU : IsOpen U := isOpen_lt hf.continuous continuous_const
  have hle : IsClosed {x | f x ≤ 0} := isClosed_le hf.continuous continuous_const
  have hX0 : ∀ x ∈ X, f x = 0 := fun x hx => ((hX.symm ▸ Finset.mem_coe.2 hx :
    x ∈ T.image ∩ f ⁻¹' {0})).2
  have hside : ∀ c, (∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.coupon c p ∈ U) ∨
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.coupon c p ∉ U ∪ X := by
    intro c
    by_cases h : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.coupon c p ∈ U
    · exact .inl h
    push Not at h
    obtain ⟨p, hp, hpU⟩ := h
    refine .inr fun q hq hqU => ?_
    rcases hqU with hqU | hqX
    · obtain ⟨z, hz, hz0⟩ := ((Icc_prod_eq (0 : ℝ × ℝ) 1 ▸
          isPreconnected_Icc.prod isPreconnected_Icc : IsPreconnected _)).intermediate_value hq hp
        (hf.continuous.comp (T.smooth_coupon c).continuous).continuousOn
        ⟨le_of_lt hqU, not_lt.1 hpU⟩
      exact hcoupon c z hz hz0
    · exact hcoupon c q hq (hX0 _ hqX)
  have hstrand : ∀ e, ∀ t ∈ T.domain e, T.curve e t ∈ T.image := fun e t ht =>
    .inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩)
  have hrs : T.arrangement.picture.ribbonSet = ⋃ e, T.curve e '' T.domain e := by
    rw [T.picture_arrangement]
    ext x
    constructor
    · rintro ⟨_, ⟨e, t, ht, r, hr, rfl⟩, rfl⟩
      exact mem_iUnion.2 ⟨e, t, ht, rfl⟩
    · rintro h
      obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 h
      exact ⟨_, ⟨e, t, ht, 1, one_pos, rfl⟩, rfl⟩
  obtain ⟨B, hB, hpic, hpair, hBc⟩ := T.isJoinable_arrangement.exists_isCutAlong hU X
    (disjoint_left.2 fun x hx hxU => (hxU : f x < 0).ne (hX0 x hx))
    (fun x ⟨h1, h2⟩ => by
      have hx : f x ≤ 0 := hle.closure_subset_iff.2
        (fun y hy => (hy.2 : f y < 0).le) h1
      rcases hx.lt_or_eq with hx | hx
      · exact .inl hx
      · exact .inr (hX ▸ ⟨.inl (hrs ▸ h2), hx⟩))
    hside (T.isPairedIn_arrangement fun i b k hk hX' => hend i b k hk (hX0 _ hX'))
  rw [T.picture_arrangement] at hpic
  set P : Set M := {x | ∃ i b k, T.endpoint (i, b) = Sum.inr k ∧ f x < 0 ∧
    (T.edge i ((b : ℕ) : ℝ)).proj = x}
  have hpU : B.IsPairedIn (U \ P) := hpair _
    (T.isPairedIn_arrangement fun i b k hk hU' => hU'.2 ⟨i, b, k, hk, hU'.1, rfl⟩)
  -- the pieces of the cut below the level
  let S : Skein.RibbonArrangement κ Coupon I M :=
    { Loop := {i // B.LoopIn U i}
      Arc := {k // B.ArcIn U k}
      Square := {c // B.SquareIn U c}
      finite_loop := inferInstance
      finite_arc := inferInstance
      finite_square := inferInstance
      loop := fun i => B.loop i.1
      arc := fun k => B.arc k.1
      square := fun c => B.square c.1
      loopColour := fun i => B.loopColour i.1
      arcColour := fun k => B.arcColour k.1
      label := fun c => B.label c.1 }
  have hendle : ∀ k, B.ArcIn U k → ∀ b, f (B.endPoint (k, b)) ≤ 0 := fun k hk b =>
    (hBc.end_in k hk b).elim (fun h => (h : f _ < 0).le) fun h => (hX0 _ h).le
  have hjS : ∀ {k l : S.Arc}, B.IsJunction k.1 l.1 → S.IsJunction k l := by
    rintro k l ⟨g, α, β, h⟩
    exact ⟨g, α, β, ⟨h.colour_eq, h.smooth, h.smooth_left, h.deriv_left, h.left_one,
      h.smooth_right, h.deriv_right, h.right_zero, h.eq_left, h.eq_right⟩⟩
  have hatt : ∀ {k : S.Arc} {b : Fin 2}, B.IsAttached (k.1, b) → S.IsAttached (k, b) := by
    rintro k b ⟨⟨c, p⟩, hc⟩
    have hp := (B.label c).portPoint_mem p
    have hin : B.SquareIn U c := by
      by_contra hn
      exact hBc.square_out c hn _ hp ((show B.endPoint (k.1, b) = B.square c _ from hc) ▸
        hBc.end_in k.1 k.2 b)
    exact ⟨⟨⟨c, hin⟩, p⟩, hc⟩
  have hS : S.IsJoinable :=
    { loop_regular := fun i => hB.loop_regular i.1
      loop_periodic := fun i => hB.loop_periodic i.1
      loop_injective := fun i j s t h =>
        ⟨Subtype.ext (hB.loop_injective i.1 j.1 s t h).1, (hB.loop_injective i.1 j.1 s t h).2⟩
      arc_regular := fun k => hB.arc_regular k.1
      arc_meet := fun k l s hs t ht h => by
        rcases hB.arc_meet k.1 l.1 s hs t ht h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        exacts [.inl ⟨Subtype.ext h1, h2⟩, .inr (.inl ⟨h1, h2, hjS h3⟩),
          .inr (.inr ⟨h1, h2, hjS h3⟩)]
      loop_ne_arc := fun i k => hB.loop_ne_arc i.1 k.1
      smooth_square := fun c => hB.smooth_square c.1
      immersed_square := fun c => hB.immersed_square c.1
      injOn_square := fun c d p hp q hq h =>
        ⟨Subtype.ext (hB.injOn_square c.1 d.1 p hp q hq h).1,
          (hB.injOn_square c.1 d.1 p hp q hq h).2⟩
      loop_notMem_square := fun i s c => hB.loop_notMem_square i.1 s c.1
      arc_notMem_square := fun k t ht c => hB.arc_notMem_square k.1 t ht c.1
      end_notMem_square := fun ⟨k, b⟩ h c => hB.end_notMem_square (k.1, b) (mt hatt h) c.1
      port_used := fun ⟨c, p⟩ => by
        obtain ⟨⟨k, b⟩, hq⟩ := hB.port_used ⟨c.1, p⟩
        have hk : B.ArcIn U k := by
          by_contra hn
          refine hBc.arc_out k hn _ (arcEnd_mem_Icc b) ?_
          show B.endPoint (k, b) ∈ U
          rw [hq]
          exact hBc.square_in c.1 c.2 _ ((B.label c.1).portPoint_mem p)
        exact ⟨(⟨k, hk⟩, b), hq⟩
      attached := fun k b c p h => hB.attached k.1 b c.1 p h }
  have hSp : S.IsPairedIn (U \ P) := fun k => by
    refine ⟨fun hn hm => ?_, fun hn hm => ?_⟩
    · obtain ⟨l, hl⟩ := (hpU k.1).1 (mt hatt hn) hm
      have hlU : B.ArcIn U l := by
        by_contra hno
        refine hBc.arc_out l hno _ (arcEnd_mem_Icc 0) ?_
        show B.endPoint (l, 0) ∈ U
        rw [← hl.endPoint_eq]
        exact hm.1
      exact ⟨⟨l, hlU⟩, hjS hl⟩
    · obtain ⟨l, hl⟩ := (hpU k.1).2 (mt hatt hn) hm
      have hlU : B.ArcIn U l := by
        by_contra hno
        refine hBc.arc_out l hno _ (arcEnd_mem_Icc 1) ?_
        show B.endPoint (l, 1) ∈ U
        rw [hl.endPoint_eq]
        exact hm.1
      exact ⟨⟨l, hlU⟩, hjS hl⟩
  obtain ⟨G, hG, hfree⟩ := hS.exists_graph hSp
  have hGT : (Skein.RibbonPicture.ofGraph G).ribbons ⊆ (Skein.RibbonPicture.ofGraph T).ribbons := by
    rw [hG, ← hpic]
    rintro d (h | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
    · exact .inl (mem_iUnion.2 ⟨i.1, hi⟩)
    · exact .inr (mem_iUnion.2 ⟨i.1, hi⟩)
  have hmatch : ∀ (e : G.Strand) (s : ℝ), s ∈ G.domain e →
      ∀ e' : T.Strand, ∀ t ∈ T.domain e', T.curve e' t = G.curve e s →
      T.band e' t = G.band e s ∧ T.strandColour e' = G.strandColour e ∧
        ∃ a : ℝ, 0 < a ∧ (G.velocity e s : E) = a • (T.velocity e' t : E) :=
    fun e s hs e' t ht he =>
    T.exists_of_mem_ofGraph (hGT ⟨e, s, hs, 1, one_pos, by rw [one_smul]; rfl⟩) ht he
  have hexT : ∀ (e : G.Strand) (s : ℝ), s ∈ G.domain e →
      ∃ e' : T.Strand, ∃ t ∈ T.domain e', T.curve e' t = G.curve e s := fun e s hs => by
    obtain ⟨e', t, ht, r, -, hd⟩ := hGT ⟨e, s, hs, 1, one_pos, rfl⟩
    exact ⟨e', t, ht, (congrArg (fun d : Skein.RibbonPoint κ I M => d.framed.proj) hd).symm⟩
  have hGle : ∀ (e : G.Strand) (s : ℝ), s ∈ G.domain e → f (G.curve e s) ≤ 0 := fun e s hs => by
    have hm : ((G.band e s, ⟨G.curve e s, (1 : ℝ) • (G.velocity e s : E)⟩, G.strandColour e) :
        Skein.RibbonPoint κ I M) ∈ S.picture.ribbons := hG ▸ ⟨e, s, hs, 1, one_pos, rfl⟩
    rcases hm with h | h <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h <;>
      obtain ⟨u, hu, he⟩ := Skein.exists_of_mem_framedPoints hi
    · rw [show G.curve e s = (B.loop i.1 u).proj from he.symm]
      exact (hBc.loop_in i.1 i.2 u : f _ < 0).le
    · rw [show G.curve e s = (B.arc i.1 u).proj from he.symm]
      rcases eq_or_lt_of_le hu.1 with h0 | h0
      · subst h0; simpa [Skein.RibbonArrangement.endPoint] using hendle i.1 i.2 0
      rcases eq_or_lt_of_le hu.2 with h1 | h1
      · subst h1; simpa [Skein.RibbonArrangement.endPoint] using hendle i.1 i.2 1
      exact (hBc.arc_in i.1 i.2 u ⟨h0, h1⟩ : f _ < 0).le
  have hsqeq : ∀ c, ∃ c', B.label c = T.label c' ∧
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, B.square c p = T.coupon c' p := fun c => by
    obtain ⟨c', hc'⟩ := (congrArg Prod.snd hpic).subset ⟨c, rfl⟩
    exact ⟨c', (congrArg Prod.snd hc').symm,
      fun p hp => (congrFun (congrArg Prod.fst hc') ⟨p, hp⟩).symm⟩
  have hGc : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, f (G.coupon c p) < 0 := fun c p hp => by
    obtain ⟨c', hc'⟩ := (congrArg Prod.snd hG).subset ⟨c, rfl⟩
    rw [← show B.square c'.1 p = G.coupon c p from congrFun (congrArg Prod.fst hc') ⟨p, hp⟩]
    exact hBc.square_in c'.1 c'.2 p hp
  have hcoup : G.couponsAlong id = {q ∈ T.couponsAlong id | range q.2 ⊆ {x | f x ≤ 0}} := by
    ext q
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨c', hc'⟩ := (congrArg Prod.snd hG).subset ⟨c, rfl⟩
        obtain ⟨c'', hl, hs⟩ := hsqeq c'.1
        refine ⟨c'', Prod.ext (hl.symm.trans (congrArg Prod.snd hc')) (funext fun p => ?_)⟩
        exact (hs p.1 p.2).symm.trans (congrFun (congrArg Prod.fst hc') p)
      · rintro _ ⟨p, rfl⟩
        exact (hGc c p.1 p.2).le
    · rintro ⟨⟨c, rfl⟩, hle'⟩
      obtain ⟨d, hd⟩ := (congrArg Prod.snd hpic).superset ⟨c, rfl⟩
      have hin : B.SquareIn U d := by
        have h0 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := left_mem_Icc.2 zero_le_one
        show f (B.square d 0) < 0
        rw [show B.square d 0 = T.coupon c 0 from congrFun (congrArg Prod.fst hd) ⟨0, h0⟩]
        exact lt_of_le_of_ne (hle' ⟨⟨0, h0⟩, rfl⟩) (hcoupon c 0 h0)
      obtain ⟨c', hc'⟩ := (congrArg Prod.snd hG).superset ⟨⟨d, hin⟩, rfl⟩
      exact ⟨c', Prod.ext ((congrArg Prod.snd hc').trans (congrArg Prod.snd hd))
        (funext fun p => (congrFun (congrArg Prod.fst hc') p).trans
          (congrFun (congrArg Prod.fst hd) p))⟩
  have hnot : ∀ x, f x = 0 → ∀ c, x ∉ G.coupon c '' Icc (0 : ℝ × ℝ) 1 := by
    rintro _ h0 c ⟨p, hp, rfl⟩
    exact (hGc c p hp).ne h0
  have hneg : ∀ x ∈ T.image, f x < 0 → x ∈ G.image := by
    rintro x (hx | hx) hfx
    · have hx' : x ∈ B.picture.ribbonSet := by
        rw [hpic, ← T.picture_arrangement, hrs]; exact hx
      obtain ⟨d, hd, rfl⟩ := hx'
      have hdS : d ∈ S.picture.ribbons := by
        rcases hd with h | h <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h <;>
          obtain ⟨u, hu, he⟩ := Skein.exists_of_mem_framedPoints hi
        · exact .inl (mem_iUnion.2 ⟨⟨i, by_contra fun hn => hBc.loop_out i hn u (he ▸ hfx)⟩, hi⟩)
        · exact .inr (mem_iUnion.2 ⟨⟨i, by_contra fun hn => hBc.arc_out i hn u hu (he ▸ hfx)⟩, hi⟩)
      rw [← hG] at hdS
      obtain ⟨e, s, hs, r, -, rfl⟩ := hdS
      exact .inl (mem_iUnion.2 ⟨e, s, hs, rfl⟩)
    · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hx
      have hq : (T.label c, fun p : Icc (0 : ℝ × ℝ) 1 => T.coupon c p) ∈ G.couponsAlong id :=
        hcoup ▸ ⟨⟨c, rfl⟩, by
          rintro _ ⟨q, rfl⟩
          rcases hside c with h | h
          · exact le_of_lt (show f (T.coupon c q.1) < 0 from h q.1 q.2)
          · exact absurd (Or.inl hfx) (h p hp)⟩
      obtain ⟨c', hc'⟩ := hq
      exact .inr (mem_iUnion.2 ⟨c', p, hp, congrFun (congrArg Prod.snd hc') ⟨p, hp⟩⟩)
  -- where the graph crosses the level it passes strictly below
  have hlevel : ∀ e, ∀ t ∈ T.domain e, f (T.curve e t) = 0 →
      ∃ e' : G.Strand, ∃ s ∈ G.domain e', G.curve e' s = T.curve e t := by
    intro e t ht h0
    have hnhds : T.domain e ∈ 𝓝 t := by
      rcases e with i | i
      · exact univ_mem
      rcases eq_or_lt_of_le (ht : t ∈ Icc (0 : ℝ) 1).1 with ha | ha
      · rcases hx : T.endpoint (i, 0) with x | k
        swap
        · exact absurd
            (by simpa [EmbeddedRibbonGraph.curve, EmbeddedRibbonGraph.band, ← ha] using h0)
            (hend i 0 k hx)
        have := (T.attached i 0 x.1 x.2 hx).2.2.1
        simp only [Fin.val_zero, Nat.cast_zero, ha] at this
        exact absurd ((congrArg f this).symm.trans h0) (hcoupon _ _ ((T.label x.1).portPoint_mem _))
      rcases eq_or_lt_of_le (ht : t ∈ Icc (0 : ℝ) 1).2 with hb | hb
      · rcases hx : T.endpoint (i, 1) with x | k
        swap
        · exact absurd (by simpa [EmbeddedRibbonGraph.curve, EmbeddedRibbonGraph.band, hb] using h0)
            (hend i 1 k hx)
        have := (T.attached i 1 x.1 x.2 hx).2.2.1
        simp only [Fin.val_one, Nat.cast_one, ← hb] at this
        exact absurd ((congrArg f this).symm.trans h0) (hcoupon _ _ ((T.label x.1).portPoint_mem _))
      exact Icc_mem_nhds ha hb
    have hd := (T.hasDerivWithinAt_comp_curve hf e ht).hasDerivAt hnhds
    have hfreq : ∃ᶠ u in 𝓝 t, f (T.curve e u) < 0 := by
      by_contra h
      rw [Filter.not_frequently] at h
      refine hcross e t ht h0 (IsLocalMin.hasDerivAt_eq_zero ?_ hd)
      exact h.mono fun u hu => by simpa [h0] using hu
    have hmem : T.curve e t ∈ G.image := by
      rw [← G.isCompact_image.isClosed.closure_eq]
      refine mem_closure_of_frequently_of_tendsto
        ((hfreq.and_eventually ((Filter.eventually_mem_set.2 hnhds))).mono fun u hu =>
          hneg _ (hstrand e u hu.2) hu.1) ?_
      exact ((T.contMDiffOn_curve e).continuousOn.continuousAt hnhds).tendsto
    rcases hmem with h | h
    · obtain ⟨e', s, hs, hse⟩ := mem_iUnion.1 h
      exact ⟨e', s, hs, hse⟩
    · obtain ⟨c, hc⟩ := mem_iUnion.1 h
      exact absurd hc (hnot _ h0 c)
  have himage : G.image = T.image ∩ {x | f x ≤ 0} := by
    ext x
    constructor
    · rintro (h | h)
      · obtain ⟨e, s, hs, rfl⟩ := mem_iUnion.1 h
        obtain ⟨e', t, ht, he⟩ := hexT e s hs
        exact ⟨he ▸ hstrand e' t ht, hGle e s hs⟩
      · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 h
        obtain ⟨⟨c', hc'⟩, -⟩ := hcoup.subset ⟨c, rfl⟩
        exact ⟨.inr (mem_iUnion.2 ⟨c', p, hp, congrFun (congrArg Prod.snd hc') ⟨p, hp⟩⟩),
          (hGc c p hp).le⟩
    · rintro ⟨hx, hfx⟩
      rcases (show f x ≤ 0 from hfx).lt_or_eq with hlt | h0
      · exact hneg x hx hlt
      rcases hx with h | h
      · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 h
        obtain ⟨e', s, hs, hse⟩ := hlevel e t ht h0
        exact .inl (mem_iUnion.2 ⟨e', s, hs, hse⟩)
      · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 h
        exact absurd h0 (hcoupon c p hp)
  have hstr : G.strandsAlong I id univ = T.strandsAlong I id {x | f x ≤ 0} := by
    have key : ∀ {e s e' t}, s ∈ G.domain e → t ∈ T.domain e' → T.curve e' t = G.curve e s →
        (G.strandColour e, G.band e s, (fun a : ℝ => a • (G.velocity e s : E)) '' Ioi 0) =
          (T.strandColour e', T.band e' t, (fun a : ℝ => a • (T.velocity e' t : E)) '' Ioi 0) := by
      intro e s e' t hs ht he
      obtain ⟨hb, hc, a, ha, hv⟩ := hmatch e s hs e' t ht he
      refine Prod.ext hc.symm (Prod.ext hb.symm ?_)
      ext w
      simp only [mem_image, mem_Ioi, hv, smul_smul]
      exact ⟨fun ⟨x, hx, hw⟩ => ⟨x * a, mul_pos hx ha, hw⟩,
        fun ⟨x, hx, hw⟩ => ⟨x / a, div_pos hx ha, by rwa [div_mul_cancel₀ x ha.ne']⟩⟩
    ext q
    rw [mem_strandsAlong_id, mem_strandsAlong_id]
    constructor
    · rintro ⟨e, s, hs, -, rfl⟩
      obtain ⟨e', t, ht, he⟩ := hexT e s hs
      exact ⟨e', t, ht, he.symm ▸ hGle e s hs, key hs ht he⟩
    · rintro ⟨e', t, ht, hle', rfl⟩
      obtain ⟨e, s, hs, hse⟩ : ∃ e, ∃ s ∈ G.domain e, G.curve e s = T.curve e' t := by
        rcases (show f _ ≤ 0 from hle').lt_or_eq with hlt | h0
        · rcases hneg _ (hstrand e' t ht) hlt with h | h
          · obtain ⟨e, s, hs, hse⟩ := mem_iUnion.1 h
            exact ⟨e, s, hs, hse⟩
          · obtain ⟨c, p, hp, hc⟩ := mem_iUnion.1 h
            obtain ⟨⟨c', hc'⟩, -⟩ := hcoup.subset ⟨c, rfl⟩
            obtain ⟨i, b, port, rfl, rfl, hend, rfl⟩ := T.exists_port_of_curve_eq_coupon ht hp
              (hc.symm.trans (congrFun (congrArg Prod.snd hc') ⟨p, hp⟩).symm)
            have hlab : G.label c = T.label c' := (congrArg Prod.fst hc').symm
            obtain ⟨port', hpp⟩ : ∃ port' : (G.label c).Port,
                (G.label c).portPoint port' = (T.label c').portPoint port := by
              rw [hlab]; exact ⟨port, rfl⟩
            obtain ⟨⟨j, b'⟩, hj⟩ := G.endpoint.surjective (Sum.inl ⟨c, port'⟩)
            refine ⟨Sum.inr j, ((b' : ℕ) : ℝ), arcEnd_mem_Icc b', ?_⟩
            rw [← hc]
            exact (G.attached j b' c port' hj).2.2.1.trans (by rw [hpp])
        · exact hlevel e' t ht h0
      exact ⟨e, s, hs, mem_univ _, (key hs ht hse.symm).symm⟩
  -- the free ends
  have hfreeX : ∀ i b k, G.endpoint (i, b) = Sum.inr k →
      (G.edge i ((b : ℕ) : ℝ)).proj ∈ X ∨ (G.edge i ((b : ℕ) : ℝ)).proj ∈ P := fun i b k hk => by
    have hmem : (G.edge i ((b : ℕ) : ℝ)).proj ∈ T.image ∩ {x | f x ≤ 0} :=
      himage ▸ .inl (mem_iUnion.2 ⟨Sum.inr i, _, arcEnd_mem_Icc b, rfl⟩)
    rcases (show f _ ≤ 0 from hmem.2).lt_or_eq with h0 | h0
    · exact .inr (by_contra fun hn => hfree i b k hk ⟨h0, hn⟩)
    · exact .inl (Finset.mem_coe.1 (hX ▸ ⟨hmem.1, h0⟩))
  let σ : Fin G.numEnds → {x : M // x ∈ X ∨ x ∈ P} := fun k =>
    ⟨(G.edge (G.endpoint.symm (Sum.inr k)).1 ((G.endpoint.symm (Sum.inr k)).2 : ℕ)).proj,
      hfreeX _ _ k (G.endpoint.apply_symm_apply _)⟩
  have hσinj : Injective σ := fun k l h => by
    have := G.injOn_edge (x₁ := ((G.endpoint.symm (Sum.inr k)).1,
        (((G.endpoint.symm (Sum.inr k)).2 : ℕ) : ℝ)))
      (x₂ := ((G.endpoint.symm (Sum.inr l)).1, (((G.endpoint.symm (Sum.inr l)).2 : ℕ) : ℝ)))
      (arcEnd_mem_Icc _) (arcEnd_mem_Icc _) (congrArg Subtype.val h)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 this
    exact Sum.inr_injective (G.endpoint.symm.injective
      (Prod.ext h1 (Fin.ext (Nat.cast_injective h2))))
  have hGd : ∀ e, ∀ s ∈ G.domain e, f (G.curve e s) = 0 →
      differential I 𝓘(ℝ) f (G.curve e s) (G.velocity e s) ≠ (0 : ℝ) := by
    intro e s hs h0
    obtain ⟨e', t, ht, he⟩ := hexT e s hs
    obtain ⟨-, -, a, ha, hv⟩ := hmatch e s hs e' t ht he
    rw [hv, map_smul, ← he]
    exact smul_ne_zero ha.ne' (hcross e' t ht (he ▸ h0))
  have hσend : ∀ i b k, G.endpoint (i, b) = Sum.inr k →
      (σ k : M) = (G.edge i ((b : ℕ) : ℝ)).proj := fun i b k hk => by
    show (G.edge (G.endpoint.symm (Sum.inr k)).1 ((G.endpoint.symm (Sum.inr k)).2 : ℕ)).proj = _
    rw [← hk, G.endpoint.symm_apply_apply]
  have hnc : ∀ j c' l, T.endpoint (j, c') = Sum.inr l → ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      G.coupon c p ≠ (T.edge j ((c' : ℕ) : ℝ)).proj := fun j c' l hl c p hp h => by
    obtain ⟨⟨d, hd⟩, -⟩ := hcoup.subset ⟨c, rfl⟩
    exact T.end_notMem_coupon j c' l hl d
      ⟨p, hp, ((congrFun (congrArg Prod.snd hd) ⟨p, hp⟩).trans h :)⟩
  have hold : ∀ j c' l, T.endpoint (j, c') = Sum.inr l →
      f (T.edge j ((c' : ℕ) : ℝ)).proj < 0 → ∃ k, (σ k : M) = (T.edge j ((c' : ℕ) : ℝ)).proj := by
    intro j c' l hl hlt
    obtain ⟨h, hhd, hhmin, hhne⟩ := hwall j c' l hl hlt
    obtain ⟨i, b, k, hk, hx⟩ := G.exists_freeEnd_of_isLocalMin
      (hneg _ (hstrand (Sum.inr j) _ (arcEnd_mem_Icc c')) hlt)
      (hnc j c' l hl) hhd hhmin fun e' s hs hse => by
        obtain ⟨-, -, a, ha, hv⟩ := hmatch e' s hs (Sum.inr j) _ (arcEnd_mem_Icc c') hse.symm
        rw [hv, map_smul, hse]
        exact smul_ne_zero ha.ne' hhne
    exact ⟨k, (hσend i b k hk).trans hx⟩
  have hσsurj : Surjective σ := by
    rintro ⟨x, hx | ⟨j, c', l, hl, hlt, rfl⟩⟩
    swap
    · obtain ⟨k, hk⟩ := hold j c' l hl hlt
      exact ⟨k, Subtype.ext hk⟩
    obtain ⟨hxT, hx0⟩ := (hX.symm ▸ Finset.mem_coe.2 hx : x ∈ T.image ∩ f ⁻¹' {0})
    rcases hxT with h | h
    swap
    · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 h
      exact absurd hx0 (hcoupon c p hp)
    obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 h
    obtain ⟨e', s, hs, hse⟩ := hlevel e t ht hx0
    have hs0 : f (G.curve e' s) = 0 := hse ▸ hx0
    have hint : G.domain e' ∈ 𝓝 s → False := fun hn =>
      hGd e' s hs hs0 (IsLocalMax.hasDerivAt_eq_zero
        ((Filter.eventually_mem_set.2 hn).mono fun u hu => (hGle e' u hu).trans hs0.ge)
        ((G.hasDerivWithinAt_comp_curve hf e' hs).hasDerivAt hn))
    rcases e' with i | i
    · exact (hint univ_mem).elim
    obtain ⟨b, rfl⟩ : ∃ b : Fin 2, s = ((b : ℕ) : ℝ) := by
      rcases eq_or_lt_of_le (hs : s ∈ Icc (0 : ℝ) 1).1 with h0 | h0
      · exact ⟨0, by simp [h0]⟩
      rcases eq_or_lt_of_le (hs : s ∈ Icc (0 : ℝ) 1).2 with h1 | h1
      · exact ⟨1, by simp [h1]⟩
      exact (hint (Icc_mem_nhds h0 h1)).elim
    rcases hk : G.endpoint (i, b) with ⟨c, port⟩ | k
    · have := (G.attached i b c port hk).2.2.1
      exact absurd hs0 (ne_of_lt (by
        rw [show G.curve (Sum.inr i) ((b : ℕ) : ℝ) = _ from this]
        exact hGc c _ ((G.label c).portPoint_mem port)))
    refine ⟨k, Subtype.ext ?_⟩
    show (G.edge (G.endpoint.symm (Sum.inr k)).1 ((G.endpoint.symm (Sum.inr k)).2 : ℕ)).proj = _
    rw [← hk, G.endpoint.symm_apply_apply]
    exact hse
  refine ⟨G, himage, hGc, hcoup, hstr, Equiv.ofBijective σ ⟨hσinj, hσsurj⟩, fun i b k hk => ?_⟩
  have hσk : (σ k : M) = (G.edge i ((b : ℕ) : ℝ)).proj := by
    show (G.edge (G.endpoint.symm (Sum.inr k)).1 ((G.endpoint.symm (Sum.inr k)).2 : ℕ)).proj = _
    rw [← hk, G.endpoint.symm_apply_apply]
  refine ⟨hσk.symm, fun e t ht he => ?_⟩
  have he' : T.curve e t = G.curve (Sum.inr i) ((b : ℕ) : ℝ) := he.trans hσk
  obtain ⟨hb, hc, a, ha, hv⟩ := hmatch (Sum.inr i) _ (arcEnd_mem_Icc b) e t ht he'
  refine ⟨hc, hb, ⟨a, ha, hv⟩, fun hs0' => ?_, fun j c l hl hej htc hlt => ?_⟩
  swap
  · subst hej htc
    obtain ⟨h, hhd, hhmin, hhne⟩ := hwall j c l hl (he ▸ hlt : f (T.curve (Sum.inr j) _) < 0)
    exact eq_of_isLocalMin i b j c he' ha hv hhd hhmin hhne
  -- the sign of the derivative at an end of an arc below the level
  have hs0 : f (G.curve (Sum.inr i) ((b : ℕ) : ℝ)) = 0 := (congrArg f hσk).symm.trans hs0'
  have hd := G.hasDerivWithinAt_comp_curve hf (Sum.inr i) (arcEnd_mem_Icc b)
  have hne := hGd (Sum.inr i) _ (arcEnd_mem_Icc b) hs0
  have hmax : IsLocalMaxOn (fun u => f (G.curve (Sum.inr i) u)) (Icc 0 1) ((b : ℕ) : ℝ) :=
    eventually_nhdsWithin_of_forall fun u hu => (hGle (Sum.inr i) u hu).trans hs0.ge
  have hcone : ∀ y ∈ Icc (0 : ℝ) 1,
      (y - ((b : ℕ) : ℝ)) * differential I 𝓘(ℝ) f (G.curve (Sum.inr i) ((b : ℕ) : ℝ))
        (G.velocity (Sum.inr i) ((b : ℕ) : ℝ)) ≤ (0 : ℝ) := fun y hy => by
    simpa [mul_comm] using hmax.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset
        ((convex_Icc 0 1).segment_subset (arcEnd_mem_Icc b) hy))
  have hval : differential I 𝓘(ℝ) f (G.curve (Sum.inr i) ((b : ℕ) : ℝ))
      (G.velocity (Sum.inr i) ((b : ℕ) : ℝ)) =
        a * differential I 𝓘(ℝ) f (T.curve e t) (T.velocity e t) := by
    rw [hv, map_smul, ← he']; rfl
  rw [hval] at hne hcone
  have hne' := right_ne_zero_of_mul hne
  rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
  · have := hcone 1 (right_mem_Icc.2 zero_le_one)
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero, one_mul] at this
    exact ⟨fun _ => lt_of_le_of_ne (nonpos_of_mul_nonpos_right this ha) hne', fun _ => rfl⟩
  · have := hcone 0 (left_mem_Icc.2 zero_le_one)
    simp only [Fin.val_one, Nat.cast_one, zero_sub, neg_mul, one_mul, Left.neg_nonpos_iff] at this
    exact ⟨fun h => absurd h (by decide),
      fun h => absurd (nonneg_of_mul_nonneg_right this ha) (not_le.2 h)⟩

omit [FiniteDimensional ℝ E] in
/-- A closed graph crossing the zero level of a function transversally at finitely many points
outside its coupons has as part below the level a graph with the crossings as free ends. -/
theorem exists_sublevel (hT : T.numEnds = 0) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (X : Finset M) (hX : T.image ∩ f ⁻¹' {0} = X)
    (hcoupon : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, f (T.coupon c p) ≠ 0)
    (hcross : ∀ e, ∀ t ∈ T.domain e, f (T.curve e t) = 0 →
      differential I 𝓘(ℝ) f (T.curve e t) (T.velocity e t) ≠ (0 : ℝ)) :
    ∃ G : EmbeddedRibbonGraph κ Coupon I M,
      G.image = T.image ∩ {x | f x ≤ 0} ∧
      (∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, f (G.coupon c p) < 0) ∧
      G.couponsAlong id = {q ∈ T.couponsAlong id | range q.2 ⊆ {x | f x ≤ 0}} ∧
      G.strandsAlong I id univ = T.strandsAlong I id {x | f x ≤ 0} ∧
      ∃ σ : Fin G.numEnds ≃ X, ∀ i b k, G.endpoint (i, b) = Sum.inr k →
        (G.edge i ((b : ℕ) : ℝ)).proj = (σ k : M) ∧
        ∀ e, ∀ t ∈ T.domain e, T.curve e t = σ k →
          T.strandColour e = G.edgeColour i ∧ T.band e t = G.edge i ((b : ℕ) : ℝ) ∧
          (∃ a : ℝ, 0 < a ∧
            (G.velocity (Sum.inr i) ((b : ℕ) : ℝ) : E) = a • (T.velocity e t : E)) ∧
          (b = 0 ↔ differential I 𝓘(ℝ) f (T.curve e t) (T.velocity e t) < (0 : ℝ)) := by
  have hno : ∀ (k : Fin T.numEnds), False := fun k => (Fin.cast hT k).elim0
  obtain ⟨G, himage, hGc, hcoup, hstr, σ, hσ⟩ := T.exists_sublevel_of_ends hf
    (fun _ _ k => (hno k).elim) (fun _ _ k => (hno k).elim) X hX hcoupon hcross
  refine ⟨G, himage, hGc, hcoup, hstr,
    σ.trans (Equiv.subtypeEquivRight fun x => or_iff_left fun ⟨_, _, k, _⟩ => hno k),
    fun i b k hk => ⟨(hσ i b k hk).1, fun e t ht he => ?_⟩⟩
  obtain ⟨hc, hb, hv, hcr, -⟩ := (hσ i b k hk).2 e t ht he
  refine ⟨hc, hb, hv, hcr ?_⟩
  have hx := ((σ k).2.resolve_right fun ⟨_, _, l, _⟩ => hno l)
  exact ((hX.symm ▸ Finset.mem_coe.2 hx : (σ k : M) ∈ T.image ∩ f ⁻¹' {0})).2

end Canon.EmbeddedRibbonGraph

end
