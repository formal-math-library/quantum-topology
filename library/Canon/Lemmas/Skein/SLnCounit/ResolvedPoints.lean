/-
The oriented framed points of a resolved drawing.
-/
import Canon.Lemmas.Skein.SLnCounit.FramedDrawings
import Canon.Lemmas.Skein.SLnCounit.Renumbering

/-!
# The points of a resolved drawing

The figure of the resolved diagram of a drawing consists of its oriented framed points and of the
squares of its coupons.  An oriented framed point of it is one of a loop, one of the middle of an
edge, or one of a piece at an end of an edge; at small sizes the pieces and the squares lie in
given neighbourhoods of the ends and vertices.

## Main definitions

* `Skein.SLnCounit.resolvedPoints`: the oriented framed points.

## Main results

* `Skein.SLnCounit.strandFigure_eq_resolvedPoints`, `Skein.SLnCounit.couponFigure_eq`: the figure.
* `Skein.SLnCounit.Fits.mem_resolvedPoints_iff`: the three kinds of points.
* `Skein.SLnCounit.eventually_pieces_mem`: small pieces are near their ends.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {n : ℕ} [NeZero n] {N : Net n}

/-- The oriented framed points of the resolved drawing. -/
def resolvedPoints (D : Drawing N) (C : Choice N) (η : ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  (⋃ i, framedSet (Icc 0 1) (D.loop i) (deriv (D.loop i)) (D.loopFraming i)) ∪
    ⋃ j, framedSet (Icc 0 1) (fun σ => resolvedEdge D C η j (edgeTime D j σ))
      (deriv fun σ => resolvedEdge D C η j (edgeTime D j σ))
      fun σ => resolvedFraming D η j (edgeTime D j σ)

section Figure

variable {R : Type u} [CommRing R] (v : Rˣ) {D : Drawing N} {C : Choice N} {η : ℝ}

/-- The ribbons of the resolved diagram are its oriented framed points in the one colour. -/
theorem strandFigure_eq_resolvedPoints
    {T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N)}
    (hT : T.shape = resolvedShape v D C η) :
    T.figure.1 = (fun z => (z.1, z.2.1, z.2.2, colour v)) '' resolvedPoints D C η := by
  rw [← T.ofShape_eq _ hT]
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    change Fin (N.loops + N.edges) at r
    induction r using Fin.addCases with
    | left i =>
      exact ⟨(D.loop i s, a • deriv (D.loop i) s, b • D.loopFraming i s + c • deriv (D.loop i) s),
        Or.inl (mem_iUnion.2 ⟨i, s, hs, rfl, a, b, c, ha, hb, rfl, rfl⟩),
        by simp [Diagram.ofShape, Shape.mk, Shape.strand, Shape.framing, Shape.colouring,
          resolvedShape, resolvedGraph, resolvedColouring, outward]⟩
    | right j =>
      exact ⟨(resolvedEdge D C η j (edgeTime D j s),
          a • deriv (fun σ => resolvedEdge D C η j (edgeTime D j σ)) s,
          b • resolvedFraming D η j (edgeTime D j s) +
            c • deriv (fun σ => resolvedEdge D C η j (edgeTime D j σ)) s),
        Or.inr (mem_iUnion.2 ⟨j, s, hs, rfl, a, b, c, ha, hb, rfl, rfl⟩),
        by simp [Diagram.ofShape, Shape.mk, Shape.strand, Shape.framing, Shape.colouring,
          resolvedShape, resolvedGraph, resolvedColouring, outward]⟩
  · rintro ⟨⟨p, τ, μ⟩, hm | hm, rfl⟩ <;> obtain ⟨i, s, hs, hp, a, b, c, ha, hb, hτ, hμ⟩ :=
      mem_iUnion.1 hm <;> simp only at hp hτ hμ <;> subst hp hτ hμ
    · exact ⟨Fin.castAdd N.edges i, s, hs, a, ha, b, hb, c,
        by simp [Diagram.ofShape, Shape.mk, Shape.strand, Shape.framing, Shape.colouring,
          resolvedShape, resolvedGraph, resolvedColouring, outward]⟩
    · exact ⟨Fin.natAdd N.loops i, s, hs, a, ha, b, hb, c,
        by simp [Diagram.ofShape, Shape.mk, Shape.strand, Shape.framing, Shape.colouring,
          resolvedShape, resolvedGraph, resolvedColouring, outward]⟩

/-- The coloured squares of the resolved diagram. -/
theorem couponFigure_eq {T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N)}
    (hT : T.shape = resolvedShape v D C η) :
    T.figure.2 = range fun c => (unitSquare.domRestrict (resolvedPlaque D C η c),
      Arrow.mk ((listPowIso n v (!N.kind c) n).hom ≫ vertexColour v (!N.kind c))) := by
  rw [← T.ofShape_eq _ hT]
  refine congrArg range (funext fun c => Prod.ext rfl ?_)
  exact arrow_mk_eqToHom_comp (baseColour_resolvedGraph v C c) _

end Figure

namespace Fits

variable {D : Drawing N} {C : Choice N} {η δ : ℝ} {r : Fin N.vertices → ℝ}
  (h : Fits D C η δ r)
include h

/-- **The three kinds of points of a resolved drawing**: those of the loops, those of the middles
of the edges and those of the pieces at the ends. -/
theorem mem_resolvedPoints_iff (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    z ∈ resolvedPoints D C η ↔
      (∃ i, ∃ s ∈ Icc (0 : ℝ) 1, z.1 = D.loop i s ∧
        SameFrame (deriv (D.loop i) s) (D.loopFraming i s) z.2.1 z.2.2) ∨
      (∃ j, ∃ s ∈ Icc (2 * η) (1 - 2 * η), z.1 = D.edge j s ∧
        SameFrame (deriv (D.edge j) s) (D.edgeFraming j s) z.2.1 z.2.2) ∨
      ∃ x : Fin N.edges × Bool, ∃ u ∈ Ico (startTime D x) (2 * η), z.1 = endPiece D C η x u ∧
        SameFrame ((-outward x.2) • deriv (endPiece D C η x) u) (endPieceFraming D x u)
          z.2.1 z.2.2 := by
  have hspeed : ∀ (j : Fin N.edges) {w μ : ℝ × ℝ × ℝ},
      SameFrame w μ ((1 - startTime D (j, true) - startTime D (j, false)) • w) μ := fun j w μ =>
    ⟨_, 1, 0, edgeSpeed_pos h.good.toIsShaped j, one_pos, rfl, by simp⟩
  have hpiece : ∀ (x : Fin N.edges × Bool) {s : ℝ},
      (∀ᶠ t in 𝓝 s, resolvedEdge D C η x.1 t = endPiece D C η x (intoTime x.2 t)) →
      ∀ σ, edgeTime D x.1 σ = s →
        deriv (fun σ => resolvedEdge D C η x.1 (edgeTime D x.1 σ)) σ =
          (1 - startTime D (x.1, true) - startTime D (x.1, false)) •
            (-outward x.2) • deriv (endPiece D C η x) (intoTime x.2 s) := by
    intro x s hev σ hσ
    subst hσ
    rw [(h.hasDerivAt_ribbon x.1 σ hev).deriv]
    refine congrArg _ (HasDerivAt.deriv ?_)
    exact (((h.contDiff_endPiece x).1.differentiable (by simp)) _).hasDerivAt.scomp _
      (hasDerivAt_intoTime x.2 _)
  constructor
  · rintro (hz | hz)
    · exact Or.inl (mem_iUnion.1 hz)
    obtain ⟨j, σ, hσ, hp, hs⟩ := mem_iUnion.1 hz
    have hmem := edgeTime_mem h.good.toIsShaped j hσ
    rcases h.resolvedEdge_eventually j (edgeTime D j σ) with ⟨b, hb, hev⟩ | ⟨hmid, hev⟩
    · refine Or.inr (Or.inr ⟨(j, b), intoTime b (edgeTime D j σ), ⟨?_, hb⟩,
        hp.trans hev.self_of_nhds.1, ?_⟩)
      · cases b
        · rw [intoTime_false]
          exact hmem.1
        · rw [intoTime_true]
          linarith [hmem.2]
      · have hd := hpiece (j, b) (hev.mono fun _ e => e.1) σ rfl
        dsimp only at hd hs ⊢
        rw [hd, hev.self_of_nhds.2] at hs
        exact (hspeed j).trans hs
    · refine Or.inr (Or.inl ⟨j, edgeTime D j σ, hmid, hp.trans hev.self_of_nhds.1, ?_⟩)
      dsimp only at hs ⊢
      rw [(h.hasDerivAt_ribbon j σ (hev.mono fun _ e => e.1)).deriv, hev.self_of_nhds.2] at hs
      exact (hspeed j).trans hs
  · have hσ : ∀ j, ∀ s ∈ Icc (startTime D (j, false)) (1 - startTime D (j, true)),
        ∃ σ ∈ Icc (0 : ℝ) 1, edgeTime D j σ = s := by
      intro j s hs
      have hL := edgeSpeed_pos h.good.toIsShaped j
      refine ⟨(s - startTime D (j, false)) /
        (1 - startTime D (j, true) - startTime D (j, false)), ⟨?_, ?_⟩, ?_⟩
      · exact div_nonneg (by linarith [hs.1]) hL.le
      · rw [div_le_one hL]
        linarith [hs.2]
      · rw [edgeTime, div_mul_cancel₀ _ hL.ne']
        ring
    have hη := h.pos
    have hm := h.margin
    have hm' := h.margin_le
    rintro (hz | ⟨j, s, hs, hp, hf⟩ | ⟨x, u, hu, hp, hf⟩)
    · exact Or.inl (mem_iUnion.2 hz)
    · have h0 := startTime_nonpos h.good.toIsShaped (j, false)
      have h1 := startTime_nonpos h.good.toIsShaped (j, true)
      obtain ⟨σ, hσI, rfl⟩ := hσ j s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hev : ∀ᶠ t in 𝓝 (edgeTime D j σ), resolvedEdge D C η j t = D.edge j t :=
        mem_of_superset (Ioo_mem_nhds (by linarith [hs.1] : η < edgeTime D j σ)
          (by linarith [hs.2] : edgeTime D j σ < 1 - η))
          fun t ht => (h.resolvedEdge_of_mem j (Ioo_subset_Icc_self ht)).1
      obtain ⟨e1, e2⟩ := h.resolvedEdge_of_mem j
        (s := edgeTime D j σ) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      refine Or.inr (mem_iUnion.2 ⟨j, σ, hσI, hp.trans e1.symm, ?_⟩)
      dsimp only
      rw [(h.hasDerivAt_ribbon j σ hev).deriv, e2]
      exact (hspeed j).symm.trans hf
    · obtain ⟨j, b⟩ := x
      have h0 := startTime_nonpos h.good.toIsShaped (j, false)
      have h1 := startTime_nonpos h.good.toIsShaped (j, true)
      obtain ⟨σ, hσI, hσe⟩ := hσ j (intoTime b u) (by
        cases b
        · rw [intoTime_false]
          exact ⟨hu.1, by linarith [hu.2]⟩
        · rw [intoTime_true]
          exact ⟨by linarith [hu.2], by linarith [hu.1]⟩)
      have hev : ∀ᶠ t in 𝓝 (intoTime b u),
          resolvedEdge D C η j t = endPiece D C η (j, b) (intoTime b t) := by
        have hc : Continuous (intoTime b) := by unfold intoTime; fun_prop
        exact (hc.continuousAt.eventually (eventually_lt_nhds
          (show intoTime b (intoTime b u) < 2 * η by simpa using hu.2))).mono fun t ht => by
            simpa using (h.resolvedEdge_intoTime (j, b) ht).1
      obtain ⟨e1, e2⟩ := h.resolvedEdge_intoTime (j, b) hu.2
      refine Or.inr (mem_iUnion.2 ⟨j, σ, hσI, ?_, ?_⟩) <;> dsimp only
      · rw [hσe]
        exact hp.trans e1.symm
      · rw [hpiece (j, b) hev σ hσe, intoTime_intoTime, hσe, e2]
        exact (hspeed j).symm.trans hf

end Fits

/-- **Small pieces and squares are near their ends**: in given neighbourhoods of the ends, and so
are the beginnings of the edges. -/
theorem eventually_pieces_mem {D : Drawing N} {C : Choice N}
    {U : Fin N.edges × Bool → Set (ℝ × ℝ × ℝ)} (hU : ∀ x, U x ∈ 𝓝 (D.reading.pos x))
    {V : Fin N.vertices → Set (ℝ × ℝ × ℝ)} (hV : ∀ c, V c ∈ 𝓝 (vertexPos D c)) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ δ r, Fits D C η δ r →
      (∀ x, ∀ u ∈ Icc 0 (2 * η),
        endPiece D C η x u ∈ U x ∧ D.edge x.1 (intoTime x.2 u) ∈ U x) ∧
      ∀ c, ∀ q ∈ unitSquare, resolvedPlaque D C η c q ∈ V c := by
  have hK : ∀ x, ∃ K : ℝ, ∀ η δ r, Fits D C η δ r → η ≤ 1 → ∀ u ∈ Icc 0 (2 * η),
      dist (endPiece D C η x u) (D.reading.pos x) ≤ K * η ∧
        dist (D.edge x.1 (intoTime x.2 u)) (D.reading.pos x) ≤ K * η := by
    intro x
    refine ⟨2 * ‖D.away x‖ + ∑ c, (‖cross (C.up c) (D.reading.frame x)‖ + ‖C.up c‖ +
      ‖D.reading.frame x‖) * (3 + legSpeed D C c x + |legLift D C c x|), fun η δ r h hη1 u hu => ?_⟩
    have hη := h.pos
    have hsum : 0 ≤ ∑ c, (‖cross (C.up c) (D.reading.frame x)‖ + ‖C.up c‖ +
        ‖D.reading.frame x‖) * (3 + legSpeed D C c x + |legLift D C c x|) :=
      Finset.sum_nonneg fun c _ => mul_nonneg (by positivity)
        (add_nonneg (add_nonneg (by norm_num) (Real.sqrt_nonneg _)) (abs_nonneg _))
    have hline : dist (D.reading.pos x + u • D.away x) (D.reading.pos x) ≤
        2 * ‖D.away x‖ * η := by
      rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hu.1]
      nlinarith [norm_nonneg (D.away x), hu.2]
    have hadd := mul_nonneg hsum hη.le
    refine ⟨?_, ?_⟩
    · rcases le_or_gt η u with hle | hlt
      · rw [endPiece_eq_line h.good.toIsShaped h.adapted h.scale x hle]
        linarith
      cases hx : N.attach x with
      | inl i =>
        rw [endPiece_of_inl D C η hx, collarPoint_of_nonneg hη
          (((N.attach_eq_inl _ i).1 hx) ▸ h.good.placed.end_level i) (h.away_neg hx) hu.1]
        linarith
      | inr c =>
        rw [endPiece_of_inr D C η hx]
        refine (dist_chartPoint_le _ _ _ _).trans ?_
        refine (mul_le_mul_of_nonneg_left (norm_spiderPoint_le (h.scale.2 x c hx)
          (spiderSlope_mem _ _) hη1 hu.1 hlt.le) (by positivity)).trans ?_
        have hone := Finset.single_le_sum (f := fun c => (‖cross (C.up c) (D.reading.frame x)‖ +
            ‖C.up c‖ + ‖D.reading.frame x‖) * (3 + legSpeed D C c x + |legLift D C c x|))
          (fun c _ => mul_nonneg (by positivity) (add_nonneg (add_nonneg (by norm_num)
            (Real.sqrt_nonneg _)) (abs_nonneg _))) (Finset.mem_univ c)
        rw [← mul_assoc]
        nlinarith [norm_nonneg (D.away x)]
    · have habs : |intoTime x.2 u - endTime x.2| ≤ δ := by
        have := h.margin
        cases x.2 <;> simp [intoTime, endTime, outward, abs_of_nonneg hu.1] <;> linarith [hu.2]
      rw [(h.straight x _ habs).1,
        show (intoTime x.2 u - endTime x.2) • D.reading.vel x = u • D.away x by
          rw [Drawing.away, smul_smul]
          congr 1
          simp only [intoTime]
          ring]
      linarith
  choose K hK using hK
  choose e he heU using fun x => Metric.mem_nhds_iff.1 (hU x)
  have hplaque : ∀ c, ∀ᶠ η in 𝓝 (0 : ℝ), ∀ q ∈ unitSquare, resolvedPlaque D C η c q ∈ V c := by
    intro c
    refine IsCompact.eventually_forall_of_forall_eventually
      (isCompact_Icc.prod isCompact_Icc) fun q _ => ?_
    have hc : Continuous fun p : ℝ × ℝ × ℝ => resolvedPlaque D C p.1 c p.2 := by
      unfold resolvedPlaque chartPoint
      fun_prop
    refine hc.continuousAt.preimage_mem_nhds ?_
    simpa [resolvedPlaque, chartPoint] using hV c
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), (∀ x, K x * η < e x) ∧ η ≤ 1 := by
    refine ((eventually_all.2 fun x => ?_).and (eventually_le_nhds one_pos)).filter_mono
      nhdsWithin_le_nhds
    exact (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
      (by simpa using he x)
  filter_upwards [hsmall, (eventually_all.2 hplaque).filter_mono nhdsWithin_le_nhds]
    with η ⟨hη, hη1⟩ hq δ r h
  exact ⟨fun x u hu => ⟨heU x ((hK x η δ r h hη1 u hu).1.trans_lt (hη x)),
    heU x ((hK x η δ r h hη1 u hu).2.trans_lt (hη x))⟩, hq⟩

end Skein.SLnCounit

end
