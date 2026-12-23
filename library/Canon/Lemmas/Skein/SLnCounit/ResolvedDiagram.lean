/-
The ribbon diagram of a resolved drawing.
-/
import Canon.Lemmas.Skein.SLnCounit.Pieces

/-!
# The resolved drawing as a ribbon diagram

The data of the resolved drawing of a fitting drawing form a ribbon diagram from the empty
boundary to the end points on the top.

## Main results

* `Skein.SLnCounit.Fits.exists_diagram`: the diagram.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Metric
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] (v : Rˣ) {N : Net n} {D : Drawing N}
  {C : Choice N} {η δ : ℝ} {r : Fin N.vertices → ℝ}

omit [NeZero n] in
omit [NeZero n] in
/-- The bases of the edges that are free are those at the end points. -/
theorem isFree_resolvedGraph (C : Choice N) (j : Fin N.edges) (b : Bool) :
    (resolvedGraph C).IsFree (Fin.natAdd N.loops j, b) ↔ ∃ i, N.attach (j, b) = .inl i := by
  constructor
  · rintro ⟨-, hlegs⟩
    cases hx : N.attach (j, b) with
    | inl i => exact ⟨i, rfl⟩
    | inr c =>
      refine absurd ?_ (hlegs c false)
      exact (List.mem_ofFn' _ _).2 ⟨(C.legOrder c).symm ⟨(j, b), hx⟩, by simp; rfl⟩
  · rintro ⟨i, hi⟩
    refine ⟨by simp [resolvedGraph], fun c top hb => ?_⟩
    cases top
    · obtain ⟨k, hk⟩ := (List.mem_ofFn' _ _).1 hb
      have hkk : (C.legOrder c k).1 = (j, b) :=
        Prod.ext (Fin.natAdd_injective _ _ (Prod.mk.inj hk).1) (Prod.mk.inj hk).2
      have h2 : N.attach (C.legOrder c k).1 = .inr c := (C.legOrder c k).2
      rw [hkk, hi] at h2
      cases h2
    · exact List.not_mem_nil hb

omit [NeZero n] in
/-- An annulus has no free base. -/
theorem not_isFree_loop (C : Choice N) (i : Fin N.loops) (b : Bool) :
    ¬ (resolvedGraph C).IsFree (Fin.castAdd N.edges i, b) := by
  simp [IsFree, resolvedGraph]

omit [NeZero n] in
/-- The derivative of measuring from an end. -/
theorem hasDerivAt_intoTime (b : Bool) (s : ℝ) : HasDerivAt (intoTime b) (-outward b) s := by
  show HasDerivAt (fun s => endTime b - outward b * s) _ s
  simpa using ((hasDerivAt_id s).const_mul (outward b)).const_sub (endTime b)

namespace Fits

variable (h : Fits D C η δ r)
include h

omit h [NeZero n] in
/-- The ribbon of an edge runs over the edge and its continuations. -/
theorem edgeTime_mem (hD : D.IsShaped) (j : Fin N.edges) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    edgeTime D j σ ∈ Icc (startTime D (j, false)) (1 - startTime D (j, true)) := by
  have h0 := startTime_nonpos hD (j, false)
  have h1 := startTime_nonpos hD (j, true)
  rw [edgeTime]
  constructor <;> nlinarith [hσ.1, hσ.2]

omit h [NeZero n] in
/-- The speed of the reparametrisation is positive. -/
theorem edgeSpeed_pos (hD : D.IsShaped) (j : Fin N.edges) :
    0 < 1 - startTime D (j, true) - startTime D (j, false) := by
  linarith [startTime_nonpos hD (j, false), startTime_nonpos hD (j, true)]

omit h [NeZero n] in
/-- The reparametrisation is injective. -/
theorem edgeTime_injective (hD : D.IsShaped) (j : Fin N.edges) :
    Function.Injective (edgeTime D j) := fun σ σ' e => by
  simpa [edgeTime, (edgeSpeed_pos hD j).ne'] using e

omit h [NeZero n] in
/-- The ribbon of an edge starts and ends with its parts at the ends. -/
theorem edgeTime_level (j : Fin N.edges) (b : Bool) :
    edgeTime D j (level b) = intoTime b (startTime D (j, b)) := by
  cases b <;> simp [edgeTime, level, intoTime, endTime, outward]

/-- The velocity of the ribbon of an edge at a time near an end. -/
theorem hasDerivAt_ribbon (j : Fin N.edges) (σ : ℝ) {f : ℝ → ℝ × ℝ × ℝ}
    (hf : ∀ᶠ t in 𝓝 (edgeTime D j σ), resolvedEdge D C η j t = f t) :
    HasDerivAt (fun σ => resolvedEdge D C η j (edgeTime D j σ))
      ((1 - startTime D (j, true) - startTime D (j, false)) •
        deriv f (edgeTime D j σ)) σ := by
  have h1 : HasDerivAt (edgeTime D j) (1 - startTime D (j, true) - startTime D (j, false)) σ := by
    show HasDerivAt (fun σ => startTime D (j, false) +
      σ * (1 - startTime D (j, true) - startTime D (j, false))) _ σ
    simpa using
      (((hasDerivAt_id σ).mul_const (1 - startTime D (j, true) - startTime D (j, false))).const_add
        (startTime D (j, false)))
  have h2 : HasDerivAt (resolvedEdge D C η j) (deriv f (edgeTime D j σ)) (edgeTime D j σ) := by
    rw [← Filter.EventuallyEq.deriv_eq hf]
    exact (((h.contDiff_resolvedEdge j).1.differentiable (by simp)) _).hasDerivAt
  exact h2.scomp σ h1

/-- The ribbon of an edge is regular. -/
theorem ribbon_independent (j : Fin N.edges) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (fun σ => resolvedEdge D C η j (edgeTime D j σ)) σ,
      resolvedFraming D η j (edgeTime D j σ)] := by
  have hs := edgeTime_mem h.good.toIsShaped j hσ
  have hne := (edgeSpeed_pos h.good.toIsShaped j).ne'
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  rcases h.resolvedEdge_eventually j (edgeTime D j σ) with ⟨e, -, hev⟩ | ⟨hmid, hev⟩
  · have hd : HasDerivAt (fun t => endPiece D C η (j, e) (intoTime e t))
        ((-outward e) • deriv (endPiece D C η (j, e)) (intoTime e (edgeTime D j σ)))
        (edgeTime D j σ) := by
      exact (((h.contDiff_endPiece (j, e)).1.differentiable (by simp)) _).hasDerivAt.scomp
        (edgeTime D j σ) (hasDerivAt_intoTime e _)
    rw [(h.hasDerivAt_ribbon j σ (hev.mono fun _ e => e.1)).deriv, hd.deriv, smul_smul, smul_smul,
      hev.self_of_nhds.2] at hab
    have hu : ∀ c, N.attach (j, e) = .inr c → 0 ≤ intoTime e (edgeTime D j σ) := fun c hc => by
      have hst : startTime D (j, e) = 0 := by unfold startTime; rw [hc]
      cases e
      · rw [intoTime_false]
        linarith [hs.1]
      · rw [intoTime_true]
        linarith [hs.2]
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (h.piece_independent (j, e) hu) _ _ hab
    refine ⟨?_, h2⟩
    rcases mul_eq_zero.1 h1 with h1 | h1
    · exact (mul_eq_zero.1 h1).resolve_right hne
    · cases e <;> simp [outward] at h1
  · rw [(h.hasDerivAt_ribbon j σ (hev.mono fun _ e => e.1)).deriv, smul_smul,
      hev.self_of_nhds.2] at hab
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (h.good.embedded.edge_independent j _
      ⟨by linarith [hmid.1, h.pos], by linarith [hmid.2, h.pos]⟩) _ _ hab
    exact ⟨(mul_eq_zero.1 h1).resolve_right hne, h2⟩

omit h in
/-- The derivative of the square of a coupon. -/
theorem fderiv_plaque (c : Fin N.vertices) (q : ℝ × ℝ) (a b : ℝ) :
    fderiv ℝ (resolvedPlaque D C η c) q (a, b) =
      (η ^ 2 * a) • cross (C.up c) (vertexFrame D c) + (η ^ 2 * b) • C.up c := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => η ^ 2 * (q.1 - 1 / 2))
      (η ^ 2 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (hasFDerivAt_fst.sub_const _).const_mul _
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => η ^ 2 * (q.2 - 2))
      (η ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (hasFDerivAt_snd.sub_const _).const_mul _
  have e : resolvedPlaque D C η c = fun q : ℝ × ℝ => vertexPos D c +
      (η ^ 2 * (q.1 - 1 / 2)) • cross (C.up c) (vertexFrame D c) +
      (η ^ 2 * (q.2 - 2)) • C.up c := funext fun q => by
    simp [resolvedPlaque, chartPoint]
  have h3 : HasFDerivAt (fun q : ℝ × ℝ => vertexPos D c +
      (η ^ 2 * (q.1 - 1 / 2)) • cross (C.up c) (vertexFrame D c) +
      (η ^ 2 * (q.2 - 2)) • C.up c) _ q :=
    ((h1.smul_const _).const_add _).add (h2.smul_const _)
  rw [e, h3.fderiv]
  simp

/-- A leg is attached to its coupon. -/
theorem isLegAt_ribbon (c : Fin N.vertices) (k : Fin n) :
    IsLegAt (fun σ => resolvedEdge D C η (C.legOrder c k).1.1 (edgeTime D (C.legOrder c k).1.1 σ))
      (fun σ => resolvedFraming D η (C.legOrder c k).1.1 (edgeTime D (C.legOrder c k).1.1 σ))
      (resolvedPlaque D C η c) (C.legOrder c k).1.2 false (spiderSlope n k + 1 / 2) := by
  set j := (C.legOrder c k).1.1
  set b := (C.legOrder c k).1.2
  have hx : N.attach (j, b) = .inr c := (C.legOrder c k).2
  have hslope : C.slope c (j, b) hx = spiderSlope n k :=
    congrArg (spiderSlope n) ((C.legOrder c).symm_apply_eq.2 (Subtype.ext (Prod.ext rfl rfl)))
  have hst : startTime D (j, b) = 0 := by unfold startTime; rw [hx]
  have h2η : (0 : ℝ) < 2 * η := by linarith [h.pos]
  have heq := h.resolvedEdge_intoTime (j, b) h2η
  have hlev : edgeTime D j (level b) = intoTime b 0 := by rw [edgeTime_level, hst]
  have hsc := h.scale.2 (j, b) c hx
  have hν := h.cross_vertex_ne_zero c
  have hP0 : spiderPoint η (C.slope c (j, b) hx) (C.angle (j, b)) (legSpeed D C c (j, b))
      (legLift D C c (j, b)) 0 = (η ^ 2 * spiderSlope n k, η ^ 2 * -2, 0) := by
    rw [hslope, spiderPoint_zero h.pos (spiderSlope_mem _ _)]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    rw [hlev, heq.1, h.endPiece_vertex hx, hP0]
    simp [resolvedPlaque, level]
  · set L := 1 - startTime D (j, true) - startTime D (j, false)
    have hev : ∀ᶠ t in 𝓝 (edgeTime D j (level b)),
        resolvedEdge D C η j t = endPiece D C η (j, b) (intoTime b t) := by
      have hc : Continuous (intoTime b) := by unfold intoTime; fun_prop
      rw [hlev]
      filter_upwards [hc.continuousAt.eventually (eventually_lt_nhds
        (show intoTime b (intoTime b 0) < 2 * η by rw [intoTime_intoTime]; linarith [h.pos]))]
        with t ht
      have := (h.resolvedEdge_intoTime (j, b) ht).1
      rwa [intoTime_intoTime] at this
    have hd : HasDerivAt (fun t => endPiece D C η (j, b) (intoTime b t))
        ((-outward b) • deriv (endPiece D C η (j, b)) (intoTime b (edgeTime D j (level b))))
        (edgeTime D j (level b)) := by
      exact (((h.contDiff_endPiece (j, b)).1.differentiable (by simp)) _).hasDerivAt.scomp
        (edgeTime D j (level b)) (hasDerivAt_intoTime b _)
    have h0 : HasDerivAt (endPiece D C η (j, b)) _ 0 :=
      (hasDerivAt_chartPoint (hasDerivAt_spiderPoint_zero (θ := C.angle (j, b))
      (z := legLift D C c (j, b)) hsc (spiderSlope_mem n k)) (vertexPos D c) (C.up c)
      (vertexFrame D c)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
        rw [← hslope]; exact h.endPiece_vertex hx t)
    have harm := spiderArm_mul_sin (spiderSlope n k)
    have hsin : Real.sin (spiderAngle (spiderSlope n k)) < 0 := by
      nlinarith [spiderArm_pos (spiderSlope n k)]
    have hη2 : (0 : ℝ) < η ^ 2 := pow_pos h.pos 2
    have hη0 : η ≠ 0 := h.pos.ne'
    refine ⟨L * legSpeed D C c (j, b) * Real.cos (spiderAngle (spiderSlope n k)) / η ^ 2,
      -(L * legSpeed D C c (j, b) * Real.sin (spiderAngle (spiderSlope n k))) / η ^ 2, ?_, ?_⟩
    · refine div_pos (neg_pos.2 (mul_neg_of_pos_of_neg ?_ hsin)) hη2
      exact mul_pos (edgeSpeed_pos h.good.toIsShaped j) hsc.speed_pos
    · rw [(h.hasDerivAt_ribbon j (level b) hev).deriv, hd.deriv, hlev, intoTime_intoTime, h0.deriv]
      simp only [fderiv_plaque, chartPoint, zero_add, zero_smul, add_zero, mul_one, mul_zero,
        smul_add, smul_smul]
      have hob : outward b * outward b = 1 := by cases b <;> simp [outward]
      have hof : outward false = -1 := rfl
      congr 2
      · simp only [L]
        field_simp
        linear_combination L * legSpeed D C c (j, b) *
          Real.cos (spiderAngle (spiderSlope n k)) * hob
      · rw [hof]
        simp only [L]
        field_simp
        linear_combination L * legSpeed D C c (j, b) *
          Real.sin (spiderAngle (spiderSlope n k)) * hob
  · simp only [hlev, heq.2, endPieceFraming_of_inr D hx, fderiv_plaque,
      (pos_eq_vertexPos h.good.placed hx).2]
    have hdet := mul_pos (pow_pos h.pos 4) (det3_cross_pos hν)
    simp only [det3, cross, mul_one, mul_zero, zero_smul, add_zero, zero_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at hdet ⊢
    linarith

/-- The framed end of the ribbon of an edge at an end point. -/
theorem ribbon_vertical {j : Fin N.edges} {b : Bool} {i : Fin N.ends}
    (hx : N.attach (j, b) = .inl i) :
    IsVerticalEnd (fun σ => resolvedEdge D C η j (edgeTime D j σ))
      (fun σ => resolvedFraming D η j (edgeTime D j σ)) b true (1 / 2, slot N.ends i) (1, 0) := by
  have hw := h.away_neg hx
  have hst : startTime D (j, b) = collarTime (D.away (j, b)) := by unfold startTime; rw [hx]
  have hcont : Continuous fun σ => intoTime b (edgeTime D j σ) := by
    unfold intoTime edgeTime; fun_prop
  have hev : ∀ᶠ σ in 𝓝 (level b),
      resolvedEdge D C η j (edgeTime D j σ) =
          (1 / 2, slot N.ends i, 1 / 2 + intoTime b (edgeTime D j σ) * (D.away (j, b)).2.2) ∧
        resolvedFraming D η j (edgeTime D j σ) = (1, 0, 0) := by
    have hval : intoTime b (edgeTime D j (level b)) = collarTime (D.away (j, b)) := by
      rw [edgeTime_level, intoTime_intoTime, hst]
    have hlt : collarTime (D.away (j, b)) < 2 * η := by linarith [collarTime_neg hw, h.pos]
    filter_upwards [hcont.continuousAt.eventually (hval.symm ▸
      ((collarPoint_eventually (η := η) (p := D.reading.pos (j, b)) (q := slot N.ends i)
        (r := (D.reading.frame (j, b)).1) hw).and (eventually_lt_nhds hlt)))] with σ hσ
    have e := h.resolvedEdge_intoTime (j, b) hσ.2
    rw [intoTime_intoTime] at e
    rw [e.1, e.2, endPiece_of_inl D C η hx, endPieceFraming_of_inl D hx]
    exact hσ.1
  obtain ⟨e1, e2⟩ := hev.self_of_nhds
  refine ⟨?_, e2, (hev.filter_mono nhdsWithin_le_nhds).mono fun σ hσ => ?_⟩
  · dsimp only
    rw [e1, edgeTime_level, intoTime_intoTime, hst, collarPoint_level_time hw]
    rfl
  · dsimp only
    rw [hσ.1, hσ.2, e2]
    exact ⟨rfl, rfl, rfl⟩

/-- The ribbon of an edge is in the open cube apart from its ends at end points. -/
theorem ribbon_mem_openCube (j : Fin N.edges) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hfree : ∀ b i, N.attach (j, b) = .inl i → σ ≠ level b) :
    resolvedEdge D C η j (edgeTime D j σ) ∈ openCube := by
  rcases h.edge_cases j (edgeTime_mem h.good.toIsShaped j hσ) with
    ⟨b, i, hx, hu, e, -⟩ | ⟨b, w, hx, -, -, hm⟩ | ⟨h01, -, e, -⟩
  · rw [e, endPiece_of_inl D C η hx]
    have hfe := (N.attach_eq_inl _ i).1 hx
    refine collarPoint_mem_openCube h.pos (h.away_neg hx) (slot_mem _ i)
      (hfe ▸ h.collar_fst i) (hfe ▸ h.collar_snd i) hu.2 (lt_of_le_of_ne hu.1 fun he => ?_)
    refine hfree b i hx (edgeTime_injective h.good.toIsShaped j ?_)
    rw [edgeTime_level, show startTime D (j, b) = collarTime (D.away (j, b)) by
      unfold startTime; rw [hx], he, intoTime_intoTime]
  · exact (h.ball_subset w _ hm).1
  · rw [e]
    exact h.good.embedded.edge_mem j _ (Ioo_subset_Icc_self h01)

/-- A loop avoids the resolved edges. -/
theorem loop_ne_resolvedEdge (i : Fin N.loops) (j : Fin N.edges) {s σ : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hσ : σ ∈ Icc (0 : ℝ) 1) :
    D.loop i s ≠ resolvedEdge D C η j (edgeTime D j σ) := by
  intro he
  rcases h.edge_cases j (edgeTime_mem h.good.toIsShaped j hσ) with
    ⟨b, k, -, -, -, l⟩ | ⟨b, w, -, -, -, hm⟩ | ⟨h01, -, e, -⟩
  · have hbelow : (D.loop i s).2.2 < 1 / 2 := h.good.placed.loop_below i s hs
    rw [he] at hbelow
    linarith
  · exact h.ball_loop w i s hs (he ▸ hm)
  · exact h.good.embedded.loop_edge i j s hs _ (Ioo_subset_Icc_self h01) (he.trans e)

/-- **The resolved drawing of a fitting drawing is a ribbon diagram.** -/
theorem exists_diagram : ∃ T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N),
    T.shape = resolvedShape v D C η := by
  have hD := h.good.toIsShaped
  refine ⟨{
    graph := resolvedGraph C
    colouring := resolvedColouring v C
    strand := Fin.addCases (fun i => D.loop i)
      (fun j σ => resolvedEdge D C η j (edgeTime D j σ))
    framing := Fin.addCases (fun i => D.loopFraming i)
      (fun j σ => resolvedFraming D η j (edgeTime D j σ))
    plaque := resolvedPlaque D C η
    boundary_covered := ?_
    plaque_upward := ?_
    strand_contDiff := ?_
    framing_contDiff := ?_
    plaque_contDiff := ?_
    framing_independent := ?_
    plaque_immersion := ?_
    annular_periodic := ?_
    strand_injective := ?_
    plaque_injective := ?_
    strand_plaque := ?_
    legs_attached := ?_
    strand_mem_openCube := ?_
    plaque_mem_openCube := ?_
    free_end := ?_ }, rfl⟩
  · intro top a ha
    cases top
    · exact ha.elim
    · obtain ⟨i, rfl⟩ := ha
      have hx : N.attach ((N.freeEnd i).1, (N.freeEnd i).2) = .inl i :=
        (N.attach_eq_inl _ i).2 rfl
      refine ⟨(Fin.natAdd N.loops (N.freeEnd i).1, (N.freeEnd i).2),
        (isFree_resolvedGraph C _ _).2 ⟨i, hx⟩, ?_⟩
      simp only [Fin.addCases_right]
      exact (h.ribbon_vertical hx).1
  · intro (c : Fin N.vertices) q _
    rw [fderiv_plaque]
    simpa using mul_pos (pow_pos h.pos 2) (h.adapted.up_pos c)
  · intro (r' : Fin (N.loops + N.edges))
    induction r' using Fin.addCases with
    | left i => simpa using h.good.loop_contDiff i
    | right j =>
      simp only [Fin.addCases_right]
      exact (h.contDiff_resolvedEdge j).1.comp (by unfold edgeTime; fun_prop)
  · intro (r' : Fin (N.loops + N.edges))
    induction r' using Fin.addCases with
    | left i => simpa using h.good.loopFraming_contDiff i
    | right j =>
      simp only [Fin.addCases_right]
      exact (h.contDiff_resolvedEdge j).2.comp (by unfold edgeTime; fun_prop)
  · intro (c : Fin N.vertices)
    unfold resolvedPlaque chartPoint
    fun_prop
  · intro (r' : Fin (N.loops + N.edges)) s hs
    induction r' using Fin.addCases with
    | left i => simpa [Drawing.reading] using h.good.embedded.loop_independent i s hs
    | right j => simpa using h.ribbon_independent j hs
  · intro (c : Fin N.vertices) q _ d d' hdd
    rw [show d = (d.1, d.2) from rfl, show d' = (d'.1, d'.2) from rfl, fderiv_plaque,
      fderiv_plaque] at hdd
    have := chartPoint_injective (h.cross_vertex_ne_zero c) 0
      (a₁ := (η ^ 2 * d.1, η ^ 2 * d.2, 0)) (a₂ := (η ^ 2 * d'.1, η ^ 2 * d'.2, 0))
      (by simpa [chartPoint] using hdd)
    simpa [h.pos.ne', Prod.ext_iff] using this
  · intro (r' : Fin (N.loops + N.edges)) hr
    induction r' using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left]
      exact ⟨h.good.placed.loop_periodic i, h.good.placed.loopFraming_periodic i⟩
    | right j => simp [resolvedGraph] at hr
  · intro (r' : Fin (N.loops + N.edges)) (r'' : Fin (N.loops + N.edges)) s s' hs hs' he
    induction r' using Fin.addCases with
    | left i =>
      induction r'' using Fin.addCases with
      | left i' =>
        simp only [Fin.addCases_left] at he
        obtain ⟨rfl, hss⟩ := h.good.embedded.loop_injective i i' s hs s' hs' he
        exact ⟨rfl, hss.imp_right fun hss => ⟨by simp [resolvedGraph], hss⟩⟩
      | right j =>
        simp only [Fin.addCases_left, Fin.addCases_right] at he
        exact absurd he (h.loop_ne_resolvedEdge i j hs hs')
    | right j =>
      induction r'' using Fin.addCases with
      | left i =>
        simp only [Fin.addCases_left, Fin.addCases_right] at he
        exact absurd he.symm (h.loop_ne_resolvedEdge i j hs' hs)
      | right j' =>
        simp only [Fin.addCases_right] at he
        obtain ⟨rfl, hss⟩ := h.resolvedEdge_injective (edgeTime_mem hD j hs)
          (edgeTime_mem hD j' hs') he
        exact ⟨rfl, .inl (edgeTime_injective hD j hss)⟩
  · intro (c : Fin N.vertices) (c' : Fin N.vertices) q q' hq hq' he
    have hc : c = c' := by
      by_contra hne
      exact disjoint_left.1 (h.ball_disjoint c c' hne) (h.plaque_mem c q hq)
        (he ▸ h.plaque_mem c' q' hq')
    subst hc
    exact ⟨rfl, by simpa [h.pos.ne', Prod.ext_iff] using
      chartPoint_injective (h.cross_vertex_ne_zero c) _ he⟩
  · intro (r' : Fin (N.loops + N.edges)) (c : Fin N.vertices) s q hs hq he
    induction r' using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left] at he
      exact absurd (he ▸ h.plaque_mem c q hq) (h.ball_loop c i s hs)
    | right j =>
      simp only [Fin.addCases_right] at he
      obtain ⟨b, hx, hsb, hq2⟩ := h.resolvedEdge_ne_plaque (edgeTime_mem hD j hs) hq he
      refine ⟨b, false, ?_, edgeTime_injective hD j ?_, hq2⟩
      · exact (List.mem_ofFn' _ _).2 ⟨(C.legOrder c).symm ⟨(j, b), hx⟩, by simp; rfl⟩
      · rw [edgeTime_level, hsb]
        simp [intoTime, startTime, hx]
  · intro (c : Fin N.vertices) top
    cases top
    · refine ⟨List.ofFn fun k => spiderSlope n k + 1 / 2,
        List.sortedLT_ofFn_iff.2 ((strictMono_spiderSlope n).add_const _), fun x hx => ?_, ?_⟩
      · obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hx
        have := spiderSlope_mem n k
        constructor <;> linarith [this.1, this.2]
      · refine List.forall₂_iff_get.2 ⟨by simp [resolvedGraph], fun k hk hk' => ?_⟩
        have hk₀ : k < n := by simpa using hk'
        have e := h.isLegAt_ribbon c ⟨k, hk₀⟩
        rw [List.get_eq_getElem, List.get_eq_getElem]
        simp [resolvedGraph] at *
        exact e
    · exact ⟨[], List.sortedLT_iff_pairwise.2 List.Pairwise.nil, by simp, by simp [resolvedGraph]⟩
  · intro (r' : Fin (N.loops + N.edges)) s hs hfree
    induction r' using Fin.addCases with
    | left i => simpa [Drawing.reading] using h.good.embedded.loop_mem i s hs
    | right j =>
      simp only [Fin.addCases_right]
      exact h.ribbon_mem_openCube j hs fun b i hb =>
        hfree b ((isFree_resolvedGraph C j b).2 ⟨i, hb⟩)
  · exact fun c q hq => (h.ball_subset c _ (h.plaque_mem c q hq)).1
  · rintro ⟨(r' : Fin (N.loops + N.edges)), b⟩ hb
    induction r' using Fin.addCases with
    | left i => exact absurd hb (not_isFree_loop C i b)
    | right j =>
      obtain ⟨i, hi⟩ := (isFree_resolvedGraph C j b).1 hb
      have hfe := (N.attach_eq_inl _ i).1 hi
      refine ⟨true, _, mem_range_self i, rfl, ?_, ?_⟩
      · simp [upward, resolvedGraph, hfe]
      · simp only [Fin.addCases_right]
        exact h.ribbon_vertical hi

end Fits

end Skein.SLnCounit

end
