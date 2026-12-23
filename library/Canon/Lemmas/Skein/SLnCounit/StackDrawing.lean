/-
The last stage of pulling a stack apart is a stack.
-/
import Canon.Lemmas.Skein.SLnCounit.LaneEntries
import Canon.Lemmas.Skein.SLnCounit.ResolvedPoints
import Canon.Lemmas.Skein.SLnCounit.StackStages

/-!
# Two drawings side by side under lanes

In the last stage of pulling a stack apart the two resolved drawings stand side by side in the
lower half of the cube, each squeezed into its half in the second coordinate, and above them the
end points run along lanes into the common slots.  So that stage is the juxtaposition of the two
resolved diagrams with lanes stacked on it.

## Main definitions

* `Skein.SLnCounit.halfBlock`, `Skein.SLnCounit.downMap`: the place of a part in the stack.
* `Skein.SLnCounit.laneTrack`: the lane of an end point.
* `Skein.SLnCounit.stackLanes`: the lanes of both parts.

## Main results

* `Skein.SLnCounit.movedPoints_stage₃`: the framed points of a part.
* `Skein.SLnCounit.IsStacked.sameEntries_stage₃`: the last stage has the entries of the
  juxtaposition followed by the lanes.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {n : ℕ} {N N' : Net n}

/-- The half of the square of a part. -/
def halfBlock (upper : Bool) : Block :=
  if upper then Block.rHalf else Block.lHalf

/-- A part goes into its half and into the lower half of the levels. -/
def downMap (upper : Bool) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, sideShift upper + p.2.1 / 2, p.2.2 / 2)

/-- The derivative of `Skein.SLnCounit.downMap`. -/
def downLin : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((1 / 2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

/-- The derivative of `Skein.SLnCounit.downMap`. -/
theorem hasFDerivAt_downMap (upper : Bool) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (downMap upper) downLin p := by
  have e : downMap upper = fun q => ((0 : ℝ), sideShift upper, (0 : ℝ)) + downLin q := by
    funext q
    ext <;> simp [downMap, downLin] <;> ring
  rw [e]
  exact downLin.hasFDerivAt.const_add _

/-- Going down is putting into the half and squeezing. -/
theorem downMap_eq (upper : Bool) :
    downMap upper = squeeze false ∘ Block.tube fun _ => halfBlock upper := by
  funext p
  cases upper <;>
    simp [downMap, halfBlock, squeeze, Block.tube, Block.app_rect, Block.lHalf, Block.rHalf,
      sideShift, level] <;> ring

/-- The lane of an end point at a time: across the middle in the first coordinate, on the side of
its part, and from its halved slot to its target. -/
def laneTrack (upper : Bool) (w : Fin N.ends → ℝ) (i : Fin N.ends) (τ : ℝ) : ℝ × ℝ :=
  (1 / 2 + sideSign upper / 4 *
      (smoothStep (1 / 9) (2 / 9) τ - smoothStep (7 / 9) (8 / 9) τ),
    (1 - smoothStep (4 / 9) (5 / 9) τ) * (sideShift upper + 1 / 2 * slot N.ends i) +
      smoothStep (4 / 9) (5 / 9) τ * w i)

/-- A lane is smooth. -/
theorem contDiff_laneTrack (upper : Bool) (w : Fin N.ends → ℝ) (i : Fin N.ends) :
    ContDiff ℝ ∞ (laneTrack upper w i) :=
  (contDiff_const.add (contDiff_const.mul
      ((contDiff_smoothStep _ _).sub (contDiff_smoothStep _ _)))).prodMk
    (((contDiff_const.sub (contDiff_smoothStep _ _)).mul contDiff_const).add
      ((contDiff_smoothStep _ _).mul contDiff_const))

/-- The world line of an end point, in the coordinates of the stack. -/
def laneCurve (upper : Bool) (w : Fin N.ends → ℝ) (i : Fin N.ends) (h : ℝ) : ℝ × ℝ × ℝ :=
  ((laneTrack upper w i (2 * h - 1)).1, (laneTrack upper w i (2 * h - 1)).2, h)

/-- The world line of an end point is smooth. -/
theorem contDiff_laneCurve (upper : Bool) (w : Fin N.ends → ℝ) (i : Fin N.ends) :
    ContDiff ℝ ∞ (laneCurve upper w i) :=
  ((contDiff_laneTrack upper w i).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).fst
    |>.prodMk (((contDiff_laneTrack upper w i).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).snd.prodMk contDiff_id)

/-- Up to the lanes the world line is vertical. -/
theorem laneCurve_of_le (upper : Bool) (w : Fin N.ends → ℝ) (i : Fin N.ends) {h : ℝ}
    (hh : h ≤ 5 / 9) :
    laneCurve upper w i h = (1 / 2, sideShift upper + 1 / 2 * slot N.ends i, h) := by
  simp only [laneCurve, laneTrack, smoothStep_of_le (show (1 / 9 : ℝ) < 2 / 9 by norm_num)
      (by linarith : 2 * h - 1 ≤ 1 / 9),
    smoothStep_of_le (show (4 / 9 : ℝ) < 5 / 9 by norm_num) (by linarith : 2 * h - 1 ≤ 4 / 9),
    smoothStep_of_le (show (7 / 9 : ℝ) < 8 / 9 by norm_num) (by linarith : 2 * h - 1 ≤ 7 / 9)]
  simp

/-- The framed points of the world line of an end point over given levels. -/
def lanePoints (upper : Bool) (w : Fin N.ends → ℝ) (i : Fin N.ends) (K : Set ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  framedSet K (laneCurve upper w i)
    (fun h => outward (N.freeEnd i).2 • deriv (laneCurve upper w i) h) fun _ => (1, 0, 0)

/-- The map of framed points of a linear map over a map of points. -/
theorem image_framedSet (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)
    (K : Set ℝ) (c v ν : ℝ → ℝ × ℝ × ℝ) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (f z.1, L z.2.1, L z.2.2)) ''
        framedSet K c v ν =
      framedSet K (fun t => f (c t)) (fun t => L (v t)) fun t => L (ν t) := by
  ext ⟨p, τ, μ⟩
  constructor
  · rintro ⟨⟨q, τ', μ'⟩, ⟨t, ht, hq, a, b, e, ha, hb, hτ, hμ⟩, he⟩
    simp only at hq hτ hμ
    subst hq hτ hμ
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨t, ht, rfl, a, b, e, ha, hb, by simp, by simp⟩
  · rintro ⟨t, ht, hp, a, b, e, ha, hb, hτ, hμ⟩
    simp only at hp hτ hμ
    subst hp hτ hμ
    exact ⟨(c t, a • v t, b • ν t + e • v t), ⟨t, ht, rfl, a, b, e, ha, hb, rfl, rfl⟩, by simp⟩

/-- A curve which follows the world line of an end point at changing levels has its frames. -/
theorem sameFrame_laneCurve (upper : Bool) (w : Fin N.ends → ℝ) (i : Fin N.ends)
    {f : ℝ → ℝ × ℝ × ℝ} {l : ℝ → ℝ} {σ a c : ℝ} (hf : f =ᶠ[𝓝 σ] laneCurve upper w i ∘ l)
    (hl : HasDerivAt l (a * outward (N.freeEnd i).2) σ) (ha : 0 < a) (hc : 0 < c) :
    SameFrame (outward (N.freeEnd i).2 • deriv (laneCurve upper w i) (l σ)) (1, 0, 0)
      (deriv f σ) (c, 0, 0) := by
  have hd := (((contDiff_laneCurve upper w i).differentiable (by simp)) (l σ)).hasDerivAt.scomp σ
    hl
  refine ⟨a, c, 0, ha, hc, ?_, by simp⟩
  rw [hf.deriv_eq, hd.deriv, mul_smul]

/-- The points of a part below the lanes: the ribbons away from their continuations. -/
def lowPoints (D : Drawing N) (C : Choice N) (η : ℝ) (upper : Bool) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  (⋃ i, framedSet (Icc 0 1) (fun s => downMap upper (D.loop i s))
      (fun s => downLin (deriv (D.loop i) s)) fun s => downLin (D.loopFraming i s)) ∪
    ⋃ j, framedSet {σ | σ ∈ Icc (0 : ℝ) 1 ∧
        ∀ b i, N.attach (j, b) = .inl i → endLevel D (j, b) (edgeTime D j σ) < 91 / 100}
      (fun σ => downMap upper (resolvedEdge D C η j (edgeTime D j σ)))
      (fun σ => downLin (deriv (fun σ => resolvedEdge D C η j (edgeTime D j σ)) σ))
      fun σ => downLin (resolvedFraming D η j (edgeTime D j σ))

variable [NeZero n] {D : Drawing N} {C : Choice N} {η δ : ℝ} {r : Fin N.vertices → ℝ}
  {w : Fin N.ends → ℝ}

omit [NeZero n] in
/-- The level of an end along a ribbon changes with the sign of the end. -/
theorem hasDerivAt_endLevel (hD : D.IsShaped) {j : Fin N.edges} {b : Bool} {i : Fin N.ends}
    (hx : N.attach (j, b) = .inl i) (σ : ℝ) :
    ∃ κ > (0 : ℝ),
      HasDerivAt (fun τ => endLevel D (j, b) (edgeTime D j τ)) (κ * outward b) σ := by
  set L := 1 - startTime D (j, true) - startTime D (j, false) with hL
  refine ⟨L * -(D.away (j, b)).2.2,
    mul_pos (Fits.edgeSpeed_pos hD j) (neg_pos.2 (away_level_neg hD hx)), ?_⟩
  have h1 : HasDerivAt (edgeTime D j) L σ := by
    show HasDerivAt (fun σ => startTime D (j, false) + σ * L) L σ
    simpa using ((hasDerivAt_id σ).mul_const L).const_add (startTime D (j, false))
  have h2 := (((hasDerivAt_intoTime b (edgeTime D j σ)).comp σ h1).mul_const
    (D.away (j, b)).2.2).const_add (1 / 2)
  rw [show L * -(D.away (j, b)).2.2 * outward b = -outward b * L * (D.away (j, b)).2.2 by ring]
  exact h2

omit [NeZero n] in
/-- Along a ribbon every level up to the top occurs, and no higher one. -/
theorem endLevel_range (hD : D.IsShaped) {j : Fin N.edges} {b : Bool} {i : Fin N.ends}
    (hx : N.attach (j, b) = .inl i) :
    (∀ σ ∈ Icc (0 : ℝ) 1, endLevel D (j, b) (edgeTime D j σ) ≤ 1) ∧
      ∀ t ∈ Icc (1 / 2 : ℝ) 1, ∃ σ ∈ Icc (0 : ℝ) 1, endLevel D (j, b) (edgeTime D j σ) = t := by
  have hw := away_level_neg hD hx
  have hst : startTime D (j, b) = collarTime (D.away (j, b)) := by unfold startTime; rw [hx]
  have h1 : endLevel D (j, b) (edgeTime D j (level b)) = 1 := by
    rw [endLevel, Fits.edgeTime_level, intoTime_intoTime, hst]
    exact collarPoint_level_time hw
  have h0 : endLevel D (j, b) (edgeTime D j (level !b)) ≤ 1 / 2 := by
    rw [endLevel, Fits.edgeTime_level]
    have : 0 ≤ intoTime b (intoTime (!b) (startTime D (j, !b))) := by
      have := Fits.startTime_nonpos hD (j, !b)
      cases b <;> simp [intoTime, endTime, outward] at this ⊢ <;> linarith
    nlinarith
  constructor
  · intro σ hσ
    have hm := Fits.edgeTime_mem hD j hσ
    have hu : collarTime (D.away (j, b)) ≤ intoTime b (edgeTime D j σ) := by
      rw [← hst]
      cases b
      · rw [intoTime_false]; exact hm.1
      · rw [intoTime_true]; linarith [hm.2]
    have := collarPoint_level_time hw
    rw [endLevel]
    nlinarith
  · intro t ht
    have hc : Continuous fun σ => endLevel D (j, b) (edgeTime D j σ) := by
      unfold endLevel intoTime edgeTime
      fun_prop
    have := intermediate_value_uIcc (f := fun σ => endLevel D (j, b) (edgeTime D j σ))
      (a := level !b) (b := level b) hc.continuousOn (show t ∈ uIcc _ _ from
        mem_uIcc.2 (Or.inl ⟨h0.trans ht.1, by rw [h1]; exact ht.2⟩))
    obtain ⟨σ, hσ, e⟩ := this
    refine ⟨σ, ?_, e⟩
    cases b <;> simpa [level, uIcc_of_le, uIcc_of_ge] using hσ

omit [NeZero n] in
/-- **Ribbons that follow the low points and then world lines**: their framed points. -/
theorem iUnion_framedSet_eq (hD : D.IsShaped) (upper : Bool) {F : ℝ → ℝ} {top : ℝ}
    (hF : F '' Icc (91 / 100) 1 = Icc (91 / 200) top) {f ν : Fin N.edges → ℝ → ℝ × ℝ × ℝ}
    (hlow : ∀ j, ∀ σ, σ ∈ Icc (0 : ℝ) 1 →
      (∀ b i, N.attach (j, b) = .inl i → endLevel D (j, b) (edgeTime D j σ) < 91 / 100) →
      f j σ = downMap upper (resolvedEdge D C η j (edgeTime D j σ)) ∧
        SameFrame (downLin (deriv (fun σ => resolvedEdge D C η j (edgeTime D j σ)) σ))
          (downLin (resolvedFraming D η j (edgeTime D j σ))) (deriv (f j) σ) (ν j σ))
    (hhigh : ∀ j b i σ, σ ∈ Icc (0 : ℝ) 1 → N.attach (j, b) = .inl i →
      91 / 100 ≤ endLevel D (j, b) (edgeTime D j σ) →
      f j σ = laneCurve upper w i (F (endLevel D (j, b) (edgeTime D j σ))) ∧
        SameFrame (outward (N.freeEnd i).2 •
            deriv (laneCurve upper w i) (F (endLevel D (j, b) (edgeTime D j σ))))
          (1, 0, 0) (deriv (f j) σ) (ν j σ)) :
    (⋃ i, framedSet (Icc 0 1) (fun s => downMap upper (D.loop i s))
      (fun s => downLin (deriv (D.loop i) s)) fun s => downLin (D.loopFraming i s)) ∪
      (⋃ j, framedSet (Icc 0 1) (f j) (deriv (f j)) (ν j)) =
    lowPoints D C η upper ∪ ⋃ i, lanePoints upper w i (Icc (91 / 200) top) := by
  rw [lowPoints, union_assoc]
  congr 1
  ext z
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro ⟨j, σ, hσ, hz, hfr⟩
    by_cases hl : ∀ b i, N.attach (j, b) = .inl i →
        endLevel D (j, b) (edgeTime D j σ) < 91 / 100
    · obtain ⟨e1, e2⟩ := hlow j σ hσ hl
      exact Or.inl ⟨j, σ, ⟨hσ, hl⟩, hz.trans e1, e2.trans hfr⟩
    · push Not at hl
      obtain ⟨b, i, hx, ht⟩ := hl
      obtain ⟨e1, e2⟩ := hhigh j b i σ hσ hx ht
      exact Or.inr ⟨i, _, hF ▸ mem_image_of_mem F ⟨ht, (endLevel_range hD hx).1 σ hσ⟩,
        hz.trans e1, e2.trans hfr⟩
  · rintro (⟨j, σ, ⟨hσ, hl⟩, hz, hfr⟩ | ⟨i, u, hu, hz, hfr⟩)
    · obtain ⟨e1, e2⟩ := hlow j σ hσ hl
      exact ⟨j, σ, hσ, hz.trans e1.symm, e2.symm.trans hfr⟩
    · rw [← hF] at hu
      obtain ⟨t, ht, rfl⟩ := hu
      rcases hfe : N.freeEnd i with ⟨j, b⟩
      have hx : N.attach (j, b) = .inl i := (N.attach_eq_inl _ i).2 hfe
      obtain ⟨σ, hσ, he⟩ := (endLevel_range hD hx).2 t ⟨by linarith [ht.1], ht.2⟩
      obtain ⟨e1, e2⟩ := hhigh j b i σ hσ hx (he ▸ ht.1)
      rw [he] at e1 e2
      exact ⟨j, σ, hσ, hz.trans e1.symm, e2.symm.trans hfr⟩

variable (h : Fits D C η δ r)
include h

omit h [NeZero n] in
/-- Over the levels of the lanes the track of the last stage is the lane. -/
theorem stage₃_track (upper : Bool) (i : Fin N.ends) {t : ℝ} (ht : 9 / 10 ≤ t) :
    (stage₃ D η w upper).track i t = laneTrack upper w i (laneTime t) := by
  simp [stage₃, stagePlacement, laneTrack,
    smoothStep_of_ge (show (6 / 10 : ℝ) < 7 / 10 by norm_num) (by linarith : (7 / 10 : ℝ) ≤ t),
    smoothStep_of_ge (show (8 / 10 : ℝ) < 9 / 10 by norm_num) ht]

omit h [NeZero n] in
/-- The last stage below the lanes. -/
theorem stage₃_space (upper : Bool) {p : ℝ × ℝ × ℝ} (hp : p.2.2 < 92 / 100) :
    (stage₃ D η w upper).space =ᶠ[𝓝 p] downMap upper := by
  filter_upwards [continuous_snd.snd.continuousAt.eventually (eventually_lt_nhds hp)] with q hq
  simp only [Placement.space, stage₃, stagePlacement, downMap, finalHeight,
    smoothStep_of_le (show (92 / 100 : ℝ) < 98 / 100 by norm_num) hq.le]
  ring_nf

/-- Below the lanes the map on vectors of the last stage is that of going down. -/
theorem stage₃_spaceDeriv (upper : Bool) (hw : StrictMono w) (hw' : ∀ i, w i ∈ Ioo (0 : ℝ) 1)
    {p : ℝ × ℝ × ℝ} (hp : p.2.2 < 92 / 100) :
    (stage₃ D η w upper).spaceDeriv p = downLin :=
  (Placement.hasFDerivAt_space (isAdmissible_stage h hw hw' upper).2.2.2 p).unique
    ((hasFDerivAt_downMap upper p).congr_of_eventuallyEq (stage₃_space upper hp))

/-- Below the lanes the ribbons of the last stage are those going down. -/
theorem stage₃_movedEdge_low (upper : Bool) (hw : StrictMono w) (hw' : ∀ i, w i ∈ Ioo (0 : ℝ) 1)
    (j : Fin N.edges) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hl : ∀ b i, N.attach (j, b) = .inl i → endLevel D (j, b) (edgeTime D j σ) < 91 / 100) :
    ((stage₃ D η w upper).movedEdge D η C j =ᶠ[𝓝 σ]
        fun τ => downMap upper (resolvedEdge D C η j (edgeTime D j τ))) ∧
      (stage₃ D η w upper).movedFraming D η C j σ =
        downLin (resolvedFraming D η j (edgeTime D j σ)) := by
  set P := stage₃ D η w upper
  have hlev : (resolvedEdge D C η j (edgeTime D j σ)).2.2 < 92 / 100 := by
    rcases Placement.movedEdge_cases h j hσ with ⟨b, i, hx, hu, -⟩ | ⟨hz, -⟩
    · have e := (h.resolvedEdge_intoTime (j, b)
        (show intoTime b (edgeTime D j σ) < 2 * η by linarith [hu.2, h.pos])).1
      rw [intoTime_intoTime] at e
      rw [e, endPiece_of_inl D C η hx]
      show 1 / 2 + _ * _ < _
      have := hl b i hx
      rw [endLevel] at this
      linarith
    · linarith
  have hsh : ∀ b, ∀ᶠ τ in 𝓝 σ, P.shift D η (j, b) (edgeTime D j τ) = 0 ∧
      P.frameShift D (j, b) (edgeTime D j τ) = 0 := fun b => by
    cases hx : N.attach (j, b) with
    | inl i =>
      have hc : Continuous fun τ => endLevel D (j, b) (edgeTime D j τ) := by
        unfold endLevel intoTime edgeTime
        fun_prop
      filter_upwards [hc.continuousAt.eventually (eventually_lt_nhds (hl b i hx))] with τ hτ
      have hz : laneTime (endLevel D (j, b) (edgeTime D j τ)) ≤ 0 := by
        rw [laneTime, finalHeight,
          smoothStep_of_le (show (92 / 100 : ℝ) < 98 / 100 by norm_num) (by linarith)]
        linarith
      have hw₀ := (h.away_neg hx).ne
      rw [← (N.attach_eq_inl _ i).1 hx] at hw₀
      unfold Placement.shift Placement.frameShift
      rw [hx]
      refine ⟨?_, by simp [P, stage₃, stagePlacement]⟩
      simp only [P, stage₃, stagePlacement, collarTrack_eq D η i _ hw₀,
        smoothStep_of_le (show (1 / 9 : ℝ) < 2 / 9 by norm_num) (hz.trans (by norm_num)),
        smoothStep_of_le (show (4 / 9 : ℝ) < 5 / 9 by norm_num) (hz.trans (by norm_num)),
        smoothStep_of_le (show (7 / 9 : ℝ) < 8 / 9 by norm_num) (hz.trans (by norm_num))]
      ext <;> simp
      ring
    | inr c =>
      exact Eventually.of_forall fun τ => by
        unfold Placement.shift Placement.frameShift; rw [hx]; exact ⟨rfl, rfl⟩
  have hcont : Continuous fun τ => resolvedEdge D C η j (edgeTime D j τ) :=
    (h.contDiff_resolvedEdge j).1.continuous.comp (by unfold edgeTime; fun_prop)
  refine ⟨?_, ?_⟩
  · filter_upwards [hsh false, hsh true,
      hcont.continuousAt.eventually (stage₃_space (D := D) (η := η) (w := w) upper hlev)]
      with τ h0 h1 h2
    rw [Placement.movedEdge, h0.1, h1.1, add_zero, add_zero]
    exact h2
  · simp [Placement.movedFraming, (hsh false).self_of_nhds.2, (hsh true).self_of_nhds.2,
      P, stage₃_spaceDeriv h upper hw hw' hlev]

omit h in
/-- The final change of levels maps the upper levels onto those of the lanes. -/
theorem image_finalHeight : finalHeight '' Icc (91 / 100) 1 = Icc (91 / 200) 1 := by
  have hm : StrictMono finalHeight := strictMono_of_deriv_pos finalHeight_smooth.2
  have e0 : finalHeight (91 / 100) = 91 / 200 := by
    rw [finalHeight, smoothStep_of_le (by norm_num) (by norm_num : (91 / 100 : ℝ) ≤ 92 / 100)]
    norm_num
  have e1 : finalHeight 1 = 1 := by
    rw [finalHeight, smoothStep_of_ge (by norm_num) (by norm_num : (98 / 100 : ℝ) ≤ 1)]
    norm_num
  rw [finalHeight_smooth.1.continuous.continuousOn.image_Icc_of_monotoneOn (by norm_num)
    (hm.monotone.monotoneOn _), e0, e1]

/-- **The framed points of a part in the last stage**: those below the lanes and those of the
world lines. -/
theorem movedPoints_stage₃ (upper : Bool) (hw : StrictMono w) (hw' : ∀ i, w i ∈ Ioo (0 : ℝ) 1) :
    (⋃ i, framedSet (Icc 0 1) (fun s => (stage₃ D η w upper).space (D.loop i s))
        (deriv fun s => (stage₃ D η w upper).space (D.loop i s))
        fun s => (stage₃ D η w upper).spaceDeriv (D.loop i s) (D.loopFraming i s)) ∪
      (⋃ j, framedSet (Icc 0 1) ((stage₃ D η w upper).movedEdge D η C j)
        (deriv ((stage₃ D η w upper).movedEdge D η C j))
        ((stage₃ D η w upper).movedFraming D η C j)) =
    lowPoints D C η upper ∪ ⋃ i, lanePoints upper w i (Icc (91 / 200) 1) := by
  set P := stage₃ D η w upper with hP
  rw [← iUnion_framedSet_eq (f := fun j => P.movedEdge D η C j)
    (ν := fun j => P.movedFraming D η C j) h.good.toIsShaped upper image_finalHeight
    (fun j σ hσ hl => ?_) fun j b i σ _ hx ht => ?_]
  · congr 1
    refine iUnion_congr fun i => Set.ext fun z => ?_
    have hz : ∀ s ∈ Icc (0 : ℝ) 1, P.space (D.loop i s) = downMap upper (D.loop i s) ∧
        deriv (fun s => P.space (D.loop i s)) s = downLin (deriv (D.loop i) s) ∧
        P.spaceDeriv (D.loop i s) = downLin := fun s hs => by
      have hlev : (D.loop i s).2.2 < 92 / 100 := by
        have := h.good.placed.loop_below i s hs
        simp only [Drawing.reading] at this
        linarith
      have he := stage₃_space (D := D) (η := η) (w := w) upper hlev
      refine ⟨he.self_of_nhds, ?_, stage₃_spaceDeriv h upper hw hw' hlev⟩
      show deriv (P.space ∘ D.loop i) s = _
      rw [(show P.space ∘ D.loop i =ᶠ[𝓝 s] downMap upper ∘ D.loop i from
        he.comp_tendsto (h.good.loop_contDiff i).continuous.continuousAt).deriv_eq]
      exact ((hasFDerivAt_downMap upper _).comp_hasDerivAt s
        (((h.good.loop_contDiff i).differentiable (by simp)) s).hasDerivAt).deriv
    refine exists_congr fun s => and_congr_right fun hs => ?_
    obtain ⟨e1, e2, e3⟩ := hz s hs
    simp only [e1, e2, e3]
  · obtain ⟨e1, e2⟩ := stage₃_movedEdge_low h upper hw hw' j hσ hl
    refine ⟨e1.self_of_nhds, ?_⟩
    rw [show deriv (P.movedEdge D η C j) σ = _ from e1.deriv_eq, e2]
    have ht : ContDiff ℝ ∞ (edgeTime D j) := by unfold edgeTime; fun_prop
    have hd := ((hasFDerivAt_downMap upper _).comp_hasDerivAt σ
      (((h.contDiff_resolvedEdge j).1.comp ht).differentiable (by simp) σ).hasDerivAt).deriv
    rw [show deriv (fun τ => downMap upper (resolvedEdge D C η j (edgeTime D j τ))) σ = _ from hd]
    exact SameFrame.refl _ _
  · have hP' := (isAdmissible_stage h hw hw' upper).2.2.2
    have hcont : Continuous fun τ => endLevel D (j, b) (edgeTime D j τ) := by
      unfold endLevel intoTime edgeTime
      fun_prop
    have hneg : ∀ τ, 9 / 10 < endLevel D (j, b) (edgeTime D j τ) →
        intoTime b (edgeTime D j τ) ≤ 0 := fun τ hτ => by
      by_contra hu
      rw [endLevel] at hτ
      nlinarith [h.away_neg hx]
    have he : ∀ τ, 9 / 10 < endLevel D (j, b) (edgeTime D j τ) →
        P.movedEdge D η C j τ =
          laneCurve upper w i (finalHeight (endLevel D (j, b) (edgeTime D j τ))) := fun τ hτ => by
      rw [(Placement.movedEdge_collar h hP' hx (hneg τ hτ)).1, stage₃_track upper i hτ.le]
      rfl
    obtain ⟨κ, hκ, hd⟩ := hasDerivAt_endLevel h.good.toIsShaped hx σ
    have hfe : (N.freeEnd i).2 = b := by rw [(N.attach_eq_inl _ i).1 hx]
    refine ⟨he σ (by linarith), ?_⟩
    rw [(Placement.movedEdge_collar h hP' hx (hneg σ (by linarith))).2]
    have hd' := ((finalHeight_smooth.1.differentiable (by simp)) _).hasDerivAt.comp σ hd
    refine sameFrame_laneCurve upper w i
      (l := fun τ => finalHeight (endLevel D (j, b) (edgeTime D j τ))) ?_
      (show HasDerivAt _ (deriv finalHeight (endLevel D (j, b) (edgeTime D j σ)) * κ *
        outward (N.freeEnd i).2) σ by rw [hfe, mul_assoc]; exact hd')
      (mul_pos (finalHeight_smooth.2 _) hκ) ?_
    · filter_upwards [hcont.continuousAt.eventually
        (eventually_gt_nhds (show 9 / 10 < endLevel D (j, b) (edgeTime D j σ) by linarith))]
        with τ hτ using he τ hτ
    · obtain ⟨r₀, hr₀, er⟩ := h.good.placed.end_framing i
      rw [(N.attach_eq_inl _ i).1 hx] at er
      simp only [stage₃, stagePlacement, sub_self, zero_mul, add_zero, one_mul]
      exact collarFraming_pos (by rw [er]; exact hr₀) _

/-- **The framed points of a resolved drawing that has gone down.** -/
theorem image_resolvedPoints (upper : Bool) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        (downMap upper z.1, downLin z.2.1, downLin z.2.2)) '' resolvedPoints D C η =
      lowPoints D C η upper ∪ ⋃ i, lanePoints upper w i (Icc (91 / 200) (1 / 2)) := by
  rw [resolvedPoints, image_union, image_iUnion, image_iUnion]
  simp only [image_framedSet]
  have hF : (fun t : ℝ => t / 2) '' Icc (91 / 100) 1 = Icc (91 / 200) (1 / 2) := by
    rw [show (fun t : ℝ => t / 2) = fun t => 1 / 2 * t + 0 by funext t; ring,
      Set.image_affine_Icc' (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  have hd : ∀ j σ, deriv (fun τ => downMap upper (resolvedEdge D C η j (edgeTime D j τ))) σ =
      downLin (deriv (fun τ => resolvedEdge D C η j (edgeTime D j τ)) σ) := fun j σ => by
    have ht : ContDiff ℝ ∞ (edgeTime D j) := by unfold edgeTime; fun_prop
    exact ((hasFDerivAt_downMap upper _).comp_hasDerivAt σ
      (((h.contDiff_resolvedEdge j).1.comp ht).differentiable (by simp) σ).hasDerivAt).deriv
  rw [← iUnion_framedSet_eq (w := w) h.good.toIsShaped upper hF
    (f := fun j τ => downMap upper (resolvedEdge D C η j (edgeTime D j τ)))
    (ν := fun j τ => downLin (resolvedFraming D η j (edgeTime D j τ)))
    (fun j σ _ _ => ⟨rfl, by rw [hd]; exact SameFrame.refl _ _⟩) fun j b i σ hσ hx ht => ?_]
  · simp only [fun j => funext (hd j)]
  have hw₀ := h.away_neg hx
  have hcont : Continuous fun τ => endLevel D (j, b) (edgeTime D j τ) := by
    unfold endLevel intoTime edgeTime
    fun_prop
  have hlt : ∀ τ, 9 / 10 < endLevel D (j, b) (edgeTime D j τ) →
      intoTime b (edgeTime D j τ) < 2 * η := fun τ hτ => by
    by_contra hu
    rw [endLevel] at hτ
    nlinarith [h.pos]
  have hfe := (N.attach_eq_inl _ i).1 hx
  have he : ∀ τ, 9 / 10 < endLevel D (j, b) (edgeTime D j τ) →
      endLevel D (j, b) (edgeTime D j τ) < 11 / 10 →
      downMap upper (resolvedEdge D C η j (edgeTime D j τ)) =
        laneCurve upper w i (endLevel D (j, b) (edgeTime D j τ) / 2) := fun τ hτ hτ' => by
    have e := (h.resolvedEdge_intoTime (j, b) (hlt τ hτ)).1
    rw [intoTime_intoTime] at e
    have := collarPoint_eq_collarTrack D η i (by rw [hfe]; exact hw₀.ne)
      (intoTime b (edgeTime D j τ))
    rw [hfe] at this
    rw [e, endPiece_of_inl D C η hx, this, laneCurve_of_le upper w i (by linarith),
      collarTrack_eq D η i _ (by rw [hfe]; exact hw₀.ne)]
    show downMap upper (_, _, endLevel D (j, b) (edgeTime D j τ)) = _
    simp only [downMap, endLevel,
      smoothStep_of_ge (show (6 / 10 : ℝ) < 7 / 10 by norm_num)
        (show (7 / 10 : ℝ) ≤ 1 / 2 + intoTime b (edgeTime D j τ) * (D.away (j, b)).2.2 by
          rw [endLevel] at hτ; linarith),
      smoothStep_of_ge (show (8 / 10 : ℝ) < 9 / 10 by norm_num)
        (show (9 / 10 : ℝ) ≤ 1 / 2 + intoTime b (edgeTime D j τ) * (D.away (j, b)).2.2 by
          rw [endLevel] at hτ; linarith)]
    ring_nf
  have h11 : endLevel D (j, b) (edgeTime D j σ) < 11 / 10 :=
    ((endLevel_range h.good.toIsShaped hx).1 σ hσ).trans_lt (by norm_num)
  obtain ⟨κ, hκ, hdl⟩ := hasDerivAt_endLevel h.good.toIsShaped hx σ
  refine ⟨he σ (by linarith) h11, ?_⟩
  have hf : ∀ c : ℝ, downLin ((c, 0, 0) : ℝ × ℝ × ℝ) = (c, 0, 0) := fun c => by simp [downLin]
  have e2 := (h.resolvedEdge_intoTime (j, b) (hlt σ (by linarith))).2
  rw [intoTime_intoTime] at e2
  obtain ⟨r₀, hr₀, er⟩ := h.good.placed.end_framing i
  rw [hfe] at er
  simp only [e2, endPieceFraming_of_inl D hx, collarFraming, hf]
  have hb : (N.freeEnd i).2 = b := by rw [hfe]
  refine sameFrame_laneCurve upper w i
    (l := fun τ => endLevel D (j, b) (edgeTime D j τ) / 2) (a := κ / 2) ?_ ?_
    (half_pos hκ) ?_
  · filter_upwards [hcont.continuousAt.eventually
      (eventually_gt_nhds (show 9 / 10 < endLevel D (j, b) (edgeTime D j σ) by linarith)),
      hcont.continuousAt.eventually (eventually_lt_nhds h11)] with τ hτ hτ' using he τ hτ hτ'
  · rw [hb, show κ / 2 * outward b = κ * outward b / 2 by ring]
    exact hdl.div_const 2
  · exact collarFraming_pos (w := D.away (j, b)) (by rw [er]; exact hr₀) _

omit h

/-- The union over the ribbons or coupons of two graphs. -/
theorem iUnion_addCases {α : Type*} {a b : ℕ} (f : Fin a → Set α) (g : Fin b → Set α) :
    (⋃ x, Fin.addCases (motive := fun _ => Set α) f g x) = (⋃ i, f i) ∪ ⋃ j, g j := by
  ext z
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨x, hx⟩
    induction x using Fin.addCases with
    | left i => exact Or.inl ⟨i, by simpa using hx⟩
    | right j => exact Or.inr ⟨j, by simpa using hx⟩
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · exact ⟨Fin.castAdd b i, by simpa using hi⟩
    · exact ⟨Fin.natAdd a j, by simpa using hj⟩

/-- The range over the ribbons or coupons of two graphs. -/
theorem range_addCases {α : Type*} {a b : ℕ} (f : Fin a → α) (g : Fin b → α) :
    range (Fin.addCases (motive := fun _ => α) f g) = range f ∪ range g := by
  rw [← iUnion_singleton_eq_range, ← iUnion_singleton_eq_range, ← iUnion_singleton_eq_range,
    ← iUnion_addCases]
  refine iUnion_congr fun x => ?_
  induction x using Fin.addCases <;> simp

/-- Two equal constants over the ribbons of two graphs. -/
theorem addCases_const {α : Type*} (y : α) {a b : ℕ} (x : Fin (a + b)) :
    Fin.addCases (motive := fun _ => α) (fun _ => y) (fun _ => y) x = y := by
  induction x using Fin.addCases <;> simp

variable {R : Type u} [CommRing R] (v : Rˣ)

omit [NeZero n] in
/-- The ribbons of a diagram in the one colour, all directed with their parameters. -/
theorem strandFigure_of_shape {A B : Boundary (VectorCat R n v)} (T : Diagram A B)
    {Γ : RibbonGraphB} {col : Γ.Colouring (VectorCat R n v)}
    {γ ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ} {κ : Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hT : T.shape = Shape.mk Γ col γ ν κ) (hdir : ∀ x, Γ.dir x = true)
    (hcol : ∀ x, col.ribbon x = colour v) :
    T.figure.1 = (fun z => (z.1, z.2.1, z.2.2, colour v)) ''
      ⋃ x, framedSet (Icc 0 1) (γ x) (deriv (γ x)) (ν x) := by
  rw [← T.ofShape_eq _ hT]
  ext ⟨p, τ, μ, X⟩
  constructor
  · rintro ⟨(x : Fin Γ.ribbons), s, hs, a, ha, b, hb, c, he⟩
    simp only [Diagram.ofShape, Shape.graph, Shape.strand, Shape.framing, Shape.colouring,
      hdir, hcol, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact ⟨(γ x s, a • deriv (γ x) s, b • ν x s + c • deriv (γ x) s),
      mem_iUnion.2 ⟨x, s, hs, rfl, a, b, c, ha, hb, rfl, rfl⟩, by simp [outward]⟩
  · rintro ⟨⟨q, τ', μ'⟩, hz, he⟩
    obtain ⟨x, s, hs, hq, a, b, c, ha, hb, hτ, hμ⟩ := mem_iUnion.1 hz
    simp only [Prod.mk.injEq] at he hq hτ hμ
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    subst hq hτ hμ
    exact ⟨x, s, hs, a, ha, b, hb, c, by
      simp [Diagram.ofShape, Shape.graph, Shape.colouring, Shape.strand, Shape.framing, Shape.mk,
        hdir, hcol, outward]⟩

omit [NeZero n] in
/-- The lanes of both parts, those of the lower first. -/
def stackLanes {w' : Fin N'.ends → ℝ} (hw : StrictMono w) (hw' : StrictMono w')
    (hm : ∀ i, w i ∈ Ioo (0 : ℝ) 1) (hm' : ∀ k, w' k ∈ Ioo (0 : ℝ) 1)
    (hne : ∀ i k, w i ≠ w' k) : Lanes (N'.ends + N.ends) where
  pos := Fin.append (laneTrack false w') (laneTrack true w)
  contDiff_pos x := by
    induction x using Fin.addCases <;> simp [contDiff_laneTrack]
  pos_mem x t := by
    have key : ∀ {K : Net n} (upper : Bool) (u : Fin K.ends → ℝ) (i : Fin K.ends),
        u i ∈ Ioo (0 : ℝ) 1 → laneTrack upper u i t ∈ openSquare := by
      intro K upper u i hu
      have h1 := smoothStep_mem_Icc (1 / 9) (2 / 9) t
      have h7 := smoothStep_mem_Icc (7 / 9) (8 / 9) t
      have hs := slot_mem K.ends i
      refine ⟨?_, MovingPoints.combo_mem_Ioo ?_ hu (smoothStep_nonneg _ _ _)
        (smoothStep_le_one _ _ _)⟩ <;>
      cases upper <;> simp [laneTrack, sideSign, sideShift] <;> constructor <;>
        linarith [h1.1, h1.2, h7.1, h7.2, hs.1, hs.2]
    induction x using Fin.addCases with
    | left k => simpa using key false w' k (hm' k)
    | right i => simpa using key true w i (hm i)
  pos_injective x y t he := by
    have same : ∀ {K : Net n} (upper : Bool) {u : Fin K.ends → ℝ}, StrictMono u →
        ∀ i k, laneTrack upper u i t = laneTrack upper u k t → i = k := by
      intro K upper u hu i k he
      have hinj : Function.Injective fun i => (laneTrack upper u i t).2 := by
        refine StrictMono.injective fun a b hab => ?_
        have h1 := strictMono_slot K.ends hab
        have h2 := hu hab
        simp only [laneTrack]
        rcases (smoothStep_nonneg (4 / 9) (5 / 9) t).eq_or_lt with h0 | h0
        · rw [← h0]; linarith
        · nlinarith [smoothStep_le_one (4 / 9) (5 / 9) t, mul_pos h0 (sub_pos.2 h2)]
      exact hinj (congrArg Prod.snd he)
    have cross : ∀ k i, laneTrack false w' k t ≠ laneTrack true w i t := by
      intro k i he
      simp only [laneTrack, sideSign, sideShift, Bool.false_eq_true, if_false, if_true,
        Prod.mk.injEq] at he
      have hs := slot_mem N.ends i
      have hs' := slot_mem N'.ends k
      rcases le_or_gt t (4 / 9) with h4 | h4
      · rw [smoothStep_of_le (show (4 / 9 : ℝ) < 5 / 9 by norm_num) h4] at he
        linarith [he.2, hs.1, hs'.2]
      rcases le_or_gt (5 / 9) t with h5 | h5
      · rw [smoothStep_of_ge (show (4 / 9 : ℝ) < 5 / 9 by norm_num) h5] at he
        exact hne i k (by linarith [he.2])
      rw [smoothStep_of_ge (show (1 / 9 : ℝ) < 2 / 9 by norm_num) (by linarith),
        smoothStep_of_le (show (7 / 9 : ℝ) < 8 / 9 by norm_num) (by linarith)] at he
      linarith [he.1]
    induction x using Fin.addCases with
    | left i =>
      induction y using Fin.addCases with
      | left k => simp only [Fin.append_left] at he; rw [same false hw' i k he]
      | right k => simp only [Fin.append_left, Fin.append_right] at he; exact (cross i k he).elim
    | right i =>
      induction y using Fin.addCases with
      | left k =>
        simp only [Fin.append_left, Fin.append_right] at he
        exact (cross k i he.symm).elim
      | right k => simp only [Fin.append_right] at he; rw [same true hw i k he]
  const_near := ⟨1 / 9, by norm_num, fun x t => by
    induction x using Fin.addCases <;>
    refine ⟨fun ht => ?_, fun ht => ?_⟩ <;>
    simp only [Fin.append_left, Fin.append_right, laneTrack]
    all_goals
      first
      | simp only [smoothStep_of_le (show (1 / 9 : ℝ) < 2 / 9 by norm_num) ht,
          smoothStep_of_le (show (4 / 9 : ℝ) < 5 / 9 by norm_num) (ht.trans (by norm_num)),
          smoothStep_of_le (show (7 / 9 : ℝ) < 8 / 9 by norm_num) (ht.trans (by norm_num)),
          smoothStep_of_le (show (1 / 9 : ℝ) < 2 / 9 by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 9),
          smoothStep_of_le (show (4 / 9 : ℝ) < 5 / 9 by norm_num) (by norm_num : (0 : ℝ) ≤ 4 / 9),
          smoothStep_of_le (show (7 / 9 : ℝ) < 8 / 9 by norm_num) (by norm_num : (0 : ℝ) ≤ 7 / 9)]
      | simp only [smoothStep_of_ge (show (1 / 9 : ℝ) < 2 / 9 by norm_num)
            (by linarith : (2 / 9 : ℝ) ≤ t),
          smoothStep_of_ge (show (4 / 9 : ℝ) < 5 / 9 by norm_num) (by linarith : (5 / 9 : ℝ) ≤ t),
          smoothStep_of_ge (show (7 / 9 : ℝ) < 8 / 9 by norm_num) (by linarith : (8 / 9 : ℝ) ≤ t),
          smoothStep_of_ge (show (1 / 9 : ℝ) < 2 / 9 by norm_num) (by norm_num : (2 / 9 : ℝ) ≤ 1),
          smoothStep_of_ge (show (4 / 9 : ℝ) < 5 / 9 by norm_num) (by norm_num : (5 / 9 : ℝ) ≤ 1),
          smoothStep_of_ge (show (7 / 9 : ℝ) < 8 / 9 by norm_num) (by norm_num : (8 / 9 : ℝ) ≤ 1)]⟩
  fst_zero x := by
    induction x using Fin.addCases <;>
      simp (disch := norm_num) [laneTrack, smoothStep_of_le]
  fst_one x := by
    induction x using Fin.addCases <;>
      simp (disch := norm_num) [laneTrack, smoothStep_of_ge]

/-- The letters of the end points of both parts, those of the lower first. -/
def stackLetters (N N' : Net n) : Fin (N'.ends + N.ends) → Bool :=
  Fin.append (fun k => !(N'.freeEnd k).2) fun i => !(N.freeEnd i).2

omit [NeZero n] in
/-- The framed points of a world line over a union of levels. -/
theorem lanePoints_union (upper : Bool) (w : Fin N.ends → ℝ) (i : Fin N.ends) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    lanePoints upper w i (Icc a c) =
      lanePoints upper w i (Icc a b) ∪ lanePoints upper w i (Icc b c) := by
  rw [← Icc_union_Icc_eq_Icc hab hbc]
  ext z
  simp [lanePoints, framedSet, or_and_right, exists_or]

omit [NeZero n] in
/-- The lanes of one part, squeezed into the upper half of the levels, are its world lines. -/
theorem squeeze_lane (upper : Bool) (w : Fin N.ends → ℝ) (i : Fin N.ends) :
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) | ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ),
      ∃ b > (0 : ℝ), ∃ c : ℝ, z =
        (squeeze true ((laneTrack upper w i s).1, (laneTrack upper w i s).2, s),
          squeezeL ((a * outward (N.freeEnd i).2) •
            ((deriv (laneTrack upper w i) s).1, (deriv (laneTrack upper w i) s).2, (1 : ℝ))),
          squeezeL (b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c •
            ((deriv (laneTrack upper w i) s).1, (deriv (laneTrack upper w i) s).2, (1 : ℝ))))} =
      lanePoints upper w i (Icc (1 / 2) 1) := by
  have hd : ∀ h, deriv (laneCurve upper w i) h =
      (2 * (deriv (laneTrack upper w i) (2 * h - 1)).1,
        2 * (deriv (laneTrack upper w i) (2 * h - 1)).2, 1) := fun h => by
    have h1 := (((contDiff_laneTrack upper w i).differentiable (by simp)) (2 * h - 1)).hasDerivAt
    have h2 : HasDerivAt (fun h : ℝ => 2 * h - 1) 2 h := by
      simpa using ((hasDerivAt_id h).const_mul 2).sub_const 1
    have h3 := h1.scomp h h2
    have h5 : HasDerivAt (fun h => (laneTrack upper w i (2 * h - 1)).1)
        (2 * (deriv (laneTrack upper w i) (2 * h - 1)).1) h := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt h h3
    have h6 : HasDerivAt (fun h => (laneTrack upper w i (2 * h - 1)).2)
        (2 * (deriv (laneTrack upper w i) (2 * h - 1)).2) h := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt h h3
    exact (h5.prodMk (h6.prodMk (hasDerivAt_id h))).deriv
  have hsq : ∀ s : ℝ, 2 * ((level true + s) / 2) - 1 = s := fun s => by simp [level]; ring
  ext ⟨p, τ, μ⟩
  constructor
  · rintro ⟨s, hs, a, ha, b, hb, c, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    refine ⟨(level true + s) / 2, ⟨by simp [level]; linarith [hs.1], by
      simp [level]; linarith [hs.2]⟩, by simp [laneCurve, squeeze, hsq], a / 2, b,
      c / 2 * outward (N.freeEnd i).2, half_pos ha, hb, ?_, ?_⟩ <;>
    · simp only [hd, hsq]
      cases (N.freeEnd i).2 <;> ext <;> simp [squeezeL_apply, outward] <;> ring
  · rintro ⟨u, hu, hp, a, b, c, ha, hb, hτ, hμ⟩
    simp only at hp hτ hμ
    subst hp hτ hμ
    refine ⟨2 * u - 1, ⟨by linarith [hu.1], by linarith [hu.2]⟩, 2 * a, by linarith, b, hb,
      2 * c * outward (N.freeEnd i).2, ?_⟩
    simp only [hd, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · simp [laneCurve, squeeze, level]
    all_goals
      cases (N.freeEnd i).2 <;> ext <;> simp [squeezeL_apply, outward] <;> ring

omit [NeZero n] in
/-- The squeezed lanes of both parts. -/
theorem figure_stackLanes {w' : Fin N'.ends → ℝ} (hw : StrictMono w) (hw' : StrictMono w')
    (hm : ∀ i, w i ∈ Ioo (0 : ℝ) 1) (hm' : ∀ k, w' k ∈ Ioo (0 : ℝ) 1)
    (hne : ∀ i k, w i ≠ w' k) :
    ((strandTracks v (stackLanes hw hw' hm hm' hne) (stackLetters N N')).figure.map
        (squeeze true)).1 =
      (fun z => (z.1, z.2.1, z.2.2, colour (R := R) (n := n) v)) ''
        ((⋃ i, lanePoints true w i (Icc (1 / 2) 1)) ∪
          ⋃ k, lanePoints false w' k (Icc (1 / 2) 1)) := by
  simp only [← squeeze_lane]
  ext ⟨p, τ, μ, X⟩
  constructor
  · rintro ⟨z', ⟨x, s, hs, a, ha, b, hb, c, rfl⟩, he⟩
    simp only [fderiv_squeeze, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    set W := strandTracks (R := R) (n := n) v (stackLanes hw hw' hm hm' hne) (stackLetters N N')
    refine ⟨(squeeze true (W.curve x s), squeezeL ((a * outward (W.dir x)) • W.velocity x s),
      squeezeL (b • W.normal x s + c • W.velocity x s)), ?_, rfl⟩
    induction x using Fin.addCases with
    | left k =>
      exact Or.inr (mem_iUnion.2 ⟨k, s, hs, a, ha, b, hb, c, by
        simp [W, MovingPoints.curve, MovingPoints.velocity, MovingPoints.normal, Lanes.tracks,
          stackLanes, stackLetters]⟩)
    | right i =>
      exact Or.inl (mem_iUnion.2 ⟨i, s, hs, a, ha, b, hb, c, by
        simp [W, MovingPoints.curve, MovingPoints.velocity, MovingPoints.normal, Lanes.tracks,
          stackLanes, stackLetters]⟩)
  · rintro ⟨z', hz, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    rcases hz with hz | hz <;> obtain ⟨i, s, hs, a, ha, b, hb, c, rfl⟩ := mem_iUnion.1 hz
    · exact ⟨_, ⟨Fin.natAdd _ i, s, hs, a, ha, b, hb, c, rfl⟩, by
        simp [fderiv_squeeze, MovingPoints.curve, MovingPoints.velocity, MovingPoints.normal,
          Lanes.tracks, stackLanes, stackLetters]⟩
    · exact ⟨_, ⟨Fin.castAdd _ i, s, hs, a, ha, b, hb, c, rfl⟩, by
        simp [fderiv_squeeze, MovingPoints.curve, MovingPoints.velocity, MovingPoints.normal,
          Lanes.tracks, stackLanes, stackLetters]⟩

omit [NeZero n] in
/-- A resolved diagram squeezed into its place in the stack. -/
theorem map_downMap {A B : Boundary (VectorCat R n v)} (T : Diagram A B) (upper : Bool) :
    (T.figure.map (Block.tube fun _ => halfBlock upper)).map (squeeze false) =
      T.figure.map (downMap upper) := by
  rw [Figure.map_map (fun p => (Block.hasFDerivAt_tube_const _ p).differentiableAt)
    ((contDiff_squeeze false).differentiable (by simp)), downMap_eq]

/-- The resolved diagram of a part in the stack. -/
theorem figure_map_downMap {T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N)}
    (hT : T.shape = resolvedShape v D C η) (upper : Bool) :
    T.figure.map (downMap upper) =
      ((fun z => (z.1, z.2.1, z.2.2, colour (R := R) (n := n) v)) ''
          ((fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
            (downMap upper z.1, downLin z.2.1, downLin z.2.2)) '' resolvedPoints D C η),
        range fun c => (unitSquare.domRestrict fun q => downMap upper (resolvedPlaque D C η c q),
          Arrow.mk ((resolvedColouring (R := R) v C).coupon c))) := by
  refine Prod.ext ?_ ?_
  · show _ '' T.figure.1 = _
    rw [strandFigure_eq_resolvedPoints v hT, image_image, image_image]
    simp only [(hasFDerivAt_downMap upper _).fderiv]
  · show _ '' T.figure.2 = _
    rw [← T.ofShape_eq _ hT]
    show _ '' range _ = _
    rw [← range_comp]
    rfl

variable {D' : Drawing N'} {C' : Choice N'} {η' δ' : ℝ} {r' : Fin N'.vertices → ℝ}
  {w' : Fin N'.ends → ℝ}

/-- **The last stage has the entries of the juxtaposition followed by the lanes.** -/
theorem IsStacked.sameEntries_stage₃ (hst : IsStacked D C η w D' C' η' w') (h : Fits D C η δ r)
    (h' : Fits D' C' η' δ' r') {B : Boundary (VectorCat R n v)} (hB : B.IsCentred)
    (hBp : B.pts =
      (stage₃ D η w true).targetPts v ∪ (stage₃ D' η' w' false).targetPts v)
    {T : Diagram (∅ : Boundary (VectorCat R n v)) B}
    (hT : T.shape = Placement.pairShape v (stage₃ D η w true) (stage₃ D' η' w' false)
      D C η D' C' η')
    {T₁ : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N)}
    (hT₁ : T₁.shape = resolvedShape v D C η)
    {T₂ : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N')}
    (hT₂ : T₂.shape = resolvedShape v D' C' η')
    {X Y Z : VectorCat R n v} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : SameEntries f (T₂.presentedVal (VectorCat.isRibbon_twist v) Boundary.isCentred_empty
        (isCentred_topBoundary v N') ⊗ₘ
      T₁.presentedVal (VectorCat.isRibbon_twist v) Boundary.isCentred_empty
        (isCentred_topBoundary v N)))
    (hg : SameEntries g (lanesVal v
      (stackLanes hst.strictMono hst.strictMono' hst.slot_mem hst.slot_mem' hst.slot_ne)
      (stackLetters N N'))) :
    SameEntries (T.presentedVal (VectorCat.isRibbon_twist v) Boundary.isCentred_empty hB)
      (f ≫ g) := by
  have hθ := VectorCat.isRibbon_twist (R := R) (n := n) v
  set M := stackLanes hst.strictMono hst.strictMono' hst.slot_mem hst.slot_mem' hst.slot_ne
  set W := strandTracks (R := R) (n := n) v M (stackLetters N N')
  obtain rfl : B = W.boundary 1 := Boundary.eq_of_pts_eq (by
    have h1 : laneTime 1 = 1 := laneTime_eq (by norm_num)
    rw [hBp]
    simp only [Placement.targetPts, stage₃_track (D := D) (η := η) (w := w) true _
      (by norm_num : (9 / 10 : ℝ) ≤ 1), stage₃_track (D := D') (η := η') (w := w') false _
      (by norm_num : (9 / 10 : ℝ) ≤ 1), h1, MovingPoints.boundary, Lanes.tracks, W]
    rw [union_comm, ← range_addCases]
    refine congrArg range (funext fun x => ?_)
    induction x using Fin.addCases <;> simp [M, stackLanes, stackLetters])
  obtain ⟨H₀, hH₀⟩ := Diagram.exists_isTensor T₂ T₁
  have hc₀ : (topBoundary (R := R) v N').tensor (topBoundary v N) = W.boundary 0 := by
    refine Boundary.eq_of_pts_eq ?_
    simp only [Boundary.tensor, topBoundary, ← range_comp, MovingPoints.boundary, Lanes.tracks, W]
    rw [← range_addCases]
    refine congrArg range (funext fun x => ?_)
    induction x using Fin.addCases <;>
      simp (disch := norm_num) [M, stackLanes, stackLetters, laneTrack, smoothStep_of_le,
        sideShift, Boundary.movePt, Block.lHalf, Block.rHalf, Block.app_rect, Block.lin_rect]
  have he₀ : (∅ : Boundary (VectorCat R n v)).tensor ∅ = ∅ :=
    Boundary.eq_of_pts_eq (by
      show _ '' ∅ ∪ _ '' ∅ = ∅
      simp)
  have htr : ∀ {A A' B B' : Boundary (VectorCat R n v)} (_ : A = A') (_ : B = B')
      (hA : A.IsCentred) (hA' : A'.IsCentred) (hB : B.IsCentred) (hB' : B'.IsCentred)
      (H : Diagram A B), ∃ H' : Diagram A' B', H'.figure = H.figure ∧
        SameEntries (H'.presentedVal hθ hA' hB') (H.presentedVal hθ hA hB) := by
    rintro A _ B _ rfl rfl hA hA' hB hB' H
    exact ⟨H, rfl, SameEntries.refl _⟩
  obtain ⟨H₁, hH₁, hval⟩ := htr he₀ hc₀
    (Boundary.isCentred_empty.tensor Boundary.isCentred_empty) Boundary.isCentred_empty
    ((isCentred_topBoundary v N').tensor (isCentred_topBoundary v N))
    (M.isCentred_tracks_zero _ _) H₀
  have hlow : ∀ {K : Net n} {E : Drawing K} {Q : Choice K} {e d : ℝ} {ρ : Fin K.vertices → ℝ}
      {u : Fin K.ends → ℝ}, Fits E Q e d ρ → ∀ (upper : Bool) (c : Fin K.vertices)
      (q : unitSquare), (stage₃ E e u upper).space (resolvedPlaque E Q e c q) =
        downMap upper (resolvedPlaque E Q e c q) := fun {K E Q e d ρ u} hf upper c q => by
    refine (stage₃_space upper ?_).self_of_nhds
    have := (hf.ball_subset c _ (hf.plaque_mem c q q.2)).2
    linarith
  have hstack : H₁.IsStack W.diagram T := by
    have hH : H₁.figure.map (squeeze false) =
        T₂.figure.map (downMap false) ⊔ T₁.figure.map (downMap true) := by
      rw [hH₁, show H₀.figure = _ from hH₀, Figure.map_sup, ← map_downMap, ← map_downMap]
      rfl
    have hdir : ∀ x, ((resolvedGraph C).sum (resolvedGraph C')).dir x = true :=
      fun x => addCases_const true x
    have hcol : ∀ x, ((resolvedColouring (R := R) v C).sum (resolvedColouring v C')).ribbon x =
        colour v := fun x => addCases_const (colour v) x
    refine ⟨?_, ?_⟩
    · rw [strandFigure_of_shape v T hT hdir hcol, hH, MovingPoints.figure_diagram,
        figure_stackLanes v hst.strictMono hst.strictMono' hst.slot_mem hst.slot_mem' hst.slot_ne,
        Prod.fst_sup, figure_map_downMap v hT₁, figure_map_downMap v hT₂]
      simp only [sup_eq_union]
      rw [← image_union, ← image_union, image_resolvedPoints (w := w') h' false,
        image_resolvedPoints (w := w) h true]
      refine congrArg _ ?_
      have hsplit : ∀ {m l : ℕ} (F G : Fin m → ℝ → ℝ × ℝ × ℝ) (F' G' : Fin l → ℝ → ℝ × ℝ × ℝ),
          (⋃ x, framedSet (Icc 0 1) (Fin.addCases (motive := fun _ => ℝ → ℝ × ℝ × ℝ) F F' x)
            (deriv (Fin.addCases (motive := fun _ => ℝ → ℝ × ℝ × ℝ) F F' x))
            (Fin.addCases (motive := fun _ => ℝ → ℝ × ℝ × ℝ) G G' x)) =
          (⋃ x, framedSet (Icc 0 1) (F x) (deriv (F x)) (G x)) ∪
            ⋃ x, framedSet (Icc 0 1) (F' x) (deriv (F' x)) (G' x) := fun F G F' G' => by
        rw [← iUnion_addCases]
        refine iUnion_congr fun x => ?_
        induction x using Fin.addCases <;> simp
      refine (hsplit _ _ _ _).trans ?_
      simp only [movedShape, Shape.mk, Shape.strand, Shape.framing]
      refine (congrArg₂ (· ∪ ·)
        ((hsplit _ _ _ _).trans (movedPoints_stage₃ h true hst.strictMono hst.slot_mem))
        ((hsplit _ _ _ _).trans (movedPoints_stage₃ h' false hst.strictMono' hst.slot_mem'))).trans
        ?_
      simp only [lanePoints_union _ _ _ (show (91 / 200 : ℝ) ≤ 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) ≤ 1 by norm_num), iUnion_union_distrib]
      ext z
      simp only [mem_union]
      tauto
    · rw [hH, MovingPoints.figure_diagram, Prod.snd_sup,
        figure_map_downMap v hT₁, figure_map_downMap v hT₂]
      simp only [sup_eq_union]
      rw [show (W.figure.map (squeeze true)).2 = ∅ from image_empty _, union_empty,
        union_comm, ← range_addCases, ← T.ofShape_eq _ hT]
      refine congrArg range (funext fun c => ?_)
      simp only [Diagram.ofShape]
      induction c using Fin.addCases with
      | left c =>
        erw [Fin.addCases_left]
        refine Prod.ext (funext fun q => ?_)
          (Colouring.sum_coupon_castAdd (resolvedColouring v C) (resolvedColouring v C') c)
        refine (congrFun (show Fin.addCases (motive := fun _ => ℝ × ℝ → ℝ × ℝ × ℝ)
          (movedShape v (stage₃ D η w true) D C η).plaque
          (movedShape v (stage₃ D' η' w' false) D' C' η').plaque (Fin.castAdd _ c) = _ from
          Fin.addCases_left _) _).trans ?_
        exact hlow h true c q
      | right c =>
        erw [Fin.addCases_right]
        refine Prod.ext (funext fun q => ?_)
          (Colouring.sum_coupon_natAdd (resolvedColouring v C) (resolvedColouring v C') c)
        refine (congrFun (show Fin.addCases (motive := fun _ => ℝ × ℝ → ℝ × ℝ × ℝ)
          (movedShape v (stage₃ D η w true) D C η).plaque
          (movedShape v (stage₃ D' η' w' false) D' C' η').plaque (Fin.natAdd _ c) = _ from
          Fin.addCases_right _) _).trans ?_
        exact hlow h' false c q
  rw [hstack.presentedVal_eq hθ Boundary.isCentred_empty (M.isCentred_tracks_zero _ _) hB]
  refine SameEntries.comp ((hval.trans ?_).trans hf.symm) hg.symm
  rw [hH₀.presentedVal_eq R hθ Boundary.isCentred_empty (isCentred_topBoundary v N')
    Boundary.isCentred_empty (isCentred_topBoundary v N)]
  exact (SameEntries.comp_left (Preserves.inv (Preserves.evalObjTensor _ _)) _).trans
    (SameEntries.comp_right _ (Preserves.evalObjTensor _ _))

end Skein.SLnCounit

end
