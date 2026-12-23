import Canon.Other.Proofs.Lemmas.Knot.WindingParity.Motion
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.DrawnColour

/-!
# The winding colour outside the discs of columns

The motion of a column keeps the colours of ends and circles outside its disc, so the winding
colour of drawn diagrams is kept outside discs.

## Main results

* `Canon.LinkCobordism.ColumnCut.endColour_hole`;
* `Canon.LinkCobordism.ColumnCut.circleColour_circle`;
* `Canon.LinkHomology.isKeptOutside_windingColour`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

/-- A continuous map into the plane stays off a closed disc near a point mapped off it. -/
private lemma eventually_notMem_roundDisc {α : Type*} [TopologicalSpace α] {f : α → ℝ × ℝ}
    {x : α} (hf : ContinuousAt f x) {c : ℝ × ℝ} {r : ℝ} (h : f x ∉ roundDisc c r) :
    ∀ᶠ y in 𝓝 x, f y ∉ roundDisc c r :=
  hf.eventually ((isClosed_le (by fun_prop) continuous_const).isOpen_compl.mem_nhds h)

namespace Link

variable {L : Link} {c : ℝ × ℝ} {r : ℝ} {k : ℕ} {e : Fin k → PictureEnd}

/-- A rim end leaves the disc on the side that counts. -/
lemma IsRimList.exists_outward (h : L.IsRimList c r e) (j : Fin k) :
    ∃ i s, L.curve i s = (e j).1 ∧ L.shadow i s ∉ openRoundDisc c r ∧
      ∀ᶠ a in 𝓝[>] (0 : ℝ),
        L.shadow i (if (e j).2 then s + a else s - a) ∉ roundDisc c r := by
  obtain ⟨i, s, hs, hne, hiff⟩ := h.1 j
  have hsh : L.shadow i s = ((e j).1 0, (e j).1 1) := by rw [← hs]; rfl
  have hr2 : ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 := by
    rw [hsh]; exact h.sq_add_sq j
  refine ⟨i, s, hs, fun hlt => lt_irrefl (r ^ 2) ?_, ?_⟩
  · calc r ^ 2 = _ := hr2.symm
      _ < r ^ 2 := hlt
  set f : ℝ → ℝ := fun u => ((L.shadow i u).1 - c.1) ^ 2 + ((L.shadow i u).2 - c.2) ^ 2
  have hd := ((L.contDiff_shadow_infty i).differentiable (by simp) s).hasDerivAt
  have hf : HasDerivAt f (2 * L.radialSpeed c i s) s := by
    have h₁ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd).sub_const c.1
    have h₂ := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd).sub_const c.2
    refine ((h₁.pow 2).add (h₂.pow 2)).congr_deriv ?_
    simp only [radialSpeed, Function.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd']
    ring
  have hslope := hasDerivAt_iff_tendsto_slope.1 hf
  have hlim : Tendsto (fun a : ℝ => if (e j).2 then s + a else s - a) (𝓝[>] 0) (𝓝[≠] s) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun a (ha : 0 < a) h => ?_⟩
    · have hc : Continuous fun a : ℝ => if (e j).2 then s + a else s - a := by
        cases (e j).2 <;> simp <;> fun_prop
      exact (hc.tendsto' 0 _ (by cases (e j).2 <;> simp)).mono_left nhdsWithin_le_nhds
    · cases hb : (e j).2 <;> simp [hb, ha.ne'] at h
  cases hb : (e j).2 <;> simp only [hb] at hlim hiff ⊢
  · have hneg : 2 * L.radialSpeed c i s < 0 := by
      rcases hne.lt_or_gt with h | h
      · linarith
      · exact absurd (hiff.2 h) Bool.false_ne_true
    filter_upwards [hlim.eventually (hslope.eventually (gt_mem_nhds hneg)),
      eventually_mem_nhdsWithin] with a ha (hpos : 0 < a) hin
    simp only [Bool.false_eq_true, if_false, slope_def_field, sub_sub_cancel_left] at ha hin
    have hin' : f (s - a) ≤ r ^ 2 := hin
    rw [show f s = r ^ 2 from hr2, div_neg, neg_lt_zero, div_pos_iff] at ha
    rcases ha with ⟨h, -⟩ | ⟨-, h⟩ <;> linarith
  · have hpos' : 0 < 2 * L.radialSpeed c i s := by linarith [hiff.1 trivial]
    filter_upwards [hlim.eventually (hslope.eventually (lt_mem_nhds hpos')),
      eventually_mem_nhdsWithin] with a ha (hpos : 0 < a) hin
    simp only [if_true, slope_def_field, add_sub_cancel_left] at ha hin
    have hin' : f (s + a) ≤ r ^ 2 := hin
    rw [show f s = r ^ 2 from hr2, div_pos_iff] at ha
    rcases ha with ⟨h, -⟩ | ⟨-, h⟩ <;> linarith

end Link

namespace LinkCobordism.ColumnCut

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {centre : ℝ × ℝ} {radius a b : ℝ}
  {D D' : LinkDiagram} {V : D.Drawing L} {V' : D'.Drawing L'}
  (K : T.ColumnCut centre radius a b V V')

/-- The ends at the holes lie off the open disc and run outside it on the side that counts. -/
lemma exists_hole_outward (i : Fin (1 + K.numOutside)) (j : Fin (K.numEnds i)) :
    ∃ i₀ s, L.curve i₀ s = (K.hole i j).1 ∧ L.shadow i₀ s ∉ openRoundDisc centre radius ∧
      ∀ᶠ u in 𝓝[>] (0 : ℝ),
        L.shadow i₀ (if (K.hole i j).2 then s + u else s - u) ∉ roundDisc centre radius := by
  have h := K.isPiece.isHoleList i
  induction i using Fin.addCases with
  | left z =>
    obtain rfl : z = 0 := Subsingleton.elim _ _
    simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, Fin.append_left] at h
    exact h.exists_outward j
  | right x =>
    simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, Fin.append_right] at h
    obtain ⟨hk, u, w, p, hu, hw, -, -, -, -, he⟩ := h
    have key : ∀ q : Fin L.numComponents × ℝ, L.shadow q.1 q.2 = K.outside x → ∀ fl : Bool,
        L.shadow q.1 q.2 ∉ openRoundDisc centre radius ∧
        ∀ᶠ v in 𝓝[>] (0 : ℝ),
          L.shadow q.1 (if fl then q.2 + v else q.2 - v) ∉ roundDisc centre radius := by
      intro q hq fl
      have hout : L.shadow q.1 q.2 ∉ roundDisc centre radius := hq ▸ K.outside_notMem x
      refine ⟨fun h => hout (le_of_lt (α := ℝ) h), ?_⟩
      have hc : Continuous fun v : ℝ => L.shadow q.1 (if fl then q.2 + v else q.2 - v) := by
        have := (L.contDiff_shadow_infty q.1).continuous
        cases fl <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
      exact (eventually_notMem_roundDisc hc.continuousAt
        (by cases fl <;> simpa using hout)).filter_mono nhdsWithin_le_nhds
    rw [he j]
    generalize Fin.cast hk j = n
    fin_cases n
    exacts [⟨w.1, w.2, rfl, key w hw _⟩, ⟨u.1, u.2, rfl, key u hu _⟩, ⟨w.1, w.2, rfl, key w hw _⟩,
      ⟨u.1, u.2, rfl, key u hu _⟩]

/-- **The motion keeps the colours of the ends at the holes.** -/
theorem endColour_hole (hab : a < b) (hr : 0 ≤ radius) (hL : T.IsSliceAt a L)
    (hL' : T.IsSliceAt b L') (hg : L.IsGeneric) (hg' : L'.IsGeneric) (i : Fin (1 + K.numOutside))
    (j : Fin (K.numEnds i)) :
    L'.endColour (Prod.map K.motion.spaceMap id (K.hole i j)) = L.endColour (K.hole i j) := by
  obtain ⟨i₀, s, hs, hout, hside⟩ := K.exists_hole_outward i j
  rw [show K.hole i j = (L.curve i₀ s, (K.hole i j).2) from Prod.ext hs.symm rfl]
  exact K.motion.endColour_spaceMap hab hL hL' hg hg' hr hout hside

/-- **The motion keeps the colours of the circles outside.** -/
theorem circleColour_circle (hab : a < b) (hr : 0 ≤ radius) (hL : T.IsSliceAt a L)
    (hL' : T.IsSliceAt b L') (hg : L.IsGeneric) (hg' : L'.IsGeneric)
    (f : Fin K.code.numFreeCircles) :
    L'.circleColour (K.motion.spaceMap '' K.circle f) = L.circleColour (K.circle f) := by
  obtain ⟨i, hi, hin⟩ : ∃ i, K.circle f = range (L.curve i) ∧ ∀ s, L.shadow i s ∈
      (PictureRegion.ofDisc (0, 0) K.largeRadius centre radius K.outside).interior :=
    Set.ext_iff.1 K.isPiece.range_circle (K.circle f) |>.1 (mem_range_self f)
  obtain ⟨j, hj, hjn⟩ : ∃ j, K.motion.spaceMap '' K.circle f = range (L'.curve j) ∧ ∀ s,
      L'.shadow j s ∈ ((PictureRegion.ofDisc (0, 0) K.largeRadius centre radius K.outside).map
        K.motion.planeMap).interior :=
    Set.ext_iff.1 K.isPiece'.range_circle _ |>.1 (mem_range_self f)
  have hout : ∀ s, L.shadow i s ∉ roundDisc centre radius := fun s h => by
    refine (hin s).2 (mem_iUnion.2 ⟨Fin.castAdd K.numOutside 0, ?_⟩)
    simpa [PictureRegion.ofDisc, PictureHole.carrier] using h
  have hfree : ∀ u, ¬L.IsDoublePoint (i, u) := fun u =>
    Link.not_isDoublePoint_of_forall fun l t ht =>
      (K.isPiece.simple i l u t (hin u) ht.symm).symm
  have hfree' : ∀ u, ¬L'.IsDoublePoint (j, u) := fun u =>
    Link.not_isDoublePoint_of_forall fun l t ht =>
      (K.isPiece'.simple j l u t (hjn u) ht.symm).symm
  obtain ⟨t, ht⟩ : K.motion.spaceMap (L.curve i 0) ∈ range (L'.curve j) :=
    hj ▸ mem_image_of_mem _ (hi ▸ mem_range_self 0)
  rw [hj, hi, ← Link.endColour_eq_circleColour hg' hfree' t true,
    ← Link.endColour_eq_circleColour hg hfree 0 true, ht]
  exact K.motion.endColour_spaceMap hab hL hL' hg hg' hr
    (fun h => hout 0 (le_of_lt (α := ℝ) h)) (Eventually.of_forall fun v => hout _)

end LinkCobordism.ColumnCut

namespace LinkHomology

/-- **The winding colour is kept outside discs.** -/
theorem isKeptOutside_windingColour : LinkCobordism.IsKeptOutside windingColour :=
  LinkCobordism.isKeptOutside_of_isEndColouring
    (S := fun X => (VirtualTangleDiagram.ofLinkDiagram X.diagram).orientedLayer.1)
    (fun X => (isCanonicalColour_windingColour X).toIsColoured) Link.endColour Link.circleColour
    isEndColouring_endColour (fun _ _ _ => rfl) (fun _ _ => rfl)
    fun {_ _ _ _ _ _ _ X Y} K hcol hX hY =>
      ⟨K.endColour_hole hcol.lt hcol.radius_pos.le hX hY X.drawing.generic Y.drawing.generic,
        K.circleColour_circle hcol.lt hcol.radius_pos.le hX hY X.drawing.generic
          Y.drawing.generic⟩

end LinkHomology

end Canon

end
