import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.SweptTopEdges
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Side
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.RenumberedDrawing
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar

/-!
# Sides over the strip of a bent arc

Over the strip of the ball a strand stays on the arc or off it. So an edge drawn over the strip
joins two visits of the top or two of the rest; where the arc is bent upwards the top is the upper
strand of its crossings, so a side of the top joins switched crossings that follow each other,
and no other switched crossing lies between them on the axis.

## Main results

* `Link.FarArc.IsTurnPair.onArc_strand_iff`, `Link.FarArc.IsTurnPair.onArc_strand_iff_of_sin_ne`,
  `Link.FarArc.onArc_side_iff`;
* `Link.FarArc.IsTurnPair.isTopNext_of_side`, `Link.FarArc.IsTurnPair.fst_lt_iff_of_isTopNext`.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology
open Real (sin cos)

namespace Canon

namespace LinkDiagram.Drawing

variable {D : LinkDiagram} {K : Link} (V : D.Drawing K)

/-- The visit of the strand at a slot. -/
abbrev slotStrand (x : Fin D.numCrossings × Fin 4) : Fin K.numComponents × ℝ :=
  V.strand (x.1, isUpper x)

/-- The shadow of the strand at a slot is the crossing. -/
theorem shadow_slotStrand (x : Fin D.numCrossings × Fin 4) :
    K.shadow (V.slotStrand x).1 (V.slotStrand x).2 = V.crossingPoint x.1 :=
  V.shadow_strand _ _

/-- An edge is the stretch between the visit of its slot and the next double point, ahead or
behind as the slot says. -/
theorem exists_stretch (x : Fin D.numCrossings × Fin 4) :
    ∃ t, ((V.slotStrand x).2 < t ↔ D.isOutgoing x = true) ∧ t ≠ (V.slotStrand x).2 ∧
      SameParam (V.slotStrand (D.edge x)) ((V.slotStrand x).1, t) ∧
      ∀ u ∈ uIoo (V.slotStrand x).2 t, V.LiesOn (.inl x) ((V.slotStrand x).1, u) ∧
        ¬K.IsDoublePoint ((V.slotStrand x).1, u) := by
  obtain ⟨c, j⟩ := x
  cases hflag : D.isOutgoing (c, j)
  · obtain ⟨a, b, ha⟩ : ∃ a b, D.edge (c, j) = (a, D.outSlot a b) :=
      ⟨_, _, eq_outSlot_of_isOutgoing (by rw [D.isOutgoing_edge, hflag]; rfl)⟩
    obtain ⟨c', b', hnext, hcomp, δ, hδ, -, ⟨m, hm⟩, hgap⟩ := V.next a b
    rw [← ha, D.edge_edge] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hnext
    simp only [slotStrand, isUpper_inSlot, ha, isUpper_outSlot]
    refine ⟨(V.strand (c, b')).2 - δ, iff_of_false (by linarith) (by simp), by linarith,
      ⟨hcomp.symm, -m, by push_cast; linarith⟩, fun u hu => ?_⟩
    rw [uIoo_of_gt (by linarith)] at hu
    have hfree : ∀ ε ∈ Ioo 0 δ,
        ¬K.IsDoublePoint ((V.strand (c, b')).1, (V.strand (c, b')).2 - ε) := fun ε hε hd => by
      refine hgap ((V.strand (a, b)).2 + δ - ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩ ?_
      rw [← hcomp, show (V.strand (a, b)).2 + δ - ε = (V.strand (c, b')).2 - ε + m by linarith]
      exact (K.isDoublePoint_iff_of_eq_add_int _ _ m).2 hd
    refine ⟨V.liesOn_inSlot.2 ⟨rfl, (V.strand (c, b')).2 - u, by linarith [hu.2],
      ⟨0, by push_cast; ring⟩, fun ε hε => hfree ε ⟨hε.1, by linarith [hε.2, hu.1]⟩⟩, ?_⟩
    simpa using hfree ((V.strand (c, b')).2 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · obtain ⟨b, rfl⟩ : ∃ b, j = D.outSlot c b :=
      ⟨_, congrArg Prod.snd (eq_outSlot_of_isOutgoing (x := (c, j)) hflag)⟩
    obtain ⟨c', b', hnext, hcomp, δ, hδ, -, ⟨m, hm⟩, hgap⟩ := V.next c b
    simp only [slotStrand, hnext, isUpper_inSlot, isUpper_outSlot]
    refine ⟨(V.strand (c, b)).2 + δ, iff_of_true (by linarith) trivial, by linarith,
      ⟨hcomp, m, by linarith⟩, fun u hu => ?_⟩
    rw [uIoo_of_lt (by linarith)] at hu
    refine ⟨V.liesOn_outSlot.2 ⟨rfl, u - (V.strand (c, b)).2, by linarith [hu.1],
      ⟨0, by push_cast; ring⟩, fun ε hε => hgap _ ⟨by linarith [hε.1],
        by linarith [hε.2, hu.2]⟩⟩, hgap u hu⟩

/-- The stretch of an edge drawn in a set between crossings drawn there is drawn there, from
whichever parameter of its first visit it is counted. -/
theorem exists_stretch_inside {x : Fin D.numCrossings × Fin 4} {U : Set (ℝ × ℝ)}
    (h : V.EdgeInside x U) (hx : V.crossingPoint x.1 ∈ U)
    (hy : V.crossingPoint (D.edge x).1 ∈ U) {i : Fin K.numComponents} {s : ℝ}
    (hs : SameParam (V.slotStrand x) (i, s)) :
    ∃ t, (s < t ↔ D.isOutgoing x = true) ∧ t ≠ s ∧ SameParam (V.slotStrand (D.edge x)) (i, t) ∧
      (∀ u ∈ uIoo s t, ¬K.IsDoublePoint (i, u)) ∧ ∀ u ∈ uIcc s t, K.shadow i u ∈ U := by
  obtain ⟨t, hdir, hne, hend, hin⟩ := V.exists_stretch x
  obtain ⟨hi, k, hk⟩ := hs
  simp only at hi hk
  subst hi hk
  have hshift : ∀ u ∈ uIoo ((V.slotStrand x).2 + k) (t + k),
      u - k ∈ uIoo (V.slotStrand x).2 t := fun u hu => by
    rcases hne.lt_or_gt with hlt | hlt
    · rw [uIoo_of_gt (by linarith)] at hu
      rw [uIoo_of_gt hlt]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · rw [uIoo_of_lt (by linarith)] at hu
      rw [uIoo_of_lt hlt]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hfree : ∀ u ∈ uIoo ((V.slotStrand x).2 + k) (t + k),
      ¬K.IsDoublePoint ((V.slotStrand x).1, u) := fun u hu hd => (hin _ (hshift u hu)).2
    ((K.isDoublePoint_iff_of_eq_add_int _ (u - k) k).1 (by rwa [sub_add_cancel]))
  have hend' : SameParam (V.slotStrand (D.edge x)) ((V.slotStrand x).1, t + k) :=
    hend.trans ⟨rfl, k, rfl⟩
  refine ⟨t + k, by rw [← hdir, add_lt_add_iff_right], fun e => hne (by linarith), hend', hfree,
    fun u hu => ?_⟩
  by_cases hs' : u = (V.slotStrand x).2 + k
  · rw [hs', K.shadow_add_int, V.shadow_slotStrand]
    exact hx
  by_cases ht : u = t + k
  · rw [ht]
    have e := K.shadow_eq_of_sameParam hend'
    rw [V.shadow_slotStrand] at e
    simp only at e
    rw [e]
    exact hy
  have := h _ (hin _ (hshift u ?_)).1
  · simpa [← K.shadow_add_int _ (u - k) k] using this
  rcases hne.lt_or_gt with hlt | hlt
  · rw [uIcc_of_ge (by linarith)] at hu
    rw [uIoo_of_gt (by linarith)]
    exact ⟨hu.1.lt_of_ne' ht, hu.2.lt_of_ne hs'⟩
  · rw [uIcc_of_le (by linarith)] at hu
    rw [uIoo_of_lt (by linarith)]
    exact ⟨hu.1.lt_of_ne' hs', hu.2.lt_of_ne ht⟩

end LinkDiagram.Drawing

namespace Link.FarArc

variable {L : Link} (F : L.FarArc)

/-- Over the strip a strand stays on the arc or off it. -/
theorem onArc_iff_of_abs_lt {i : Fin L.numComponents} {s t : ℝ}
    (h : ∀ u ∈ uIcc s t, |L.curve i u 0| < F.radius) {u : ℝ} (hu : u ∈ uIcc s t) :
    F.OnArc i u ↔ F.OnArc i s := by
  have hsub : uIcc s t ⊆ interior {r | F.OnArc i r} ∪ interior {r | ¬F.OnArc i r} := fun r hr => by
    by_cases hr' : F.OnArc i r
    · exact .inl (mem_interior_iff_mem_nhds.2 (F.eventually_onArc hr'))
    · exact .inr (mem_interior_iff_mem_nhds.2 (F.eventually_not_onArc hr' (h r hr)))
  rcases isPreconnected_uIcc.subset_or_subset isOpen_interior isOpen_interior
    (disjoint_left.2 fun r hr hr' =>
      interior_subset (s := {r | ¬F.OnArc i r}) hr'
        (interior_subset (s := {r | F.OnArc i r}) hr)) hsub with hA | hA
  · exact iff_of_true (interior_subset (s := {r | F.OnArc i r}) (hA hu))
      (interior_subset (s := {r | F.OnArc i r}) (hA left_mem_uIcc))
  · exact iff_of_false (interior_subset (s := {r | ¬F.OnArc i r}) (hA hu))
      (interior_subset (s := {r | ¬F.OnArc i r}) (hA left_mem_uIcc))

variable {θ : ℝ} {d : ℝ → ℝ} {hd : ContDiff ℝ ∞ d} {hf : F.Fits θ d} {D : LinkDiagram}
  (V : D.Drawing (F.bentLink θ d hd hf))

/-- The strands of a crossing are over its place on the axis. -/
theorem apply_zero_of_sameParam {x : Fin D.numCrossings × Bool} {i : Fin L.numComponents}
    {t : ℝ} (h : SameParam (n := L.numComponents) (V.strand x) (i, t)) :
    L.curve i t 0 = (V.crossingPoint x.1).1 := by
  obtain ⟨c, β⟩ := x
  rw [← F.bentCurve_apply_zero θ d, ← V.shadow_strand c β]
  exact congrArg Prod.fst ((F.bentLink θ d hd hf).shadow_eq_of_sameParam h)

variable {a b : ℝ} {U : Set (ℝ × ℝ)}

/-- A point over a set of the strip is over the inside of the ball. -/
theorem abs_apply_zero_lt (hU : ∀ p ∈ U, |p.1| < F.radius) {i : Fin L.numComponents} {t : ℝ}
    (h : (F.bentLink θ d hd hf).shadow i t ∈ U) : |L.curve i t 0| < F.radius := by
  rw [← F.bentCurve_apply_zero θ d]
  exact hU _ h

/-- Over the ball, where the arc is bent upwards the strands on it are the upper ones at the
switched crossings. -/
theorem IsTurnPair.onArc_strand_iff (hT : F.IsTurnPair a b) (hs : 0 < sin θ)
    {c : Fin D.numCrossings} (hx : |(V.crossingPoint c).1| ≤ F.radius) (β : Bool) :
    F.OnArc (L := L) (V.strand (c, β)).1 (V.strand (c, β)).2 ↔
      c ∈ F.switched V ∧ β = true := by
  refine ⟨fun h => ?_, fun ⟨hc, hβ⟩ => hT.onArc_of_onTop ((hT.onTop_strand_iff hs V hc).2 hβ)⟩
  have hc : c ∈ F.switched V := (F.mem_switched_iff_onArc V).2 ⟨β, h⟩
  refine ⟨hc, (hT.onTop_strand_iff hs V hc).1 (hT.onTop_of_onArc h ?_)⟩
  rwa [F.apply_zero_of_sameParam V (x := (c, β)) ⟨rfl, 0, by simp⟩]

/-- Over the ball the strands on the arc at switched crossings are the upper ones or the lower
ones, as the sign of the sine says. -/
theorem IsTurnPair.onArc_strand_iff_of_sin_ne (hT : F.IsTurnPair a b) (hn : sin θ ≠ 0)
    {c : Fin D.numCrossings} (hx : |(V.crossingPoint c).1| ≤ F.radius) (β : Bool) :
    F.OnArc (L := L) (V.strand (c, β)).1 (V.strand (c, β)).2 ↔
      c ∈ F.switched V ∧ β = decide (0 < sin θ) := by
  rcases hn.lt_or_gt with hneg | hpos
  swap
  · simpa [hpos] using hT.onArc_strand_iff F V hpos hx β
  rw [decide_eq_false hneg.not_gt]
  by_cases hc : c ∈ F.switched V
  swap
  · exact iff_of_false (fun h => hc ((F.mem_switched_iff_onArc V).2 ⟨β, h⟩)) fun h => hc h.1
  let S := F.switching V (θ' := -θ) (hf' := fun x => (hf x).imp_right fun h => by simpa using h)
    rfl (Real.cos_neg θ) (Real.sin_neg θ)
  have key := hT.onArc_strand_iff F S.drawing (c := c) (by simpa using hneg)
    (by rwa [S.crossingPoint_drawing]) !β
  rw [F.mem_switched_congr V S.drawing (S.crossingPoint_drawing c),
    show S.drawing.strand (c, !β) = V.strand (c, β) by
      simp [S, LinkDiagram.Drawing.Switching.drawing, LinkDiagram.Drawing.Switching.strand,
        switching, LinkDiagram.switchVisits, hc]; rfl] at key
  simpa using key

/-- A side over the strip joins two visits of the arc or two of the rest. -/
theorem onArc_side_iff (hU : ∀ p ∈ U, |p.1| < F.radius) {x : Fin D.numCrossings × Fin 4}
    (h : V.EdgeInside x U) (hx : V.crossingPoint x.1 ∈ U)
    (hy : V.crossingPoint (D.edge x).1 ∈ U) :
    F.OnArc (L := L) (V.slotStrand (D.edge x)).1 (V.slotStrand (D.edge x)).2 ↔
      F.OnArc (L := L) (V.slotStrand x).1 (V.slotStrand x).2 := by
  obtain ⟨t, -, -, hend, -, hin⟩ := V.exists_stretch_inside h hx hy
    (i := (V.slotStrand x).1) (s := (V.slotStrand x).2) ⟨rfl, 0, by simp⟩
  rw [← F.onArc_congr hend]
  exact F.onArc_iff_of_abs_lt (t := t) (fun u hu => F.abs_apply_zero_lt hU (hin u hu))
    right_mem_uIcc

/-- A side of the top over the strip joins switched crossings that follow each other, in the
direction of the strand. -/
theorem IsTurnPair.isTopNext_of_side (hT : F.IsTurnPair a b) (hs : 0 < sin θ)
    (hU : ∀ p ∈ U, |p.1| < F.radius) {x : Fin D.numCrossings × Fin 4}
    (hc : x.1 ∈ F.switched V) (hup : LinkDiagram.isUpper x = true) (h : V.EdgeInside x U) :
    ((D.edge x).1 ∈ F.switched V ∧ LinkDiagram.isUpper (D.edge x) = true) ∧
      if D.isOutgoing x then F.IsTopNext V x.1 (D.edge x).1
      else F.IsTopNext V (D.edge x).1 x.1 := by
  obtain ⟨c, j⟩ := x
  cases hflag : D.isOutgoing (c, j)
  · obtain rfl : j = D.inSlot c true :=
      (congrArg Prod.snd (LinkDiagram.eq_inSlot_of_not_isOutgoing hflag)).trans (by rw [hup])
    obtain ⟨c', hn, he⟩ := hT.exists_isTopNext_of_edgeInside_inSlot hs V hU hc h
    rw [he]
    exact ⟨⟨hn.mem, LinkDiagram.isUpper_outSlot c' true⟩, by simpa using hn⟩
  · obtain rfl : j = D.outSlot c true :=
      (congrArg Prod.snd (LinkDiagram.eq_outSlot_of_isOutgoing (x := (c, j)) hflag)).trans
        (by rw [hup])
    obtain ⟨c', hn, he⟩ := hT.exists_isTopNext_of_edgeInside hs V hU hc h
    rw [he]
    exact ⟨⟨hn.mem', LinkDiagram.isUpper_inSlot c' true⟩, by simpa using hn⟩

/-- The two ends of a stretch of the top are on the same side of any other switched crossing. -/
theorem IsTurnPair.fst_lt_iff_of_isTopNext (hT : F.IsTurnPair a b) (hs : 0 < sin θ)
    {c c' z : Fin D.numCrossings} (hn : F.IsTopNext V c c') (hz : z ∈ F.switched V)
    (hne : z ≠ c) (hne' : z ≠ c') :
    (V.crossingPoint c).1 < (V.crossingPoint z).1 ↔
      (V.crossingPoint c').1 < (V.crossingPoint z).1 := by
  set x := fun c => (V.crossingPoint c).1
  set P := L.curve F.component b 0 - L.curve F.component a 0 
  have h₁ : x z ≠ x c := fun e => hne (hT.crossingPoint_fst_injOn V hz hn.mem e)
  have h₂ : x z ≠ x c' := fun e => hne' (hT.crossingPoint_fst_injOn V hz hn.mem' e)
  have hcc' : 0 < (x c' - x c) * P := (hT.topTime_lt_iff hs V hn.mem hn.mem').1 hn.lt
  have hno : ¬(0 < (x z - x c) * P ∧ 0 < (x c' - x z) * P) := fun ⟨l₁, l₂⟩ =>
    hn.notMem z hz
      ⟨(hT.topTime_lt_iff hs V hn.mem hz).2 l₁, (hT.topTime_lt_iff hs V hz hn.mem').2 l₂⟩
  show x c < x z ↔ x c' < x z
  rcases mul_pos_iff.1 hcc' with ⟨e, hp⟩ | ⟨e, hp⟩
  · refine ⟨fun hlt => not_le.1 fun hle => hno ⟨mul_pos (sub_pos.2 hlt) hp,
      mul_pos (sub_pos.2 (hle.lt_of_ne h₂)) hp⟩, fun hlt => by linarith⟩
  · refine ⟨fun hlt => by linarith, fun hlt => not_le.1 fun hle => hno
      ⟨mul_pos_of_neg_of_neg (sub_neg.2 (hle.lt_of_ne h₁)) hp,
        mul_pos_of_neg_of_neg (sub_neg.2 hlt) hp⟩⟩

end Link.FarArc

end Canon

end
