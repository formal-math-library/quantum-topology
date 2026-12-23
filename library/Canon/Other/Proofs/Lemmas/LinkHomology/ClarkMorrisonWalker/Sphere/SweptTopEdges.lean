import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.SweptTop
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.Kink

/-!
# The edges of the top of a bent arc

Switched crossings that follow each other along the top are joined by edges. Over the ball an edge
of the top stays on the top and an edge of the rest on the rest, and a curl that the top makes off
the strip over the ball has its loop at the end of the top towards its turn.

## Main results

* `Link.FarArc.IsTurnPair.edge_outSlot_of_isTopNext`;
* `Link.FarArc.IsTurnPair.exists_isTopNext_of_edgeInside`;
* `Link.FarArc.IsTopEnd.markedCircle_eq_of_curl`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology
open Real (sin cos)

namespace Canon

open LinkHomology

namespace LinkHomology.ReidemeisterOneData

variable {D E : LinkDiagram} (M : ReidemeisterOneData D E)

/-- Both slots of the loop of a curl lie on its circle. -/
theorem markedCircle_loop_succ (B : Finset (Fin E.numCrossings)) :
    markedCircle (.inl (M.crossing, M.s + 1)) B = markedCircle M.loopPoint B :=
  ((markedCircle_inl_eq_iff B).2 (.rel _ _ (Or.inl M.isKink))).symm

/-- Both slots of the strand of a curl lie on one circle in every state. -/
theorem markedCircle_strand_succ (B : Finset (Fin E.numCrossings)) :
    markedCircle (.inl (M.crossing, M.s + 3)) B = markedCircle M.strandPoint B := by
  refine ((markedCircle_inl_eq_iff B).2 ?_).symm
  have key : E.smoothPartner B (M.crossing, M.s + 2) = (M.crossing, M.s + 3) ∨
      E.smoothPartner B (M.crossing, M.s + 2) = (M.crossing, M.s + 1) ∧
        E.smoothPartner B (M.crossing, M.s) = (M.crossing, M.s + 3) := by
    unfold UnorientedDiagram.smoothPartner
    generalize M.s = s
    fin_cases s <;> by_cases hB : M.crossing ∈ B <;> simp [hB]
  rcases key with hk | ⟨hk₁, hk₂⟩
  · exact .rel _ _ (Or.inr hk)
  · exact .trans _ _ _ (.rel _ _ (Or.inr hk₁)) (.trans _ _ _
      (.symm _ _ (.rel _ _ (Or.inl M.isKink))) (.rel _ _ (Or.inr hk₂)))

end LinkHomology.ReidemeisterOneData

namespace Link.FarArc

variable {L : Link} {F : L.FarArc} {D : LinkDiagram} {a b θ : ℝ} {d : ℝ → ℝ}
  {hd : ContDiff ℝ ∞ d} {hf : F.Fits θ d}

private theorem isDoublePoint_translate {K : Link} {p q : Fin K.numComponents × ℝ}
    (h : SameParam p q) : K.IsDoublePoint q ↔ K.IsDoublePoint p := by
  obtain ⟨i, t⟩ := p
  obtain ⟨j, u⟩ := q
  obtain ⟨h₁, k, hk⟩ := h
  simp only at h₁ hk
  subst h₁ hk
  exact K.isDoublePoint_iff_of_eq_add_int i t k

namespace IsTurnPair

variable (h : F.IsTurnPair a b) (hs : 0 < sin θ) (V : D.Drawing (F.bentLink θ d hd hf))

include h hs

/-- Switched crossings that follow each other along the top are joined by an edge. -/
theorem edge_outSlot_of_isTopNext {c c' : Fin D.numCrossings} (hn : F.IsTopNext V c c') :
    D.edge (c, D.outSlot c true) = (c', D.inSlot c' true) := by
  obtain ⟨hτ, h₁, m, hm⟩ := h.topTime_spec hs V hn.mem
  obtain ⟨hτ', hs'⟩ := h.topTime_spec hs V hn.mem'
  simp only at h₁ hm
  obtain ⟨c'', b'', he, hcomp, δ, hδ, -, ⟨k, hk⟩, hgap⟩ := V.next c true
  have hnext : SameParam (n := L.numComponents) (V.strand (c'', b''))
      (F.component, F.topTime V c + δ) := ⟨hcomp.trans h₁, k + m, by
    push_cast
    linarith⟩
  rcases lt_trichotomy (F.topTime V c + δ) (F.topTime V c') with hlt | heq | hgt
  · obtain ⟨hsw, -, heq⟩ := h.visit_of_mem_top hs V
      ⟨hτ.1.trans (lt_add_of_pos_right _ hδ), hlt.trans hτ'.2⟩ hnext
    exact absurd ⟨heq ▸ lt_add_of_pos_right _ hδ, heq ▸ hlt⟩ (hn.notMem _ hsw)
  · rw [heq] at hnext
    have e := V.injective (Link.param_eq_of_mem_Ico (V.strand_mem _) (V.strand_mem _)
      (SameParam.trans (n := L.numComponents) hnext hs'.symm))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact he
  · have hd₁ : (F.bentLink θ d hd hf).IsDoublePoint
        ((V.strand (c, true)).1, F.topTime V c' - m) :=
      V.isDoublePoint_of_sameParam (x := (c', true)) (SameParam.trans hs' ⟨h₁.symm, -m, by
        show F.topTime V c' - m = _
        push_cast
        ring⟩)
    exact absurd hd₁ (hgap _ ⟨by linarith [hn.lt], by linarith⟩)

/-- An edge by which the top leaves a switched crossing over the ball leads to the next one. -/
theorem exists_isTopNext_of_edgeInside {U : Set (ℝ × ℝ)} (hU : ∀ q ∈ U, |q.1| < F.radius)
    {c : Fin D.numCrossings} (hc : c ∈ F.switched V)
    (hE : V.EdgeInside (c, D.outSlot c true) U) :
    ∃ c', F.IsTopNext V c c' ∧ D.edge (c, D.outSlot c true) = (c', D.inSlot c' true) := by
  obtain ⟨hτ, h₁, m, hm⟩ := h.topTime_spec hs V hc
  simp only at h₁ hm
  obtain ⟨c', b', he, hcomp, δ, hδ, -, ⟨k, hk⟩, hgap⟩ := V.next c true
  have hfree : ∀ u ∈ Ioo (F.topTime V c) (F.topTime V c + δ),
      ¬(F.bentLink θ d hd hf).IsDoublePoint (F.component, u) := fun u hu hd₁ =>
    hgap (u - m) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      ((isDoublePoint_translate ⟨h₁, m, (sub_add_cancel u (m : ℝ)).symm⟩).1 hd₁)
  have hin : ∀ u ∈ Ioo (F.topTime V c) (F.topTime V c + δ),
      |L.curve F.component u 0| < F.radius := fun u hu => by
    have hlie : V.LiesOn (.inl (c, D.outSlot c true)) (F.component, u) :=
      V.liesOn_outSlot.2 ⟨h₁.symm, u - F.topTime V c, sub_pos.2 hu.1, ⟨m, by
        show u = _
        linarith⟩, fun ε hε => fun hd₁ => hgap _ ⟨by linarith [hε.1], by linarith [hε.2, hu.2]⟩
          (h₁ ▸ hd₁)⟩
    rw [← F.bentCurve_apply_zero θ d]
    exact hU _ (hE _ hlie)
  have hlt : F.topTime V c + δ < b := by
    by_contra hle
    obtain ⟨u, hu, hu'⟩ := ((eventually_mem_set.2 (Ioo_mem_nhdsLT hτ.2)).and
      ((F.contDiff_axisCoord.continuous.abs.continuousAt.eventually
        (eventually_gt_nhds (h.radius_lt_abs_right (t := b) ⟨le_rfl, h.lt_last⟩).1)).filter_mono
          nhdsWithin_le_nhds)).exists
    exact (hin u ⟨hu.1, by linarith [hu.2]⟩).not_ge hu'.le
  obtain ⟨hsw, rfl, hτ'⟩ := h.visit_of_mem_top hs V (x := (c', b'))
    ⟨hτ.1.trans (lt_add_of_pos_right _ hδ), hlt⟩ ⟨hcomp.trans h₁, k + m, by
      show F.topTime V c + δ = _
      push_cast
      linarith⟩
  refine ⟨c', ⟨hc, hsw, hτ' ▸ lt_add_of_pos_right _ hδ, fun c'' hc'' hmem => ?_⟩, he⟩
  rw [hτ'] at hmem
  exact hfree _ hmem (V.isDoublePoint_of_sameParam (h.topTime_spec hs V hc'').2)

/-- An edge by which the top enters a switched crossing over the ball comes from the one before. -/
theorem exists_isTopNext_of_edgeInside_inSlot {U : Set (ℝ × ℝ)}
    (hU : ∀ q ∈ U, |q.1| < F.radius) {c : Fin D.numCrossings} (hc : c ∈ F.switched V)
    (hE : V.EdgeInside (c, D.inSlot c true) U) :
    ∃ c', F.IsTopNext V c' c ∧ D.edge (c, D.inSlot c true) = (c', D.outSlot c' true) := by
  obtain ⟨hτ, h₁, m, hm⟩ := h.topTime_spec hs V hc
  simp only at h₁ hm
  have hout : D.isOutgoing (D.edge (c, D.inSlot c true)) = true := by
    rw [D.isOutgoing_edge]
    cases hp : D.isPositive c <;> simp [LinkDiagram.isOutgoing, LinkDiagram.inSlot, hp]
  obtain ⟨c', b', he⟩ : ∃ c' b', D.edge (c, D.inSlot c true) = (c', D.outSlot c' b') :=
    ⟨_, _, LinkDiagram.eq_outSlot_of_isOutgoing hout⟩
  obtain ⟨c'', b'', hnext, hcomp, δ, hδ, -, ⟨k, hk⟩, hgap⟩ := V.next c' b'
  rw [← he, D.edge_edge] at hnext
  obtain ⟨rfl, hin'⟩ := Prod.mk.inj hnext
  obtain rfl : b'' = true := by
    simpa [LinkDiagram.isUpper_inSlot] using
      (congrArg (fun s => LinkDiagram.isUpper (D := D) (c, s)) hin').symm
  have hfree : ∀ u ∈ Ioo (F.topTime V c - δ) (F.topTime V c),
      ¬(F.bentLink θ d hd hf).IsDoublePoint (F.component, u) := fun u hu hd₁ =>
    hgap (u - m + k) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      ((isDoublePoint_translate (p := ((V.strand (c', b')).1, u - m + k))
        ⟨hcomp.symm.trans h₁, m - k, by show u = _; push_cast; ring⟩).1 hd₁)
  have hin : ∀ u ∈ Ioo (F.topTime V c - δ) (F.topTime V c),
      |L.curve F.component u 0| < F.radius := fun u hu => by
    have hlie : V.LiesOn (.inl (c, D.inSlot c true)) (F.component, u) :=
      V.liesOn_inSlot.2 ⟨h₁.symm, F.topTime V c - u, sub_pos.2 hu.2, ⟨m, by
        show u = _
        linarith⟩, fun ε hε => fun hd₁ => hfree (F.topTime V c - ε)
          ⟨by linarith [hε.2, hu.1], by linarith [hε.1]⟩
          ((isDoublePoint_translate (K := F.bentLink θ d hd hf)
            (p := (F.component, (V.strand (c, true)).2 - ε)) (q := (F.component, F.topTime V c - ε))
            ⟨rfl, m, by show F.topTime V c - ε = _; linarith⟩).2 hd₁)⟩
    rw [← F.bentCurve_apply_zero θ d]
    exact hU _ (hE _ hlie)
  have hlt : a < F.topTime V c - δ := by
    by_contra hle
    obtain ⟨u, hu, hu'⟩ := ((eventually_mem_set.2 (Ioo_mem_nhdsGT hτ.1)).and
      ((F.contDiff_axisCoord.continuous.abs.continuousAt.eventually
        (eventually_gt_nhds (h.radius_lt_abs_left (t := a) ⟨h.first_lt, le_rfl⟩).1)).filter_mono
          nhdsWithin_le_nhds)).exists
    exact (hin u ⟨by linarith [hu.1], hu.2⟩).not_ge hu'.le
  obtain ⟨hsw, rfl, hτ'⟩ := h.visit_of_mem_top hs V (x := (c', b'))
    ⟨hlt, by linarith [hτ.2]⟩ ⟨hcomp.symm.trans h₁, m - k, by
      show F.topTime V c - δ = _
      push_cast
      linarith⟩
  refine ⟨c', ⟨hsw, hc, hτ'.trans_lt (sub_lt_self _ hδ), fun d' hd' hmem => ?_⟩, he⟩
  rw [hτ'] at hmem
  exact hfree _ hmem (V.isDoublePoint_of_sameParam (h.topTime_spec hs V hd').2)

end IsTurnPair

/-- The loop of a curl that the top makes off the strip over the ball at the turn `t` lies with
the end of the top that leaves if `t` is the second turn and with the one that enters otherwise;
the other end lies with the strand of the curl. -/
theorem IsTopEnd.markedCircle_eq_of_curl {E : LinkDiagram} (hT : F.IsTurnPair a b)
    (hs : 0 < sin θ) {U : Set (ℝ × ℝ)} (hU : ∀ q ∈ U, F.radius < |q.1|)
    (M : ReidemeisterOneData D E) {V : E.Drawing (F.bentLink θ d hd hf)}
    (hsw : F.switched V = {M.crossing}) (hE : V.EdgeInside (M.crossing, M.s) U)
    {i : Fin (F.bentLink θ d hd hf).numComponents} (hi : (i : ℕ) = F.component) {t : ℝ}
    (ht : t = a ∨ t = b) (hlie : V.LiesOn (.inl (M.crossing, M.s)) (i, t)) {e : Bool}
    {p : MarkedPoint E.toUnorientedDiagram} (hp : F.IsTopEnd V e p)
    (B : Finset (Fin E.numCrossings)) :
    ((e = true ↔ t = b) → markedCircle p B = markedCircle M.loopPoint B) ∧
      (¬(e = true ↔ t = b) → markedCircle p B = markedCircle M.strandPoint B) := by
  obtain ⟨c, hc, -, rfl⟩ := hp
  obtain rfl : c = M.crossing := by simpa [hsw] using hc
  obtain ⟨hτ, h₁, m, hm⟩ := hT.topTime_spec hs V hc
  simp only at h₁ hm
  set z := M.crossing with hz
  set τ := F.topTime V z
  -- at which of the two slots of the top the loop is
  have hedge : E.edge (z, M.s) = (z, M.s + 1) := M.isKink
  have hdec : ∀ (s : Fin 4) (q : Bool),
      (![false, q, true, !q] (s + 1) = !(![false, q, true, !q] s)) →
      let out : Fin 4 := if q then 1 else 3
      let inn : Fin 4 := if q then 3 else 1
      (out = s ∧ inn = s + 2 ∨ out = s + 1 ∧ inn = s + 3) ∨
        (inn = s ∧ out = s + 2 ∨ inn = s + 1 ∧ out = s + 3) := by decide
  have hdir : ((z, E.outSlot z true) = (z, M.s) ∧ (z, E.inSlot z true) = (z, M.s + 2) ∨
      (z, E.outSlot z true) = (z, M.s + 1) ∧ (z, E.inSlot z true) = (z, M.s + 3)) ∨
      ((z, E.inSlot z true) = (z, M.s) ∧ (z, E.outSlot z true) = (z, M.s + 2) ∨
      (z, E.inSlot z true) = (z, M.s + 1) ∧ (z, E.outSlot z true) = (z, M.s + 3)) := by
    have h' := E.isOutgoing_edge (z, M.s)
    rw [hedge] at h'
    have := hdec M.s (E.isPositive z) h'
    simpa [LinkDiagram.outSlot, LinkDiagram.inSlot] using this
  have hopp : E.opposite (z, M.s) = (z, M.s + 2) := rfl
  have hloop : ∀ {x}, x = (z, M.s) ∨ x = (z, M.s + 1) →
      V.LiesOn (.inl x) (i, t) ∧ (∀ q, V.LiesOn (.inl x) q → V.LiesOn (.inl (z, M.s)) q) ∧
        markedCircle (.inl x) B = markedCircle M.loopPoint B := by
    rintro x (rfl | rfl)
    · exact ⟨hlie, fun _ hq => hq, rfl⟩
    · refine ⟨hedge ▸ V.liesOn_edge hlie, fun q hq => ?_, M.markedCircle_loop_succ B⟩
      have := V.liesOn_edge hq
      rwa [← hedge, E.edge_edge] at this
  have hstrand : ∀ {x}, x = (z, M.s + 2) ∨ x = (z, M.s + 3) →
      markedCircle (.inl x) B = markedCircle M.strandPoint B := by
    rintro x (rfl | rfl)
    exacts [rfl, M.markedCircle_strand_succ B]
  have hfar : ∀ {q}, V.LiesOn (.inl (z, M.s)) (i, q) → F.radius < |L.curve F.component q 0| :=
    fun {q} hq => by
      have hi' : i = F.component := Fin.ext hi
      have := hU _ (hE _ hq)
      rw [← F.bentCurve_apply_zero θ d]
      exact hi' ▸ this
  rcases hdir with hd₁ | hd₁
  · -- the loop leaves by the top, so it turns at `b`
    obtain ⟨hout, hinn⟩ : ((z, E.outSlot z true) = (z, M.s) ∨
        (z, E.outSlot z true) = (z, M.s + 1)) ∧
        ((z, E.inSlot z true) = (z, M.s + 2) ∨ (z, E.inSlot z true) = (z, M.s + 3)) := by
      rcases hd₁ with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      exacts [⟨.inl e₁, .inl e₂⟩, ⟨.inr e₁, .inr e₂⟩]
    obtain ⟨hlt, hback, hcirc⟩ := hloop hout
    obtain ⟨hi₁, δ, hδ, ⟨k, hk⟩, hfree⟩ := V.liesOn_outSlot.1 hlt
    simp only at hi₁ hk
    have htb : t = b := ht.resolve_left fun hta => by
      have hpos : (0 : ℝ) < ((m - k : ℤ) : ℝ) := by push_cast; linarith [hτ.1]
      have hone : (1 : ℤ) ≤ m - k := by exact_mod_cast hpos
      have hone' : (1 : ℝ) ≤ ((m - k : ℤ) : ℝ) := by exact_mod_cast hone
      push_cast at hone'
      have hlast := hfar (hback (i, F.last) (V.liesOn_outSlot.2 ⟨hi₁, F.last - τ,
        by linarith [hτ.2, hT.lt_last], ⟨m, by show F.last = _; linarith⟩, fun ε hε =>
          hfree ε ⟨hε.1, by linarith [hε.2, F.last_lt, hT.first_lt]⟩⟩))
      exact hlast.ne' (F.abs_apply_zero_ends (.inr rfl))
    cases e
    · exact ⟨fun he => by simp [htb] at he, fun _ => hstrand hinn⟩
    · exact ⟨fun _ => hcirc, fun he => by simp [htb] at he⟩
  · -- the loop arrives at the top, so it turns at `a`
    obtain ⟨hinn, hout⟩ : ((z, E.inSlot z true) = (z, M.s) ∨
        (z, E.inSlot z true) = (z, M.s + 1)) ∧
        ((z, E.outSlot z true) = (z, M.s + 2) ∨ (z, E.outSlot z true) = (z, M.s + 3)) := by
      rcases hd₁ with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      exacts [⟨.inl e₁, .inl e₂⟩, ⟨.inr e₁, .inr e₂⟩]
    obtain ⟨hlt, hback, hcirc⟩ := hloop hinn
    obtain ⟨hi₁, δ, hδ, ⟨k, hk⟩, hfree⟩ := V.liesOn_inSlot.1 hlt
    simp only at hi₁ hk
    have htb : t ≠ b := fun htb => by
      have hpos : (0 : ℝ) < ((k - m : ℤ) : ℝ) := by push_cast; linarith [hτ.2]
      have hone : (1 : ℤ) ≤ k - m := by exact_mod_cast hpos
      have hone' : (1 : ℝ) ≤ ((k - m : ℤ) : ℝ) := by exact_mod_cast hone
      push_cast at hone'
      have hfirst := hfar (hback (i, F.first) (V.liesOn_inSlot.2 ⟨hi₁, τ - F.first,
        by linarith [hτ.1, hT.first_lt], ⟨m, by show F.first = _; linarith⟩, fun ε hε =>
          hfree ε ⟨hε.1, by linarith [hε.2, F.last_lt, hT.lt_last]⟩⟩))
      exact hfirst.ne' (F.abs_apply_zero_ends (.inl rfl))
    cases e
    · exact ⟨fun _ => hcirc, fun he => by simp [htb] at he⟩
    · exact ⟨fun he => absurd (he.1 rfl) htb, fun _ => hstrand hout⟩

end Link.FarArc

end Canon
