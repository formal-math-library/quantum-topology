import Canon.Other.Proofs.Lemmas.Knot.Satellite.LoopModelBlackboard
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode
import Canon.Other.Proofs.Lemmas.Knot.WhiteheadDouble.Visits

/-!
# The diagram of a thin flattened pattern

A thin copy of the flattened Whitehead pattern in the blackboard coordinates of a knot is in
general position, and its diagram is the doubled code of the diagram of the knot cut at the clasp.

## Main results

* `Canon.DoublePattern.isIso_whiteheadDouble`: a link that crosses itself at the visits of the
  doubled code has that code.
* `Canon.DoublePattern.exists_isProjectionOf_double`: thin flattened patterns have doubled
  diagrams.
-/

noncomputable section

open Set Filter Function Real
open scoped Topology ContDiff

namespace Canon.DoublePattern

open LinkDiagram

variable {D : LinkDiagram} {K : CutDiagram} {ψ : Fin K.numCrossings ≃ Fin D.numCrossings}
  {σ : Bool}

/-- A link whose crossings are at the visits of the doubled code, with its signs, has that code
and the writhe of its clasp. -/
theorem isIso_whiteheadDouble {x : Fin D.numCrossings × Bool → ℝ} (h : IsCutOrder D K ψ x)
    {phase : (Fin D.numCrossings × Bool) × Fin 2 × Fin 2 → ℝ} (habs : ∀ u, |phase u| ≤ 1 / 10)
    (hmono : ∀ v w k p q, IsBefore x (v, p) (w, q) → phase (v, k, p) < phase (w, k, q))
    {L : Link} {D' : LinkDiagram} (hD' : D'.IsProjectionOf L) (i : Fin L.numComponents)
    (hi : ∀ j, j = i) (hP : L.IsCrossingList fun y => (i, visitTime phase (visitAt ψ σ y)))
    (hsign : ∀ g, 0 < Link.planeCross
        (deriv (L.shadow i) (visitTime phase (visitAt ψ σ (g, true))))
        (deriv (L.shadow i) (visitTime phase (visitAt ψ σ (g, false)))) ↔
      isPositiveAt ψ σ g = true) :
    D'.toUnorientedDiagram.IsIso (K.whiteheadDouble σ) ∧
      D'.writhe = if σ then -2 else 2 := by
  obtain ⟨e, ⟨-, hord⟩, hfree, hs⟩ := hD'.exists_equiv hP
  have hpos : ∀ c, D'.isPositive c = isPositiveAt ψ σ (e c) := fun c => by
    rw [Bool.eq_iff_iff, hs c, hsign]
  set T : Fin D'.numCrossings × Bool → ℝ := fun y =>
    visitTime phase (visitAt ψ σ (e y.1, y.2)) with hTdef
  let φ : Fin D'.numCrossings × Fin 4 → Fin (K.whiteheadDouble σ).numCrossings × Fin 4 :=
    fun y => (K.doubleIndex (e y.1), y.2 + if turnAt ψ σ (e y.1) then 2 else 0)
  have hin : ∀ y : Fin D'.numCrossings × Bool,
      φ (y.1, D'.inSlot y.1 y.2) = entry ψ σ (visitAt ψ σ (e y.1, y.2)) := fun y => by
    rw [entry_visitAt, ← hpos y.1]
    rfl
  have hout : ∀ y : Fin D'.numCrossings × Bool,
      φ (y.1, D'.outSlot y.1 y.2) = exit ψ σ (visitAt ψ σ (e y.1, y.2)) := fun y => by
    rw [exit, ← hin y]
    refine Prod.ext rfl ?_
    simp only [φ, outSlot_eq_inSlot_add_two]
    abel
  have key : ∀ y : Fin D'.numCrossings × Bool,
      φ (D'.edge (y.1, D'.outSlot y.1 y.2)) =
        (K.whiteheadDouble σ).edge (φ (y.1, D'.outSlot y.1 y.2)) := fun y => by
    obtain ⟨w, hw, -, hmin⟩ := hord y
    rw [hw, hin, hout]
    set ty := T y with hty
    set tw := T w with htw
    have hmem : ∀ z, visitTime phase z ∈ Ico (claspTimes 0) (claspTimes 0 + 1) :=
      fun z => visitTime_mem habs z
    have hz : ∀ z : DoubleVisit D, ∃ q : Fin D'.numCrossings × Bool, T q = visitTime phase z ∧
        circleGap ty tw ≤ circleGap ty (T q) := fun z => by
      obtain ⟨⟨g, β⟩, rfl⟩ := visitAt_surjective ψ σ z
      exact ⟨(e.symm g, β), by simp [T], hmin (e.symm g, β) rfl⟩
    have gap : ∀ a ∈ Ico (claspTimes 0) (claspTimes 0 + 1),
        ∀ b ∈ Ico (claspTimes 0) (claspTimes 0 + 1),
          (a < b → circleGap a b = b - a) ∧ (b ≤ a → circleGap a b = b - a + 1) :=
      fun a ha b hb =>
        ⟨fun hab => circleGap_eq (by linarith) (by linarith [ha.1, hb.2]) ⟨0, by push_cast; ring⟩,
          fun hab => circleGap_eq (by linarith [ha.2, hb.1]) (by linarith) ⟨1, by push_cast; ring⟩⟩
    refine (edge_exit h habs hmono (fun z hzI => ?_) ?_).symm
    · obtain ⟨h1, h2⟩ := hzI
      obtain ⟨q, hq, hle⟩ := hz z
      change ty < _ at h1
      change _ < tw at h2
      rw [← hq] at h1 h2
      rw [(gap ty (hmem _) tw (hmem _)).1 (h1.trans h2),
        (gap ty (hmem _) _ (hq ▸ hmem z)).1 h1] at hle
      linarith
    rcases lt_or_ge ty tw with hlt | hge
    · exact .inl hlt
    have hg := (gap ty (hmem _) tw (hmem _)).2 hge
    refine .inr ⟨fun z => not_lt.1 fun hlt => ?_, fun z => not_lt.1 fun hlt => ?_⟩ <;>
      obtain ⟨q, hq, hle⟩ := hz z <;> rw [← hq] at hlt
    · change ty < _ at hlt
      rw [hg, (gap ty (hmem _) _ (hq ▸ hmem z)).1 hlt] at hle
      linarith [(hmem z).2, (hmem (visitAt ψ σ (e w.1, w.2))).1]
    · change _ < tw at hlt
      rw [hg, (gap ty (hmem _) _ (hq ▸ hmem z)).2 (hlt.le.trans hge)] at hle
      linarith
  refine ⟨⟨?_, e.trans K.doubleIndex, fun c => turnAt ψ σ (e c), fun y => ?_⟩, ?_⟩
  · rw [CutDiagram.numFreeCircles_whiteheadDouble, hfree, Nat.card_eq_zero]
    exact .inl ⟨fun j => j.2 (.inr 0, true) (hi j.1).symm⟩
  · show φ (D'.edge y) = _
    obtain ⟨z, rfl | rfl⟩ := D'.exists_outgoing y
    · exact key z
    · rw [D'.edge_edge]
      exact ((congrArg _ (key z)).trans ((K.whiteheadDouble σ).edge_edge _)).symm
  · rw [writhe, ← sum_sign (D := D) ψ σ]
    exact Fintype.sum_equiv e _ _ fun c => by simp [LinkDiagram.sign, hpos]

lemma deriv_spread_one_eq_zero {c : ℝ} (h : 24 / 25 ≤ |c|) : deriv (spread 1) c = 0 := by
  rcases le_abs.1 h with h | h
  · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => ?_)
    rw [spread_one_of_ge h]
    exact spread_mem.2
  · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => ?_)
    rw [spread_one_of_le (by linarith)]
    exact spread_mem.1

lemma mate_claspTimes {j j' : Fin 4}
    (hS : sin (2 * π * claspTimes j') = -sin (2 * π * claspTimes j))
    (hC : cos (2 * π * claspTimes j') = cos (2 * π * claspTimes j)) : j' = j.rev := by
  have h7 : (0 : ℝ) < √7 := sqrt_pos.2 (by norm_num)
  rw [(trig_claspTimes j).1, (trig_claspTimes j').1] at hS
  rw [(trig_claspTimes j).2, (trig_claspTimes j').2] at hC
  fin_cases j <;> fin_cases j' <;>
    first | rfl | (exfalso; simp at hS hC; linarith)

lemma trig_claspTimes_rev (j : Fin 4) :
    sin (2 * π * claspTimes j.rev) = -sin (2 * π * claspTimes j) ∧
      cos (2 * π * claspTimes j.rev) = cos (2 * π * claspTimes j) := by
  rw [(trig_claspTimes _).1, (trig_claspTimes _).1, (trig_claspTimes _).2, (trig_claspTimes _).2]
  fin_cases j <;> simp

/-- The two passes through a crossing of the clasp are opposite, the upper one where the height is
positive. -/
lemma exists_claspPass (ψ : Fin K.numCrossings ≃ Fin D.numCrossings) (σ : Bool) (k : Fin 2) :
    ∃ j : Fin 4, visitAt ψ σ (.inr k, true) = (.inr j : DoubleVisit D) ∧
      visitAt ψ σ (.inr k, false) = (.inr j.rev : DoubleVisit D) ∧
      0 < (if σ then 1 else -1) * sin (2 * π * claspTimes j) * cos (2 * π * claspTimes j) := by
  have h7 : (0 : ℝ) < √7 := sqrt_pos.2 (by norm_num)
  refine ⟨![![1, 2], ![3, 0]] k (if true = σ then 1 else 0), rfl, congrArg Sum.inr ?_, ?_⟩
  · revert σ k; decide
  · rw [(trig_claspTimes _).1, (trig_claspTimes _).2]
    cases σ <;> fin_cases k <;> simp [h7]

/-- Every pass through the clasp is at one of its crossings, with the opposite one. -/
lemma exists_visitAt_clasp (ψ : Fin K.numCrossings ≃ Fin D.numCrossings) (σ : Bool) (j : Fin 4) :
    ∃ k β, visitAt ψ σ (.inr k, β) = (.inr j : DoubleVisit D) ∧
      visitAt ψ σ (.inr k, !β) = (.inr j.rev : DoubleVisit D) := by
  have : ∀ (σ : Bool) (j : Fin 4), ∃ (k : Fin 2) (β : Bool),
      ![![(1 : Fin 4), 2], ![3, 0]] k (if β = σ then 1 else 0) = j ∧
        ![![(1 : Fin 4), 2], ![3, 0]] k (if (!β) = σ then 1 else 0) = j.rev := by decide
  obtain ⟨k, β, e₁, e₂⟩ := this σ j
  exact ⟨k, β, congrArg Sum.inr e₁, congrArg Sum.inr e₂⟩

/-- A parameter that is over no crossing, with room to either side. -/
lemma exists_cut {M : Link} (W : D.Drawing M) :
    ∃ c δ : ℝ, c ∈ Ioo (0 : ℝ) 1 ∧ 0 < δ ∧ δ ≤ 1 ∧ (∀ v (k : ℤ), (W.strand v).2 ≠ c + k) ∧
      ∀ v, c + δ < W.cutParam c v ∧ W.cutParam c v < c + 1 - δ := by
  obtain ⟨c, hc, hne⟩ := ((Ioo_infinite (zero_lt_one' ℝ)).sdiff
    (finite_range fun v => (W.strand v).2)).nonempty
  have hc' : ∀ v (k : ℤ), (W.strand v).2 ≠ c + k := fun v k e => hne ⟨v, by
    have hv := ((W.mem_range _).1 ⟨v, rfl⟩).1
    obtain rfl := Link.sub_eq_zero_of_mem_Ico (Ioo_subset_Ico_self hc) hv e
    simpa using e⟩
  have hev : ∀ v, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      c + δ < W.cutParam c v ∧ W.cutParam c v < c + 1 - δ := fun v => by
    obtain ⟨h1, h2⟩ := W.cutParam_mem hc' v
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (W.cutParam c v - c)
      (c + 1 - W.cutParam c v) from lt_min (by linarith) (by linarith))] with δ hδ
    obtain ⟨h3, h4⟩ := lt_min_iff.1 hδ.2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨δ, hδ, hδ'⟩ := ((eventually_all.2 hev).and (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
  exact ⟨c, δ, hc, hδ'.1, hδ'.2, hc', hδ⟩

/-- For small sizes the thin flattened pattern in the blackboard coordinates of a drawn knot, its
band spread over all but a short arc at the cut, has the doubled code of the cut diagram. -/
theorem exists_isProjectionOf_double {M : Link} (hM : M.IsKnot) (hD : D.IsProjectionOf M)
    (i : Fin M.numComponents) (σ : Bool) :
    ∃ (K : CutDiagram) (ψ : Fin K.numCrossings ≃ Fin D.numCrossings) (h : CircleReparam),
      (∀ y, D.edge (Prod.map ψ id y) = Prod.map ψ id (K.closeEdge y)) ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ L, IsLoopLink (blackboardFrame (M.curve i))
          (thinLoop ε fun t => (h.toFun (curve (if σ then 1 else -1) 1 t).1,
            (curve (if σ then 1 else -1) 1 t).2)) L →
          ∃ D' : LinkDiagram, D'.IsProjectionOf L ∧
            D'.toUnorientedDiagram.IsIso (K.whiteheadDouble σ) ∧
              D'.writhe = if σ then -2 else 2 := by
  have hknot : D.IsKnotDiagram := hD.represents.isKnotDiagram_iff.2 hM
  obtain ⟨W⟩ := hD.nonempty_drawing
  obtain ⟨c, δ, hc01, hδ0, hδ1, hc, hδ⟩ := exists_cut W
  obtain ⟨K, ψ, hcut⟩ := exists_isCutOrder W hM hknot hc
  set s : ℝ := if σ then 1 else -1 with hs
  set Φ := bandReparam c δ hδ0 hδ1 with hΦ
  refine ⟨K, ψ, Φ, hcut.closeEdge, ?_⟩
  clear_value s
  have : Subsingleton (Fin M.numComponents) := by
    rw [show M.numComponents = 1 from hM]; infer_instance
  set xv := W.cutParam c with hxv
  filter_upwards [W.eventually_exists_cableTiming_near (fun _ => 2) (half_pos hδ0),
    M.eventually_shiftedShadow_meet i (W.generic.immersed i) (half_pos hδ0),
    self_mem_nhdsWithin] with ε ⟨τ, hτ, hnear⟩ ⟨hframe, hmeet⟩ (hε : 0 < ε) L hL
  -- the levels of the visits
  choose lift₀ hlift₀ using fun v => W.exists_cutParam_eq c v
  let lev : (Fin D.numCrossings × Bool) × Fin 2 × Fin 2 → ℝ := fun u =>
    τ (toCableVisit u) + lift₀ u.1
  have hlev : ∀ u, lev u ∈ Ioo (c + 2 * δ / 5) (c + 1 - 2 * δ / 5) := fun u => by
    have h1 := abs_lt.1 (hnear (toCableVisit u))
    have h2 := hδ u.1
    have h3 := hlift₀ u.1
    simp only [lev, toCableVisit] at h1 h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  choose phase habs hphase using fun u => exists_bandReparam_eq hδ0 hδ1 (hlev u)
  have hmono : ∀ v w k p q, IsBefore xv (v, p) (w, q) → phase (v, k, p) < phase (w, k, q) :=
    fun v w k p q hb => by
      refine Φ.strictMono.lt_iff_lt.1 ?_
      rw [hphase, hphase]
      rcases hb with hlt | ⟨rfl, hpq⟩
      · have hl : ∀ v, ((lift₀ v : ℤ) : ℝ) ∈ Ioo (-1 : ℝ) 2 := fun v => by
          have h1 := ((W.mem_range _).1 ⟨v, rfl⟩).1
          have h2 := W.cutParam_mem hc v
          have h3 := hlift₀ v
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hc01.1, hc01.2]
        have hm : |lift₀ v - lift₀ w| ≤ 3 := by
          have : |((lift₀ v - lift₀ w : ℤ) : ℝ)| ≤ ((3 : ℤ) : ℝ) := abs_le.2 ⟨by
            push_cast; linarith [(hl v).1, (hl w).2], by push_cast; linarith [(hl v).2, (hl w).1]⟩
          exact_mod_cast this
        have := hτ.order (toCableVisit (v, k, p)) (toCableVisit (w, k, q)) _ hm (by
          have h1 := hlift₀ v
          have h2 := hlift₀ w
          simp only [toCableVisit, xv] at hlt ⊢
          push_cast; linarith)
        simp only [lev]
        push_cast at this
        linarith
      · have := hτ.place (toCableVisit (v, k, p)) (toCableVisit (v, k, q)) rfl rfl hpq
        simp only [lev]
        linarith
  set T : DoubleVisit D → ℝ := visitTime phase with hT
  -- the shadow and the height of the link
  obtain ⟨e, he⟩ := hL
  let X : ℝ → ℝ := fun t => Φ.toFun (2 / 3 * sin (2 * π * t))
  let r : ℝ → ℝ := fun t => -spread 1 (cos (2 * π * t))
  let H : ℝ → ℝ := fun t => s * sin (2 * π * t) * lift 1 (sin (2 * π * t)) * cos (2 * π * t)
  have hsh : ∀ t, L.shadow (e 0) t = M.shiftedShadow i (ε * r t) (X t) := fun t => by
    simp only [Link.shadow, he, blackboardFrame, linFrame, thinLoop, curve, blackboardField,
      Link.shiftedShadow, Link.shadowNormal, Link.deriv_shadow, X, r]
    simp
  have hz : ∀ t, L.curve (e 0) t 2 = M.curve i (X t) 2 + ε * H t := fun t => by
    simp only [he, blackboardFrame, linFrame, thinLoop, curve, blackboardField, X, H]
    simp
  have hr : ∀ t, r t ∈ Icc (-1 : ℝ) 0 := fun t => by
    have := spread_mem (c := cos (2 * π * t))
    exact ⟨by simp only [r]; linarith [this.2], by simp only [r]; linarith [this.1]⟩
  have hper : ∀ (t : ℝ) (m : ℤ), sin (2 * π * (t + m)) = sin (2 * π * t) ∧
      cos (2 * π * (t + m)) = cos (2 * π * t) := fun t m => by
    rw [show 2 * π * (t + m) = 2 * π * t + m * (2 * π) by ring]
    exact ⟨sin_add_int_mul_two_pi _ _, cos_add_int_mul_two_pi _ _⟩
  have hstrand : ∀ (k : Fin 2) a (m : ℤ), |a| ≤ 1 / 10 →
      X (strandTime k a + m) = Φ.toFun a ∧ r (strandTime k a + m) = -((k : ℕ) : ℝ) ∧
        H (strandTime k a + m) = 0 := fun k a m ha => by
    simp only [X, r, H, (hper _ _).1, (hper _ _).2]
    refine ⟨?_, by rw [spread_strandTime k ha], ?_⟩
    · rw [(trig_strandTime k ha).1]; ring_nf
    · rw [(trig_strandTime k ha).1, lift_one_of_le (by
        rw [abs_le] at ha ⊢; constructor <;> linarith)]
      ring
  have hclasp : ∀ j, (∃ n : ℤ, X (claspTimes j) = c + n) ∧
      r (claspTimes j.rev) = r (claspTimes j) ∧
      H (claspTimes j) = s * sin (2 * π * claspTimes j) * cos (2 * π * claspTimes j) := fun j => by
    obtain ⟨hS, hC⟩ := trig_claspTimes j
    obtain ⟨h1, h2⟩ := bandReparam_half (c := c) hδ0 hδ1
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨![1, 1, 0, 0] j, ?_⟩
      simp only [X, hS, hΦ]
      fin_cases j <;> norm_num <;> norm_num at h1 h2 <;> assumption
    · simp only [r, (trig_claspTimes_rev j).2]
    · simp only [H, lift]
      rw [Real.smoothTransition.one_of_one_le (by
        rw [hS]; fin_cases j <;> norm_num)]
      ring
  have hTu : ∀ u (m : ℤ), X (T (.inl u) + m) = lev u ∧ r (T (.inl u) + m) = -((u.2.1 : ℕ) : ℝ) ∧
      H (T (.inl u) + m) = 0 := fun u m => by
    obtain ⟨h1, h2, h3⟩ := hstrand u.2.1 (phase u) m (habs u)
    exact ⟨h1.trans (hphase u), h2, h3⟩
  have hpar : ∀ a : D.CableVisit fun _ => 2, (W.parallelOf a).1 = i ∧
      W.shift ε (W.parallelOf a) = ε * -((a.2.1 : ℕ) : ℝ) := fun a =>
    ⟨Subsingleton.elim _ _, by simp [Drawing.shift, Drawing.parallelOf, mul_comm]⟩
  have hcs : ∀ u, M.shiftedShadow i (ε * -((u.2.1 : ℕ) : ℝ)) (lev u) =
      M.shiftedShadow (W.parallelOf (toCableVisit u)).1
        (W.shift ε (W.parallelOf (toCableVisit u))) (τ (toCableVisit u)) := fun u => by
    rw [(hpar _).1, (hpar _).2]
    exact M.shiftedShadow_add_int i _ _ _
  -- where the shadow meets itself
  have hcross : ∀ t t', r t = r t' → (∃ m : ℤ, X t' = X t + m) → (∃ m : ℤ, t' = t + m) ∨
      ∃ g β, ∃ m n : ℤ, t = T (visitAt ψ σ (g, β)) + m ∧ t' = T (visitAt ψ σ (g, !β)) + n := by
    rintro t t' hr ⟨k, hk⟩
    simp only [X, ← Φ.map_add_int] at hk
    rcases eq_or_clasp (right_mem_Icc.2 zero_le_one) (Φ.strictMono.injective hk)
      (neg_injective hr).symm with h | ⟨h1, h2, h3⟩
    · exact .inl h
    obtain ⟨j, m, rfl⟩ := exists_claspTimes h1
    obtain ⟨j', n, rfl⟩ := exists_claspTimes (t := t') (by rw [h2, abs_neg, h1])
    simp only [(hper _ _).1, (hper _ _).2] at h2 h3
    obtain rfl := mate_claspTimes h2 h3
    obtain ⟨k, β, e1, e2⟩ := exists_visitAt_clasp ψ σ j
    exact .inr ⟨.inr k, β, m, n, by simp [T, visitTime, e1], by simp [T, visitTime, e2]⟩
  have hband : ∀ t, (∃ (u : ℝ) (k : ℤ), M.IsDoublePoint (i, u) ∧ |X t - u - k| < δ / 2) →
      |2 / 3 * sin (2 * π * t)| ≤ 1 / 10 := by
    rintro t ⟨u, k, hu, hk⟩
    obtain ⟨v, hv⟩ := (W.mem_range (i, Int.fract u)).2 ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      by simpa [Int.fract, sub_eq_add_neg] using (M.isDoublePoint_iff_of_eq_add_int i u (-⌊u⌋)).2 hu⟩
    have hy : X t - ((k + ⌊u⌋ - lift₀ v : ℤ) : ℝ) ∈ Ioo (c + 2 * δ / 5) (c + 1 - 2 * δ / 5) := by
      have h1 := hlift₀ v
      rw [hv] at h1
      have h2 := hδ v
      have h3 := abs_lt.1 hk
      have h4 := Int.fract_add_floor u
      simp only at h1
      push_cast
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    obtain ⟨a, ha, hae⟩ := exists_bandReparam_eq hδ0 hδ1 hy
    have hXa : Φ.toFun (a + ((k + ⌊u⌋ - lift₀ v : ℤ) : ℝ)) =
        Φ.toFun (2 / 3 * sin (2 * π * t)) := by
      rw [Φ.map_add_int, hΦ, hae]; simp [X, hΦ]
    have heq := Φ.strictMono.injective hXa
    have h0 : k + ⌊u⌋ - lift₀ v = 0 := by
      have h5 := abs_le.1 (abs_sin_le_one (2 * π * t))
      have h6 := abs_le.1 ha
      have : |((k + ⌊u⌋ - lift₀ v : ℤ) : ℝ)| < ((1 : ℤ) : ℝ) :=
        abs_lt.2 ⟨by push_cast at heq ⊢; linarith, by push_cast at heq ⊢; linarith⟩
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    rw [h0, Int.cast_zero, add_zero] at heq
    rwa [← heq]
  have key : ∀ t t', L.shadow (e 0) t = L.shadow (e 0) t' → (∃ m : ℤ, t' = t + m) ∨
      ∃ g β, ∃ m n : ℤ, t = T (visitAt ψ σ (g, β)) + m ∧ t' = T (visitAt ψ σ (g, !β)) + n := by
    intro t t' h
    rw [hsh, hsh] at h
    rcases hmeet _ _ _ (hr t) _ (hr t') h with ⟨h1, h2⟩ | h1
    · exact hcross t t' h1 h2
    rcases hmeet _ _ _ (hr t') _ (hr t) h.symm with ⟨h2, k, hk⟩ | h2
    · exact hcross t t' h2.symm ⟨-k, by push_cast; linarith⟩
    obtain ⟨p, m₁, e1⟩ := exists_strandTime (hband t h1)
    obtain ⟨q, m₂, e2⟩ := exists_strandTime (hband t' h2)
    set a := 2 / 3 * sin (2 * π * t) with ha
    set a' := 2 / 3 * sin (2 * π * t') with ha'
    obtain ⟨hX, hR, -⟩ := hstrand p a m₁ (hband t h1)
    obtain ⟨hX', hR', -⟩ := hstrand q a' m₂ (hband t' h2)
    rw [← e1] at hX hR
    rw [← e2] at hX' hR'
    rw [hR, hR', hX, hX'] at h
    rcases hτ.all_meets ⟨i, p⟩ ⟨i, q⟩ (Φ.toFun a) (Φ.toFun a')
      (by simpa only [Drawing.shift, Pi.zero_apply, zero_sub, mul_comm ε] using h) with
      ⟨hpq, m, hm⟩ | ⟨av, m, n, hp, hq, hm, hn⟩
    · obtain rfl : p = q := eq_of_heq (Sigma.mk.inj_iff.1 hpq).2
      exact hcross t t' (hR.trans hR'.symm) ⟨m, by rw [hX, hX', hm]⟩
    obtain ⟨⟨g, β⟩, hg⟩ := visitAt_surjective ψ σ (.inl (av.1, av.2.1, av.2.2) : DoubleVisit D)
    rcases g with g | g
    swap
    · simp [visitAt] at hg
    obtain ⟨u, u', hu, hu', hmate, -⟩ := cableMate_visitAt ψ σ g β
    obtain rfl : u = (av.1, av.2.1, av.2.2) := Sum.inl_injective (hu.symm.trans hg)
    change cableMate av = toCableVisit u' at hmate
    rw [hmate] at hq hn
    have back : ∀ (w : (Fin D.numCrossings × Bool) × Fin 2 × Fin 2) (k : Fin 2) (b : ℝ) (m : ℤ),
        W.parallelOf (toCableVisit w) = ⟨i, k⟩ → |b| ≤ 1 / 10 →
        Φ.toFun b = τ (toCableVisit w) + m → strandTime k b = T (.inl w) := fun w k b m hw hb hm => by
      obtain rfl : w.2.1 = k :=
        Fin.ext (congrArg (fun z : W.Parallels (fun _ => 2) => (z.2 : ℕ)) hw)
      have h1 := bandReparam_mem (c := c) hδ0 hδ1 hb
      have h2 := hlev w
      rw [← hΦ, hm] at h1
      have : |((m - lift₀ w.1 : ℤ) : ℝ)| < ((1 : ℤ) : ℝ) := by
        simp only [lev] at h2
        exact abs_lt.2 ⟨by push_cast; linarith [h1.1, h2.2], by push_cast; linarith [h1.2, h2.1]⟩
      have hml : m = lift₀ w.1 := sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast this))
      obtain rfl : b = phase w := Φ.strictMono.injective (by rw [hphase, hm, hml])
      rfl
    refine .inr ⟨.inl g, β, m₁, m₂, ?_, ?_⟩
    · rw [hg, ← back (av.1, av.2.1, av.2.2) p a m hp (hband t h1) hm]; exact e1
    · rw [hu', ← back u' q a' n hq (hband t' h2) hn]; exact e2
  -- the crossings
  set P : ((Fin K.numCrossings × Fin 2 × Fin 2) ⊕ Fin 2) × Bool → Fin L.numComponents × ℝ :=
    fun y => (e 0, T (visitAt ψ σ y)) with hP
  have hlist : L.IsCrossingList P := by
    have hmeets : ∀ g, L.shadow (e 0) (T (visitAt ψ σ (g, true))) =
        L.shadow (e 0) (T (visitAt ψ σ (g, false))) := fun g => by
      rw [hsh, hsh]
      rcases g with g | k
      · obtain ⟨u, u', hu, hu', hmate, -⟩ := cableMate_visitAt ψ σ g true
        rw [Bool.not_true] at hu'
        rw [hu, hu', ← add_zero (T (.inl u)), ← add_zero (T (.inl u')), ← Int.cast_zero,
          (hTu u 0).1, (hTu u 0).2.1, (hTu u' 0).1, (hTu u' 0).2.1, hcs, hcs, ← hmate]
        exact hτ.meet _
      · obtain ⟨j, e₁, e₂, -⟩ := exists_claspPass ψ σ k
        simp only [T, visitTime, e₁, e₂, Sum.elim_inr]
        obtain ⟨⟨n, hn⟩, hj, -⟩ := hclasp j
        obtain ⟨⟨n', hn'⟩, -, -⟩ := hclasp j.rev
        rw [hn, hn', hj, M.shiftedShadow_add_int, M.shiftedShadow_add_int]
    have hheight : ∀ g, L.curve (e 0) (T (visitAt ψ σ (g, false))) 2 <
        L.curve (e 0) (T (visitAt ψ σ (g, true))) 2 := fun g => by
      rw [hz, hz]
      rcases g with g | k
      · obtain ⟨u, u', hu, hu', hmate, htrue⟩ := cableMate_visitAt ψ σ g true
        rw [Bool.not_true] at hu'
        rw [hu, hu', ← add_zero (T (.inl u)), ← add_zero (T (.inl u')), ← Int.cast_zero,
          (hTu u 0).1, (hTu u 0).2.2, (hTu u' 0).1, (hTu u' 0).2.2, mul_zero, add_zero, add_zero]
        simp only [lev, M.curve_add_int]
        have := hτ.higher (toCableVisit u) (by simp [toCableVisit, htrue])
        rwa [hmate, (hpar _).1, (hpar _).1] at this
      · obtain ⟨j, e₁, e₂, hu⟩ := exists_claspPass ψ σ k
        rw [← hs] at hu
        simp only [T, visitTime, e₁, e₂, Sum.elim_inr]
        obtain ⟨⟨n, hn⟩, -, hj⟩ := hclasp j
        obtain ⟨⟨n', hn'⟩, -, hj'⟩ := hclasp j.rev
        obtain ⟨hS, hC⟩ := trig_claspTimes_rev j
        rw [hn, hn', hj, hj', hS, hC, M.curve_add_int, M.curve_add_int]
        nlinarith [mul_pos hε hu]
    refine ⟨hmeets, hheight, fun y z ⟨_, m, hm⟩ => ?_, fun p q hpq hlt => ?_⟩
    · have h1 := visitTime_mem habs (visitAt ψ σ y)
      have h2 := visitTime_mem habs (visitAt ψ σ z)
      simp only [P, T] at hm
      have : |((m : ℤ) : ℝ)| < ((1 : ℤ) : ℝ) :=
        abs_lt.2 ⟨by push_cast; linarith [h1.1, h1.2, h2.1, h2.2],
          by push_cast; linarith [h1.1, h1.2, h2.1, h2.2]⟩
      obtain rfl := Int.abs_lt_one_iff.1 (by exact_mod_cast this : |m| < 1)
      exact visitAt_injective ψ σ
        (visitTime_injective hcut habs hmono (by simpa using hm.symm))
    obtain ⟨p₁, p₂⟩ := p
    obtain ⟨q₁, q₂⟩ := q
    obtain ⟨x₁, rfl⟩ := e.surjective p₁
    obtain ⟨x₂, rfl⟩ := e.surjective q₁
    obtain rfl := Subsingleton.elim x₁ 0
    obtain rfl := Subsingleton.elim x₂ 0
    rcases key p₂ q₂ hpq with ⟨m, rfl⟩ | ⟨g, β, m, n, rfl, rfl⟩
    · simp only [L.curve_add_int] at hlt
      exact absurd hlt (lt_irrefl _)
    cases β
    · simp only [Bool.not_false, L.curve_add_int] at hlt
      exact absurd hlt (hheight g).not_gt
    · exact ⟨g, ⟨rfl, m, rfl⟩, ⟨rfl, n, rfl⟩⟩
  -- the velocities
  have hlevel : ∀ t, HasDerivAt (fun t => 2 / 3 * sin (2 * π * t))
      (2 / 3 * (cos (2 * π * t) * (2 * π))) t := fun t => by
    simpa [mul_assoc] using (((hasDerivAt_id t).const_mul (2 * π)).sin).const_mul (2 / 3 : ℝ)
  have hplace : ∀ t, HasDerivAt r
      (-(deriv (spread 1) (cos (2 * π * t)) * (-sin (2 * π * t) * (2 * π)))) t := fun t => by
    have hc : HasDerivAt (fun t => cos (2 * π * t)) (-sin (2 * π * t) * (2 * π)) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * π)).cos
    exact ((hasDerivAt_spread 1 _).differentiableAt.hasDerivAt.comp t hc).neg
  have hd : ∀ t, HasDerivAt (L.shadow (e 0))
      ((deriv Φ.toFun (2 / 3 * sin (2 * π * t)) * (2 / 3 * (cos (2 * π * t) * (2 * π)))) •
        deriv (M.shiftedShadow i (ε * r t)) (X t) +
        (ε * -(deriv (spread 1) (cos (2 * π * t)) * (-sin (2 * π * t) * (2 * π)))) •
          M.shadowNormal i (X t)) t := fun t => by
    rw [funext hsh]
    exact hasDerivAt_strip ε ((Φ.differentiable _).hasDerivAt.comp t (hlevel t)) (hplace t)
  have himm : ∀ j t, deriv (L.shadow j) t ≠ 0 := fun j t h0 => by
    obtain ⟨x₁, rfl⟩ := e.surjective j
    obtain rfl := Subsingleton.elim x₁ 0
    rw [(hd t).deriv] at h0
    have hn := hframe (X t) (r t) (hr t)
    have h1 := congrArg (fun v => Link.planeCross v (M.shadowNormal i (X t))) h0
    have h2 := congrArg (Link.planeCross (deriv (M.shiftedShadow i (ε * r t)) (X t))) h0
    simp only [Link.planeCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h1 h2 hn
    rcases deriv_ne_zero (right_mem_Icc.2 zero_le_one) t with h | h <;> refine h ?_
    · rw [(hlevel t).deriv]
      rcases mul_eq_zero.1 (show deriv Φ.toFun (2 / 3 * sin (2 * π * t)) *
          (2 / 3 * (cos (2 * π * t) * (2 * π))) = 0 from
        (mul_eq_zero.1 (by linear_combination h1)).resolve_right hn.ne') with h | h
      · exact absurd h (Φ.deriv_pos _).ne'
      · exact h
    · rw [show (fun t => -spread 1 (cos (2 * π * t))) = r from rfl, (hplace t).deriv]
      exact (mul_eq_zero.1 ((mul_eq_zero.1 (by linear_combination h2)).resolve_right
        hn.ne')).resolve_left hε.ne'
  have hsign : ∀ g, Link.planeCross (deriv (L.shadow (e 0)) (T (visitAt ψ σ (g, true))))
        (deriv (L.shadow (e 0)) (T (visitAt ψ σ (g, false)))) ≠ 0 ∧
      (0 < Link.planeCross (deriv (L.shadow (e 0)) (T (visitAt ψ σ (g, true))))
          (deriv (L.shadow (e 0)) (T (visitAt ψ σ (g, false)))) ↔
        isPositiveAt ψ σ g = true) := fun g => by
    rw [(hd _).deriv, (hd _).deriv]
    rcases g with g | k
    · obtain ⟨u, u', hu, hu', hmate, htrue⟩ := cableMate_visitAt ψ σ g true
      rw [Bool.not_true] at hu'
      have hflat : ∀ w, deriv (spread 1) (cos (2 * π * T (.inl w))) = 0 := fun w => by
        refine deriv_spread_one_eq_zero ?_
        obtain ⟨h1, h2⟩ := abs_le.1 (habs w)
        simp only [T, visitTime, Sum.elim_inl, (trig_strandTime _ (habs w)).2]
        have hsq : (24 / 25 : ℝ) ≤ √(1 - (3 * phase w / 2) ^ 2) := le_sqrt_of_sq_le (by nlinarith)
        generalize w.2.1 = k
        fin_cases k <;> simp [abs_of_nonneg (sqrt_nonneg _), hsq]
      have hvel : ∀ w, ∃ μ : ℝ, (if w.2.1 = 1 then 0 < μ else μ < 0) ∧
          (deriv Φ.toFun (2 / 3 * sin (2 * π * T (.inl w))) *
              (2 / 3 * (cos (2 * π * T (.inl w)) * (2 * π)))) •
            deriv (M.shiftedShadow i (ε * r (T (.inl w)))) (X (T (.inl w))) +
            (ε * -(deriv (spread 1) (cos (2 * π * T (.inl w))) *
              (-sin (2 * π * T (.inl w)) * (2 * π)))) • M.shadowNormal i (X (T (.inl w))) =
          μ • deriv (M.shiftedShadow (W.parallelOf (toCableVisit w)).1
            (W.shift ε (W.parallelOf (toCableVisit w)))) (τ (toCableVisit w)) := fun w => by
        refine ⟨deriv Φ.toFun (2 / 3 * sin (2 * π * T (.inl w))) *
          (2 / 3 * (cos (2 * π * T (.inl w)) * (2 * π))), ?_, ?_⟩
        · have hp := mul_pos (Φ.deriv_pos (2 / 3 * sin (2 * π * T (.inl w))))
            (show (0 : ℝ) < 2 / 3 * (√(1 - (3 * phase w / 2) ^ 2) * (2 * π)) by
              have : 0 < 1 - (3 * phase w / 2) ^ 2 := by
                obtain ⟨h1, h2⟩ := abs_le.1 (habs w); nlinarith
              positivity)
          rw [show cos (2 * π * T (.inl w)) = _ from (trig_strandTime w.2.1 (habs w)).2]
          generalize w.2.1 = k
          fin_cases k <;> simp <;> linarith
        · rw [hflat w, zero_mul, neg_zero, mul_zero, zero_smul, add_zero,
            ← add_zero (T (.inl w)), ← Int.cast_zero, (hTu w 0).1, (hTu w 0).2.1, (hpar _).1,
            (hpar _).2]
          simp only [lev, M.deriv_shiftedShadow_add_int]
          rfl
      rw [hu, hu']
      obtain ⟨μ, hμ, hd₁⟩ := hvel u
      obtain ⟨μ', hμ', hd₂⟩ := hvel u'
      rw [hd₁, hd₂]
      obtain ⟨hne, hiff⟩ := hτ.positive (toCableVisit u) (by simp [toCableVisit, htrue])
      rw [hmate] at hne hiff
      have hk : isPositiveAt ψ σ (.inl g) =
          (D.isPositive (toCableVisit u).1.1 ^^ decide (u'.2.1 ≠ u.2.1)) := by
        obtain ⟨c, a, b⟩ := g
        obtain rfl := Sum.inl_injective hu
        obtain rfl := Sum.inl_injective hu'
        rfl
      generalize D.isPositive (toCableVisit u).1.1 = pos at hiff hk
      simp only [Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hne hiff ⊢
      generalize (deriv (M.shiftedShadow _ _) (τ (toCableVisit u))) = A at hne hiff ⊢
      generalize (deriv (M.shiftedShadow _ _) (τ (toCableVisit u'))) = B at hne hiff ⊢
      have e3 : μ * A.1 * (μ' * B.2) - μ * A.2 * (μ' * B.1) =
          μ * μ' * (A.1 * B.2 - A.2 * B.1) := by ring
      rw [e3, hk]
      generalize A.1 * B.2 - A.2 * B.1 = z at hne hiff
      generalize u.2.1 = k₁ at hμ
      generalize u'.2.1 = k₂ at hμ'
      have hμ0 : μ * μ' ≠ 0 := by
        fin_cases k₁ <;> fin_cases k₂ <;> simp at hμ hμ' <;>
          exact mul_ne_zero (by linarith) (by linarith)
      refine ⟨mul_ne_zero hμ0 hne, ?_⟩
      fin_cases k₁ <;> fin_cases k₂ <;> simp at hμ hμ' <;> cases pos <;>
        simp [mul_pos_iff, hμ, hμ', hμ.not_gt, hμ'.not_gt] at hiff ⊢ <;>
        first
        | exact hiff
        | exact lt_of_le_of_ne hiff hne
        | exact fun _ => hiff.le
        | exact ⟨mul_neg_of_neg_of_pos hμ hμ', lt_of_le_of_ne hiff hne⟩
        | exact ⟨mul_neg_of_pos_of_neg hμ hμ', lt_of_le_of_ne hiff hne⟩
    · obtain ⟨j, e₁, e₂, hu⟩ := exists_claspPass ψ σ k
      rw [← hs] at hu
      simp only [T, visitTime, e₁, e₂, Sum.elim_inr, isPositiveAt]
      obtain ⟨⟨n, hn⟩, hj, -⟩ := hclasp j
      obtain ⟨⟨n', hn'⟩, -, -⟩ := hclasp j.rev
      obtain ⟨hS, hC⟩ := trig_claspTimes_rev j
      have hD : 0 < deriv (spread 1) (cos (2 * π * claspTimes j)) := by
        refine deriv_spread_pos (right_mem_Icc.2 zero_le_one) ?_
        rw [(trig_claspTimes _).2]
        have : √7 < 3 := (sqrt_lt' (by norm_num)).2 (by norm_num)
        have := sqrt_nonneg (7 : ℝ)
        rw [abs_lt]
        fin_cases j <;> simp <;> constructor <;> linarith
      rw [hn, hn', hj, hS, hC, M.deriv_shiftedShadow_add_int, M.deriv_shiftedShadow_add_int,
        M.shadowNormal_add_int, M.shadowNormal_add_int, neg_neg, planeCross_smul_add]
      have := planeCross_clasp (Φ.deriv_pos (2 / 3 * sin (2 * π * claspTimes j)))
        (Φ.deriv_pos (2 / 3 * -sin (2 * π * claspTimes j))) hD (hframe c _ (hr (claspTimes j)))
        hε _ _ hu
      suffices key : ∀ z : ℝ, 0 < -s * z → z ≠ 0 ∧ (0 < z ↔ (!σ) = true) from key _ this
      intro z hz
      cases σ <;> simp [hs] at hz ⊢
      · exact ⟨hz.ne', hz⟩
      · exact ⟨hz.ne, hz.le⟩
  obtain ⟨D', hD'⟩ := exists_isProjectionOf (hlist.isGeneric himm fun g => (hsign g).1) hlist
  exact ⟨D', hD', isIso_whiteheadDouble hcut habs hmono hD' (e 0) (fun j => by
    obtain ⟨x₁, rfl⟩ := e.surjective j
    rw [Subsingleton.elim x₁ 0]) hlist fun g => (hsign g).2⟩

end Canon.DoublePattern
