import Canon.Other.Proofs.Lemmas.Knot.CodeRealisation.Sketch
import Canon.Other.Proofs.Lemmas.Knot.CodeRealisation.Splice
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Diagram
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Every planar oriented code is the diagram of a link

In a sketch of a planar code the arcs that leave the crossings along the orientation follow one
another along the components. Each component is lifted to space by a height that is one at the
upper visits and zero at the lower ones, and the free circles are drawn above the sketch.

## Main results

* `Canon.LinkDiagram.IsPlanar.exists_represents`: a planar oriented code represents some link.
-/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace Canon.LinkDiagram

open CodeRealisation

variable (D : LinkDiagram)

/-- A component with crossings, as a cycle of visits. -/
abbrev VisitCycle : Type := Quotient (Equiv.Perm.SameCycle.setoid D.visitPerm)

/-- The visits along a cycle, numbered by the integers from a chosen one. -/
def cycleVisit (q : D.VisitCycle) (k : ℤ) : Fin D.numCrossings × Bool := (D.visitPerm ^ k) q.out

/-- The number of visits along a cycle. -/
def cycleLength (q : D.VisitCycle) : ℕ := Function.minimalPeriod D.visitPerm q.out

/-- The next visit along a cycle is the successor. -/
theorem cycleVisit_succ (q : D.VisitCycle) (k : ℤ) :
    D.cycleVisit q (k + 1) = D.visitPerm (D.cycleVisit q k) := by
  rw [cycleVisit, cycleVisit, add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]

/-- A cycle has at least one visit. -/
theorem cycleLength_pos (q : D.VisitCycle) : 0 < D.cycleLength q :=
  Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos D.visitPerm)
    (show D.visitPerm^[orderOf D.visitPerm] q.out = q.out by
      rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.one_apply])

/-- Two numbers give one visit exactly when they agree modulo the length of the cycle. -/
theorem cycleVisit_eq_iff {q : D.VisitCycle} {k l : ℤ} :
    D.cycleVisit q k = D.cycleVisit q l ↔ (D.cycleLength q : ℤ) ∣ l - k := by
  have h : D.cycleVisit q l = (D.visitPerm ^ k) ((D.visitPerm ^ (l - k)) q.out) := by
    rw [← Equiv.Perm.mul_apply, ← zpow_add, cycleVisit, add_sub_cancel]
  rw [h, cycleVisit, EmbeddingLike.apply_eq_iff_eq, eq_comm, ← Equiv.Perm.smul_def,
    MulAction.zpow_smul_eq_iff_minimalPeriod_dvd]
  rfl

/-- The numbering repeats after the length of the cycle. -/
theorem cycleVisit_add_length (q : D.VisitCycle) (k : ℤ) :
    D.cycleVisit q (k + D.cycleLength q) = D.cycleVisit q k :=
  D.cycleVisit_eq_iff.2 ⟨-1, by ring⟩

/-- The visits along a cycle belong to it. -/
theorem mk_cycleVisit (q : D.VisitCycle) (k : ℤ) :
    Quotient.mk _ (D.cycleVisit q k) = q :=
  (Quotient.sound (Equiv.Perm.sameCycle_zpow_left.2 (.refl _ _))).trans (Quotient.out_eq q)

/-- Every visit has a number in its cycle. -/
theorem exists_cycleVisit (w : Fin D.numCrossings × Bool) :
    ∃ k, D.cycleVisit (Quotient.mk _ w) k = w :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (Equiv.Perm.SameCycle.setoid D.visitPerm) w))

/-- The height of a visit: one on the upper strand and zero on the lower. -/
def visitLevel (w : Fin D.numCrossings × Bool) : ℝ :=
  if xor w.2 (D.isPositive w.1) then 1 else 0

variable {D}
variable (K : D.toUnorientedDiagram.Sketch Finset.univ [])

/-- The plane arc that leaves a visit. -/
def visitArc (w : Fin D.numCrossings × Bool) : ℝ → ℝ × ℝ := K.curve (D.visitOut w)

/-- The arc that leaves a visit, lifted to the heights of its two ends near them and to the plane
of the sketch in its middle half. -/
def liftedArc (w : Fin D.numCrossings × Bool) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(visitArc K w t).1, (visitArc K w t).2,
    D.visitLevel w * (1 - ramp (4 * t)) + D.visitLevel (D.visitPerm w) * ramp (4 * t - 3)]

/-- The space curve of a cycle of visits, of period one. -/
def cycleCurve (q : D.VisitCycle) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spliced (fun k => liftedArc K (D.cycleVisit q k)) (D.cycleLength q * t)

/-- The curves of the components: the cycles, then round circles above the sketch. -/
def componentCurve : D.VisitCycle ⊕ Fin D.numFreeCircles → ℝ → EuclideanSpace ℝ (Fin 3)
  | .inl q => cycleCurve K q
  | .inr j => fun t => !₂[3 * (j : ℝ) + Real.cos (2 * Real.pi * t),
      K.height + 2 + Real.sin (2 * Real.pi * t), 0]

/-- The plane curves of the components. -/
def componentPlane (i : D.VisitCycle ⊕ Fin D.numFreeCircles) (t : ℝ) : ℝ × ℝ :=
  (componentCurve K i t 0, componentCurve K i t 1)

/-- A parameter at which the curve of a component passes a visit. -/
def PassesVisit (p : (D.VisitCycle ⊕ Fin D.numFreeCircles) × ℝ)
    (w : Fin D.numCrossings × Bool) : Prop :=
  ∃ (q : D.VisitCycle) (k : ℤ), p.1 = .inl q ∧ (D.cycleLength q : ℝ) * p.2 = k ∧
    D.cycleVisit q k = w

/-- An arc leaves its visit from the crossing. -/
theorem visitArc_zero (w : Fin D.numCrossings × Bool) : visitArc K w 0 = K.point w.1 :=
  K.curve_zero (Finset.mem_univ _)

/-- Near its end the arc of a visit is the start of the next one, shifted. -/
theorem visitArc_eventually_one (w : Fin D.numCrossings × Bool) :
    ∀ᶠ u in 𝓝 (1 : ℝ), visitArc K w u = visitArc K (D.visitPerm w) (u - 1) := by
  have h₁ : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 0) := by
    simpa using (continuous_const.sub continuous_id).tendsto (1 : ℝ) (f := fun u : ℝ => 1 - u)
  have h₂ : Tendsto (fun u : ℝ => u - 1) (𝓝 1) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const).tendsto (1 : ℝ) (f := fun u : ℝ => u - 1)
  obtain ⟨-, -, he⟩ := K.closed (D.visitOut w) (Finset.mem_univ _) List.not_mem_nil
  filter_upwards [h₁.eventually (K.germ (D.visitIn (D.visitPerm w)) (Finset.mem_univ _)),
    h₂.eventually (K.germ (D.visitOut (D.visitPerm w)) (Finset.mem_univ _))] with u e₁ e₂
  have hi : visitArc K w u = K.curve (D.visitIn (D.visitPerm w)) (1 - u) := by
    rw [visitArc, D.visitIn_visitPerm, he, sub_sub_cancel]
  rw [hi, e₁, visitArc, e₂, D.visitOut_eq_opposite]
  simp only [UnorientedDiagram.opposite]
  rw [show (D.visitIn (D.visitPerm w)).2 + 2 + K.rot (D.visitIn (D.visitPerm w)).1 =
      (D.visitIn (D.visitPerm w)).2 + K.rot (D.visitIn (D.visitPerm w)).1 + 2 from
        add_right_comm ..,
    cornerVector_add_two, smul_neg, ← neg_smul, neg_sub]

/-- Lifted arcs are smooth. -/
theorem contDiff_liftedArc (w : Fin D.numCrossings × Bool) : ContDiff ℝ ∞ (liftedArc K w) := by
  have h := K.smooth (D.visitOut w) (Finset.mem_univ _)
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · simp [liftedArc, visitArc]
    exact contDiff_fst.comp h
  · simp [liftedArc, visitArc]
    exact contDiff_snd.comp h
  · simp only [liftedArc]
    exact (contDiff_const.mul (contDiff_const.sub
      (contDiff_ramp.comp (contDiff_const.mul contDiff_id)))).add
      (contDiff_const.mul (contDiff_ramp.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- Near its end a lifted arc is the start of the next one, shifted. -/
theorem liftedArc_eventually_one (w : Fin D.numCrossings × Bool) :
    ∀ᶠ u in 𝓝 (1 : ℝ), liftedArc K w u = liftedArc K (D.visitPerm w) (u - 1) := by
  filter_upwards [visitArc_eventually_one K w,
    eventually_ge_nhds (show (15 : ℝ) / 16 < 1 by norm_num),
    eventually_le_nhds (show (1 : ℝ) < 17 / 16 by norm_num)] with u e h h'
  simp [liftedArc, e, ramp_of_ge (show 3 / 4 ≤ 4 * u by linarith),
    ramp_of_ge (show 3 / 4 ≤ 4 * u - 3 by linarith),
    ramp_of_le (show 4 * (u - 1) ≤ 1 / 4 by linarith),
    ramp_of_le (show 4 * (u - 1) - 3 ≤ 1 / 4 by linarith)]

/-- Consecutive lifted arcs of a cycle fit smoothly. -/
theorem seam_cycle (q : D.VisitCycle) (k : ℤ) :
    ∀ᶠ u in 𝓝 (1 : ℝ),
      liftedArc K (D.cycleVisit q k) u = liftedArc K (D.cycleVisit q (k + 1)) (u - 1) := by
  rw [D.cycleVisit_succ]
  exact liftedArc_eventually_one K _

/-- Consecutive plane arcs of a cycle fit smoothly. -/
theorem seam_cyclePlane (q : D.VisitCycle) (k : ℤ) :
    ∀ᶠ u in 𝓝 (1 : ℝ),
      visitArc K (D.cycleVisit q k) u = visitArc K (D.cycleVisit q (k + 1)) (u - 1) := by
  rw [D.cycleVisit_succ]
  exact visitArc_eventually_one K _

/-- The shadow of a cycle splices the plane arcs of its visits. -/
theorem componentPlane_inl (q : D.VisitCycle) :
    componentPlane K (.inl q) =
      fun t => spliced (fun k => visitArc K (D.cycleVisit q k)) (D.cycleLength q * t) := by
  funext t
  simp [componentPlane, componentCurve, cycleCurve, spliced, liftedArc]

/-- The shadow of a free circle is a round circle above the sketch. -/
theorem componentPlane_inr (j : Fin D.numFreeCircles) :
    componentPlane K (.inr j) = fun t => (3 * (j : ℝ) + Real.cos (2 * Real.pi * t),
      K.height + 2 + Real.sin (2 * Real.pi * t)) := by
  funext t
  simp [componentPlane, componentCurve]

/-- The curves of the components have period one. -/
theorem periodic_componentCurve (i : D.VisitCycle ⊕ Fin D.numFreeCircles) :
    Function.Periodic (componentCurve K i) 1 := by
  intro t
  cases i with
  | inl q =>
    simp only [componentCurve, cycleCurve]
    rw [mul_add, mul_one, ← Int.cast_natCast (R := ℝ) (D.cycleLength q)]
    exact spliced_add_intCast (fun k => by rw [D.cycleVisit_add_length]) _
  | inr j =>
    simp [componentCurve, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The curves of the components are smooth. -/
theorem contDiff_componentCurve (i : D.VisitCycle ⊕ Fin D.numFreeCircles) :
    ContDiff ℝ ∞ (componentCurve K i) := by
  cases i with
  | inl q =>
    exact (contDiff_spliced (fun k => contDiff_liftedArc K _) (seam_cycle K q)).comp
      (contDiff_const.mul contDiff_id)
  | inr j =>
    refine contDiff_euclidean.2 fun l => ?_
    fin_cases l <;> simp [componentCurve] <;> fun_prop

/-- The velocity of the plane curve of a cycle. -/
theorem hasDerivAt_componentPlane_inl (q : D.VisitCycle) (t : ℝ) :
    HasDerivAt (componentPlane K (.inl q)) ((D.cycleLength q : ℝ) •
      deriv (visitArc K (D.cycleVisit q ⌊(D.cycleLength q : ℝ) * t⌋))
        (Int.fract ((D.cycleLength q : ℝ) * t))) t := by
  have hd : ∀ k, ContDiff ℝ ∞ (visitArc K (D.cycleVisit q k)) :=
    fun k => K.smooth _ (Finset.mem_univ _)
  have h₁ : HasDerivAt (fun u : ℝ => (D.cycleLength q : ℝ) * u) (D.cycleLength q : ℝ) t := by
    simpa using (hasDerivAt_id t).const_mul (D.cycleLength q : ℝ)
  rw [componentPlane_inl]
  exact (hasDerivAt_spliced hd (seam_cyclePlane K q) _).scomp t h₁

/-- The shadows of the components are immersed. -/
theorem deriv_componentPlane_ne_zero (i : D.VisitCycle ⊕ Fin D.numFreeCircles) (t : ℝ) :
    deriv (componentPlane K i) t ≠ 0 := by
  cases i with
  | inl q =>
    rw [(hasDerivAt_componentPlane_inl K q t).deriv]
    exact smul_ne_zero (Nat.cast_ne_zero.2 (D.cycleLength_pos q).ne')
      (K.deriv_ne_zero _ (Finset.mem_univ _) _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  | inr j =>
    have ha : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    rw [componentPlane_inr,
      ((ha.cos.const_add (3 * (j : ℝ))).prodMk (ha.sin.const_add (K.height + 2))).deriv]
    intro h
    simp only [Prod.mk_eq_zero, mul_eq_zero, neg_eq_zero] at h
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    have := Real.pi_ne_zero
    simp_all

/-- The curves of the components are immersed. -/
theorem deriv_componentCurve_ne_zero (i : D.VisitCycle ⊕ Fin D.numFreeCircles) (t : ℝ) :
    deriv (componentCurve K i) t ≠ 0 := fun h => by
  refine deriv_componentPlane_ne_zero K i t ?_
  have hd := ((contDiff_componentCurve K i).differentiable (by simp) t).hasDerivAt
  have h₂ := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd).prodMk
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd)
  rw [show componentPlane K i = fun u => (componentCurve K i u 0, componentCurve K i u 1) from rfl]
  refine h₂.deriv.trans ?_
  simp [h]

/-- Two plane arcs of visits meet only at their common starts. -/
theorem visitArc_eq {w w' : Fin D.numCrossings × Bool} {t u : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hu : u ∈ Ico (0 : ℝ) 1) (e : visitArc K w t = visitArc K w' u) :
    w = w' ∧ t = u ∨ t = 0 ∧ u = 0 ∧ w.1 = w'.1 := by
  have inner : ∀ {v v' : Fin D.numCrossings × Bool} {a b : ℝ}, a ∈ Ioo (0 : ℝ) 1 →
      b ∈ Ico (0 : ℝ) 1 → visitArc K v a = visitArc K v' b → v' = v ∧ b = a := by
    intro v v' a b ha hb e
    rcases K.meet _ _ (Finset.mem_univ _) (Finset.mem_univ _) a ha b (Ico_subset_Icc_self hb) e
      with ⟨h, h'⟩ | ⟨-, h, -⟩
    · exact ⟨by simpa using congrArg D.slotVisit h, h'⟩
    · have h' := congrArg D.isOutgoing h
      simp [isOutgoing_edge, isOutgoing_visitOut] at h'
  rcases eq_or_lt_of_le ht.1 with rfl | ht'
  · rcases eq_or_lt_of_le hu.1 with rfl | hu'
    · rw [visitArc_zero, visitArc_zero] at e
      exact Or.inr ⟨rfl, rfl, K.point_injOn (Finset.mem_univ _) (Finset.mem_univ _) e⟩
    · exact absurd (inner ⟨hu', hu.2⟩ ht e.symm).2 hu'.ne
  · obtain ⟨h₁, h₂⟩ := inner ⟨ht', ht.2⟩ hu e
    exact Or.inl ⟨h₁.symm, h₂.symm⟩

/-- A visit is passed by one component at one time modulo the period. -/
theorem passesVisit_unique {p p' : (D.VisitCycle ⊕ Fin D.numFreeCircles) × ℝ}
    {w : Fin D.numCrossings × Bool} (h : PassesVisit p w) (h' : PassesVisit p' w) :
    p.1 = p'.1 ∧ ∃ l : ℤ, p'.2 = p.2 + l := by
  obtain ⟨q, k, hp, hk, hw⟩ := h
  obtain ⟨q', k', hp', hk', hw'⟩ := h'
  obtain rfl : q = q' := by rw [← D.mk_cycleVisit q k, hw, ← hw', D.mk_cycleVisit]
  obtain ⟨l, hl⟩ := D.cycleVisit_eq_iff.1 (hw.trans hw'.symm)
  refine ⟨hp.trans hp'.symm, l, mul_left_cancel₀
    (Nat.cast_ne_zero.2 (D.cycleLength_pos q).ne' : (D.cycleLength q : ℝ) ≠ 0) ?_⟩
  rw [hk', mul_add, hk]
  have : (k' : ℝ) - k = (D.cycleLength q : ℝ) * l := by exact_mod_cast hl
  linarith

/-- A parameter passes at most one visit. -/
theorem passesVisit_right_unique {p : (D.VisitCycle ⊕ Fin D.numFreeCircles) × ℝ}
    {w w' : Fin D.numCrossings × Bool} (h : PassesVisit p w) (h' : PassesVisit p w') :
    w = w' := by
  obtain ⟨q, k, hp, hk, hw⟩ := h
  obtain ⟨q', k', hp', hk', hw'⟩ := h'
  obtain rfl : q = q' := Sum.inl_injective (hp.symm.trans hp')
  obtain rfl : k = k' := by exact_mod_cast hk.symm.trans hk'
  exact hw.symm.trans hw'

/-- A visit is passed over its crossing. -/
theorem componentPlane_of_passes {p : (D.VisitCycle ⊕ Fin D.numFreeCircles) × ℝ}
    {w : Fin D.numCrossings × Bool} (h : PassesVisit p w) :
    componentPlane K p.1 p.2 = K.point w.1 := by
  obtain ⟨q, k, hp, hk, rfl⟩ := h
  rw [hp, componentPlane_inl]
  simp only [hk, spliced_intCast, visitArc_zero]

/-- A visit is passed at its height. -/
theorem componentHeight_of_passes {p : (D.VisitCycle ⊕ Fin D.numFreeCircles) × ℝ}
    {w : Fin D.numCrossings × Bool} (h : PassesVisit p w) :
    componentCurve K p.1 p.2 2 = D.visitLevel w := by
  obtain ⟨q, k, hp, hk, rfl⟩ := h
  rw [hp, componentCurve, cycleCurve, hk, spliced_intCast]
  simp [liftedArc, ramp_of_le (show (0 : ℝ) ≤ 1 / 4 by norm_num),
    ramp_of_le (show (-3 : ℝ) ≤ 1 / 4 by norm_num)]

/-- The velocity at a visit points along the corner of the slot by which it leaves. -/
theorem deriv_componentPlane_of_passes {p : (D.VisitCycle ⊕ Fin D.numFreeCircles) × ℝ}
    {w : Fin D.numCrossings × Bool} (h : PassesVisit p w) :
    ∃ a : ℝ, 0 < a ∧ deriv (componentPlane K p.1) p.2 =
      a • cornerVector ((D.visitOut w).2 + K.rot w.1) := by
  obtain ⟨q, k, hp, hk, rfl⟩ := h
  refine ⟨D.cycleLength q, Nat.cast_pos.2 (D.cycleLength_pos q), ?_⟩
  rw [hp, (hasDerivAt_componentPlane_inl K q p.2).deriv, hk, Int.floor_intCast, Int.fract_intCast]
  congr 1
  refine (Filter.EventuallyEq.deriv_eq (K.germ _ (Finset.mem_univ _))).trans ?_
  simpa [visitOut] using (((hasDerivAt_id (0 : ℝ)).smul_const
    (cornerVector ((D.visitOut (D.cycleVisit q k)).2 + K.rot (D.cycleVisit q k).1))).const_add
      (K.point (D.cycleVisit q k).1)).deriv

/-- The plane curves meet only at the visits of one crossing. -/
theorem componentPlane_eq {i j : D.VisitCycle ⊕ Fin D.numFreeCircles} {s t : ℝ}
    (e : componentPlane K i s = componentPlane K j t) :
    (i = j ∧ ∃ k : ℤ, t = s + k) ∨ ∃ w w', w.1 = w'.1 ∧ w ≠ w' ∧
      PassesVisit (i, s) w ∧ PassesVisit (j, t) w' := by
  have low : ∀ (q : D.VisitCycle) (u : ℝ), (componentPlane K (.inl q) u).2 ≤ K.height := by
    intro q u
    rw [componentPlane_inl]
    exact K.snd_le (Finset.mem_univ _) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have high : ∀ (l : Fin D.numFreeCircles) (u : ℝ),
      K.height < (componentPlane K (.inr l) u).2 := by
    intro l u
    simp only [componentPlane_inr]
    linarith [Real.neg_one_le_sin (2 * Real.pi * u)]
  cases i with
  | inl q =>
    cases j with
    | inr l => exact absurd ((congrArg Prod.snd e).ge.trans (low q s)) (not_le.2 (high l t))
    | inl q' =>
      simp only [componentPlane_inl, spliced] at e
      rcases visitArc_eq K ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
          ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ e with ⟨hw, hf⟩ | ⟨hs, ht, hc⟩
      · left
        obtain rfl : q = q' := by
          rw [← D.mk_cycleVisit q ⌊(D.cycleLength q : ℝ) * s⌋, hw, D.mk_cycleVisit]
        obtain ⟨l, hl⟩ := D.cycleVisit_eq_iff.1 hw
        refine ⟨rfl, l, mul_left_cancel₀
          (Nat.cast_ne_zero.2 (D.cycleLength_pos q).ne' : (D.cycleLength q : ℝ) ≠ 0) ?_⟩
        have h' : ((⌊(D.cycleLength q : ℝ) * t⌋ - ⌊(D.cycleLength q : ℝ) * s⌋ : ℤ) : ℝ) =
            (D.cycleLength q : ℝ) * l := by exact_mod_cast congrArg (Int.cast (R := ℝ)) hl
        push_cast at h'
        rw [mul_add, ← h']
        have hf' := hf
        simp only [Int.fract] at hf'
        linarith
      · have hp : PassesVisit (Sum.inl q, s) (D.cycleVisit q ⌊(D.cycleLength q : ℝ) * s⌋) :=
          ⟨q, _, rfl, sub_eq_zero.1 hs, rfl⟩
        have hp' : PassesVisit (Sum.inl q', t) (D.cycleVisit q' ⌊(D.cycleLength q' : ℝ) * t⌋) :=
          ⟨q', _, rfl, sub_eq_zero.1 ht, rfl⟩
        rcases eq_or_ne (D.cycleVisit q ⌊(D.cycleLength q : ℝ) * s⌋)
            (D.cycleVisit q' ⌊(D.cycleLength q' : ℝ) * t⌋) with h | h
        · exact Or.inl (passesVisit_unique hp (h ▸ hp'))
        · exact Or.inr ⟨_, _, hc, h, hp, hp'⟩
  | inr l =>
    cases j with
    | inl q => exact absurd ((congrArg Prod.snd e).le.trans (low q t)) (not_le.2 (high l s))
    | inr l' =>
      left
      simp only [componentPlane_inr, Prod.mk.injEq] at e
      obtain ⟨h, h'⟩ := (Link.unlink D.numFreeCircles).eq_imp l l' s t <| by
        ext m
        fin_cases m <;> simp [Link.unlink, Link.unitCircleAt, e.1, (add_right_injective _ e.2)]
      exact ⟨congrArg Sum.inr h, h'⟩

/-- The lifted components are disjoint and simple. -/
theorem componentCurve_eq {i j : D.VisitCycle ⊕ Fin D.numFreeCircles} {s t : ℝ}
    (e : componentCurve K i s = componentCurve K j t) : i = j ∧ ∃ k : ℤ, t = s + k := by
  rcases componentPlane_eq K (i := i) (j := j) (s := s) (t := t) (by simp [componentPlane, e])
    with h | ⟨w, w', hc, hne, hw, hw'⟩
  · exact h
  · have h₁ : D.visitLevel w = D.visitLevel w' := by
      rw [← componentHeight_of_passes K hw, ← componentHeight_of_passes K hw', e]
    obtain ⟨c, b⟩ := w
    obtain ⟨c', b'⟩ := w'
    simp only at hc
    subst hc
    refine absurd ?_ hne
    cases b <;> cases b' <;> cases h : D.isPositive c <;> simp [visitLevel, h] at h₁ ⊢

variable (D)

/-- A parameter in the unit interval at which a visit is passed. -/
def visitPosition (w : Fin D.numCrossings × Bool) :
    (D.VisitCycle ⊕ Fin D.numFreeCircles) × ℝ :=
  (.inl (Quotient.mk _ w), Int.fract (((D.exists_cycleVisit w).choose : ℝ) /
    D.cycleLength (Quotient.mk _ w)))

variable {D}

/-- The chosen parameter of a visit is in the unit interval. -/
theorem visitPosition_mem (w : Fin D.numCrossings × Bool) :
    (D.visitPosition w).2 ∈ Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- The chosen parameter passes the visit. -/
theorem passesVisit_visitPosition (w : Fin D.numCrossings × Bool) :
    PassesVisit (D.visitPosition w) w := by
  set q : D.VisitCycle := Quotient.mk _ w
  set k := (D.exists_cycleVisit w).choose
  have hm : (D.cycleLength q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (D.cycleLength_pos q).ne'
  refine ⟨q, k - D.cycleLength q * ⌊(k : ℝ) / D.cycleLength q⌋, rfl, ?_, ?_⟩
  · show (D.cycleLength q : ℝ) * Int.fract ((k : ℝ) / D.cycleLength q) = _
    rw [Int.fract, mul_sub, mul_div_cancel₀ _ hm]
    push_cast
    rfl
  · exact (D.cycleVisit_eq_iff.2 (by rw [sub_sub_cancel]; exact dvd_mul_right _ _)).trans
      (D.exists_cycleVisit w).choose_spec

/-- In the unit interval only the chosen parameter passes a visit. -/
theorem eq_visitPosition {p : (D.VisitCycle ⊕ Fin D.numFreeCircles) × ℝ}
    {w : Fin D.numCrossings × Bool} (h : PassesVisit p w) (hp : p.2 ∈ Ico (0 : ℝ) 1) :
    p = D.visitPosition w := by
  obtain ⟨h₁, l, hl⟩ := passesVisit_unique (passesVisit_visitPosition w) h
  have hq := visitPosition_mem w
  have h₂ : ((l : ℤ) : ℝ) < (1 : ℤ) := by push_cast; linarith [hp.2, hq.1]
  have h₃ : ((-1 : ℤ) : ℝ) < (l : ℤ) := by push_cast; linarith [hp.1, hq.2]
  rw [Int.cast_lt] at h₂ h₃
  obtain rfl : l = 0 := by omega
  exact Prod.ext h₁.symm (by simpa using hl)

/-- The cross product of multiples. -/
theorem planeCross_smul (x y : ℝ) (u v : ℝ × ℝ) :
    Link.planeCross (x • u) (y • v) = x * y * Link.planeCross u v := by
  simp only [Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Neighbouring corners turn anticlockwise, and in the other order clockwise. -/
theorem planeCross_cornerVector (r : Fin 4) :
    0 < Link.planeCross (cornerVector (1 + r)) (cornerVector (2 + r)) ∧
      Link.planeCross (cornerVector (3 + r)) (cornerVector (2 + r)) < 0 := by
  fin_cases r <;> simp [Link.planeCross, cornerVector, legSide, legRise] <;> norm_num

/-- At a crossing the upper velocity followed by the lower one turns as the sign says. -/
theorem planeCross_of_passes {p p' : (D.VisitCycle ⊕ Fin D.numFreeCircles) × ℝ}
    {c : Fin D.numCrossings} (hp : PassesVisit p (c, xor true (D.isPositive c)))
    (hp' : PassesVisit p' (c, xor false (D.isPositive c))) :
    Link.planeCross (deriv (componentPlane K p.1) p.2) (deriv (componentPlane K p'.1) p'.2) ≠ 0 ∧
      (D.isPositive c = true ↔
        0 < Link.planeCross (deriv (componentPlane K p.1) p.2)
          (deriv (componentPlane K p'.1) p'.2)) := by
  obtain ⟨x, hx, dx⟩ := deriv_componentPlane_of_passes K hp
  obtain ⟨y, hy, dy⟩ := deriv_componentPlane_of_passes K hp'
  rw [dx, dy, planeCross_smul]
  obtain ⟨h₁, h₂⟩ := planeCross_cornerVector (K.rot c)
  have hxy := mul_pos hx hy
  cases h : D.isPositive c
  · simp only [visitOut, outSlot, h, Bool.xor_false, Bool.false_eq_true, false_iff, not_lt, if_true,
      if_false]
    have h₃ := mul_neg_of_pos_of_neg hxy h₂
    exact ⟨h₃.ne, h₃.le⟩
  · simp only [visitOut, outSlot, h, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, true_iff, if_true, if_false]
    exact ⟨(mul_pos hxy h₁).ne', mul_pos hxy h₁⟩

/-- A numbering of the components. -/
def componentIndex : Fin (Nat.card (D.VisitCycle ⊕ Fin D.numFreeCircles)) ≃
    D.VisitCycle ⊕ Fin D.numFreeCircles :=
  (Finite.equivFin _).symm

/-- The link that lifts a sketch. -/
def sketchLink : Link where
  numComponents := Nat.card (D.VisitCycle ⊕ Fin D.numFreeCircles)
  curve i := componentCurve K (componentIndex i)
  smooth _ := contDiff_componentCurve K _
  periodic _ := periodic_componentCurve K _
  deriv_ne_zero _ t := deriv_componentCurve_ne_zero K _ t
  eq_imp _ _ _ _ h := (componentCurve_eq K h).imp_left fun h => componentIndex.injective h

/-- The shadow of the lifted link is the plane curve of its component. -/
theorem shadow_sketchLink (i : Fin (sketchLink K).numComponents) :
    (sketchLink K).shadow i = componentPlane K (componentIndex i) := rfl

/-- The double points of the lifted link are the visits. -/
theorem isDoublePoint_sketchLink (p : Fin (sketchLink K).numComponents × ℝ) :
    (sketchLink K).IsDoublePoint p ↔ ∃ w, PassesVisit (componentIndex p.1, p.2) w := by
  constructor
  · rintro ⟨q, -, hne, h⟩
    rw [shadow_sketchLink, shadow_sketchLink] at h
    rcases componentPlane_eq K h with ⟨h₁, k, h₂⟩ | ⟨-, w, -, -, -, hw⟩
    · exact absurd ⟨componentIndex.injective h₁, k, h₂⟩ hne
    · exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    refine ⟨(componentIndex.symm (D.visitPosition (w.1, !w.2)).1, (D.visitPosition (w.1, !w.2)).2),
      visitPosition_mem _, ?_, ?_⟩
    · rintro ⟨h₁, k, h₂⟩
      have h₁' : componentIndex p.1 = (D.visitPosition (w.1, !w.2)).1 := by
        rw [← h₁]; simp
      have hw' : PassesVisit (componentIndex p.1, p.2) (w.1, !w.2) := by
        obtain ⟨q, l, hq, hl, he⟩ := passesVisit_visitPosition (D := D) (w.1, !w.2)
        refine ⟨q, l + D.cycleLength q * k, h₁'.trans hq, ?_, ?_⟩
        · rw [h₂, mul_add, hl]; push_cast; rfl
        · rw [← he]; exact D.cycleVisit_eq_iff.2 ⟨-k, by ring⟩
      have := congrArg Prod.snd (passesVisit_right_unique hw hw')
      revert this
      cases w.2 <;> simp
    · rw [shadow_sketchLink, shadow_sketchLink, componentPlane_of_passes K hw]
      simpa using componentPlane_of_passes K (passesVisit_visitPosition (D := D) (w.1, !w.2))

/-- Two parameters with one shadow pass the two visits of a crossing. -/
theorem passesVisit_of_shadow_eq {p q : Fin (sketchLink K).numComponents × ℝ}
    (hp : p.2 ∈ Ico (0 : ℝ) 1) (hq : q.2 ∈ Ico (0 : ℝ) 1) (hne : p ≠ q)
    (h : (sketchLink K).shadow p.1 p.2 = (sketchLink K).shadow q.1 q.2) :
    ∃ w w', w.1 = w'.1 ∧ w ≠ w' ∧ PassesVisit (componentIndex p.1, p.2) w ∧
      PassesVisit (componentIndex q.1, q.2) w' := by
  rw [shadow_sketchLink, shadow_sketchLink] at h
  refine (componentPlane_eq K h).resolve_left ?_
  rintro ⟨h₁, k, h₂⟩
  have h₃ : ((k : ℤ) : ℝ) < (1 : ℤ) := by push_cast; linarith [hq.2, hp.1]
  have h₄ : ((-1 : ℤ) : ℝ) < (k : ℤ) := by push_cast; linarith [hq.1, hp.2]
  rw [Int.cast_lt] at h₃ h₄
  obtain rfl : k = 0 := by omega
  exact hne (Prod.ext (componentIndex.injective h₁) (by simpa using h₂.symm))

/-- The lifted link is in general position. -/
theorem isGeneric_sketchLink : (sketchLink K).IsGeneric := by
  refine ⟨fun i t => deriv_componentPlane_ne_zero K _ t, ?_, ?_⟩
  · intro p q r hp hq hr hpq hpr
    by_contra hne
    simp only [not_or] at hne
    obtain ⟨w, w', hc, hn, hw, hw'⟩ := passesVisit_of_shadow_eq K hp hq hne.1 hpq
    obtain ⟨v, v', hc', hn', hv, hv'⟩ := passesVisit_of_shadow_eq K hp hr hne.2.1 hpr
    obtain rfl := passesVisit_right_unique hw hv
    have : w' = v' := by
      obtain ⟨c, a⟩ := w
      obtain ⟨c', b⟩ := w'
      obtain ⟨c'', b'⟩ := v'
      simp only at hc hc'
      subst hc hc'
      cases a <;> cases b <;> cases b' <;> simp_all
    subst this
    have := (eq_visitPosition hw' hq).trans (eq_visitPosition hv' hr).symm
    simp only [Prod.mk.injEq] at this
    exact hne.2.2 (Prod.ext (componentIndex.injective this.1) this.2)
  · intro p q hp hq hne h
    obtain ⟨⟨c, a⟩, ⟨c', b⟩, hc, hn, hw, hw'⟩ := passesVisit_of_shadow_eq K hp hq hne h
    simp only at hc
    subst hc
    rw [shadow_sketchLink, shadow_sketchLink]
    obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
    by_cases ha : a = xor true (D.isPositive c)
    · subst ha
      exact (planeCross_of_passes K hw (p' := (componentIndex q.1, q.2)) (by simpa using hw')).1
    · have ha' : a = xor false (D.isPositive c) := by
        cases a <;> cases hd : D.isPositive c <;> simp_all
      subst ha'
      have h₁ := (planeCross_of_passes K (p := (componentIndex q.1, q.2)) (by simpa using hw') hw).1
      intro h₂
      simp only [Link.planeCross] at h₁ h₂
      exact h₁ (by linarith)

/-- The position on the sketched link of the strand through a crossing. -/
def sketchStrand (x : Fin D.numCrossings × Bool) : Fin (sketchLink K).numComponents × ℝ :=
  (componentIndex.symm (D.visitPosition (x.1, xor x.2 (D.isPositive x.1))).1,
    (D.visitPosition (x.1, xor x.2 (D.isPositive x.1))).2)

/-- A strand is at the visit of its crossing. -/
theorem passesVisit_sketchStrand (x : Fin D.numCrossings × Bool) :
    PassesVisit (componentIndex (sketchStrand K x).1, (sketchStrand K x).2)
      (x.1, xor x.2 (D.isPositive x.1)) := by
  rw [sketchStrand, Equiv.apply_symm_apply]
  exact passesVisit_visitPosition (x.1, xor x.2 (D.isPositive x.1))

/-- A sketched code is the projection of the lifted link. -/
theorem isProjectionOf_sketchLink : D.IsProjectionOf (sketchLink K) := by
  refine ⟨isGeneric_sketchLink K, sketchStrand K, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    have := passesVisit_right_unique (passesVisit_sketchStrand K x)
      (by rw [h]; exact passesVisit_sketchStrand K y)
    obtain ⟨c, a⟩ := x
    obtain ⟨c', b⟩ := y
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, h'⟩ := this
    cases a <;> cases b <;> simp_all
  · intro p
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨visitPosition_mem _,
        (isDoublePoint_sketchLink K _).2 ⟨_, passesVisit_sketchStrand K x⟩⟩
    · rintro ⟨hp, hd⟩
      obtain ⟨w, hw⟩ := (isDoublePoint_sketchLink K p).1 hd
      have h' := eq_visitPosition hw hp
      refine ⟨(w.1, xor w.2 (D.isPositive w.1)), ?_⟩
      have hxor : xor (xor w.2 (D.isPositive w.1)) (D.isPositive w.1) = w.2 := by simp
      simp only [sketchStrand, hxor]
      rw [← h']
      exact Prod.ext (Equiv.symm_apply_apply componentIndex p.1) rfl
  · intro c
    have h₁ := passesVisit_sketchStrand K (c, true)
    have h₂ := passesVisit_sketchStrand K (c, false)
    refine ⟨?_, ?_, ?_⟩
    · rw [shadow_sketchLink, shadow_sketchLink]
      exact (componentPlane_of_passes K h₁).trans (componentPlane_of_passes K h₂).symm
    · show componentCurve K _ _ 2 < componentCurve K _ _ 2
      rw [componentHeight_of_passes K h₁, componentHeight_of_passes K h₂]
      cases h : D.isPositive c <;> simp [visitLevel, h]
    · rw [shadow_sketchLink, shadow_sketchLink]
      exact (planeCross_of_passes K h₁ h₂).2
  · intro c b
    set w : Fin D.numCrossings × Bool := (c, xor b (D.isPositive c)) with hw
    set w' := D.visitPerm w with hw'
    have hb : xor (xor w'.2 (D.isPositive w'.1)) (D.isPositive w'.1) = w'.2 := by simp
    refine ⟨w'.1, xor w'.2 (D.isPositive w'.1), ?_, ?_⟩
    · have h := D.visitIn_visitPerm w
      rw [← hw'] at h
      simp only [visitIn, visitOut, hw, Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at h
      exact h.symm
    obtain ⟨q, k, hq, hk, hkw⟩ := passesVisit_sketchStrand K (c, b)
    have hm : (0 : ℝ) < D.cycleLength q := Nat.cast_pos.2 (D.cycleLength_pos q)
    have hnext : PassesVisit (componentIndex (sketchStrand K (c, b)).1,
        (sketchStrand K (c, b)).2 + 1 / D.cycleLength q) w' :=
      ⟨q, k + 1, hq, by rw [mul_add, hk, mul_one_div_cancel hm.ne']; push_cast; ring,
        by rw [D.cycleVisit_succ, hkw]⟩
    have hsw : PassesVisit (componentIndex (sketchStrand K (w'.1, xor w'.2 (D.isPositive w'.1))).1,
        (sketchStrand K (w'.1, xor w'.2 (D.isPositive w'.1))).2) w' := by
      have := passesVisit_sketchStrand K (w'.1, xor w'.2 (D.isPositive w'.1))
      rwa [hb] at this
    obtain ⟨h₁, l, hl⟩ := passesVisit_unique hsw hnext
    refine ⟨componentIndex.injective h₁, 1 / D.cycleLength q, one_div_pos.2 hm, ?_, ⟨l, hl⟩, ?_⟩
    · rw [div_le_one hm]
      exact_mod_cast D.cycleLength_pos q
    · intro u hu hd
      obtain ⟨v, q', l', hq', hl', -⟩ := (isDoublePoint_sketchLink K _).1 hd
      obtain rfl : q = q' := Sum.inl_injective (hq.symm.trans hq')
      have hu₁ := mul_lt_mul_of_pos_left hu.1 hm
      have hu₂ := mul_lt_mul_of_pos_left hu.2 hm
      rw [hk] at hu₁
      rw [mul_add, hk, mul_one_div_cancel hm.ne'] at hu₂
      simp only at hl'
      rw [hl'] at hu₁ hu₂
      have a₁ : k < l' := by exact_mod_cast hu₁
      have a₂ : l' < k + 1 := by exact_mod_cast hu₂
      omega
  · refine (Nat.card_fin _).symm.trans (Nat.card_eq_of_bijective
      (fun j => (⟨componentIndex.symm (Sum.inr j), fun x h => ?_⟩ :
        {i : Fin (sketchLink K).numComponents // ∀ x, (sketchStrand K x).1 ≠ i}))
      ⟨fun j j' h => ?_, fun i => ?_⟩)
    · obtain ⟨q, -, hq, -⟩ := passesVisit_sketchStrand K x
      simp [h] at hq
    · exact Sum.inr_injective (componentIndex.symm.injective (congrArg Subtype.val h))
    · obtain ⟨i, hi⟩ := i
      cases hei : componentIndex i with
      | inr j => exact ⟨j, Subtype.ext (componentIndex.symm_apply_eq.2 hei.symm)⟩
      | inl q =>
        refine absurd (componentIndex.symm_apply_eq.2 ?_) (hi ((D.cycleVisit q 0).1,
          xor (D.cycleVisit q 0).2 (D.isPositive (D.cycleVisit q 0).1)))
        rw [hei]
        simp [visitPosition, D.mk_cycleVisit]

/-- A planar oriented code is a diagram of some link. -/
theorem IsPlanar.exists_represents (hD : D.IsPlanar) : ∃ L : Link, D.Represents L := by
  obtain ⟨K⟩ := (UnorientedDiagram.IsPlanar.isPeeled hD).exists_sketch
  exact ⟨sketchLink K, sketchLink K, (sketchLink K).isIsotopic_refl, isProjectionOf_sketchLink K⟩

end Canon.LinkDiagram
