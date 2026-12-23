import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Closed chains of arcs, one circle for every cycle of a permutation

Finitely many arcs `P x` are joined end to start by a permutation `σ`: the arc `P x` ends where
`P (σ x)` starts. If the arcs have no other common points, they are the arcs of disjoint simple
closed curves, one for each cycle of `σ`.

## Main results

* `ThreeDIndex.exists_circles_of_perm`: the curves.
-/

open Set Filter

namespace ThreeDIndex

variable {X M : Type*} {σ : Equiv.Perm X} {P : X → ℝ → M}

/-- The curve that runs through the arcs of a cycle, one for each unit of time. -/
noncomputable def cycleCurve (σ : Equiv.Perm X) (P : X → ℝ → M) (x : X) (t : ℝ) : M :=
  P ((σ ^ ⌊t⌋) x) (Int.fract t)

/-- In the unit interval at `m` the curve of a cycle runs along the arc with number `m`, also at
the end of that interval. -/
theorem cycleCurve_add (hP : ∀ x, P x 1 = P (σ x) 0) (x : X) (m : ℤ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : cycleCurve σ P x (m + s) = P ((σ ^ m) x) s := by
  rcases hs.2.eq_or_lt with rfl | h
  · have h1 : ((m : ℝ) + 1) = ((m + 1 : ℤ) : ℝ) := by push_cast; rfl
    rw [cycleCurve, h1, Int.floor_intCast, Int.fract_intCast, hP, add_comm m 1, zpow_add, zpow_one,
      Equiv.Perm.mul_apply]
  · rw [cycleCurve, Int.floor_intCast_add, Int.fract_intCast_add, Int.floor_eq_zero_iff.2 ⟨hs.1, h⟩,
      Int.fract_eq_self.2 ⟨hs.1, h⟩, add_zero]

/-- The curve of a cycle is continuous. -/
theorem continuous_cycleCurve [TopologicalSpace M] (hc : ∀ x, ContinuousOn (P x) (Icc 0 1))
    (hP : ∀ x, P x 1 = P (σ x) 0) (x : X) : Continuous (cycleCurve σ P x) := by
  have hl : Tendsto (fun m : ℤ => (m : ℝ)) atTop atTop := tendsto_intCast_atTop_atTop
  have hu : Tendsto (fun m : ℤ => (m : ℝ) + 1) atBot atBot :=
    tendsto_atBot_add_const_right _ _ (tendsto_intCast_atBot_iff.2 tendsto_id)
  refine (locallyFinite_Icc_of_tendsto hl hu).continuous ?_ (fun m => isClosed_Icc) fun m => ?_
  · exact eq_univ_of_forall fun t => mem_iUnion.2 ⟨⌊t⌋, Int.floor_le t, (Int.lt_floor_add_one t).le⟩
  · have h : ContinuousOn (fun t : ℝ => P ((σ ^ m) x) (t - m)) (Icc (m : ℝ) (m + 1)) :=
      (hc _).comp (continuous_sub_right _).continuousOn fun t ht =>
        ⟨sub_nonneg.2 ht.1, sub_le_iff_le_add'.2 ht.2⟩
    refine h.congr fun t ht => ?_
    have h1 := cycleCurve_add hP x m ⟨sub_nonneg.2 ht.1, sub_le_iff_le_add'.2 ht.2⟩
    rwa [add_sub_cancel] at h1

/-- The curve of a cycle closes up after as many units of time as the cycle has arcs. -/
theorem periodic_cycleCurve (x : X) :
    Function.Periodic (cycleCurve σ P x) (MulAction.period σ x : ℝ) := fun t => by
  have h : (σ ^ (MulAction.period σ x : ℤ)) x = x := by
    rw [zpow_natCast]
    exact MulAction.pow_period_smul σ x
  rw [cycleCurve, cycleCurve, ← Int.cast_natCast (MulAction.period σ x), Int.floor_add_intCast,
    Int.fract_add_intCast, zpow_add, Equiv.Perm.mul_apply, h]

/-- **Disjoint simple closed curves from a permutation of arcs.** Finitely many arcs `P x`,
continuous on `[0, 1]`, with the end of `P x` at the start of `P (σ x)` and no other common points,
are the arcs of disjoint simple closed curves, each arc being run through forwards at constant
speed. -/
theorem exists_circles_of_perm [Finite X] [TopologicalSpace M]
    (hc : ∀ x, ContinuousOn (P x) (Icc 0 1)) (hP : ∀ x, P x 1 = P (σ x) 0)
    (hinj : ∀ x y, ∀ s ∈ Ico (0 : ℝ) 1, ∀ u ∈ Ico (0 : ℝ) 1, P x s = P y u → x = y ∧ s = u) :
    ∃ (n : ℕ) (curve : Fin n → C(Circle, M)),
      Function.Injective (fun z : Fin n × Circle => curve z.1 z.2) ∧
      (∀ i z, ∃ x, ∃ s ∈ Icc (0 : ℝ) 1, curve i z = P x s) ∧
      ∀ x, ∃ i, ∃ r k : ℝ, 0 < k ∧
        ∀ s ∈ Icc (0 : ℝ) 1, P x s = curve i (Circle.exp (r + k * s)) := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid σ)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  have hpos (x : X) : (0 : ℝ) < MulAction.period σ x := by
    exact_mod_cast MulAction.period_pos_of_orderOf_pos (orderOf_pos σ) x
  have hlift (x : X) : Continuous (periodic_cycleCurve (σ := σ) (P := P) x).lift :=
    (continuous_cycleCurve hc hP x).quotient_lift _
  let γ (x : X) : C(Circle, M) :=
    ⟨fun z => (periodic_cycleCurve (σ := σ) (P := P) x).lift
      ((AddCircle.homeomorphCircle (hpos x).ne').symm z),
      (hlift x).comp (Homeomorph.continuous _)⟩
  have hγ (x : X) (t : ℝ) :
      γ x (Circle.exp (2 * Real.pi / MulAction.period σ x * t)) = cycleCurve σ P x t := by
    change (periodic_cycleCurve x).lift ((AddCircle.homeomorphCircle (hpos x).ne').symm _) = _
    rw [← AddCircle.toCircle_apply_mk, ← AddCircle.homeomorphCircle_apply (hpos x).ne',
      Homeomorph.symm_apply_apply]
    rfl
  have hex (x : X) (z : Circle) :
      ∃ t : ℝ, z = Circle.exp (2 * Real.pi / MulAction.period σ x * t) := by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    refine ⟨MulAction.period σ x / (2 * Real.pi) * t, congrArg _ ?_⟩
    have := (hpos x).ne'
    field_simp
  refine ⟨n, fun i => γ (e.symm i).out, ?_, ?_, ?_⟩
  · rintro ⟨i, z⟩ ⟨j, w⟩ h
    obtain ⟨t, rfl⟩ := hex (e.symm i).out z
    obtain ⟨u, rfl⟩ := hex (e.symm j).out w
    change γ _ _ = γ _ _ at h
    rw [hγ, hγ] at h
    obtain ⟨h1, h2⟩ := hinj _ _ _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ _
      ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩ h
    have h3 : i = j := by
      apply e.symm.injective
      rw [← Quotient.out_eq (e.symm i), ← Quotient.out_eq (e.symm j)]
      refine Quotient.sound (?_ : σ.SameCycle _ _)
      refine ⟨-⌊u⌋ + ⌊t⌋, ?_⟩
      rw [zpow_add, Equiv.Perm.mul_apply, h1, ← Equiv.Perm.mul_apply, ← zpow_add,
        neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
    subst h3
    refine Prod.ext rfl ?_
    obtain ⟨k, hk⟩ : (MulAction.period σ (e.symm i).out : ℤ) ∣ ⌊t⌋ - ⌊u⌋ := by
      rw [← MulAction.zpow_smul_eq_iff_period_dvd]
      change (σ ^ (⌊t⌋ - ⌊u⌋)) _ = _
      rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, h1, ← Equiv.Perm.mul_apply, ← zpow_add,
        neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
    have h4 : t = u + k * MulAction.period σ (e.symm i).out := by
      have h5 : (⌊t⌋ : ℝ) - ⌊u⌋ = MulAction.period σ (e.symm i).out * k := by exact_mod_cast hk
      rw [← Int.floor_add_fract t, ← Int.floor_add_fract u, h2]
      linarith
    change Circle.exp _ = Circle.exp _
    rw [h4, mul_add, Circle.exp_add]
    have h6 : 2 * Real.pi / MulAction.period σ (e.symm i).out *
        (k * MulAction.period σ (e.symm i).out) = k * (2 * Real.pi) := by
      have := (hpos (e.symm i).out).ne'
      field_simp
    rw [h6, Circle.exp_int_mul_two_pi, mul_one]
  · intro i z
    obtain ⟨t, rfl⟩ := hex (e.symm i).out z
    exact ⟨_, _, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hγ _ t⟩
  · intro x
    obtain ⟨m, hm⟩ : σ.SameCycle (Quotient.mk _ x : Q).out x := Quotient.mk_out (s :=
      Equiv.Perm.SameCycle.setoid σ) x
    refine ⟨e (Quotient.mk _ x), 2 * Real.pi / MulAction.period σ (Quotient.mk _ x : Q).out * m,
      2 * Real.pi / MulAction.period σ (Quotient.mk _ x : Q).out,
      div_pos Real.two_pi_pos (hpos _), fun s hs => ?_⟩
    change P x s = γ (e.symm (e (Quotient.mk _ x))).out _
    rw [← mul_add, Equiv.symm_apply_apply, hγ, cycleCurve_add hP _ _ hs, hm]

end ThreeDIndex
