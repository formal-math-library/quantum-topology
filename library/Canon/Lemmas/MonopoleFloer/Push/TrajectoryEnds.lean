/-
The ends of trajectories on the blow-up, and constant ones.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.EarlyEnds
import Canon.Lemmas.MonopoleFloer.Push.Datum
import Canon.Lemmas.MonopoleFloer.Signs.GaugeTransforms
import Canon.Lemmas.MonopoleFloer.Signs.KernelBasis
import Canon.Lemmas.MonopoleFloer.Signs.Velocity

/-!
# Ends of trajectories, and constant ones

The distance from the boundary shrinks along the flow near a boundary stable point, and it grows
near a boundary unstable one.  So trajectories from a stable class or to an unstable class lie in
the boundary.  A trajectory that moves has a velocity, which solves the linearised equation.  One
that is constant up to gauge is constant.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.radius_eq_zero_of_isTrajectory`: trajectories in the
  boundary.
* `FurtherProofs.MonopoleKnot.SliceDatum.one_le_of_hasDimensionWithin`: the dimension.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_eq_const`: constant trajectories.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {a b : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice}

/-- **Trajectories from a stable class or to an unstable one** lie in the boundary. -/
theorem radius_eq_zero_of_isTrajectory (h : IsTrajectory _ _ _ a b γ)
    (hab : a ∈ stableClasses _ _ _ ∨ b ∈ unstableClasses _ _ _) (t : ℝ) : (γ t).radius = 0 := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq := D.isTame
  by_contra h0
  have hpos := (h.2.1 t).2.1.lt_of_ne' h0
  refine hab.elim (h.notMem_stableClasses hu hu0 hq hpos) ?_
  rintro ⟨c', hc', hr', hΛ'⟩
  obtain ⟨c, hc, h1⟩ := h.2.2.2.2
  obtain ⟨hr, hΛ⟩ := hc'.rate_eq hu hu0 hq hc
  rw [hr'] at hr
  rw [← hΛ] at hΛ'
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((tendsto_rate hu hu0 hq (fun t => (h.2.1 t).1)
    (fun t => (h.2.1 t).2.1) hc.1.1.1 hr h1).eventually_lt_const hΛ')
  have hd : Differentiable ℝ fun t => (γ t).radius := h.1.2.differentiable (by simp)
  have h2 : MonotoneOn (fun t => (γ t).radius) (Ici T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici T) hd.continuous.continuousOn
      hd.differentiableOn fun t ht => ?_
    rw [interior_Ici] at ht
    have h3 : deriv (fun t => (γ t).radius) t =
        -(rate D.isLocalFrameOn D.field D.perturbation (γ t) * (γ t).radius) :=
      congrArg (fun v : Tangent D.Slice => v.2.1) (h.2.2.1 t)
    rw [h3, ← neg_mul]
    exact mul_nonneg (neg_nonneg.2 (hT t (le_of_lt ht)).le) (h.2.1 t).2.1
  exact (h.radius_pos hu hu0 hq hpos T).not_ge (hr ▸ ge_of_tendsto h1.2.1
    ((eventually_ge_atTop T).mono fun t ht => h2 (mem_Ici.2 le_rfl) ht ht))

/-- **Trajectories that move** lie in moduli spaces of positive dimension. -/
theorem one_le_of_hasDimensionWithin
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    (h : IsTrajectory _ _ _ a b γ) (hγ : ¬ IsConstantModuloGauge D.isLocalFrameOn D.field γ)
    {T : Set (ℝ → Tangent D.Slice)}
    (hT : T = univ ∨ T = boundaryVariations ∧ ∀ t, (γ t).radius = 0) {n : ℕ}
    (hn : HasDimensionWithin D.isLocalFrameOn D.field D.perturbation T γ n) : 1 ≤ n := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq := D.isTame
  refine Nat.one_le_iff_ne_zero.2 fun h0 => hγ fun t => ?_
  subst h0
  obtain ⟨c, hc, h₀⟩ := h.2.2.2.1
  obtain ⟨c', hc', h₁⟩ := h.2.2.2.2
  have hN := ha.1
  have h1 := velocity_mem_weightedPaths hu hu0 hq h (hN _ hc.1) (hN _ hc'.1) h₀ h₁
  have h2 := pathOperator_velocity hu hu0 hq h.1 h.2.1 h.2.2.1
  have h3 (F : ℝ → D.Slice → ℝ) : (fun t => toTangent D.frame (γ t) (velocity γ t).2 +
      gaugeDirection D.isLocalFrameOn D.field (γ t) (F t)) ∈ T := by
    rcases hT with rfl | ⟨rfl, hr⟩
    · exact mem_univ _
    · intro s
      have h3 := congrArg (fun v : Tangent D.Slice => v.2.1) (toTangent_of_isTangent
        D.isLocalFrameOn (h.2.1 s) (isTangent_tangentTimeDeriv D.isLocalFrameOn h.1 h.2.1 s))
      have h4 : deriv (fun s => (γ s).radius) s = 0 := by simp [hr]
      exact (add_zero _).trans (h3.trans h4)
  have h4 := hn.mem_span hu hu0 hq h (hN _ hc.1) (hN _ hc'.1) h₀ h₁
    (by rcases hT with rfl | ⟨rfl, -⟩ <;> simp [boundaryVariations]) (w := Fin.elim0)
      linearIndependent_empty_type (fun i => i.elim0) h1 h2 h3
  rw [range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h4
  exact ⟨fun _ => 1, const_mem_gaugeGroup norm_one, (eq_of_velocity_eq_zero D.isLocalFrameOn h.1
    h.2.1 h4 t).trans (γ 0).gauge_one.symm⟩

/-- **Trajectories that are constant up to gauge** are constant. -/
theorem exists_eq_const (h : IsTrajectory _ _ _ a b γ)
    (hγ : IsConstantModuloGauge D.isLocalFrameOn D.field γ) :
    a = b ∧ ∃ c, a.IsRepresentedBy _ _ _ c ∧ γ = fun _ => c := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq := D.isTame
  choose g hg hz using hγ
  obtain ⟨c, hc, h₀⟩ := h.2.2.2.1
  obtain ⟨c', hc', h₁⟩ := h.2.2.2.2
  set v := blownGradient D.isLocalFrameOn D.field D.perturbation (γ 0)
  -- the velocity is turned with the points
  have hv (t : ℝ) : tangentTimeDeriv (coordinates γ) t =
      -turnTangent D.isLocalFrameOn D.field (g t) v := by
    rw [h.2.2.1, hz t, blownGradient_gauge hu hu0 hq (hg t) (h.2.1 0).1]
  have hs (y : D.Slice) := contDiff_of_isSmoothFamily h.1.1 y
  have h1 (y : D.Slice) : v.1 y = 0 := by
    refine neg_eq_zero.1 (eq_zero_of_tendsto_deriv (f := fun t => (γ t).form y)
      (fun t => hasDerivAt_pi.2 fun k => ?_) (tendsto_of_tendsSmoothly h₀.1 y) tendsto_const_nhds)
    exact (((contDiff_pi.1 (hs y).1 k).differentiable (by simp) t).hasDerivAt).congr_deriv
      (congrFun (congrFun (congrArg Prod.fst (hv t)) y) k)
  have h2 (t : ℝ) (y : D.Slice) : deriv (fun t => (γ t).spinor y) t = 0 := by
    have hn := SeibergWitten.direction_sq_add_sq_add_sq D.isLocalFrameOn D.field (hu0 y)
    have h3 (t : ℝ) : (γ t).spinor y = SeibergWitten.spinorSMul
        (SeibergWitten.direction D.isLocalFrameOn D.field y) (g t y) ((γ 0).spinor y) :=
      congrFun (congrArg BlownUp.spinor (hz t)) y
    by_cases h0 : (γ 0).spinor y = 0
    · have h4 (t : ℝ) : (γ t).spinor y = 0 := by rw [h3, h0, SeibergWitten.spinorSMul, zero_mul]
      simp [h4]
    · have h4 (t : ℝ) : HasDerivAt (fun t => (γ t).spinor y)
          (-v.2.2 y * ((γ 0).spinor y)⁻¹ * (γ t).spinor y) t := by
        refine (((hs y).2.differentiable (by simp) t).hasDerivAt).congr_deriv
          ((congrFun (congrArg (fun v : Tangent D.Slice => v.2.2) (hv t)) y).trans ?_)
        rw [h3 t]
        simp only [SeibergWitten.spinorSMul]
        rw [mul_assoc, inv_mul_cancel_left₀ h0]
        exact (neg_mul _ _).symm
      have h5 := tendsto_of_tendsSmoothly h₀.2.2 y
      have h6 := eq_zero_of_tendsto_deriv h4 h5 (h5.const_mul _)
      have h7 : c.spinor y ≠ 0 := fun h7 => h0 <| by
        have h8 (t : ℝ) : ‖(γ t).spinor y‖ = ‖(γ 0).spinor y‖ := by
          rw [h3]
          exact SeibergWitten.norm_spinorSMul hn ((hg t).2 y) _
        have h9 := tendsto_nhds_unique h5.norm (by simpa only [h8] using tendsto_const_nhds)
        rw [h7, norm_zero] at h9
        exact norm_eq_zero.1 h9.symm
      rw [(h4 t).deriv, (mul_eq_zero.1 h6).resolve_right h7, zero_mul]
  have key {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V} (hf : ContDiff ℝ ∞ f)
      (h : ∀ t, deriv f t = 0) (t : ℝ) : f t = f 0 :=
    is_const_of_deriv_eq_zero (hf.differentiable (by simp)) h t 0
  have h4 (t : ℝ) : γ t = γ 0 := by
    refine BlownUp.ext (funext fun y => funext fun k => key (contDiff_pi.1 (hs y).1 k)
      (fun t => (congrFun (congrFun (congrArg Prod.fst (hv t)) y) k).trans ?_) t)
      ((congrArg BlownUp.radius (hz t)).trans rfl)
      (funext fun y => key (hs y).2 (fun t => h2 t y) t)
    exact neg_eq_zero.2 (congrFun (h1 y) k)
  have h5 {l : Filter ℝ} [l.NeBot] {c : BlownUp D.Slice} (h : TendsToPoint D.frame l γ c) :
      c = γ 0 :=
    h.unique (by rw [funext h4]; exact ⟨fun _ _ hε => .of_forall fun _ _ => by simpa using hε,
      tendsto_const_nhds, fun _ _ hε => .of_forall fun _ _ => by simpa using hε⟩)
  obtain rfl := h5 h₀
  obtain rfl := h5 h₁
  exact ⟨hc.2.symm.trans hc'.2, _, hc, funext h4⟩

end FurtherProofs.MonopoleKnot.SliceDatum
