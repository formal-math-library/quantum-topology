/-
The rates of critical classes along broken trajectories.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.RateLimits
import Canon.Lemmas.MonopoleFloer.Limits.RateGrowth
import Canon.Lemmas.MonopoleFloer.Push.GaugeLimits
import Canon.Lemmas.MonopoleFloer.Push.Nearby
import Canon.Lemmas.MonopoleFloer.Reducible.DiracFlow
import Canon.Lemmas.MonopoleFloer.Signs.GaugeTransforms

/-!
# Rates along broken trajectories

A trajectory of monopole Floer theory can go up to classes of larger rate, but only by a bounded
amount, and only if the functional drops.  The functional has finitely many values at the critical
points.  So the rates of the classes which a broken trajectory can reach are bounded.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_rate_le_of_reaches`: the bound.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}

include hu hu0 hq

omit [ConnectedSpace Y] in
/-- In the boundary over one connection the rate falls. -/
private theorem IsTrajectory.rate_le_of_form_eq (hγ : IsTrajectory he u q a b γ)
    (hr : ∀ t, (γ t).radius = 0) (hf : ∀ t, (γ t).form = (γ 0).form) {c d : BlownUp Y}
    (hc : IsCriticalPoint he u q c) (hd : IsCriticalPoint he u q d) (h0 : TendsToPoint e atBot γ c)
    (h1 : TendsToPoint e atTop γ d) : rate he u q d ≤ rate he u q c := by
  have hS := hγ.isDiracFlow hr hf
  have hρ : Continuous fun t => rate he u q (γ t) := (contDiff_rate hu hu0 hq hγ.1).continuous
  have hl {l : Filter ℝ} [l.IsCountablyGenerated] {c p : BlownUp Y} (hc : IsConfiguration e c)
      (hp : IsConfiguration e p) (h : TendsToPoint e l γ c) :=
    FurtherProofs.MonopoleKnot.tendsto_integral_inner he (fun _ => hp.1.2.continuous)
      (fun t => (hγ.2.1 t).1.2.continuous) hp.1.2.continuous hc.1.2.continuous
        (fun w ε hε => .of_forall fun t y => by simpa using hε) h.2.2
  have hp {l : Filter ℝ} [l.NeBot] {c : BlownUp Y} (h : TendsToPoint e l γ c) :
      c = ⟨(γ 0).form, 0, c.spinor⟩ :=
    BlownUp.ext (funext fun y => tendsto_nhds_unique (tendsto_of_tendsSmoothly h.1 y)
      (by simpa only [hf] using tendsto_const_nhds)) (tendsto_nhds_unique h.2.1
        (by simpa only [hr] using tendsto_const_nhds)) rfl
  have h2 {c : BlownUp Y} (hc : IsConfiguration e c) :
      ∫ y, ⟪c.spinor y, c.spinor y⟫ ∂frameVolume e = 1 := by
    simpa only [real_inner_self_eq_norm_sq] using hc.2.2
  by_contra! hlt
  have h3 := hl hd.1 hd.1 h1
  rw [h2 hd.1] at h3
  have h4 := hl hc.1 hc.1 h0
  rw [h2 hc.1] at h4
  have h5 := hl hc.1 hd.1 h0
  have ec := hp h0
  have ed := hp h1
  rw [ec] at hc
  rw [ed] at hd
  rw [ec, ed] at hlt
  refine zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds.congr fun t => ?_) h3)
  exact (eq_zero_of_tendsto hρ (hS.hasDerivAt_integral_inner hu hu0 hq hc)
    (hS.hasDerivAt_integral_inner hu hu0 hq hd) (tendsto_id.const_mul_atBot (sub_pos.2 hlt))
      one_ne_zero h4 h5 t).symm

/-- The rate at the end of a trajectory is at most the rate at its start and a constant. -/
private theorem exists_rate_le_of_isTrajectory (hf : HasFlatConnection he u)
    (hN : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) :
    ∃ M, 0 ≤ M ∧ ∀ (a b : CriticalClass he u q) γ, IsTrajectory he u q a b γ → ∀ c d,
      IsCriticalPoint he u q c → IsCriticalPoint he u q d → TendsToPoint e atBot γ c →
        TendsToPoint e atTop γ d → rate he u q d ≤ rate he u q c + M := by
  obtain ⟨M, hM⟩ := exists_rate_le_add_of_isTrajectory hu hu0 hq hf hN
  refine ⟨max M 0, le_max_right _ _, fun a b γ hγ c d hc hd h0 h1 => ?_⟩
  have h2 (s : ℝ) : rate he u q d ≤ rate he u q (γ s) + M :=
    le_of_tendsto (tendsto_rate_of_isConfiguration hu hu0 hq hγ.2.1 hd.1 h1)
      ((eventually_ge_atTop s).mono fun t => hM a b γ hγ s t)
  exact (ge_of_tendsto' ((tendsto_rate_of_isConfiguration hu hu0 hq hγ.2.1 hc.1 h0).add_const M)
    h2).trans (add_le_add_right (le_max_left _ _) _)

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- **The rates of the classes that broken trajectories reach** are bounded. -/
theorem exists_rate_le_of_reaches {D : SliceDatum} (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) (L : ℝ) :
    ∃ L', ∀ (I : Set ℝ) (a b : D.BlownUpClass) (c d : BlownUp D.Slice), Reaches I a b →
      a.IsRepresentedBy _ _ _ c → b.IsRepresentedBy _ _ _ d →
        rate D.isLocalFrameOn D.field D.perturbation c ≤ L →
          rate D.isLocalFrameOn D.field D.perturbation d ≤ L' := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq := D.isTame
  obtain ⟨M, hM0, hM⟩ := exists_rate_le_of_isTrajectory hu hu0 hq hf ha.1
  obtain ⟨H, hH, hH'⟩ := exists_height hu hu0 hf hq
  obtain ⟨S, hS⟩ := (isMorse_of_isNondegenerate hu hu0 hq ha.1).exists_isStationarySystem hu hu0 hq
  -- the number of values of the functional below a value
  set V := (hS.finite.image H).toFinset
  let n (x : ℝ) : ℕ := (V.filter (· < x)).card
  let R (a : D.BlownUpClass) : ℝ := rate D.isLocalFrameOn D.field D.perturbation (Quot.out a).1
  let h (a : D.BlownUpClass) : ℝ := H (Quot.out a).1.blowDown
  have hR {a : D.BlownUpClass} {c : BlownUp D.Slice} (hc : a.IsRepresentedBy _ _ _ c) :
      rate D.isLocalFrameOn D.field D.perturbation c = R a ∧ H c.blowDown = h a := by
    have ha : a.IsRepresentedBy _ _ _ (Quot.out a).1 := ⟨(Quot.out a).2, Quot.out_eq a⟩
    refine ⟨(ha.rate_eq hu hu0 hq hc).2, ?_⟩
    obtain ⟨g, hg, rfl⟩ := ha.areGaugeEquivalent hu0 hc
    rw [blowDown_gauge, hH g hg _ (isSmoothField_blowDown ha.1.1.1)]
  have key {I : Set ℝ} {a b : D.BlownUpClass} (hab : Reaches I a b) :
      R b + M * n (h b) ≤ R a + M * n (h a) := by
    induction hab with
    | refl => exact le_rfl
    | @tail b b' _ hb ih =>
      refine le_trans ?_ ih
      obtain ⟨γ, hγ, hγ', -⟩ := hb
      obtain ⟨c, hc, h0⟩ := hγ.2.2.2.1
      obtain ⟨d, hd, h1⟩ := hγ.2.2.2.2
      have h2 := hH' _ _ γ hγ c d hc hd
      obtain ⟨h3, h4⟩ := hR hc
      obtain ⟨h5, h6⟩ := hR hd
      rw [← h3, ← h4, ← h5, ← h6]
      rcases h2.1.eq_or_lt with h7 | h7
      · rw [h7]
        have h8 := h2.2 h7
        refine add_le_add_left (hγ.rate_le_of_form_eq hu hu0 hq (fun t => ?_)
          (fun t => congrArg Prod.fst (h8 t)) hc.1 hd.1 h0 h1) _
        by_contra hr
        have h9 := hγ.radius_pos hu hu0 hq ((hγ.2.1 t).2.1.lt_of_ne' hr)
        refine hγ' fun s => ⟨fun _ => 1, const_mem_gaugeGroup norm_one, ?_⟩
        refine Eq.trans ?_ (γ 0).gauge_one.symm
        rw [← blowUp_blowDown (hγ.2.1 s) (h9 s).ne', h8, blowUp_blowDown (hγ.2.1 0) (h9 0).ne']
      · have h8 : n (H d.blowDown) + 1 ≤ n (H c.blowDown) := by
          obtain ⟨_, ⟨hy, g, hg, rfl⟩, -⟩ :=
            hS.existsUnique _ (mem_univ _) (isStationary_blowDown hu hu0 hq hd.1)
          refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => ?_).2
            ⟨H d.blowDown, Finset.mem_filter.2 ⟨(Finite.mem_toFinset _).2 ⟨_, hy,
              hH g hg _ (isSmoothField_blowDown hd.1.1.1)⟩, h7⟩, by simp⟩)
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.trans h7⟩
        have h9 := hM _ _ γ hγ c d hc.1 hd.1 h0 h1
        have h10 : M * (n (H d.blowDown) + 1 : ℕ) ≤ M * n (H c.blowDown) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.2 h8) hM0
        push_cast at h10
        linarith
  refine ⟨L + M * V.card, fun I a b c d hab hc hd hL => ?_⟩
  have h1 := key hab
  have h2 : M * n (h a) ≤ M * V.card :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_filter_le _ _)) hM0
  have h3 : 0 ≤ M * n (h b) := by positivity
  rw [(hR hc).1] at hL
  rw [(hR hd).1]
  linarith

end FurtherProofs.MonopoleKnot.SliceDatum
