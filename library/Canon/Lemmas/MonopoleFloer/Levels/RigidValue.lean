/-
Rigid trajectories of monopole Floer theory lower the value.
-/
import Canon.Lemmas.MonopoleFloer.Degrees.Irreducible
import Canon.Lemmas.MonopoleFloer.Levels.Datum

/-!
# Values and rigid trajectories

The Chern-Simons-Dirac functional decreases along trajectories, but it is not invariant under gauge
transformations.  Neither is the degree, and the value of a pair and its degree is.  A trajectory of
index one lowers the degree by one, so it lowers the value as well.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.HasDegree.sub_eq_flow`: differences of degrees.
* `FurtherProofs.MonopoleKnot.SliceDatum.value_lt_of_integralRigid_ne_zero`: the value.
-/

open FarTopology.InstantonClosed Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {x y : MonopoleFloer.Field D.Slice} {k l : ℤ}

/-- The difference of two degrees is the flow. -/
theorem HasDegree.sub_eq_flow (hk : D.HasDegree x k) (hl : D.HasDegree y l) (hx : IsSmoothField x)
    (hy : IsSmoothField y) : k - l = D.flow x y := by
  obtain ⟨t, hk, hl⟩ := (hk.and hl).exists
  have := completeSpace_frameSobolevJets (V := SpinorPair) D.isLocalFrameOn
  rw [← hk, ← hl, flow, ← boundedFlow_add
    (compactResolvent_diracL isCliffordSystem_sliceSymbol _ isFrameChange_one)
    (zeroPart_mem_symmOps hx) (zeroPart_mem_symmOps hy)
    (zeroPart_mem_symmOps (D := D.unperturbed) ⟨contMDiff_const, contMDiff_const⟩),
    add_sub_cancel_right]

/-- **Rigid trajectories** lower the value. -/
theorem value_lt_of_integralRigid_ne_zero
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    {d : D.OrientationData} {a b : D.BlownUpClass} (h : integralRigid d a b ≠ 0)
    (hx : IsMonopole D.isLocalFrameOn D.field D.perturbation x)
    (hy : IsMonopole D.isLocalFrameOn D.field D.perturbation y)
    (ha : a.IsRepresentedBy _ _ _ (blowUp D.frame x))
    (hb : b.IsRepresentedBy _ _ _ (blowUp D.frame y)) (hk : D.HasDegree x k)
    (hl : D.HasDegree y l) : D.value y (l + 1) < D.value x k := by
  have hO {a : D.BlownUpClass} {x : MonopoleFloer.Field D.Slice}
      (hx : IsMonopole D.isLocalFrameOn D.field D.perturbation x)
      (ha : a.IsRepresentedBy _ _ _ (blowUp D.frame x)) : a ∈ irreducibleClasses _ _ _ :=
    ⟨_, ha, (isConfiguration_blowUp D.isLocalFrameOn hx.smooth hx.spinor_ne_zero).2⟩
  -- gauge transforms have the same value
  have hg {a : D.BlownUpClass} {x : MonopoleFloer.Field D.Slice} {k : ℤ}
      (hx : IsMonopole D.isLocalFrameOn D.field D.perturbation x)
      (ha : a.IsRepresentedBy _ _ _ (blowUp D.frame x)) (hk : D.HasDegree x k)
      {c : BlownUp D.Slice} (hc : a.IsRepresentedBy _ _ _ c) : IsSmoothField c.blowDown ∧
        ∃ m, D.HasDegree c.blowDown m ∧ D.value c.blowDown m = D.value x k := by
    obtain ⟨g, hg, rfl⟩ := ha.areGaugeEquivalent D.field_ne_zero hc
    rw [blowDown_gauge, blowDown_blowUp D.isLocalFrameOn hx.smooth hx.spinor_ne_zero]
    exact ⟨isSmoothField_gaugeField (SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field
      D.contMDiff_field D.field_ne_zero) hg hx.smooth, hk.gaugeField hx.smooth hg⟩
  rw [integralRigid, if_neg fun h => (disjoint_classes D).1.notMem_of_mem_left (hO hx ha) h.1] at h
  obtain ⟨-, γ, hγ, -, h2, -⟩ := nonempty_of_signedCount_ne_zero h
  obtain ⟨c, hc, h0⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h1⟩ := hγ.2.2.2.2
  have h3 := (hasDimension_iff_flow hD hγ (hO hx ha) (hO hy hb) hc h0 hc' h1).1 h2
  obtain ⟨hs, m, hm, hm'⟩ := hg hx ha hk hc
  obtain ⟨hs', m', hn, hn'⟩ := hg hy hb hl hc'
  have h4 := hm.sub_eq_flow hn hs hs'
  have hz := isFlowLine_blowDown D.contMDiff_field D.field_ne_zero D.isTame hγ hc.1.1 hc'.1.1 h0 h1
  -- the trajectory is not constant
  have h5 : D.functional c'.blowDown < D.functional c.blowDown := by
    refine (D.functional_le_of_isFlowLine hs hs' hz).lt_of_ne fun h5 => ?_
    have h6 := D.eq_of_functional_eq hs hs' hz h5
    have h7 {l : Filter ℝ} [l.NeBot] {w : MonopoleFloer.Field D.Slice}
        (h : TendsToField D.frame l (fun t => (γ t).blowDown) w) : (γ 0).blowDown = w := by
      simp only [h6] at h
      exact Prod.ext
        (funext fun p => tendsto_nhds_unique tendsto_const_nhds (tendsto_of_tendsSmoothly h.1 p))
        (funext fun p => tendsto_nhds_unique tendsto_const_nhds (tendsto_of_tendsSmoothly h.2 p))
    rw [← h7 hz.tendsto_atBot, ← h7 hz.tendsto_atTop, flow_self (isSmoothField_slice hz.smooth 0)]
      at h3
    simp at h3
  have h6 : (m : ℝ) = m' + 1 := by
    rw [h3] at h4
    exact_mod_cast (by omega : m = m' + 1)
  simp only [value] at *
  push_cast
  rw [h6] at hm'
  linarith

end FurtherProofs.MonopoleKnot.SliceDatum
