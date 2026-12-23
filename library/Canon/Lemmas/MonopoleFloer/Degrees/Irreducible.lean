/-
The dimensions of the moduli spaces between irreducible critical classes of a torsion class.
-/
import Canon.Lemmas.MonopoleFloer.GradedCounts
import Canon.Lemmas.MonopoleFloer.Height
import Canon.Lemmas.MonopoleFloer.Push.GaugeLimits
import Canon.Lemmas.MonopoleFloer.Push.Datum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Regular

/-!
# Dimensions between irreducible classes

If the determinant line has a flat connection, the spectral flow between two pairs depends on their
gauge classes only.  So the dimension of a moduli space of trajectories between irreducible classes
is the difference of two degrees, also if there are reducible critical points.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.hasDimension_iff_flow`,
  `FurtherProofs.MonopoleKnot.SliceDatum.hasDimension_iff`: the dimensions.
* `FurtherProofs.MonopoleKnot.SliceDatum.degree_eq_of_ne_zero`: the signed counts.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MonopoleFloer
open FarTopology.InstantonClosed (boundedFlow_add compactResolvent_diracL isFrameChange_one)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- The difference of two degrees is the flow between representatives. -/
theorem degree_sub_degree (hf : HasFlatConnection D.isLocalFrameOn D.field) {a b : D.BlownUpClass}
    {c c' : BlownUp D.Slice} (hc : a.IsRepresentedBy _ _ _ c) (hc' : b.IsRepresentedBy _ _ _ c') :
    D.degree a - D.degree b = D.flow c.blowDown c'.blowDown := by
  have hs {c : BlownUp D.Slice} (hc : IsConfiguration D.frame c) : IsSmoothField c.blowDown :=
    ⟨hc.1.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.2⟩
  have hg {a : D.BlownUpClass} {c : BlownUp D.Slice} (hc : a.IsRepresentedBy _ _ _ c) :
      D.flow (Quot.out a).1.blowDown c.blowDown = 0 := by
    have h1 : a.IsRepresentedBy _ _ _ (Quot.out a).1 := ⟨(Quot.out a).2, Quot.out_eq a⟩
    obtain ⟨g, hg, rfl⟩ := h1.areGaugeEquivalent D.field_ne_zero hc
    have h2 := flow_gaugeField hg (hs h1.1.1)
    rw [functional, functional, chernSimonsDirac_gaugeField_of_hasFlatConnection D.contMDiff_field
      D.field_ne_zero hf hg (hs h1.1.1), D.isTame.exists_gradient.choose_spec.1 g hg _ (hs h1.1.1),
      sub_self, mul_eq_zero, or_iff_right (by positivity)] at h2
    rw [blowDown_gauge]
    exact_mod_cast h2
  have h0 (a : D.BlownUpClass) := hs (Quot.out a).2.1
  have := completeSpace_frameSobolevJets (V := SpinorPair) D.isLocalFrameOn
  have h1 := boundedFlow_add (compactResolvent_diracL isCliffordSystem_sliceSymbol
    D.isLocalFrameOn isFrameChange_one) (zeroPart_mem_symmOps (h0 a))
    (zeroPart_mem_symmOps (h0 b)) (K'' := 0) fun v w => by simp
  have h2 := flow_add (h0 a) (hs hc.1.1) (hs hc'.1.1)
  have h3 := flow_add (h0 a) (h0 b) (hs hc'.1.1)
  rw [hg hc] at h2
  rw [hg hc'] at h3
  unfold degree
  unfold flow at *
  omega

/-- **The dimension** of the moduli space between two irreducible classes is the flow between the
limits of a trajectory. -/
theorem hasDimension_iff_flow
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    {a b : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice} (hγ : IsTrajectory _ _ _ a b γ)
    (haO : a ∈ irreducibleClasses _ _ _) (hbO : b ∈ irreducibleClasses _ _ _)
    {c c' : BlownUp D.Slice} (hc : a.IsRepresentedBy _ _ _ c) (h0 : TendsToPoint D.frame atBot γ c)
    (hc' : b.IsRepresentedBy _ _ _ c') (h1 : TendsToPoint D.frame atTop γ c') {n : ℕ} :
    HasDimension D.isLocalFrameOn D.field D.perturbation γ n ↔
      D.flow c.blowDown c'.blowDown = n := by
  have hr {a : D.BlownUpClass} (ha : a ∈ irreducibleClasses _ _ _) {c : BlownUp D.Slice}
      (hc : a.IsRepresentedBy _ _ _ c) : 0 < c.radius :=
    let ⟨_, hd, h⟩ := ha
    h.trans_eq (hd.rate_eq D.contMDiff_field D.field_ne_zero D.isTame hc).1.symm
  have hx {c : BlownUp D.Slice} (hc : IsCriticalPoint D.isLocalFrameOn D.field D.perturbation c)
      (hr : 0 < c.radius) : IsMonopole D.isLocalFrameOn D.field D.perturbation c.blowDown ∧
        MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field D.perturbation
          (blowUp D.frame c.blowDown) :=
    ⟨(isCriticalPoint_iff hc.1 hr.ne').1 hc, (blowUp_blowDown hc.1 hr.ne').symm ▸ ha.1 c hc⟩
  obtain ⟨t₀, ht₀⟩ := (h0.2.1.eventually_const_lt (hr haO hc)).exists
  have hz := isFlowLine_blowDown D.contMDiff_field D.field_ne_zero D.isTame hγ hc.1.1 hc'.1.1 h0 h1
  have h2 : (fun t => blowUp D.frame (γ t).blowDown) = γ := funext fun t =>
    blowUp_blowDown (hγ.2.1 t)
      (hγ.radius_pos D.contMDiff_field D.field_ne_zero D.isTame ht₀ t).ne'
  have hx₀ := hx hc.1 (hr haO hc)
  have hx₁ := hx hc'.1 (hr hbO hc')
  have h3 := (ha.2.1 a b γ hγ).2 fun h => (disjoint_classes D).1.notMem_of_mem_left haO h.1
  rw [← h2, isRegularWithin_univ_iff D.contMDiff_field D.field_ne_zero D.isTame hz hx₀.1
    hx₁.1] at h3
  rw [← h2, hz.hasDimension_iff D.contMDiff_field D.field_ne_zero
    D.isTame hx₀ hx₁ (fun k => IsRegularLine.eq_zero_of_isObstruction D.contMDiff_field
      D.field_ne_zero D.isTame h3 hx₀.1.smooth hx₁.1.smooth (isSmoothField_slice hz.smooth))
    (isZeroPart_zeroPart hx₀.1.smooth) (isZeroPart_zeroPart hx₁.1.smooth), eq_comm]
  rfl

/-- **The dimension** of the moduli space between two irreducible classes is the difference of their
degrees. -/
theorem hasDimension_iff (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    {a b : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice} (hγ : IsTrajectory _ _ _ a b γ)
    (haO : a ∈ irreducibleClasses _ _ _) (hbO : b ∈ irreducibleClasses _ _ _) {n : ℕ} :
    HasDimension D.isLocalFrameOn D.field D.perturbation γ n ↔ D.degree a - D.degree b = n := by
  obtain ⟨c, hc, h0⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h1⟩ := hγ.2.2.2.2
  rw [degree_sub_degree hf hc hc', hasDimension_iff_flow ha hγ haO hbO hc h0 hc' h1]

/-- **The signed counts between irreducible classes** lower the degree by one and by two. -/
theorem degree_eq_of_ne_zero (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) (d : D.OrientationData)
    {a b : D.BlownUpClass} (haO : a ∈ irreducibleClasses _ _ _)
    (hbO : b ∈ irreducibleClasses _ _ _) :
    (integralRigid d a b ≠ 0 → D.degree b = D.degree a - 1) ∧ ∀ {p : D.Slice}
      (σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ}),
        integralCut d σ a b ≠ 0 → D.degree b = D.degree a - 2 := by
  have hS := (disjoint_classes D).1.notMem_of_mem_left haO
  refine ⟨fun h => ?_, fun σ h => ?_⟩
  · rw [integralRigid, if_neg fun h => hS h.1] at h
    obtain ⟨-, γ, h1, -, h2, -⟩ := nonempty_of_signedCount_ne_zero h
    have h3 := (hasDimension_iff hf ha h1 haO hbO).1 h2
    push_cast at h3
    omega
  · rw [integralCut, if_neg fun h => hS h.1] at h
    obtain ⟨-, γ, h1, h2, -⟩ := nonempty_of_signedCount_ne_zero h
    have h3 := (hasDimension_iff hf ha h1 haO hbO).1 h2
    push_cast at h3
    omega

end FurtherProofs.MonopoleKnot.SliceDatum
