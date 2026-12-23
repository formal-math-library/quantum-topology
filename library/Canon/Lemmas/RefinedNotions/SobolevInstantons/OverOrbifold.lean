/-
Instantons of Sobolev class of a cobordism are smooth up to gauge over its orbifold.
-/
import Canon.Lemmas.RefinedNotions.SobolevInstantons.GivenLimits
import Canon.Lemmas.RefinedNotions.SobolevInstantons.RoughSolution
import Canon.Lemmas.RefinedNotions.SobolevInstantons.Sequence
import Canon.Lemmas.FurtherProofs.Excision.ExistsEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Invariance

/-!
# Instantons of Sobolev class over the orbifold of a cobordism

A solution of class `L²₅` of the perturbed equation over a cobordism without closed components is
carried to a smooth instanton by a gauge transformation over the orbifold of the cobordism, which
need not be smooth.

## Main result

* `RefinedNotions.IsSobolevInstanton.exists_isWeakGauge`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonWeb FarTopology.Excision
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace RefinedNotions

/-- Weak gauge transformations may be followed by smooth ones. -/
private theorem isWeakGauge_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {n : ℕ}
    {T : MetricFrame I M n} {F : QuaternionBundle T} {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    {u g : M → ℍ[ℝ]} (hu : F.IsWeakGauge A B u) (hg : g ∈ F.gaugeGroup) :
    F.IsWeakGauge A (F.gaugeTransform g B) (u * g) := by
  refine ⟨fun x => by rw [Pi.mul_apply, norm_mul, hu.norm_eq_one, hg.2 x, one_mul], ?_⟩
  refine (hu.isLocalJet.pairing F.isParallelPairing_mul hg.1.isLocalJet (C := 1)
    (fun x => (hu.norm_eq_one x).le) fun x => (hg.2 x).le).congr .rfl (ae_of_all _ fun x => ?_)
  ext i : 1
  have h1 := QuaternionBundle.ne_zero_of_mem_gaugeGroup hg x
  show (u x * B x i - A x i * u x) * g x + u x * F.deriv i g x =
    u x * g x * F.gaugeTransform g B x i - A x i * (u x * g x)
  rw [QuaternionBundle.gaugeTransform_apply, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel_right₀ h1, sub_mul, mul_assoc (A x i)]
  abel

variable {L L' : TwistedLink} [Nonempty L.Y] [Nonempty L'.Y] {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W}
  {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {X : CobordismData a b left right S₄ w₄ φ₄} {α : MarkedConnection a.atlas univ L.curve}
  {β : MarkedConnection b.atlas univ L'.curve} {c : MarkedConnection X.atlas univ w₄}
  {hα : X.leftEnd.IsAsymptotic c α (Iic (-2))} {hβ : X.rightEnd.IsAsymptotic c β (Ici 2)}
  {S : ∀ e, SliceTerm (X.slices α β e).quaternions} {δ : ℝ}
  [MeasurableSpace W] [BorelSpace W] [LindelofSpace W]

/-- **Instantons of Sobolev class** are smooth up to gauge over the orbifold. -/
theorem IsSobolevInstanton.exists_isWeakGauge (hW : ∀ x : W, ¬ IsCompact (connectedComponent x))
    (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hS : ∀ e, (X.slices α β e).IsTermOf (S e) (X.endGradient α β e) ∧ (S e).IsSmoothTerm ∧
      (S e).IsLocal ∧ (S e).IsRegular)
    (m : (X.bifoldEnds hα hβ).Model X.isOriented X.isConvex S δ)
    (hα' : α.form ∈ criticalForms a.metric a.perturbation α.spin)
    (hβ' : β.form ∈ criticalForms b.metric b.perturbation β.spin) {B : FrameOneForm X.atlas}
    (hB : IsSobolevInstanton X α β c B) : ∃ C : {C // c.bundle.IsConnection C},
      X.IsInstanton α β (c.withForm C) ∧
        ∃ g, m.bundle.IsWeakGauge (m.read (B - m.form)) (m.read (C.1 - m.form)) g := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient 𝓘(ℝ, Coord 4) (Bifold X.atlas)
  obtain ⟨P, hP⟩ := CobordismData.exists_isTermOf (m := m) hδ hδ' (fun e => (hS e).1)
    fun e => (hS e).2.1
  have hPS := CobordismData.isSliceTermAfter hδ (fun e => (hS e).1) hP
  obtain ⟨v, hv, hvc, hc, he, ha⟩ := hB.exists_seq hδ hδ' m hP
  have h := m.ends.isEndSystem
  -- the critical connections of the slices
  have h0 (e) : toForm (X.slices α β e).metric (X.slices α β e).convex_domain
      (X.endForm α β α.form β.form e - (X.slices α β e).form) = 0 := by
    have h1 (N : BifoldSlice) : toForm N.metric N.convex_domain (N.form - N.form) = 0 := by
      rw [sub_self]
      simpa using toForm_add N.metric N.convex_domain 0 0
    rcases e with e | e
    exacts [h1 _, h1 _]
  have h1 (e) : (S e).IsCritical 0 := by
    rw [← h0 e]
    rcases e with e | e
    · exact (isCritical_toForm_iff _ _ _ (X.slices α β (.inl e)).isConnection (hS (.inl e)).1
        α.isConnection).2 hα'
    · exact (isCritical_toForm_iff _ _ _ (X.slices α β (.inr e)).isConnection (hS (.inr e)).1
        β.isConnection).2 hβ'
  have hM (U : Set (Bifold X.atlas)) (hU : IsClopen U) (hne : U.Nonempty) :
      ∃ y ∈ U, 0 < m.ends.time y := by
    by_contra! h2
    obtain ⟨x, hx⟩ := hne
    exact hW x ((h.isCompact_le 0).of_isClosed_subset isClosed_connectedComponent
      ((hU.connectedComponent_subset hx).trans h2))
  obtain ⟨b₁, u, hb, hbn, hbu⟩ := exists_isSolution_of_tendsto m.ends (B := fun e => ⟨0, h1 e⟩) hPS
    hM (fun e => (hS e).2.2.2) hv (fun n => by
      obtain ⟨r, hr⟩ := ((hvc n).isCompact.image h.contMDiff.continuous).bddAbove
      refine ⟨max r 0, fun k t y ht => ?_⟩
      have h2 := h.apply_map k (t, y) (((m.ends.endAt k).mem_source_map _).2
        ((le_max_right _ _).trans_lt ht))
      refine (image_eq_zero_of_notMem_tsupport fun h3 => ?_).trans
        (PiLp.ext (Fin.cases rfl fun _ => rfl))
      exact ((le_max_left r 0).trans_lt ht).not_ge (h2.ge.trans (hr (mem_image_of_mem _ h3))))
      hc he ha
  obtain ⟨g, hg, C, hC, hCb, hCt⟩ := exists_tendsTo_components_of_mem_near m
    (fun e => (hS e).2.2.1) (fun e => (hS e).2.2.2) hb.isConnection
    (α := X.endForm α β α.form β.form) (fun e => by
      rcases e with e | e
      exacts [α.isConnection, β.isConnection]) (X := fun e => ⟨0, h1 e⟩) (fun e => (h0 e).symm) hbn
    (fun e => ⟨_, (hPS e).isSolutionAfter hb⟩) one_pos
  refine ⟨⟨C, hC⟩, (X.isInstanton_withForm_iff hα hβ ⟨C, hC⟩ ⟨α.form, α.isConnection⟩
    ⟨β.form, β.isConnection⟩).2 ⟨(m.isSolution_read_iff hδ hP (fun e t B ht =>
      X.endTerm_eq_zero (ht.trans (add_le_add_right hδ'.le 1)) B) (fun e t B hB => match e with
        | .inl _ | .inr _ => GaugeAnalysis.isOneForm_add (GaugeAnalysis.isOneForm_smul _
          (GaugeAnalysis.isOneForm_gradient _ _ _ hB)) (GaugeAnalysis.isOneForm_smul _
            (GaugeAnalysis.isOneForm_gradient _ _ _ hB))) hC).1 ?_, hCt⟩, u * g,
              hCb ▸ isWeakGauge_mul hbu hg⟩
  exact hCb ▸ Perturbation.isSolution_gaugeTransform hb hg

end RefinedNotions
