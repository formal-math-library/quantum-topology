/-
A function of pairs which decreases along the trajectories of monopole Floer theory.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Classes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.GaugeEnergy
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.FunctionalLimit

/-!
# The height of a pair

If the determinant line has a flat connection, the perturbed Chern-Simons-Dirac functional does not
change under gauge transformations.  It decreases along the trajectories of monopole Floer theory,
those on the boundary of the blow-up included, and it is constant only along the trajectories which
lie over one pair.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.eq_of_functional_eq`: flow lines along which the
  functional does not drop.
* `MonopoleFloer.chernSimonsDirac_gaugeField_of_hasFlatConnection`: the functional is invariant.
* `MonopoleFloer.exists_height`: the function which decreases along trajectories.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- **A flow line along which the functional does not drop is constant.** -/
theorem SliceDatum.eq_of_functional_eq (D : SliceDatum) {x y : MonopoleFloer.Field D.Slice}
    {z : ℝ → MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) (hy : IsSmoothField y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
    (h : D.functional y = D.functional x) (t : ℝ) : z t = z 0 := by
  have he := D.isLocalFrameOn
  have hs := isSmoothField_slice hz.smooth
  have hF : Antitone fun t => D.functional (z t) := fun s t hst =>
    functional_le_of_isFlowOn hst ⟨hz.smooth, fun r _ => hz.flow r⟩
  have h0 := hF.ge_of_tendsto (D.tendsto_functional hs hx
    ((tendsToField_iff he hs hx).1 hz.tendsto_atBot))
  have h1 := hF.le_of_tendsto (D.tendsto_functional hs hy
    ((tendsToField_iff he hs hy).1 hz.tendsto_atTop))
  have hc : (fun t => D.functional (z t)) = fun _ => D.functional x := funext fun t =>
    (h0 t).antisymm (h ▸ h1 t)
  have hv (t : ℝ) : timeDeriv 1 z t = 0 := by
    have h2 := D.isGradientOf_functional.hasDerivAt_comp he (isSmoothMap_gradient
      (SeibergWitten.contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero)
        D.isTame.smooth) hz.smooth t
    rw [hc] at h2
    have h3 := h2.unique (hasDerivAt_const t _)
    rw [← neg_neg (gradient _ _ _ _), ← hz.flow t] at h3
    refine eq_zero_of_fieldInner_self he
      (isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hz.smooth 1) t)
        (neg_eq_zero.1 (Eq.trans ?_ h3))
    simp only [fieldInner, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Prod.snd_neg, Prod.fst_neg, Pi.neg_apply, inner_neg_left, neg_mul,
      Finset.sum_neg_distrib, mul_neg, neg_add]
  have h2 (s : ℝ) (y : D.Slice) := hasDerivAt_timeDeriv hz.smooth s y
  simp only [hv] at h2
  exact Prod.ext
    (funext fun y => is_const_of_deriv_eq_zero (fun s => (h2 s y).1.differentiableAt)
      (fun s => (h2 s y).1.deriv) t 0)
    (funext fun y => is_const_of_deriv_eq_zero (fun s => (h2 s y).2.differentiableAt)
      (fun s => (h2 s y).2.deriv) t 0)

end FurtherProofs.MonopoleKnot

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- **The functional is invariant** under gauge transformations if the determinant line has a flat
connection. -/
theorem chernSimonsDirac_gaugeField_of_hasFlatConnection
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hf : HasFlatConnection he u) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {x : Field Y}
    (hx : IsSmoothField x) :
    chernSimonsDirac he u (gaugeField he u g x) = chernSimonsDirac he u x := by
  obtain ⟨a, ha, h0⟩ := hf
  rw [chernSimonsDirac_gaugeField he u hu hu0 hg hx, ← integral_gaugeForm he u hu hu0 hg ha, h0]
  simp

variable [ConnectedSpace Y]

/-- **A function which decreases along trajectories** and is constant only along those over one
pair. -/
theorem exists_height
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hf : HasFlatConnection he u) (hq : IsTame he u q) :
    ∃ L : Field Y → ℝ, (∀ g ∈ gaugeGroup Y, ∀ x, IsSmoothField x → L (gaugeField he u g x) = L x) ∧
      ∀ (a b : CriticalClass he u q) (γ : ℝ → BlownUp Y), IsTrajectory he u q a b γ →
        ∀ c c', a.IsRepresentedBy he u q c → b.IsRepresentedBy he u q c' →
          L c'.blowDown ≤ L c.blowDown ∧
          (L c'.blowDown = L c.blowDown → ∀ t, (γ t).blowDown = (γ 0).blowDown) := by
  borelize Y
  let D : SliceDatum := ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩
  have hL (g : Y → ℂ) (hg : g ∈ gaugeGroup Y) (x : Field Y) (hx : IsSmoothField x) :
      D.functional (gaugeField he u g x) = D.functional x :=
    congrArg₂ (· + ·) (chernSimonsDirac_gaugeField_of_hasFlatConnection hu hu0 hf hg hx)
      (hq.exists_gradient.choose_spec.1 g hg x hx)
  have hs {c : BlownUp Y} (hc : IsConfiguration e c) : IsSmoothField c.blowDown :=
    ⟨hc.1.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.2⟩
  have hr {a : CriticalClass he u q} {c c' : BlownUp Y} (h : a.IsRepresentedBy he u q c)
      (h' : a.IsRepresentedBy he u q c') : D.functional c'.blowDown = D.functional c.blowDown := by
    obtain ⟨h, rfl⟩ := h
    obtain ⟨h', h1⟩ := h'
    obtain ⟨g, hg, h2⟩ := (((equivalence_areGaugeEquivalent hu0).comap Subtype.val).quot_mk_eq_iff
      _ _).1 h1.symm
    rw [show c' = c.gauge he u g from h2, blowDown_gauge, hL g hg _ (hs h.1)]
  refine ⟨D.functional, hL, fun a b γ hγ c c' hc hc' => ?_⟩
  obtain ⟨c₀, hc₀, h0⟩ := hγ.2.2.2.1
  obtain ⟨c₁, hc₁, h1⟩ := hγ.2.2.2.2
  obtain ⟨⟨hc₀', -⟩, -⟩ := id hc₀
  obtain ⟨⟨hc₁', -⟩, -⟩ := id hc₁
  have hz := isFlowLine_blowDown hu hu0 hq hγ hc₀' hc₁' h0 h1
  rw [hr hc₀ hc, hr hc₁ hc']
  exact ⟨D.functional_le_of_isFlowLine (hs hc₀') (hs hc₁') hz,
    D.eq_of_functional_eq (hs hc₀') (hs hc₁') hz⟩

end MonopoleFloer
