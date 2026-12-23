/-
The kind of a critical class of monopole Floer theory is read off any of its members.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.MonopoleFloer.BoundaryRate
import Canon.Lemmas.MonopoleFloer.GaugeBlowUp
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Classes

/-!
# The three kinds of critical classes

The radius and the number `Λ` are gauge invariant, so the kind of a class does not depend on the
member chosen.  When all critical points are non-degenerate, each class has exactly one kind.

## Main results

* `MonopoleFloer.IsCriticalPoint.gauge`: gauge transformations preserve critical points.
* `MonopoleFloer.mem_irreducibleClasses_iff`, `MonopoleFloer.mem_stableClasses_iff`,
  `MonopoleFloer.mem_unstableClasses_iff`: the kind of a class.
* `MonopoleFloer.IsNondegenerate.rate_ne_zero`: the number of a non-degenerate reducible point.
* `MonopoleFloer.disjoint_classes`, `MonopoleFloer.union_classes_eq_univ`: each class has exactly
  one kind.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory SeibergWitten FurtherProofs.MonopoleKnot

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {c : BlownUp Y}
  {a : CriticalClass he u q}

omit [CompactSpace Y] [T2Space Y] in
/-- Members of a class differ by a gauge transformation. -/
theorem CriticalClass.areGaugeEquivalent (hu0 : ∀ y, u y ≠ 0) {c' : BlownUp Y}
    (hc : a.IsRepresentedBy he u q c) (hc' : a.IsRepresentedBy he u q c') :
    AreGaugeEquivalent he u c c' := by
  obtain ⟨h, rfl⟩ := hc
  obtain ⟨h', h1⟩ := hc'
  have h2 : Equivalence fun c c' : {c : BlownUp Y // IsCriticalPoint he u q c} =>
      AreGaugeEquivalent he u c.1 c'.1 := (equivalence_areGaugeEquivalent hu0).comap Subtype.val
  exact h2.symm (h2.eqvGen_iff.1 (Quot.eqvGen_exact h1))

omit [CompactSpace Y] [T2Space Y] in
/-- A class is irreducible if one member, hence each, has positive radius. -/
theorem mem_irreducibleClasses_iff (hu0 : ∀ y, u y ≠ 0) (hc : a.IsRepresentedBy he u q c) :
    a ∈ irreducibleClasses he u q ↔ 0 < c.radius := by
  refine ⟨fun ⟨c', hc', h⟩ => ?_, fun h => ⟨c, hc, h⟩⟩
  obtain ⟨g, -, rfl⟩ := a.areGaugeEquivalent hu0 hc hc'
  exact h

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
include hu hu0 hq

/-- **Gauge transformations preserve the critical points.** -/
theorem IsCriticalPoint.gauge {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) (hc : IsCriticalPoint he u q c) :
    IsCriticalPoint he u q (c.gauge (e := e) he u g) := by
  have hn := contMDiff_direction he u hu hu0
  refine ⟨isConfiguration_gauge_point hu0 hn hg hc.1, ?_⟩
  rw [blownGradient_gauge_of_isTame hu0 hn hg hq hc.1.1, hc.2]
  exact Prod.ext rfl (Prod.ext rfl (funext fun y => by simp [spinorSMul]))

/-- A class is boundary stable if one member, hence each, is reducible with positive `Λ`. -/
theorem mem_stableClasses_iff (hc : a.IsRepresentedBy he u q c) :
    a ∈ stableClasses he u q ↔ c.radius = 0 ∧ 0 < rate he u q c := by
  refine ⟨fun ⟨c', hc', h⟩ => ?_, fun h => ⟨c, hc, h⟩⟩
  obtain ⟨g, hg, rfl⟩ := a.areGaugeEquivalent hu0 hc hc'
  rwa [rate_gauge_of_isTame hu0 (contMDiff_direction he u hu hu0) hg hq hc.1.1.1] at h

/-- A class is boundary unstable if one member, hence each, is reducible with negative `Λ`. -/
theorem mem_unstableClasses_iff (hc : a.IsRepresentedBy he u q c) :
    a ∈ unstableClasses he u q ↔ c.radius = 0 ∧ rate he u q c < 0 := by
  refine ⟨fun ⟨c', hc', h⟩ => ?_, fun h => ⟨c, hc, h⟩⟩
  obtain ⟨g, hg, rfl⟩ := a.areGaugeEquivalent hu0 hc hc'
  rwa [rate_gauge_of_isTame hu0 (contMDiff_direction he u hu hu0) hg hq hc.1.1.1] at h

/-- **No class has two kinds.** -/
theorem disjoint_classes : Disjoint (irreducibleClasses he u q) (stableClasses he u q) ∧
    Disjoint (irreducibleClasses he u q) (unstableClasses he u q) ∧
      Disjoint (stableClasses he u q) (unstableClasses he u q) := by
  refine ⟨disjoint_left.2 fun a ⟨c, hc, h⟩ h' => ?_, disjoint_left.2 fun a ⟨c, hc, h⟩ h' => ?_,
    disjoint_left.2 fun a ⟨c, hc, h⟩ h' => ?_⟩
  · exact h.ne' ((mem_stableClasses_iff hu hu0 hq hc).1 h').1
  · exact h.ne' ((mem_unstableClasses_iff hu hu0 hq hc).1 h').1
  · exact h.2.not_gt ((mem_unstableClasses_iff hu hu0 hq hc).1 h').2

/-- **Non-degenerate reducible critical points have non-zero `Λ`**: the vector field is even in the
distance from the boundary, so the normal variation would be in the kernel of its derivative. -/
theorem IsNondegenerate.rate_ne_zero (hc : IsNondegenerate he u q c) (hr : c.radius = 0) :
    rate he u q c ≠ 0 := by
  intro h0
  obtain ⟨g, hg, heven, hgs⟩ := exists_spinorGradient_eq hu hu0 hq hc.1.1.1
  have hφ := hc.1.1.1.2
  have hzero {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E}
      (h : ∀ s, F (-s) = F s) : deriv F 0 = 0 := by
    have h1 := deriv_comp_neg F 0
    simp only [h, neg_zero] at h1
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h1
    exact (smul_eq_zero.1 h1).resolve_left two_ne_zero
  have hmove (s : ℝ) : c.move s ((0, 1, 0) : Tangent Y) = ⟨c.form, s, c.spinor⟩ := by
    simp [BlownUp.move, hr]
  have hS (s : ℝ) : spinorGradient he u q ⟨c.form, -s, c.spinor⟩ =
      spinorGradient he u q ⟨c.form, s, c.spinor⟩ := funext fun y => by rw [hgs, hgs, heven]
  have hR (s : ℝ) : rate he u q ⟨c.form, -s, c.spinor⟩ = rate he u q ⟨c.form, s, c.spinor⟩ := by
    simp only [rate, hS]
  have hn := contMDiff_direction he u hu hu0
  have hD := (isSmoothField_apply (isSmoothMap_gradient (he := he) hn (q := 0)
    fun _ _ _ => ⟨contMDiff_const, contMDiff_const⟩) hc.1.1.1).2.continuous
  simp only [gradient, Pi.zero_apply, Prod.snd_zero, add_zero] at hD
  have hrate : Continuous fun s => rate he u q ⟨c.form, s, c.spinor⟩ := by
    have := isLocallyFiniteMeasure_frameVolume he
    have h := continuous_parametric_integral_of_continuous (μ := frameVolume e) (s := univ)
      (f := fun (s : ℝ) y => ⟪c.spinor y, diracOperator he u c.form c.spinor y + g (s, y)⟫)
      ((hφ.continuous.comp continuous_snd).inner ((hD.comp continuous_snd).add hg.continuous))
      isCompact_univ
    simpa only [rate, hgs, Measure.restrict_univ] using h
  have hH : hessian he u q c ((0, 1, 0) : Tangent Y) = 0 := by
    refine Prod.ext (funext fun y => funext fun k => hzero fun s => ?_) (Prod.ext ?_
      (funext fun y => hzero fun s => ?_))
    · have h1 := gradient_gaugeField hq hu0 hn (g := fun _ => -1)
        ⟨contMDiff_const, fun _ => by simp⟩ (x := (c.form, s • c.spinor))
        ⟨hc.1.1.1.1, (s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hφ⟩
      rw [gaugeField_neg_one] at h1
      simp only [hmove, blownGradient, BlownUp.blowDown, BlownUp.form_mk, BlownUp.radius_mk,
        BlownUp.spinor_mk, h1, turnField]
    · have hd : HasDerivAt (fun s => rate he u q ⟨c.form, s, c.spinor⟩ * s)
          (rate he u q ⟨c.form, 0, c.spinor⟩) 0 := by
        rw [hasDerivAt_iff_tendsto_slope]
        refine ((hrate.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
          (eventually_nhdsWithin_of_forall fun s (hs : s ≠ 0) => ?_)
        rw [slope_def_field, mul_zero, sub_zero, sub_zero, mul_div_cancel_right₀ _ hs]
      have h1 : (fun s => (blownGradient he u q (c.move s ((0, 1, 0) : Tangent Y))).2.1) =
          fun s => rate he u q ⟨c.form, s, c.spinor⟩ * s := funext fun s => by rw [hmove]; rfl
      exact (congrArg (fun f => deriv f 0) h1).trans (hd.deriv.trans (by rw [← hr]; exact h0))
    · simp only [hmove, blownGradient, hS, hR]
  obtain ⟨f, -, hf⟩ := hc.2 (0, 1, 0) ⟨⟨contMDiff_const, contMDiff_const⟩, by simp⟩
    (hH ▸ ⟨0, contMDiff_const, by
      simp only [gaugeDirection, Pi.zero_def, frameDeriv_fun_const, mul_zero, zero_smul]
      rfl⟩)
  exact one_ne_zero (congrArg (fun v : Tangent Y => v.2.1) hf)

/-- **Each class has a kind** if all critical points are non-degenerate. -/
theorem union_classes_eq_univ
    (h : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) :
    irreducibleClasses he u q ∪ stableClasses he u q ∪ unstableClasses he u q = univ := by
  refine eq_univ_of_forall fun a => Quot.inductionOn a fun ⟨c, hc⟩ => ?_
  rcases hc.1.2.1.eq_or_lt with hr | hr
  · rcases ((h c hc).rate_ne_zero hu hu0 hq hr.symm).lt_or_gt with h1 | h1
    exacts [.inr ⟨c, ⟨hc, rfl⟩, hr.symm, h1⟩, .inl (.inr ⟨c, ⟨hc, rfl⟩, hr.symm, h1⟩)]
  · exact .inl (.inl ⟨c, ⟨hc, rfl⟩, hr⟩)

end MonopoleFloer
