/-
The critical points of monopole Floer theory are the zeros of the vector field on the quotient of
the blow-up by gauge.
-/
import Canon.Lemmas.Supplements.Monopole.OrbitSpace
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.FlowLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Orbits

/-!
# Critical classes on the quotient by gauge

A vector field on the blow-up that respects gauge transformations gives a vector field on the space
of gauge orbits `B^σ(Y, s)`.  That field vanishes at an orbit if the field upstairs is tangent to
the orbit.  For the field `V^σ + q^σ` of a tame perturbation `q` this happens only where it vanishes
itself, as it is the gradient of a gauge invariant function.

## Main results

* `MonopoleFloer.isCriticalPoint_iff_tangentToOrbit`: a zero on the quotient is one upstairs.
* `MonopoleFloer.exists_equiv_quotientZeros`: the classes of critical points are the zeros on the
  quotient.
* `MonopoleFloer.gradient_eq_zero_iff_existsUnique_class`: the irreducible classes are the solutions
  of the perturbed equations, up to gauge, whose spinor is not zero.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory SeibergWitten Supplements.Monopole FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- **The irreducible classes are the solutions up to gauge** of the perturbed equations with a
spinor that is not zero: a field with such a spinor is a solution if and only if it lies below a
representative of exactly one irreducible class. -/
theorem gradient_eq_zero_iff_existsUnique_class {x : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (h0 : x.2 ≠ 0) :
    gradient he u q x = 0 ↔ ∃! a : CriticalClass he u q, a ∈ irreducibleClasses he u q ∧
      ∃ c, a.IsRepresentedBy he u q c ∧ c.blowDown = x := by
  have hb := isConfiguration_blowUp he hx h0
  constructor
  · intro h
    have hc : IsCriticalPoint he u q (blowUp e x) := IsMonopole.isCriticalPoint ⟨⟨hx, h⟩, h0⟩
    refine ⟨Quot.mk _ ⟨_, hc⟩, ⟨⟨_, ⟨hc, rfl⟩, hb.2⟩, _, ⟨hc, rfl⟩, blowDown_blowUp he hx h0⟩, ?_⟩
    rintro _ ⟨-, c, ⟨hc', rfl⟩, rfl⟩
    have hr : c.radius ≠ 0 := fun hr => h0 (by simp [BlownUp.blowDown, hr])
    congr 2
    exact (blowUp_blowDown hc'.1 hr).symm
  · rintro ⟨a, ⟨-, c, ⟨hc, -⟩, rfl⟩, -⟩
    have hr : c.radius ≠ 0 := fun hr => h0 (by simp [BlownUp.blowDown, hr])
    exact ((isCriticalPoint_iff hc.1 hr).1 hc).gradient_eq_zero

variable [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
  (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- **A zero on the quotient by gauge is a zero upstairs**: for a tame `q` the critical points are
the configurations on the blow-up where the vector field `V^σ + q^σ` is tangent to the gauge
orbit. -/
theorem isCriticalPoint_iff_tangentToOrbit {c : BlownUp Y} :
    IsCriticalPoint he u q c ↔
      IsConfiguration e c ∧ IsOrbitTangent he u c (blownGradient he u q c) := by
  refine and_congr_right fun hc => ?_
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨a, r, φ⟩ := c
  have hs : IsSmoothField (a, φ) := hc.1
  have hsr (s : ℝ) : IsSmoothField (a, s • φ) :=
    ⟨hs.1, (s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hs.2⟩
  have hd0 (k : Fin 3) (y : Y) : frameDeriv e k (0 : Y → ℝ) y = 0 :=
    DFunLike.congr_fun mfderiv_const _
  refine ⟨fun h => ⟨0, contMDiff_const, ?_⟩, fun ⟨f, hf, h⟩ => ?_⟩
  · rw [h]
    exact Prod.ext (funext fun y => funext fun k => by simp [gaugeDirection, hd0])
      (Prod.ext rfl (funext fun y => by simp [gaugeDirection]))
  -- the gradient below is the direction of the orbit, and orthogonal to it
  have h1 : gradient he u q (a, r • φ) = orbitDirection he u (a, r • φ) f := by
    rw [show (a, r • φ) = BlownUp.blowDown ⟨a, r, φ⟩ from rfl,
      ← pushTangent_blownGradient_of_isTame hu hu0 hq hs, h]
    refine Prod.ext rfl (funext fun y => ?_)
    simp [pushTangent, gaugeDirection, orbitDirection, BlownUp.blowDown, spinorSMul_smul,
      smul_comm r (f y)]
  have h2 : gradient he u q (a, r • φ) = 0 := by
    refine eq_zero_of_fieldInner_self he
      (isSmoothField_apply (isSmoothMap_gradient hn hq.smooth) (hsr r)) ?_
    nth_rw 2 [h1]
    exact fieldInner_gradient_orbitDirection hf hu hu0 hq (hsr r)
  have hd (k : Fin 3) (y : Y) : frameDeriv e k f y = 0 := by
    have h3 := congrFun (congrFun (congrArg Prod.fst (h1.symm.trans h2)) y) k
    simpa [orbitDirection] using h3
  -- so it is orthogonal to the orbit upstairs, on the boundary by continuity
  obtain ⟨g, hg, -, hgs⟩ := exists_spinorGradient_eq hu hu0 hq hs
  let w : Y → ℍ[ℝ] := fun y => f y • spinorSMul (direction he u y) Complex.I (φ y)
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ w :=
    hf.smul (contMDiff_spinorSMul hn (contMDiff_const (c := Complex.I)) hs.2)
  let F : ℝ → ℝ := fun s => ∫ y, ⟪spinorGradient he u q ⟨a, s, φ⟩ y, w y⟫ ∂frameVolume e
  have hF0 (s : ℝ) (h0 : s ≠ 0) : F s = 0 := by
    have h3 := fieldInner_gradient_orbitDirection hf hu hu0 hq (hsr s)
    rw [show (a, s • φ) = BlownUp.blowDown ⟨a, s, φ⟩ from rfl,
      ← pushTangent_blownGradient_of_isTame hu hu0 hq hs] at h3
    have h4 : s ^ 2 * F s = 0 := by
      rw [← h3, fieldInner, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have h5 : (rate he u q ⟨a, s, φ⟩ * s) • φ y + s • (spinorGradient he u q ⟨a, s, φ⟩ y -
          rate he u q ⟨a, s, φ⟩ • φ y) = s • spinorGradient he u q ⟨a, s, φ⟩ y := by module
      simp only [pushTangent, blownGradient, orbitDirection, BlownUp.blowDown, Pi.add_apply,
        Pi.smul_apply, spinorSMul_smul, hd, h5, w, real_inner_smul_left, real_inner_smul_right]
      simp
      ring
    exact (mul_eq_zero.1 h4).resolve_left (pow_ne_zero 2 h0)
  have hF : Continuous F := by
    have := isLocallyFiniteMeasure_frameVolume he
    have h3 : Continuous (diracOperator he u a φ) := by
      simpa [MonopoleFloer.gradient] using (isSmoothField_gradient he hn hs).2.continuous
    simp only [F, hgs]
    simpa using continuous_parametric_integral_of_continuous (μ := frameVolume e)
      (f := fun s y => ⟪diracOperator he u a φ y + g (s, y), w y⟫)
      (((h3.comp continuous_snd).add hg.continuous).inner (hw.continuous.comp continuous_snd))
      isCompact_univ
  have key : F r = 0 :=
    congrFun (hF.ext_on (dense_compl_singleton 0) continuous_const hF0) r
  have hw0 : w = 0 := by
    refine congrArg Prod.snd (eq_zero_of_fieldInner_self he (x := ((0 : Y → Fin 3 → ℝ), w))
      ⟨contMDiff_const, hw⟩ (Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) key))
    have h3 : spinorGradient he u q ⟨a, r, φ⟩ y = rate he u q ⟨a, r, φ⟩ • φ y + w y :=
      sub_eq_iff_eq_add'.1 (congrFun (congrArg (fun v => v.2.2) h) y)
    simp [h3, w, inner_add_left, real_inner_smul_left, real_inner_smul_right, inner_spinorSMul_I]
  rw [h]
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext rfl hw0)
  simp [gaugeDirection, hd]

/-- **The classes of critical points are the zeros on the quotient by gauge**: for a tame `q` they
correspond to the gauge orbits of configurations on the blow-up at which the vector field induced by
`V^σ + q^σ` vanishes, that is, `V^σ + q^σ` is tangent to the orbit.  The points of the orbit are the
representatives of the class. -/
theorem exists_equiv_quotientZeros :
    ∃ E : CriticalClass he u q ≃
        {x : Quot fun c c' : {c : BlownUp Y // IsConfiguration e c} =>
            AreGaugeEquivalent he u c.1 c'.1 //
          ∀ c, Quot.mk _ c = x → IsOrbitTangent he u c.1 (blownGradient he u q c.1)},
      ∀ a c, a.IsRepresentedBy he u q c.1 ↔ Quot.mk _ c = (E a).1 := by
  let E := criticalClassEquiv hu0 hu hq
  refine ⟨E.trans (Equiv.subtypeEquivRight fun x => forall_congr' fun c => imp_congr_right fun _ =>
    and_congr_right_iff.1 (isCriticalPoint_iff_tangentToOrbit hu hu0 hq) c.2),
      fun a c => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨hc, rfl⟩
    rfl
  · have hc : IsCriticalPoint he u q c.1 := ⟨c.2, (E a).2 c h⟩
    exact ⟨hc, E.injective (Subtype.ext h)⟩

end MonopoleFloer
