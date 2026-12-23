/-
The gradients of dense cylinder functions span the slice at an irreducible connection.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.CylinderLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.Primitive
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.QuaternionDerivation
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Canon.Lemmas.SeibergWitten.Generic.UniqueContinuation
import Canon.Lemmas.SeibergWitten.Generic.UniqueContinuation.Basic

/-!
# The gradients of a perturbation space span the slice

A 1-form orthogonal to the gradients of dense cylinder functions does not change, to first order,
the real part of the holonomy round any closed curve.  At an irreducible connection the holonomies
round the loops at a point do not commute, so that this first order change is inner, and the form
is covariantly exact: the gradients span the orthogonal complement of the tangents to the orbit.

## Main results

* `FarTopology.InstantonClosed.re_mul_curveVariation_eq_zero`: the first order change vanishes.
* `FarTopology.InstantonClosed.exists_covDeriv_eq_of_re_mul_eq_zero`: inner changes are exact.
* `FarTopology.InstantonClosed.exists_covDeriv_eq_of_orthogonal_gradients`: the span.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The holonomies round the loops at a point of an irreducible connection do not commute. -/
theorem exists_not_commute [PreconnectedSpace M] {A : Form M} (hA : IsConnection A)
    (hirr : IsIrreducible e A) (x₀ : M) :
    ∃ c c' : ℝ → M, IsFlatPath x₀ x₀ c ∧ IsFlatPath x₀ x₀ c' ∧
      curveTransport e A c 1 * curveTransport e A c' 1 ≠
        curveTransport e A c' 1 * curveTransport e A c 1 := by
  by_contra! hcomm
  obtain ⟨v, hv0, hvne, hv⟩ : ∃ v : ℍ[ℝ], v.re = 0 ∧ v ≠ 0 ∧ ∀ c, IsFlatPath x₀ x₀ c →
      v * curveTransport e A c 1 = curveTransport e A c 1 * v := by
    by_cases h : ∀ c, IsFlatPath x₀ x₀ c →
        curveTransport e A c 1 = ((curveTransport e A c 1).re : ℍ[ℝ])
    · refine ⟨⟨0, 1, 0, 0⟩, rfl, fun h0 => one_ne_zero (congrArg (fun q : ℍ[ℝ] => q.imI) h0),
        fun c hc => ?_⟩
      rw [h c hc]
      exact (Quaternion.coe_commutes _ _).symm
    · push Not at h
      obtain ⟨c₀, hc₀, hne⟩ := h
      refine ⟨curveTransport e A c₀ 1 - ((curveTransport e A c₀ 1).re : ℍ[ℝ]), by simp,
        sub_ne_zero.2 hne, fun c hc => ?_⟩
      rw [sub_mul, mul_sub, hcomm c₀ c hc₀ hc, Quaternion.coe_commutes]
  have hzero : IsConnection (0 : Form M) := fun a => ⟨contMDiff_const, fun _ => rfl⟩
  obtain ⟨ξ, hξ, hξre, hξ0, hξA⟩ := exists_covDeriv_eq_neg e hA hzero x₀ hv0 fun c hc => by
    have hI : curveVariation e A 0 c 1 = 0 := by simp [curveVariation, alongCurve]
    rw [hI, mul_assoc, hv c hc, ← mul_assoc, (star_mul_curveTransport e hc.1 hA 1).1, one_mul,
      sub_self]
  have hd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ξ x := fun x =>
    (hξ x).mdifferentiableAt (by simp)
  have hξd : ∀ a x, e.deriv a ξ x = -⁅A a x, ξ x⁆ := fun a x => by
    have h := congrFun (congrFun hξA a) x
    simp only [covDeriv, Pi.neg_apply, Pi.zero_apply, neg_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hsq : ∀ x, ξ x * ξ x = ((-(‖ξ x‖ ^ 2) : ℝ) : ℍ[ℝ]) := fun x => by
    rw [Quaternion.coe_neg, pow_two, ← Quaternion.normSq_eq_norm_mul_self,
      ← Quaternion.star_mul_self, Quaternion.star_eq_neg.2 (hξre x), neg_mul, neg_neg]
  -- the norm is constant
  have hloc : IsLocallyConstant fun x => ξ x * ξ x :=
    IsLocallyConstant.iff_eventually_eq _ |>.2 fun x =>
      Manifold.eventually_eq_of_frameDeriv_eq_zero e.isFrame
        (Eventually.of_forall fun y => (((contDiff_mul (n := (1 : WithTop ℕ∞))).comp_contMDiff
          ((hξ.of_le (by simp)).prodMk_space (hξ.of_le (by simp)))) y).mdifferentiableAt (by simp))
        (Eventually.of_forall fun y a => by
          show e.deriv a (fun z => ξ z * ξ z) y = 0
          rw [e.deriv_fun_mul a (hd y) (hd y), hξd, mul_neg, neg_mul, Ring.lie_def, mul_sub,
            sub_mul, ← mul_assoc (ξ y) (A a y), ← mul_assoc (ξ y) (ξ y), mul_assoc (A a y),
            hsq y, Quaternion.coe_commutes]
          abel)
  have hnorm : ∀ x, ‖ξ x‖ ^ 2 = ‖v‖ ^ 2 := fun x => by
    have h := hloc.apply_eq_of_preconnectedSpace x x₀
    rw [hsq, hsq, hξ0] at h
    exact neg_injective (Quaternion.coe_injective h)
  set κ : ℝ := (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹
  have hκ : 0 < κ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  set g : M → ℍ[ℝ] := fun x => κ • (1 + ξ x)
  have hg : g ∈ gaugeGroup M := by
    refine ⟨(contDiff_const_smul κ).comp_contMDiff (contMDiff_const.add hξ), fun x => ?_⟩
    have h1 : ‖1 + ξ x‖ ^ 2 = 1 + ‖v‖ ^ 2 := by
      rw [← hnorm x, pow_two, pow_two, ← Quaternion.normSq_eq_norm_mul_self,
        ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Quaternion.normSq_def']
      simp [hξre x]
      ring
    rw [norm_smul, Real.norm_of_nonneg hκ.le, ← Real.sqrt_sq (norm_nonneg (1 + ξ x)), h1]
    exact inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne'
  have hfix : gaugeTransform e g A = A := funext fun a => funext fun x => by
    have hdg : e.deriv a g x = κ • e.deriv a ξ x := by
      show Manifold.frameDeriv e.toFun a
        (fun y => (κ • ContinuousLinearMap.id ℝ ℍ[ℝ]) ((fun z => 1 + ξ z) y)) x = _
      have hd' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun z => 1 + ξ z) x :=
        mdifferentiableAt_const.add (hd x)
      rw [Manifold.frameDeriv_clm_apply e.toFun a (κ • ContinuousLinearMap.id ℝ ℍ[ℝ]) hd',
        Manifold.frameDeriv_fun_add e.toFun a
        mdifferentiableAt_const (hd x), Manifold.frameDeriv_fun_const, zero_add]
      rfl
    have h1 : A a x * g x + e.deriv a g x = g x * A a x := by
      rw [hdg, hξd, Ring.lie_def]
      simp only [g, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, one_mul, mul_one]
      module
    have hne : g x ≠ 0 := fun h0 => by simpa [h0] using hg.2 x
    show (g x)⁻¹ * A a x * g x + (g x)⁻¹ * e.deriv a g x = A a x
    rw [mul_assoc, ← mul_add, h1, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rcases hirr g hg hfix with h | h <;>
  · have h1 := congrFun h x₀
    simp only [g, hξ0, Pi.one_apply, Pi.neg_apply] at h1
    refine hvne ?_
    ext
    · exact hv0
    · simpa [hκ.ne'] using congrArg (fun q : ℍ[ℝ] => q.imI) h1
    · simpa [hκ.ne'] using congrArg (fun q : ℍ[ℝ] => q.imJ) h1
    · simpa [hκ.ne'] using congrArg (fun q : ℍ[ℝ] => q.imK) h1

/-- **A form which does not change the real parts of the holonomies to first order is covariantly
exact** at an irreducible connection. -/
theorem exists_covDeriv_eq_of_re_mul_eq_zero [PreconnectedSpace M] {A b : Form M}
    (hA : IsConnection A) (hirr : IsIrreducible e A) (hb : IsConnection b)
    (hre : ∀ x₀ c, IsFlatPath x₀ x₀ c →
      (curveTransport e A c 1 * curveVariation e A b c 1).re = 0) :
    ∃ ξ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ ∧ (∀ x, (ξ x).re = 0) ∧
      covDeriv e A ξ = b := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨0, contMDiff_const, fun _ => rfl, funext fun a => funext fun x => isEmptyElim x⟩
  set Γ : Set (ℍ[ℝ] × ℍ[ℝ]) := {p | ∃ c, IsFlatPath x₀ x₀ c ∧
    p = (curveTransport e A c 1, curveVariation e A b c 1)}
  obtain ⟨c, c', hc, hc', hne⟩ := exists_not_commute e hA hirr x₀
  obtain ⟨ξ₀, hξ₀, hΓ⟩ := exists_conj_of_re_mul_eq_zero (Γ := Γ)
    (by
      rintro p ⟨c₂, hc₂, rfl⟩ r ⟨c₁, hc₁, rfl⟩
      obtain ⟨w, hw, hwTI⟩ := IsFlatPath.exists_trans e hc₁ hc₂
      obtain ⟨hT, hI⟩ := hwTI A b hA hb
      exact ⟨w, hw, Prod.ext hT.symm hI.symm⟩)
    (by
      rintro p ⟨c₁, hc₁, rfl⟩
      exact norm_curveTransport e hc₁.1 hA 1)
    (by
      rintro p ⟨c₁, hc₁, rfl⟩
      exact hre x₀ c₁ hc₁)
    ⟨_, ⟨c, hc, rfl⟩, _, ⟨c', hc', rfl⟩, hne⟩
  obtain ⟨ξ, hξ, hξre, -, hξA⟩ := exists_covDeriv_eq_neg e hA hb x₀ hξ₀
    fun c₁ hc₁ => hΓ _ ⟨c₁, hc₁, rfl⟩
  have hξd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ξ x := fun x =>
    (hξ x).mdifferentiableAt (by simp)
  refine ⟨fun x => -ξ x, hξ.neg, fun x => by simp [hξre x],
    funext fun a => funext fun x => ?_⟩
  have h := congrFun (congrFun hξA a) x
  simp only [covDeriv, Pi.neg_apply] at h ⊢
  have hneg : e.deriv a (fun y => -ξ y) x = -e.deriv a ξ x := by
    show Manifold.frameDeriv e.toFun a (fun y => -ξ y) x = _
    exact Manifold.frameDeriv_clm_apply e.toFun a (-ContinuousLinearMap.id ℝ ℍ[ℝ]) (hξd x)
  rw [Ring.lie_def] at h
  rw [hneg, Ring.lie_def, mul_neg, neg_mul]
  linear_combination (norm := abel) -h

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- **No first order change of the real part of a holonomy** along a form which is orthogonal to
the gradients of dense cylinder functions. -/
theorem re_mul_curveVariation_eq_zero (P : PerturbationSpace e) {A b : Form M}
    (hA : IsConnection A) (hb : IsConnection b) (h0 : ∀ i, l2Inner e (P.grad i A) b = 0)
    {x₀ : M} {c : ℝ → M} (hc : IsFlatPath x₀ x₀ c) :
    (curveTransport e A c 1 * curveVariation e A b c 1).re = 0 := by
  obtain ⟨re, hre⟩ : ∃ re : ℍ[ℝ] →L[ℝ] ℝ, ∀ w, re w = w.re :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun w : ℍ[ℝ] => w.re
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }, fun _ => rfl⟩
  set H : (Fin 1 → ℍ[ℝ]) →L[ℝ] ℝ := re.comp (ContinuousLinearMap.proj 0)
  obtain ⟨i, hi, -⟩ := exists_seq_tendsto_l2Inner_grad e P (c := fun _ : Fin 1 => c) (fun _ => hc)
    H.contDiff fun g w hg => by
      have hn : Quaternion.normSq g = 1 := by
        rw [Quaternion.normSq_eq_norm_mul_self, hg, one_mul]
      rw [Quaternion.normSq_def'] at hn
      simp [H, hre, Quaternion.re_mul]
      linear_combination (w 0).re * hn
  have h := hi A b hA hb
  simp only [h0] at h
  have h1 := tendsto_nhds_unique tendsto_const_nhds h
  rw [loopVariation, H.fderiv] at h1
  simp [H, hre] at h1 ⊢
  linarith

/-- **The gradients of dense cylinder functions span the slice.**  At an irreducible connection a
1-form orthogonal to all of them is tangent to the gauge orbit. -/
theorem exists_covDeriv_eq_of_orthogonal_gradients [PreconnectedSpace M] (P : PerturbationSpace e)
    {A b : Form M} (hA : IsConnection A) (hirr : IsIrreducible e A) (hb : IsConnection b)
    (h0 : ∀ i, l2Inner e (P.grad i A) b = 0) :
    ∃ ξ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ ∧ (∀ x, (ξ x).re = 0) ∧
      covDeriv e A ξ = b :=
  exists_covDeriv_eq_of_re_mul_eq_zero e hA hirr hb fun _ _ hc =>
    re_mul_curveVariation_eq_zero e P hA hb h0 hc

end FarTopology.InstantonClosed
