/-
Primitives of the forms of the topological recursion along chains.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.CutKernel
import Canon.Lemmas.Supplements.RamifiedRoot.Involution
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.KernelChain
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.RootCircle

/-!
# Chain integrals of the forms of the recursion

The chains of the non-perturbative kernels consist of a path and its image under the involution
`(m, ℓ) ↦ (1/m, 1/ℓ)`.  If this acts as `-1` on the holomorphic forms, then the integrals of the
forms of the recursion over such chains depend on the end points only.

## Main result

* `TopologicalRecursion.exists_chainPrimitive`
-/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Manifold ContDiff Real

namespace TopologicalRecursion

/-- Values that are integrals of differences of functions are differences of values. -/
theorem exists_eq_sub_of_eventually {Y : Type*} (U : ℝ → Y → ℝ → ℂ) (a b : ℝ) :
    ∃ Φ : Y → ℂ, ∀ p q v, (∀ᶠ r in 𝓝[>] (0 : ℝ),
      IntervalIntegrable (fun θ => U r p θ - U r q θ) volume a b ∧
        ∫ θ in a..b, (U r p θ - U r q θ) = v) → v = Φ p - Φ q := by
  let P (p q : Y) (v : ℂ) : Prop := ∀ᶠ r in 𝓝[>] (0 : ℝ),
    IntervalIntegrable (fun θ => U r p θ - U r q θ) volume a b ∧
      ∫ θ in a..b, (U r p θ - U r q θ) = v
  have hsub {p q s v w} (h1 : P p s v) (h2 : P q s w) : P p q (v - w) := by
    filter_upwards [h1, h2] with r h3 h4
    have h5 : (fun θ => U r p θ - U r q θ) =
        fun θ => (U r p θ - U r s θ) - (U r q θ - U r s θ) := funext fun θ => by ring
    rw [h5]
    exact ⟨h3.1.sub h4.1, by rw [intervalIntegral.integral_sub h3.1 h4.1, h3.2, h4.2]⟩
  have hrefl (p) : P p p 0 := .of_forall fun r => by simp
  have hsymm {p q v} (h : P p q v) : P q p (0 - v) := hsub (hrefl q) h
  let R : Setoid Y := ⟨fun p q => ∃ v, P p q v, fun p => ⟨0, hrefl p⟩, fun ⟨v, h⟩ => ⟨_, hsymm h⟩,
    fun ⟨v, h⟩ ⟨w, h'⟩ => ⟨_, hsub h (hsymm h')⟩⟩
  choose w hw using fun p : Y => R.symm (Quotient.mk_out p)
  refine ⟨w, fun p q v h => ?_⟩
  have h1 : (Quotient.mk R p).out = (Quotient.mk R q).out := by
    rw [Quotient.sound (show p ≈ q from ⟨v, h⟩)]
  obtain ⟨r, h2, h3⟩ := (Eventually.and h (hsub (hw p) (h1 ▸ hw q))).exists
  exact h2.2.symm.trans h3.2

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g d : ℕ} {A B : Fin g → ℝ → X} {η : Fin g → X → ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : X → X}

/-- A form that is an integral of the Bergman kernel along a path. -/
theorem integralAlong_eq_of_integral_bergman {hAB : IsMarking A B} {K : X → X → ℂ}
    (hK : IsNormalised hAB K) {c δ : ℝ → X} (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c)
    (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, c t ≠ δ θ) {w : ℝ → ℂ}
    (hw : Continuous w) {e : X → ℂ} {κ : ℂ} {a b : ℝ}
    (he : ∀ t ∈ Icc (0 : ℝ) 1, e (c t) = κ * ∫ θ in a..b, formAlong (K (c t)) δ θ * w θ) :
    IntervalIntegrable (fun θ => velocity δ θ * w θ * integralAlong (K (δ θ)) c) volume a b ∧
      integralAlong e c = κ * ∫ θ in a..b, velocity δ θ * w θ * integralAlong (K (δ θ)) c := by
  set F : ℝ → ℝ → ℂ := fun t θ => formAlong (fun p => formAlong (K p) δ θ) c t * w θ with hF
  have h1 : ContinuousOn F.uncurry (uIcc 0 1 ×ˢ uIcc a b) := fun y hy => by
    refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ (by fun_prop))
    exact Supplements.RamifiedRoot.continuousAt_formAlong_formAlong hK hc hδ
      (hne y.1 (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hy.1) y.2)
  have h2 : IntegrableOn F.uncurry (uIoc 0 1 ×ˢ uIoc a b) :=
    (h1.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have h3 (θ : ℝ) : ∫ t in (0 : ℝ)..1, F t θ =
      velocity δ θ * w θ * integralAlong (K (δ θ)) c := by
    rw [integralAlong, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hF, formAlong, hK.symm (c t)]
    rw [show velocity c t = deriv (extChartAt 𝓘(ℂ) (c t) ∘ c) t from rfl]
    ring
  refine ⟨?_, ?_⟩
  · simp only [intervalIntegrable_iff, ← h3, intervalIntegral.intervalIntegral_eq_integral_uIoc]
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h2
    exact h2.integral_prod_right.smul _
  · simp only [← h3]
    rw [← intervalIntegral_intervalIntegral_swap h2, ← intervalIntegral.integral_const_mul,
      integralAlong]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [he t ht, hF, formAlong]
    rw [mul_assoc, ← intervalIntegral.integral_mul_const]
    refine congrArg _ (intervalIntegral.integral_congr fun θ _ => ?_)
    simp only [velocity]
    ring

/-- **Primitives of the forms along chains.**  If the involution `σ` acts as `-1` on the holomorphic
forms, then the integral of a form of the recursion over a path and its image under `σ` depends only
on the end points. -/
theorem exists_chainPrimitive (S : EynardOrantin.SpectralCurve x ℓ A B d)
    (hη : IsPeriodData A B η τ) (hσ : IsInversion x ℓ σ) (hση : ActsAsNeg η σ)
    (i : S.ramification × ℕ) :
    ∃ Φ : X → ℂ, ∀ c : ℝ → X, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c →
      (∀ t ∈ Icc (0 : ℝ) 1, c t ∉ S.ramification) →
        integralAlong (Symmetry.evenForm S i) c + integralAlong (Symmetry.evenForm S i) (σ ∘ c) =
          Φ (c 1) - Φ (c 0) := by
  choose V hV using exists_primitive_bergman_chain hη S.isNormalised hσ.contMDiff hση
  obtain ⟨Φ, hΦ⟩ := exists_eq_sub_of_eventually (fun r p θ => (2 * π * Complex.I)⁻¹ *
    (velocity (rootCircle S i.1 r) θ * (circleMap 0 r θ ^ (2 * i.2 + 1))⁻¹ *
      V (rootCircle S i.1 r θ) p)) 0 (2 * π)
  refine ⟨Φ, fun c hc hcS => hΦ _ _ _ ?_⟩
  have hσc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (σ ∘ c) :=
    ((Supplements.RamifiedRoot.contMDiff_real hσ.contMDiff).of_le le_top).comp hc
  have hC : IsClosed (c '' Icc 0 1 ∪ (σ ∘ c) '' Icc 0 1) :=
    ((isCompact_Icc.image hc.continuous).union (isCompact_Icc.image hσc.continuous)).isClosed
  have hi : i.1.1 ∉ c '' Icc 0 1 ∪ (σ ∘ c) '' Icc 0 1 := by
    rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    · exact hcS t ht (h ▸ i.1.2)
    · exact hcS t ht ((Supplements.RamifiedRoot.involution_mem_ramification hσ).1
        ((show σ (c t) = i.1 from h).symm ▸ i.1.2))
  filter_upwards [eventually_evenForm_eq_integral S i hC hi, self_mem_nhdsWithin]
    with r ⟨h1, h2, h3⟩ (hr : 0 < r)
  have hw : Continuous fun θ => (circleMap 0 r θ ^ (2 * i.2 + 1))⁻¹ :=
    ((continuous_circleMap 0 r).pow _).inv₀ fun θ => pow_ne_zero _ (by simp [hr.ne'])
  have key {δ : ℝ → X} (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ)
      (hδC : ∀ t ∈ Icc (0 : ℝ) 1, δ t ∈ c '' Icc 0 1 ∪ (σ ∘ c) '' Icc 0 1) :=
    integralAlong_eq_of_integral_bergman S.isNormalised hδ h1
      (fun t ht θ h => h2 θ (h ▸ hδC t ht)) hw fun t ht => by
        simpa only [div_eq_mul_inv] using h3 _ (hδC t ht)
  obtain ⟨h4, h5⟩ := key hc fun t ht => .inl ⟨t, ht, rfl⟩
  obtain ⟨h6, h7⟩ := key hσc fun t ht => .inr ⟨t, ht, rfl⟩
  have h8 : (fun θ => (2 * π * Complex.I)⁻¹ * (velocity (rootCircle S i.1 r) θ *
      (circleMap 0 r θ ^ (2 * i.2 + 1))⁻¹ * V (rootCircle S i.1 r θ) (c 1)) -
        (2 * π * Complex.I)⁻¹ * (velocity (rootCircle S i.1 r) θ *
          (circleMap 0 r θ ^ (2 * i.2 + 1))⁻¹ * V (rootCircle S i.1 r θ) (c 0))) =
      fun θ => (2 * π * Complex.I)⁻¹ * (velocity (rootCircle S i.1 r) θ *
        (circleMap 0 r θ ^ (2 * i.2 + 1))⁻¹ *
          integralAlong (S.bergman (rootCircle S i.1 r θ)) c +
            velocity (rootCircle S i.1 r) θ * (circleMap 0 r θ ^ (2 * i.2 + 1))⁻¹ *
              integralAlong (S.bergman (rootCircle S i.1 r θ)) (σ ∘ c)) := funext fun θ => by
    rw [← mul_add (velocity _ θ * _), hV _ c hc fun t ht =>
      ⟨fun h => h2 θ (.inl ⟨t, ht, h⟩), fun h => h2 θ (.inr ⟨t, ht, h⟩)⟩]
    ring
  rw [h8]
  refine ⟨(h4.add h6).const_mul _, ?_⟩
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h4 h6, mul_add, h5, h7]

end TopologicalRecursion

end
