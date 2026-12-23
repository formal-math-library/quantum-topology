/-
The variation of the Dirac operator at a flat connection.
-/
import Canon.Lemmas.MonopoleFloer.Tower.Flow
import Canon.Lemmas.MonopoleFloer.Tower.Variation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.DualEstimate

/-!
# The variation of the Dirac operator

The derivative of the Dirac operator at a flat connection along a one-form, applied to a spinor, is
a second derivative of the gradient.  So it is linear in the one-form and in the spinor, and the
Hessian at the reducible points over the flat connection is additive.

## Main results

* `MonopoleFloer.HasOneZero.hasDerivAt_fieldDerivative`: the variation as a derivative with respect
  to the spinor.
* `MonopoleFloer.DiracBasis.diracVariation_flow`: solutions of the linear flow equation.
* `MonopoleFloer.HasOneZero.linearisedFlow_add`: the linearised flow is additive.
-/

open scoped ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}
  (h : HasOneZero he u q a) {b : Y → Fin 3 → ℝ} (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
  {φ ψ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ)

include h

/-- The pair of the flat connection without spinor is smooth. -/
theorem HasOneZero.isSmoothField : IsSmoothField ((a, 0) : Field Y) :=
  ⟨h.contMDiff, contMDiff_const⟩

include hb

/-- The derivative of the gradient along a one-form is its curl. -/
theorem HasOneZero.fieldDerivative_form :
    (fieldDerivative (gradient he u q) ![((b, 0) : Field Y)] (a, 0)).1 =
      fun y k => frameCurl he (fun i z => b z i) k y := by
  have h0 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (0 : Y → ℍ[ℝ]) := contMDiff_const
  have h1 := h.hessian_eq h0 (v := (b, 0, 0)) ⟨hb, h0⟩
  rw [hessian_boundary h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff hb h0 h0] at h1
  exact congrArg Prod.fst h1

/-- The variation of the Dirac operator is a second derivative of the gradient. -/
theorem HasOneZero.fieldDerivative_spinor (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) :
    (fieldDerivative (fun x => fieldDerivative (gradient he u q) ![((0, ψ) : Field Y)] x)
      ![((b, 0) : Field Y)] (a, 0)).2 = diracVariation he u q a b ψ := by
  refine funext fun y => congrArg (fun f : ℝ → ℍ[ℝ] => deriv f 0) (funext fun s => ?_)
  have h1 := fieldDerivative_reducible_spinor h.contMDiff_field h.field_ne_zero h.isTame
    (a := a + s • b)
    (h.contMDiff.add ((s • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hb)) hψ
  have h2 : ((a, 0) : Field Y) + s • (b, 0) = (a + s • b, 0) := by simp
  exact (congrArg (fun x => (fieldDerivative (gradient he u q) ![((0, ψ) : Field Y)] x).2 y)
    h2).trans (congrFun (congrArg Prod.snd h1) y)

omit hb in
/-- The derivatives of the gradient along a fixed direction are a smooth map. -/
theorem HasOneZero.isSmoothMap_fieldDerivative {v : Field Y} (hv : IsSmoothField v) :
    IsSmoothMap fun x => fieldDerivative (gradient he u q) ![v] x :=
  (isSmoothMap_gradient (contMDiff_direction he u h.contMDiff_field h.field_ne_zero)
    h.isTame.smooth).fieldDerivative fun i => by rwa [Subsingleton.elim i 0]

include hψ

/-- The variation of the Dirac operator is a second derivative of the gradient, in the other
order. -/
theorem HasOneZero.fieldDerivative_fieldDerivative :
    (fieldDerivative (fun x => fieldDerivative (gradient he u q) ![((b, 0) : Field Y)] x)
      ![((0, ψ) : Field Y)] (a, 0)).2 = diracVariation he u q a b ψ := by
  rw [← h.fieldDerivative_spinor hb hψ, (isSmoothMap_gradient (contMDiff_direction he u
    h.contMDiff_field h.field_ne_zero) h.isTame.smooth).fieldDerivative_comm h.isSmoothField
      ⟨hb, contMDiff_const⟩ ⟨contMDiff_const, hψ⟩]

/-- The derivative of the gradient along a one-form changes with the spinor by the variation of the
Dirac operator. -/
theorem HasOneZero.hasDerivAt_fieldDerivative (y : Y) :
    HasDerivAt (fun s : ℝ => (fieldDerivative (gradient he u q) ![((b, 0) : Field Y)]
      (a, s • ψ)).2 y) (diracVariation he u q a b ψ y) 0 := by
  have hv : IsSmoothField ((b, 0) : Field Y) := ⟨hb, contMDiff_const⟩
  have h1 := ((h.isSmoothMap_fieldDerivative hv).hasDerivAt_line h.isSmoothField
    (h := ((0, ψ) : Field Y)) ⟨contMDiff_const, hψ⟩ y).2
  simpa only [h.fieldDerivative_fieldDerivative hb hψ, Prod.smul_mk, smul_zero, Prod.mk_add_mk,
    add_zero, zero_add] using h1

/-- The variation of the Dirac operator is homogeneous. -/
theorem HasOneZero.diracVariation_smul (c : ℝ) :
    diracVariation he u q a b (c • ψ) = c • diracVariation he u q a b ψ := by
  have hv : IsSmoothField ((b, 0) : Field Y) := ⟨hb, contMDiff_const⟩
  have h1 := congrArg Prod.snd ((h.isSmoothMap_fieldDerivative hv).fieldDerivative_smul
    h.isSmoothField (h := ((0, ψ) : Field Y)) ⟨contMDiff_const, hψ⟩ c)
  rw [Prod.smul_mk, smul_zero, Prod.smul_snd, h.fieldDerivative_fieldDerivative hb hψ] at h1
  exact (h.fieldDerivative_fieldDerivative hb (ψ := c • ψ)
    ((c • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hψ)).symm.trans h1

include hφ in
/-- The variation of the Dirac operator is additive. -/
theorem HasOneZero.diracVariation_add : diracVariation he u q a b (φ + ψ) =
    diracVariation he u q a b φ + diracVariation he u q a b ψ := by
  have hv : IsSmoothField ((b, 0) : Field Y) := ⟨hb, contMDiff_const⟩
  have h1 := congrArg Prod.snd ((h.isSmoothMap_fieldDerivative hv).fieldDerivative_add
    h.isSmoothField (h := ((0, φ) : Field Y)) (k := ((0, ψ) : Field Y)) ⟨contMDiff_const, hφ⟩
      ⟨contMDiff_const, hψ⟩)
  rwa [Prod.mk_add_mk, add_zero, Prod.snd_add, h.fieldDerivative_fieldDerivative hb hφ,
    h.fieldDerivative_fieldDerivative hb hψ, h.fieldDerivative_fieldDerivative hb (hφ.add hψ)] at h1

/-- The variation of the Dirac operator is additive in the one-form. -/
theorem HasOneZero.diracVariation_add_form {b' : Y → Fin 3 → ℝ}
    (hb' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b') : diracVariation he u q a (b + b') ψ =
      diracVariation he u q a b ψ + diracVariation he u q a b' ψ := by
  have hv : IsSmoothField ((0, ψ) : Field Y) := ⟨contMDiff_const, hψ⟩
  have h1 := congrArg Prod.snd ((h.isSmoothMap_fieldDerivative hv).fieldDerivative_add
    h.isSmoothField (h := ((b, 0) : Field Y)) (k := ((b', 0) : Field Y)) ⟨hb, contMDiff_const⟩
      ⟨hb', contMDiff_const⟩)
  rwa [Prod.mk_add_mk, add_zero, Prod.snd_add, h.fieldDerivative_spinor hb hψ,
    h.fieldDerivative_spinor hb' hψ, h.fieldDerivative_spinor (hb.add hb') hψ] at h1

omit hψ in
/-- The variation of the Dirac operator on a solution of the linear flow equation. -/
theorem DiracBasis.diracVariation_flow (F : DiracBasis he u q a) (z : ℤ →₀ ℂ) (t : ℝ) :
    diracVariation he u q a b (F.flow z t) = ∑ n ∈ z.support,
      Real.exp (-(F.value n * t)) • diracVariation he u q a b (F.line n (z n)) := by
  have hs (n : ℤ) (c : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (c • F.line n (z n)) :=
    (c • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (F.contMDiff_line h n (z n))
  have key (s : Finset ℤ) (c : ℤ → ℝ) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (∑ n ∈ s, c n • F.line n (z n)) ∧
        diracVariation he u q a b (∑ n ∈ s, c n • F.line n (z n)) =
          ∑ n ∈ s, c n • diracVariation he u q a b (F.line n (z n)) := by
    induction s using Finset.induction_on with
    | empty =>
      have h1 := h.diracVariation_smul hb (F.contMDiff_line h 0 0) 0
      rw [zero_smul, zero_smul] at h1
      exact ⟨contMDiff_const, h1⟩
    | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact ⟨(hs k _).add ih.1, by
        rw [h.diracVariation_add hb (hs k _) ih.1, ih.2,
          h.diracVariation_smul hb (F.contMDiff_line h k (z k))]⟩
  rw [F.flow_eq]
  exact (key _ _).2

omit hb hψ

include hφ

/-- The Hessian at reducible points over the flat connection is additive. -/
theorem HasOneZero.hessian_add {v w : Tangent Y} (hv : IsSmoothField (v.1, v.2.2))
    (hw : IsSmoothField (w.1, w.2.2)) : hessian he u q ⟨a, 0, φ⟩ (v + w) =
      hessian he u q ⟨a, 0, φ⟩ v + hessian he u q ⟨a, 0, φ⟩ w := by
  have hd {b : Y → Fin 3 → ℝ} (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) : Integrable
      (fun y => ⟪φ y, diracVariation he u q a b φ y⟫) (frameVolume e) :=
    integrable_frameVolume he (hφ.continuous.inner (contMDiff_diracVariation h.contMDiff_field
      h.field_ne_zero h.isTame h.contMDiff hb hφ).continuous)
  have hi {η : Y → ℍ[ℝ]} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η) : Integrable
      (fun y => ⟪reducibleDirac he u q a φ y, η y⟫) (frameVolume e) :=
    integrable_frameVolume he ((contMDiff_reducibleDirac h.contMDiff_field h.field_ne_zero h.isTame
      h.contMDiff hφ).continuous.inner hη.continuous)
  have h1 := integral_add (hd hv.1) (hd hw.1)
  have h2 := integral_add (hi hv.2) (hi hw.2)
  simp only [← inner_add_right] at h1 h2
  rw [h.hessian_eq hφ hv, h.hessian_eq hφ hw, h.hessian_eq hφ ⟨hv.1.add hw.1, hv.2.add hw.2⟩]
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext (mul_add _ _ _)
    (funext fun y => ?_))
  · simpa using SeibergWitten.Cylinder.frameCurl_add_smul (he := he) hv.1 hw.1 1 k y
  · simp only [Prod.fst_add, Prod.snd_add, h.diracVariation_add_form hv.1 hφ hw.1,
      reducibleDirac_add h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff hv.2 hw.2,
      Pi.add_apply, h1, h2]
    module

omit hφ in
/-- **The linearised flow along paths over the flat connection is additive.** -/
theorem HasOneZero.linearisedFlow_add {φ : ℝ → Y → ℍ[ℝ]}
    (hφ : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (φ t)) {v w : ℝ → Tangent Y}
    (hv : IsSmoothTangentPath v) (hw : IsSmoothTangentPath w) (t : ℝ) :
    linearisedFlow he u q (fun t => ⟨a, 0, φ t⟩) (fun t => v t + w t) t =
      linearisedFlow he u q (fun t => ⟨a, 0, φ t⟩) v t +
        linearisedFlow he u q (fun t => ⟨a, 0, φ t⟩) w t := by
  have h1 : tangentTimeDeriv (fun t => v t + w t) t =
      tangentTimeDeriv v t + tangentTimeDeriv w t := by
    have hd {v : ℝ → Tangent Y} (hv : IsSmoothTangentPath v) (y : Y) :=
      contDiff_of_isSmoothFamily hv.1 y
    refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
    · exact deriv_add (differentiableAt_pi.1 ((hd hv y).1.differentiable (by simp) t) k)
        (differentiableAt_pi.1 ((hd hw y).1.differentiable (by simp) t) k)
    · exact deriv_add (hv.2.differentiable (by simp) t) (hw.2.differentiable (by simp) t)
    · exact deriv_add ((hd hv y).2.differentiable (by simp) t)
        ((hd hw y).2.differentiable (by simp) t)
  rw [linearisedFlow, h1, h.hessian_add (hφ t) (isSmoothField_slice hv.1 t)
    (isSmoothField_slice hw.1 t)]
  exact add_add_add_comm _ _ _ _

end MonopoleFloer
