/-
Functions near a holomorphic curve on its normal discs.
-/
import Canon.Lemmas.Manifold.AngularForm.ParametricIntegral
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartIntegral
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeField
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowFibre

/-!
# Functions on normal discs

In coordinates on the normal discs a function with support near a holomorphic curve is a family of
functions of the plane with compact support. The spinors of the nearest modes are a smooth function
on the curve.

## Main definition

* `SeibergWitten.VortexSurface.discFunction`: a function near the curve on one normal disc.

## Main results

* `SeibergWitten.VortexSurface.IsDiscChart.contDiffOn_discFunction`: smoothness.
* `SeibergWitten.VortexSurface.IsDiscChart.contDiffOn_nearSpinor`: the nearest modes.
-/

open Complex Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m : ℝ → Y → Fin 3 → ℝ} {d r s K κ ρ N : ℝ}
  {g : ℂ → ℝ} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- The function `U` on the normal disc of radius `r` over the point `b` of the curve, and zero
outside. -/
def discFunction {W : Type*} [Zero W] (Φ : ℂ × ℂ → ℝ × Y) (r : ℝ) (U : ℝ → Y → W) (b z : ℂ) : W :=
  (Metric.ball 0 r).indicator (fun z => U (Φ (b, z)).1 (Φ (b, z)).2) z

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The one-form of a mode of the second type is linear in its spinor. -/
theorem isLinearMap_comodeForm (n : Fin 3 → ℝ) (t : ℝ) (y : Y) :
    IsLinearMap ℝ (comodeForm e n σ t y) := by
  have h1 (a b : ℍ[ℝ]) : (a + b).im = a.im + b.im := by ext <;> simp
  have h2 (c : ℝ) (a : ℍ[ℝ]) : (c • a).im = c • a.im := by ext <;> simp
  refine ⟨fun a b => ?_, fun c a => ?_⟩
  · simp only [comodeForm, mul_add, add_mul, Finset.sum_add_distrib, h1, smul_add]
  · simp only [comodeForm, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, h2]
    rw [smul_comm]

/-- The one-form of a mode of the second type is smooth. -/
theorem contMDiff_comodeForm {w : ℝ → Y → ℍ[ℝ]}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => w p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => comodeForm e (direction he u p.2) σ p.1 p.2 (w p.1 p.2) := by
  have h1 : ContDiff ℝ ∞ fun q : ℍ[ℝ] => -(1 / 2 : ℝ) • q.im := by
    have h2 (q : ℍ[ℝ]) : -(1 / 2 : ℝ) • q.im = -(1 / 4 : ℝ) • (q - starQuaternionCLM q) := by
      ext <;> simp [starQuaternionCLM] <;> ring
    simp only [h2]
    exact (contDiff_id.sub starQuaternionCLM.contDiff).const_smul (-(1 / 4 : ℝ))
  have h2 (k : Fin 4) : IsSmoothFunctionFamily fun t y =>
      unit k * w t y * imQ (direction he u y) * star (pathDeriv e σ t y (unit k)) :=
    isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) (isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ])
      (isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) (f := fun _ _ => unit k) contMDiff_const hw)
        (imQCLM.contMDiff.comp (hn.comp contMDiff_snd)))
          (starQuaternionCLM.contMDiff.comp (contMDiff_pathDeriv he hσ (unit k)))
  exact h1.comp_contMDiff (ContMDiff.sum fun k _ => h2 k)

namespace IsDiscChart

variable {c : ℍ[ℝ]} {A : ℝ → Y → ℂ} {V : Set (ℝ × Y)} {S : Set ℂ} {Φ : ℂ × ℂ → ℝ × Y}
  (h : IsDiscChart he u v σ foot R r K c A V S Φ)
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hσ : IsNormalSection he u v Ω σ P B) (hsr : s < r) {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {U : ℝ → Y → W} (hU : IsTestField {p | ‖σ p.1 p.2‖ < s} U)

include h hn1 hv1 hσ hsr hU

/-- Functions with support near the curve vanish near the boundary of the normal discs. -/
theorem discFunction_eventuallyEq_zero {x : ℂ × ℂ} (hx : x.1 ∈ S) (hxs : s ≤ ‖x.2‖) :
    ∀ᶠ y in 𝓝 x, discFunction Φ r U y.1 y.2 = 0 := by
  have hS : ∀ᶠ y : ℂ × ℂ in 𝓝 x, y.1 ∈ S :=
    continuous_fst.continuousAt.eventually (h.isOpen_base.mem_nhds hx)
  rcases lt_or_ge ‖x.2‖ r with hr | hr
  · have hxr : x ∈ S ×ˢ Metric.ball 0 r := ⟨hx, mem_ball_zero_iff.2 hr⟩
    have h1 : Φ x ∉ tsupport fun p : ℝ × Y => U p.1 p.2 := fun h1 => by
      have h2 : ‖σ (Φ x).1 (Φ x).2‖ < s := hU.2.2 h1
      rw [h.norm_eq hn1 hv1 hσ hxr] at h2
      exact h2.not_ge hxs
    have h2 := (h.contMDiffOn.contMDiffAt ((h.isOpen_base.prod Metric.isOpen_ball).mem_nhds
      hxr)).continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.1 h1)
    filter_upwards [h2] with y hy
    exact indicator_apply_eq_zero.2 fun _ => hy
  · have h1 : ∀ᶠ y : ℂ × ℂ in 𝓝 x, s < ‖y.2‖ :=
      (continuous_norm.comp continuous_snd).continuousAt.eventually_const_lt (hsr.trans_le hr)
    filter_upwards [hS, h1] with y hy hys
    refine indicator_apply_eq_zero.2 fun hyr => ?_
    by_contra h2
    have h3 : ‖σ (Φ y).1 (Φ y).2‖ < s := hU.2.2 (subset_tsupport _ h2)
    rw [h.norm_eq hn1 hv1 hσ ⟨hy, hyr⟩] at h3
    exact h3.not_gt hys

/-- **Functions on normal discs** are smooth families. -/
theorem contDiffOn_discFunction :
    ContDiffOn ℝ ∞ (fun x : ℂ × ℂ => discFunction Φ r U x.1 x.2) (S ×ˢ univ) := by
  intro x hx
  refine ContDiffAt.contDiffWithinAt ?_
  rcases lt_or_ge ‖x.2‖ s with hr | hr
  · have hxr : S ×ˢ Metric.ball 0 r ∈ 𝓝 x := (h.isOpen_base.prod Metric.isOpen_ball).mem_nhds
      ⟨hx.1, mem_ball_zero_iff.2 (hr.trans hsr)⟩
    have h1 := (hU.1 (Φ x)).comp x (h.contMDiffOn.contMDiffAt hxr)
    refine h1.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hxr] with y hy
    exact indicator_of_mem hy.2 _
  · exact (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq
      (h.discFunction_eventuallyEq_zero hn1 hv1 hσ hsr hU hx.1 hr)

/-- A function on one normal disc. -/
theorem contDiff_discFunction {b : ℂ} (hb : b ∈ S) :
    ContDiff ℝ ∞ (discFunction Φ r U b) ∧ HasCompactSupport (discFunction Φ r U b) := by
  constructor
  · have h1 := (h.contDiffOn_discFunction hn1 hv1 hσ hsr hU).comp
      (contDiff_prodMk_right b).contDiffOn (s := univ) fun z _ => ⟨hb, mem_univ z⟩
    exact contDiffOn_univ.1 h1
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) s) fun z hz => ?_
    rw [mem_closedBall_zero_iff, not_le] at hz
    exact (h.discFunction_eventuallyEq_zero hn1 hv1 hσ hsr hU (x := (b, z)) hb hz.le).self_of_nhds

end IsDiscChart

/-- The products of functions with modes, on the normal discs. -/
theorem IsDiscChart.contDiffOn_inner_modeValue {c : ℍ[ℝ]} {A : ℝ → Y → ℂ} {V : Set (ℝ × Y)}
    {S : Set ℂ} {Φ : ℂ × ℂ → ℝ × Y} (h : IsDiscChart he u v σ foot R r K c A V S Φ)
    (hg : IsProfile κ g) (hρ : 0 < ρ) (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B) (hr : 0 < r)
    (hsr : s < r) {a w : ℝ → Y → ℍ[ℝ]}
    (ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => a p.1 p.2)
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => w p.1 p.2)
    {U : ℝ → Y → SpinorPair} (hU : IsTestField {p | ‖σ p.1 p.2‖ < s} U) :
    ContDiffOn ℝ ∞ (fun x : ℂ × ℂ => ⟪modeValue κ g ρ ‖x.2‖ (a (Φ (x.1, 0)).1 (Φ (x.1, 0)).2)
      (w (Φ (x.1, 0)).1 (Φ (x.1, 0)).2), discFunction Φ r U x.1 x.2⟫) (S ×ˢ univ) ∧
    ∀ b ∈ S, ∀ z, ⟪modeValue κ g ρ ‖z‖ (a (Φ (b, 0)).1 (Φ (b, 0)).2)
      (w (Φ (b, 0)).1 (Φ (b, 0)).2), discFunction Φ r U b z⟫ ≠ 0 → ‖z‖ ≤ s := by
  have h0 : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun b => Φ (b, 0)) S :=
    h.contMDiffOn.comp (contDiff_prodMk_left (0 : ℂ)).contMDiff.contMDiffOn fun b hb =>
      ⟨hb, Metric.mem_ball_self hr⟩
  have h1 {a : ℝ → Y → ℍ[ℝ]}
      (ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => a p.1 p.2) :
      ContDiffOn ℝ ∞ (fun x : ℂ × ℂ => a (Φ (x.1, 0)).1 (Φ (x.1, 0)).2) (S ×ˢ univ) :=
    (ha.comp_contMDiffOn h0).contDiffOn.comp contDiffOn_fst fun x hx => hx.1
  refine ⟨((contDiff_modeValue hg hρ).comp_contDiffOn (contDiffOn_snd.prodMk
    ((h1 ha).prodMk (h1 hw)))).inner ℝ (h.contDiffOn_discFunction hn1 hv1 hσ hsr hU),
      fun b hb z hz => ?_⟩
  by_contra h5
  refine hz ?_
  rw [(h.discFunction_eventuallyEq_zero hn1 hv1 hσ hsr hU (x := (b, z)) hb
    (not_le.1 h5).le).self_of_nhds, inner_zero_right]

/-- **The nearest modes** are a smooth function on the curve. -/
theorem IsDiscChart.contDiffOn_nearSpinor {c : ℍ[ℝ]} {A : ℝ → Y → ℂ} {V : Set (ℝ × Y)} {S : Set ℂ}
    {Φ : ℂ × ℂ → ℝ × Y} (h : IsDiscChart he u v σ foot R r K c A V S Φ)
    (hg : IsProfile κ g) (hρ : 0 < ρ) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
    (hσ : IsNormalSection he u v Ω σ P B) (hr : 0 < r) (hsr : s < r) {F : ℝ → Y → ℍ[ℝ] → ℍ[ℝ]}
    (hF : ∀ k, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => F p.1 p.2 (betaPart (m p.1 p.2) (direction he u p.2) (unit k)))
    {U : ℝ → Y → SpinorPair} (hU : IsTestField {p | ‖σ p.1 p.2‖ < s} U) :
    ContDiffOn ℝ ∞ (fun b => nearSpinor κ g ρ N (m (Φ (b, 0)).1 (Φ (b, 0)).2)
      (direction he u (Φ (b, 0)).2) (F (Φ (b, 0)).1 (Φ (b, 0)).2) (discFunction Φ r U b)) S := by
  refine ContDiffOn.sum fun k _ => ContDiffOn.smul (ContDiffOn.div_const ?_ N) contDiffOn_const
  obtain ⟨h1, h2⟩ := h.contDiffOn_inner_modeValue hg hρ hn1 hv1 hσ hr hsr
    (a := fun t y => F t y (betaPart (m t y) (direction he u y) (unit k)))
    (w := fun t y => betaPart (m t y) (direction he u y) (unit k)) (hF k)
    (contMDiff_betaPart (e := e) hm (m := fun _ => direction he u) (hn.comp contMDiff_snd)
      (unit k)).1 hU
  exact AngularForm.contDiffOn_integral h.isOpen_base h1 continuousOn_const h2

end SeibergWitten.VortexSurface
