/-
Strips that run along the rays of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleExists
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripAxis
import Canon.Lemmas.SeibergWitten.VortexSurface.Ambient
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscField

/-!
# Strips on the rays of the handles

On the axis of a handle a strip is given by functions that all discs have in common. On the ray
before the neck they are explicit. So are the normal fields of functions on the strip, and the
values of the linearised equation.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.FollowsAxis.ray`: **the strip on the ray**.
* `SeibergWitten.HeegaardPlug.AlignedField.FollowsAxis.isRayLift`: the fields on the ray.
-/

open Complex HeegaardFloer Manifold SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

namespace AlignedField

variable {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {k : Fin g ⊕ Fin g} {u : ℂ}
  {x : ℝ} {F₁ : ℂ → ℝ × M} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {m c' : ℂ → ℝ}

/-- **A strip on the ray of a handle** is explicit. -/
theorem FollowsAxis.ray [T2Space M] [RiemannSurface S]
    (h : N.FollowsAxis (s.axis o ι a b c T L k) k u x F₁ E m c') (hs : 156 ≤ s.room) (hw : 0 < w)
    (hd : 2 < d) (hε : ε < 1 / 2) (hμ : 0 < μ) (hH : s.handle.IsRaised H s.strip s.right) {r : ℝ}
    (hr : r ∈ Ioo 0 B) (hr' : r < s.handle.tubeLength - 1 / 2) (hx : x < N.rayPlace s r k) {z : ℂ}
    (hz : (edgeCoord (zeroSign k) z).re = N.rayPlace s r k) :
    let p := spacePoint (r, 0)
    F₁ z = ((1 - 2 * ε) * z.im, N.handle k p) ∧ m z = (1 - 2 * ε) / μ * H.rate r ∧ c' z = 0 ∧
      (∀ b : ℂ, tangentVector N.frame (F₁ z) (E z b) = ((0, mfderiv (𝓡 3) (𝓡 3) (N.handle k) p
        (spacePoint ((μ⁻¹ * (u * b).re : ℝ) * I, μ⁻¹ * zeroSign k * (u * b).im))) :
          ℝ × EuclideanSpace ℝ (Fin 3))) ∧
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z (1 : ℂ) =
        ((0, mfderiv (𝓡 3) (𝓡 3) (N.handle k) p
          (spacePoint (((-zeroSign k * (1 - 2 * ε) / μ : ℝ) : ℂ), 0))) :
            ℝ × EuclideanSpace ℝ (Fin 3)) := by
  intro p
  have hc : 1 - 2 * ε ≠ 0 := by linarith
  set Γ := s.axis o ι a b c T L k with hΓ
  have hA := (s.isCommon_axis hs hw hd o ι a b c T L).2 k
  rw [← hΓ] at hA
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = Function.invFun Γ.point r := ⟨_, rfl⟩
  obtain ⟨h1, h2⟩ := s.point_invFun (o := o) (ι := ι) (a := a) (b := b) (c := c) (T := T) (L := L)
    hs hw hd hr'.le k
  obtain ⟨h3, h4⟩ := s.point_invFun (o := o) (ι := ι) (a := a) (b := b) (c := c) (T := T) (L := L)
    hs hw hd (le_refl (s.handle.tubeLength - 1 / 2)) k
  rw [← hΓ, ← hτ] at h1 h2
  rw [← hΓ] at h3 h4
  set τ₁ := Function.invFun Γ.point (s.handle.tubeLength - 1 / 2)
  have hττ : τ < τ₁ := hA.strictMono.lt_iff_lt.1 (by rw [h1, h3]; exact hr')
  have hpt (τ' : ℝ) (h : τ' ≤ τ₁) : Γ.point τ' = r + (τ' - τ) := by
    have h5 := (hA.ray hH τ₁ h3.le).2.2.2
    have h6 := h5 τ hττ.le
    rw [h5 τ' h, h3]
    rw [h1, h3] at h6
    linarith
  have htime (z' : ℂ) : N.neckTime k z' = τ + -zeroSign k * (1 - 2 * ε) / μ * (z'.re - z.re) := by
    have h5 : (edgeCoord (zeroSign k) z').re =
        N.rayPlace s r k - zeroSign k * (z'.re - z.re) := by
      rw [← hz, edgeCoord, edgeCoord]
      ring
    rw [neckTime, h5, rayPlace, axisPlace, ← hΓ, ← hτ]
    field_simp
    ring
  have hz0 : N.neckTime k z = τ := by rw [htime, sub_self, mul_zero, add_zero]
  obtain ⟨h5, h6, h7, h8⟩ := h z (hz ▸ hx) (hz0.trans_le h2)
  rw [hz0] at h5 h6 h7 h8
  obtain ⟨h9, h10, h11, -⟩ := hA.ray hH τ (h1.trans_le hr'.le)
  rw [h1] at h5 h8 h9
  refine ⟨h5, h6.trans (by rw [h9]), h7.trans (by rw [h10]; ring), fun b => (h8 b).trans ?_, ?_⟩
  · have h12 : Γ.frame H τ ((μ⁻¹ : ℝ) * (u * b)) =
        ⟨μ⁻¹ * (u * b).re, μ⁻¹ * zeroSign k * (u * b).im⟩ := by
      rw [h11, re_ofReal_mul, im_ofReal_mul]
      apply Complex.ext
      · simp
      · simp
        ring
    simp only [h12]
    rfl
  -- the derivative along the ray
  set α : ℝ := -zeroSign k * (1 - 2 * ε) / μ with hα
  let ψ (z' : ℂ) : ℂ × ℝ := (((r + α * (z'.re - z.re) : ℝ) : ℂ), 0)
  have h12 : F₁ =ᶠ[𝓝 z] fun z' => ((1 - 2 * ε) * z'.im, N.handle k (spacePoint (ψ z'))) := by
    have h13 : Continuous fun z' : ℂ => (edgeCoord (zeroSign k) z').re := by
      simp only [edgeCoord]
      fun_prop
    have h14 : Continuous fun z' : ℂ => τ + α * (z'.re - z.re) := by fun_prop
    have h15 : τ + α * (z.re - z.re) < τ₁ := by simpa using hττ
    filter_upwards [h13.continuousAt.eventually (lt_mem_nhds (hz ▸ hx)),
      h14.continuousAt.eventually (gt_mem_nhds h15)] with z' h15 h16
    rw [← htime] at h16
    rw [(h z' h15 (h16.le.trans h4)).1, hpt _ h16.le, htime, add_sub_cancel_left]
  have h13 : HasFDerivAt (fun z' : ℂ => (1 - 2 * ε) * z'.im) ((1 - 2 * ε) • imCLM) z :=
    (imCLM.hasFDerivAt (x := z)).const_mul (1 - 2 * ε)
  have h14 : HasFDerivAt ψ (((ofRealCLM.comp (α • reCLM)).prod (0 : ℂ →L[ℝ] ℝ))) z := by
    refine HasFDerivAt.prodMk ?_ (hasFDerivAt_const (0 : ℝ) z)
    refine ofRealCLM.hasFDerivAt.comp z ?_
    exact (((reCLM.hasFDerivAt (x := z)).sub_const z.re).const_mul α).const_add r
  have h15 : HasFDerivAt (fun z' => spacePoint (ψ z'))
      (isBoundedLinearMap_spacePoint.toContinuousLinearMap.comp
        ((ofRealCLM.comp (α • reCLM)).prod (0 : ℂ →L[ℝ] ℝ))) z :=
    isBoundedLinearMap_spacePoint.toContinuousLinearMap.hasFDerivAt.comp z h14
  have h16 : ψ z = ((r : ℂ), (0 : ℝ)) := by simp [ψ]
  have h17 : spacePoint (ψ z) ∈ (N.handle k).source := by
    rw [h16]
    exact N.axis_mem_source k (abs_lt.2 ⟨by linarith [hr.1, hr.2], hr.2⟩)
  have h18 := h13.hasMFDerivAt.prodMk
    (((N.isScaled k).isSmoothChart.mdifferentiable.mdifferentiableAt h17).hasMFDerivAt.comp
      (f := fun z' => spacePoint (ψ z')) z h15.hasMFDerivAt)
  rw [(h18.congr_of_eventuallyEq h12).mfderiv]
  refine Prod.ext (show (1 - 2 * ε) * (1 : ℂ).im = 0 by simp) ?_
  have h19 : spacePoint (ψ z) = p := congrArg spacePoint h16
  rw [h19]
  refine congrArg (mfderiv (𝓡 3) (𝓡 3) (N.handle k) p) ?_
  change spacePoint (((α * (1 : ℂ).re : ℝ) : ℂ), 0) = _
  rw [one_re, mul_one]

/-- The fields and the values of functions on such a strip are those of the ray. -/
theorem FollowsAxis.isRayLift [T2Space M] [RiemannSurface S]
    (h : N.FollowsAxis (s.axis o ι a b c T L k) k u x F₁ E m c') (hs : 156 ≤ s.room) (hw : 0 < w)
    (hd : 2 < d) (hε : ε < 1 / 2) (hμ : 0 < μ) (hH : s.handle.IsRaised H s.strip s.right) {r : ℝ}
    (hr : r ∈ Ioo 0 B) (hr' : r < s.handle.tubeLength - 1 / 2) (hx : x < N.rayPlace s r k) {z : ℂ}
    (hz : (edgeCoord (zeroSign k) z).re = N.rayPlace s r k)
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : ∀ i, e i (N.handle k (spacePoint (r, 0))) = N.frame i (N.handle k (spacePoint (r, 0))))
    {σ : ℝ → M → ℍ[ℝ]} {v : ℝ → M → Fin 3 → ℝ} {b b' : ℂ} (hb : u * b' = b) {L' : ℍ[ℝ]}
    (hL' : ∀ h : ℍ[ℝ], mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z (1 : ℂ) =
      tangentVector e (F₁ z) h → h * L' = -(imQ (v (F₁ z).1 (F₁ z).2) *
        derivMap e σ (F₁ z) (E z b'))) :
    N.IsRayLift k r σ v ((1 - 2 * ε) * z.im) b (derivMap e σ (F₁ z) (E z b')) L' := by
  obtain ⟨h1, -, -, h2, h3⟩ := h.ray hs hw hd hε hμ hH hr hr' hx hz
  intro q q' hq hq'
  have h5 := h2 b'
  rw [hb, h1] at h5
  obtain rfl := injective_tangentVector N.isFrame (hq.trans h5.symm)
  refine ⟨?_, ?_⟩
  · rw [derivMap_apply, h1]
    simp only [pathDeriv, frameDeriv, he]
  · have h6 : ∀ i, e i (F₁ z).2 = N.frame i (F₁ z).2 := by rwa [h1]
    have h7 : tangentVector N.frame (F₁ z) q' = ((0, mfderiv (𝓡 3) (𝓡 3) (N.handle k)
        (spacePoint (r, 0)) (spacePoint (((-zeroSign k * (1 - 2 * ε) / μ : ℝ) : ℂ), 0))) :
          ℝ × EuclideanSpace ℝ (Fin 3)) := by rwa [h1]
    have h8 := hL' q' (h3.trans (h7.symm.trans (by simp only [tangentVector, h6]; rfl)))
    rwa [h1] at h8 ⊢

end AlignedField

end SeibergWitten.HeegaardPlug
