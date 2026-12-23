/-
Transport and its first variation along smooth curves, and their behaviour under composition.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.FrameShift
import Canon.Lemmas.InstantonFloer.Closed.HolonomyLoop

/-!
# Transport along curves and its variation

For a connection `A`, a 1-form `b` and a smooth curve `c`, `curveTransport e A c τ` solves
`T' = -A (c') T` from `1` at the time `0`, and `curveVariation e A b c τ` is the integral of
`T* b (c') T` from `0` to `τ`: the derivative of the transport along `b` is `-T I`.  A flat path
is a smooth curve which is constant before the time `1 / 3` and after `2 / 3`; flat paths are
composed and reversed, and the pairs `(T 1, I 1)` multiply as in a semidirect product.

## Main results

* `FarTopology.InstantonClosed.curveTransport_comp`, `curveVariation_comp`: reparametrisation.
* `FarTopology.InstantonClosed.IsFlatPath.exists_trans`, `IsFlatPath.symm`: composition and
  reversal.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The value on the velocity is the sum of the speeds times the components. -/
theorem alongCurve_eq_frameSpeed (A : Form M) (c : ℝ → M) (τ : ℝ) :
    alongCurve e A c τ = ∑ a, frameSpeed e c τ 1 a • A a (c τ) :=
  rfl

/-- The value on the velocity of a reparametrised curve. -/
theorem alongCurve_comp (A : Form M) {c : ℝ → M} {ψ : ℝ → ℝ} {ψ' τ : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c (ψ τ)) (hψ : HasDerivAt ψ ψ' τ) :
    alongCurve e A (c ∘ ψ) τ = ψ' • alongCurve e A c (ψ τ) := by
  rw [alongCurve_eq_frameSpeed, alongCurve_eq_frameSpeed, frameSpeed_comp_curve e hc hψ,
    show ψ' = ψ' • (1 : ℝ) from (mul_one ψ').symm, frameSpeed_smul, Finset.smul_sum]
  simp [smul_smul]

/-- The values on the velocities of a smooth family of curves are smooth. -/
theorem contDiff_alongCurve_family {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {Φ : ℝ × Y → M} (hΦ : ContMDiff 𝓘(ℝ, ℝ × Y) (𝓡 3) ∞ Φ)
    {A : Form M} (hA : IsConnection A) :
    ContDiff ℝ ∞ fun p : ℝ × Y => alongCurve e A (fun r => Φ (r, p.2)) p.1 := by
  have h : ∀ p : ℝ × Y, alongCurve e A (fun r => Φ (r, p.2)) p.1 =
      ∑ a, frameSpeed e Φ p (1, 0) a • A a (Φ p) := fun p => by
    have hl : HasDerivAt (fun r : ℝ => (r, p.2)) ((1 : ℝ), (0 : Y)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    rw [alongCurve_eq_frameSpeed, show (fun r => Φ (r, p.2)) = Φ ∘ fun r => (r, p.2) from rfl,
      frameSpeed_comp_curve e ((hΦ _).mdifferentiableAt (by simp)) hl]
  simp only [h]
  exact ContDiff.sum fun a _ => (contDiff_pi.1 (contDiff_frameSpeed e hΦ (1, 0)) a).smul
    (contMDiff_iff_contDiff.1 ((hA a).1.comp hΦ))

/-- The value on the velocity of a smooth curve is smooth. -/
theorem contDiff_alongCurve {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c) {A : Form M}
    (hA : IsConnection A) : ContDiff ℝ ∞ (alongCurve e A c) := by
  have h := (contDiff_alongCurve_family e (Φ := fun p : ℝ × ℝ => c p.1)
    (hc.comp (contDiff_fst.contMDiff)) hA).comp
      (f := fun τ : ℝ => (τ, (0 : ℝ))) (by fun_prop)
  exact h

/-- The value on a velocity is imaginary. -/
theorem re_alongCurve {A : Form M} (hA : IsConnection A) (c : ℝ → M) (τ : ℝ) :
    (alongCurve e A c τ).re = 0 := by
  simp [alongCurve, Fin.sum_univ_three, (hA _).2]

/-- The parallel transport of `A` along the curve `c` from the time `0`. -/
def curveTransport (A : Form M) (c : ℝ → M) (τ : ℝ) : ℍ[ℝ] :=
  LinearTransport.transport 0 (fun p : ℝ × ℝ => alongCurve e A c p.1) (τ, 0)

/-- The integral of `T* b (c') T`, the variation of the transport along `b`. -/
def curveVariation (A b : Form M) (c : ℝ → M) (τ : ℝ) : ℍ[ℝ] :=
  ∫ σ in (0 : ℝ)..τ,
    star (curveTransport e A c σ) * alongCurve e b c σ * curveTransport e A c σ

section

variable {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c) {A b : Form M} (hA : IsConnection A)

include hc hA

/-- The transport solves its equation. -/
theorem hasDerivAt_curveTransport (τ : ℝ) : HasDerivAt (curveTransport e A c)
    (-(alongCurve e A c τ) * curveTransport e A c τ) τ :=
  LinearTransport.hasDerivAt_transport 0 ((contDiff_alongCurve e hc hA).comp contDiff_fst) τ 0

/-- The transport starts at `1`. -/
theorem curveTransport_zero : curveTransport e A c 0 = 1 :=
  LinearTransport.transport_zero 0 ((contDiff_alongCurve e hc hA).comp contDiff_fst)
    (fun _ => re_alongCurve e hA c _) 0

/-- The transport consists of unit quaternions. -/
theorem norm_curveTransport (τ : ℝ) : ‖curveTransport e A c τ‖ = 1 :=
  LinearTransport.norm_transport 0 ((contDiff_alongCurve e hc hA).comp contDiff_fst)
    (fun _ => re_alongCurve e hA c _) _

/-- The transport is inverted by its conjugate. -/
theorem star_mul_curveTransport (τ : ℝ) :
    star (curveTransport e A c τ) * curveTransport e A c τ = 1 ∧
      curveTransport e A c τ * star (curveTransport e A c τ) = 1 :=
  LinearTransport.star_mul_self_of_norm_eq_one (norm_curveTransport e hc hA τ)

/-- The transport is continuous. -/
theorem continuous_curveTransport : Continuous (curveTransport e A c) :=
  continuous_iff_continuousAt.2 fun τ => (hasDerivAt_curveTransport e hc hA τ).continuousAt

/-- A solution of the equation on a convex set of times around `0` is the transport times its
value at `0`. -/
theorem eq_curveTransport_mul {s : Set ℝ} (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s) {u : ℝ → ℍ[ℝ]}
    (hu : ∀ τ ∈ s, HasDerivWithinAt u (-(alongCurve e A c τ) * u τ) s τ) {τ : ℝ} (hτ : τ ∈ s) :
    u τ = curveTransport e A c τ * u 0 :=
  LinearTransport.eq_transport_mul 0 ((contDiff_alongCurve e hc hA).comp contDiff_fst)
    (fun _ => re_alongCurve e hA c _) 0 hs h0 (fun r hr => hu r hr) hτ

variable (hb : IsConnection b)

include hb

/-- The integrand of the variation is continuous. -/
theorem continuous_variationIntegrand : Continuous fun σ =>
    star (curveTransport e A c σ) * alongCurve e b c σ * curveTransport e A c σ :=
  (((continuous_curveTransport e hc hA).star).mul
    (contDiff_alongCurve e hc hb).continuous).mul (continuous_curveTransport e hc hA)

/-- The variation is the integral of its derivative. -/
theorem hasDerivAt_curveVariation (τ : ℝ) : HasDerivAt (curveVariation e A b c)
    (star (curveTransport e A c τ) * alongCurve e b c τ * curveTransport e A c τ) τ :=
  ((continuous_variationIntegrand e hc hA hb).integral_hasStrictDerivAt 0 τ).hasDerivAt

omit hc hA hb in
/-- The variation starts at `0`. -/
theorem curveVariation_zero : curveVariation e A b c 0 = 0 :=
  intervalIntegral.integral_same

omit hc hA hb in
/-- Functions with one derivative on a convex set and one value at a point of it agree there. -/
theorem eqOn_of_hasDerivWithinAt {s : Set ℝ} (hs : Convex ℝ s) {t : ℝ} (ht : t ∈ s)
    {f g F : ℝ → ℍ[ℝ]} (hf : ∀ τ ∈ s, HasDerivWithinAt f (F τ) s τ)
    (hg : ∀ τ ∈ s, HasDerivWithinAt g (F τ) s τ) (h : f t = g t) : EqOn f g s := fun τ hτ => by
  have h2 := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (f := fun r => f r - g r) (fun r hr => ((hf r hr).sub (hg r hr)).congr_deriv (sub_self _))
    (fun r _ => by simp) ht hτ
  have h3 : f τ - g τ = 0 := norm_le_zero_iff.1 (by simpa [h] using h2)
  exact sub_eq_zero.1 h3

omit hb in
/-- **Transport along a reparametrised curve.** -/
theorem curveTransport_comp {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (τ : ℝ) :
    curveTransport e A (c ∘ ψ) τ =
      curveTransport e A c (ψ τ) * star (curveTransport e A c (ψ 0)) := by
  have hd : ∀ r, HasDerivAt ψ (deriv ψ r) r := fun r =>
    (hψ.differentiable (by simp) r).hasDerivAt
  have hcm : ∀ r, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c r := fun r =>
    (hc r).mdifferentiableAt (by simp)
  have h := eq_curveTransport_mul e (c := c ∘ ψ) (hc.comp hψ.contMDiff) hA
    convex_univ (mem_univ 0)
    (u := fun r => curveTransport e A c (ψ r) * star (curveTransport e A c (ψ 0)))
    (fun r _ => by
      have h1 := ((hasDerivAt_curveTransport e hc hA (ψ r)).scomp r (hd r)).mul_const
        (star (curveTransport e A c (ψ 0)))
      refine h1.hasDerivWithinAt.congr_deriv ?_
      rw [alongCurve_comp e A (hcm _) (hd r)]
      simp [mul_assoc]) (mem_univ τ)
  simp only [(star_mul_curveTransport e hc hA (ψ 0)).2, mul_one] at h
  exact h.symm

/-- **The variation along a reparametrised curve.** -/
theorem curveVariation_comp {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (τ : ℝ) :
    curveVariation e A b (c ∘ ψ) τ = curveTransport e A c (ψ 0) *
      (curveVariation e A b c (ψ τ) - curveVariation e A b c (ψ 0)) *
        star (curveTransport e A c (ψ 0)) := by
  have hd : ∀ r, HasDerivAt ψ (deriv ψ r) r := fun r =>
    (hψ.differentiable (by simp) r).hasDerivAt
  refine eqOn_of_hasDerivWithinAt convex_univ (mem_univ 0)
    (fun r _ => (hasDerivAt_curveVariation e (hc.comp hψ.contMDiff) hA hb r).hasDerivWithinAt)
    (g := fun r => curveTransport e A c (ψ 0) *
      (curveVariation e A b c (ψ r) - curveVariation e A b c (ψ 0)) *
        star (curveTransport e A c (ψ 0))) (fun r _ => ?_) ?_ (mem_univ τ)
  · refine (((((hasDerivAt_curveVariation e hc hA hb (ψ r)).scomp r (hd r)).sub_const _).const_mul
      _).mul_const _).hasDerivWithinAt.congr_deriv ?_
    rw [curveTransport_comp e hc hA hψ r,
      alongCurve_comp e b ((hc _).mdifferentiableAt (by simp)) (hd r)]
    simp [mul_assoc]
  · simp [curveVariation_zero]

/-- Curves which agree near a convex set of times around `0` have one transport and one variation
there. -/
theorem curveTransport_congr {c' : ℝ → M} (hc' : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c') {s : Set ℝ}
    (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s) (heq : ∀ τ ∈ s, c' =ᶠ[𝓝 τ] c) {τ : ℝ} (hτ : τ ∈ s) :
    curveTransport e A c' τ = curveTransport e A c τ ∧
      curveVariation e A b c' τ = curveVariation e A b c τ := by
  have hT : ∀ r ∈ s, curveTransport e A c' r = curveTransport e A c r := fun r hr => by
    have h := eq_curveTransport_mul e hc hA hs h0 (u := curveTransport e A c')
      (fun r hr => by
        have h1 := hasDerivAt_curveTransport e hc' hA r
        rw [alongCurve_congr e A (heq r hr)] at h1
        exact h1.hasDerivWithinAt) hr
    rwa [curveTransport_zero e hc' hA, mul_one] at h
  refine ⟨hT τ hτ, eqOn_of_hasDerivWithinAt hs h0 (fun r hr => ?_)
    (fun r _ => (hasDerivAt_curveVariation e hc hA hb r).hasDerivWithinAt)
    (by simp [curveVariation_zero]) hτ⟩
  have h1 := hasDerivAt_curveVariation e hc' hA hb r
  rw [alongCurve_congr e b (heq r hr), hT r hr] at h1
  exact h1.hasDerivWithinAt

end

/-! ### Flat paths -/

/-- A smooth curve which is constant before the time `1 / 3` and after the time `2 / 3`. -/
def IsFlatPath (x y : M) (c : ℝ → M) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c ∧ (∀ τ ≤ 1 / 3, c τ = x) ∧ ∀ τ, 2 / 3 ≤ τ → c τ = y

/-- A change of time from `0` to `1` which is constant before `1 / 3` and after `2 / 3`. -/
def flatTime (τ : ℝ) : ℝ := Real.smoothTransition (3 * τ - 1)

/-- The change of time is smooth. -/
theorem contDiff_flatTime : ContDiff ℝ ∞ flatTime :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The change of time is `0` early. -/
theorem flatTime_early {τ : ℝ} (h : τ ≤ 1 / 3) : flatTime τ = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The change of time is `1` late. -/
theorem flatTime_late {τ : ℝ} (h : 2 / 3 ≤ τ) : flatTime τ = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The constant path is flat. -/
theorem isFlatPath_const (x : M) : IsFlatPath x x fun _ => x :=
  ⟨contMDiff_const, fun _ _ => rfl, fun _ _ => rfl⟩

variable {x y z : M} {c c₁ c₂ : ℝ → M} {A b : Form M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The reversed path. -/
theorem IsFlatPath.symm (hc : IsFlatPath x y c) : IsFlatPath y x fun τ => c (1 - τ) :=
  ⟨hc.1.comp (contDiff_const.sub contDiff_id).contMDiff,
    fun τ hτ => hc.2.2 _ (by linarith), fun τ hτ => hc.2.1 _ (by linarith)⟩

/-- Transport and variation along the reversed path. -/
theorem IsFlatPath.symm_transport (hc : IsFlatPath x y c) (hA : IsConnection A)
    (hb : IsConnection b) :
    curveTransport e A (fun τ => c (1 - τ)) 1 = star (curveTransport e A c 1) ∧
      curveVariation e A b (fun τ => c (1 - τ)) 1 =
        -(curveTransport e A c 1 * curveVariation e A b c 1 * star (curveTransport e A c 1)) := by
  have hψ : ContDiff ℝ ∞ fun τ : ℝ => 1 - τ := contDiff_const.sub contDiff_id
  have h1 := curveTransport_comp e hc.1 hA hψ 1
  have h2 := curveVariation_comp e hc.1 hA hb hψ 1
  simp only [Function.comp_def, sub_self, sub_zero, curveTransport_zero e hc.1 hA, one_mul,
    curveVariation_zero, zero_sub, mul_neg, neg_mul] at h1 h2
  exact ⟨h1, h2⟩

/-- **Composition of flat paths**, with the product of the transports and variations. -/
theorem IsFlatPath.exists_trans (h₁ : IsFlatPath x y c₁) (h₂ : IsFlatPath y z c₂) :
    ∃ c, IsFlatPath x z c ∧ ∀ A b : Form M, IsConnection A → IsConnection b →
      curveTransport e A c 1 = curveTransport e A c₂ 1 * curveTransport e A c₁ 1 ∧
        curveVariation e A b c 1 = curveVariation e A b c₁ 1 + star (curveTransport e A c₁ 1) *
          curveVariation e A b c₂ 1 * curveTransport e A c₁ 1 := by
  set g : ℝ → M := fun τ => if τ < 1 / 2 then c₁ (2 * τ) else c₂ (2 * τ - 1)
  have hl : ∀ τ : ℝ, τ < 4 / 3 → g (1 / 2 * τ) = c₁ τ := fun τ hτ => by
    simp only [g]
    split_ifs with h
    · congr 1; ring
    · rw [h₁.2.2 τ (by linarith), h₂.2.1 _ (by linarith)]
  have hr : ∀ τ : ℝ, -(1 / 3) < τ → g (1 / 2 * τ + 1 / 2) = c₂ τ := fun τ hτ => by
    simp only [g]
    split_ifs with h
    · rw [h₂.2.1 τ (by linarith), h₁.2.2 _ (by linarith)]
    · congr 1; ring
  have hg : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ g := fun τ => by
    rcases lt_or_ge τ (1 / 2) with h | h
    · refine (h₁.1.comp (contDiff_const.mul contDiff_id).contMDiff τ).congr_of_eventuallyEq
        (f := fun τ => c₁ (2 * τ)) ?_
      filter_upwards [Iio_mem_nhds (show τ < 2 / 3 by linarith)] with r hr'
      rw [← hl (2 * r) (by linarith [mem_Iio.1 hr'])]
      congr 1; ring
    · refine (h₂.1.comp ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff
        τ).congr_of_eventuallyEq (f := fun τ => c₂ (2 * τ - 1)) ?_
      filter_upwards [Ioi_mem_nhds (show (1 / 3 : ℝ) < τ by linarith)] with r hr'
      rw [← hr (2 * r - 1) (by linarith [mem_Ioi.1 hr'])]
      congr 1; ring
  have h0 : g 0 = x := by rw [show (0 : ℝ) = 1 / 2 * 0 by ring, hl 0 (by norm_num),
    h₁.2.1 0 (by norm_num)]
  have h1 : g 1 = z := by rw [show (1 : ℝ) = 1 / 2 * 1 + 1 / 2 by ring, hr 1 (by norm_num),
    h₂.2.2 1 (by norm_num)]
  refine ⟨g ∘ flatTime, ⟨hg.comp contDiff_flatTime.contMDiff,
    fun τ hτ => by simp [flatTime_early hτ, h0], fun τ hτ => by simp [flatTime_late hτ, h1]⟩,
    fun A b hA hb => ?_⟩
  have hT0 := curveTransport_zero e hg hA
  have e1 : curveTransport e A (g ∘ flatTime) 1 = curveTransport e A g 1 ∧
      curveVariation e A b (g ∘ flatTime) 1 = curveVariation e A b g 1 := by
    rw [curveTransport_comp e hg hA contDiff_flatTime,
      curveVariation_comp e hg hA hb contDiff_flatTime, flatTime_early (τ := 0) (by norm_num),
      flatTime_late (τ := 1) (by norm_num)]
    simp [hT0, curveVariation_zero]
  rw [e1.1, e1.2]
  -- the two halves
  have hψ₁ : ContDiff ℝ ∞ fun τ : ℝ => 1 / 2 * τ := contDiff_const.mul contDiff_id
  have hψ₂ : ContDiff ℝ ∞ fun τ : ℝ => 1 / 2 * τ + 1 / 2 := hψ₁.add contDiff_const
  obtain ⟨a1, a2⟩ := curveTransport_congr e (c' := g ∘ fun τ => 1 / 2 * τ) h₁.1 hA hb
    (hg.comp hψ₁.contMDiff) (convex_Iio (4 / 3)) (by simp) (fun τ hτ => by
      filter_upwards [Iio_mem_nhds (mem_Iio.1 hτ)] with r hr'
      exact hl r hr') (τ := 1) (by norm_num)
  obtain ⟨b1, b2⟩ := curveTransport_congr e (c' := g ∘ fun τ => 1 / 2 * τ + 1 / 2) h₂.1 hA hb
    (hg.comp hψ₂.contMDiff) (convex_Ioi (-(1 / 3))) (by norm_num) (fun τ hτ => by
      filter_upwards [Ioi_mem_nhds (mem_Ioi.1 hτ)] with r hr'
      exact hr r hr') (τ := 1) (by norm_num)
  rw [curveTransport_comp e hg hA hψ₁] at a1
  rw [curveVariation_comp e hg hA hb hψ₁] at a2
  rw [curveTransport_comp e hg hA hψ₂] at b1
  rw [curveVariation_comp e hg hA hb hψ₂] at b2
  norm_num [hT0, curveVariation_zero] at a1 a2 b1 b2
  set T := curveTransport e A g (1 / 2)
  obtain ⟨hTs, hTs'⟩ := star_mul_curveTransport e hg hA (1 / 2)
  rw [← a1, ← a2, ← b1, ← b2]
  refine ⟨?_, ?_⟩
  · rw [mul_assoc, hTs, mul_one]
  · simp only [← mul_assoc]
    rw [mul_assoc _ (star _), hTs, mul_one, one_mul, add_sub_cancel]

end FarTopology.InstantonClosed
