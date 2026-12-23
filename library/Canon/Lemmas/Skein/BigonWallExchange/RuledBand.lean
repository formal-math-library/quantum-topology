/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.TwistImplant

/-!
# Implants of ruled bands

In a wall chart, the band *ruled* between the vertical lines over the points `y₀` and `y₁` of
the second axis has its core at the level `G x` of the first axis over the point
`y₀ + S x (y₁ - y₀)`, and its transversal at the parameter `x` is the convex combination, with
the weight `S x`, of two given vertical transversals `h₀`, `h₁`.  Where `S` is `0` or `1` the
band runs over one of the two lines; where `S` changes it crosses from one to the other.

Two profiles `(G₀, S₀)` and `(G₁, S₁)` with non-decreasing `S` are joined by the straight line
of profiles.  Every profile of the line is regular and injective as soon as, at the points
where both `S₀` and `S₁` are stationary, the levels `G₀` and `G₁` move in the same direction:
a point where the weight is stationary lies on a stretch where the level is strictly monotone.
So a window of a germ of a tangle which is a ruled band is moved to any other ruled band of
this kind by a family of germs (`Skein.KRel.exists_implant_germ_family`).

## Main definitions and statements

* `Skein.KRel.ruledBand y₀ y₁ h₀ h₁ G S`: the ruled band.
* `Skein.KRel.exists_implant_ruledBand`: a ruled window of a germ is moved along the straight
  line of profiles.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-- The band ruled between the vertical lines over `y₀` and `y₁`, with the levels `G`, the
weights `S` and the transversals `h₀`, `h₁` of the two lines. -/
def ruledBand (y₀ y₁ : ℝ) (h₀ h₁ G S : ℝ → ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[G p.1, y₀ + S p.1 * (y₁ - y₀), (1 - S p.1) * h₀ p.2 + S p.1 * h₁ p.2]

/-- The level of a point of a ruled band. -/
theorem ruledBand_apply_zero (y₀ y₁ : ℝ) (h₀ h₁ G S : ℝ → ℝ) (p : ℝ × ℝ) :
    ruledBand y₀ y₁ h₀ h₁ G S p 0 = G p.1 :=
  rfl

/-- The second coordinate of a point of a ruled band. -/
theorem ruledBand_apply_one (y₀ y₁ : ℝ) (h₀ h₁ G S : ℝ → ℝ) (p : ℝ × ℝ) :
    ruledBand y₀ y₁ h₀ h₁ G S p 1 = y₀ + S p.1 * (y₁ - y₀) :=
  rfl

/-- The height of a point of a ruled band. -/
theorem ruledBand_apply_two (y₀ y₁ : ℝ) (h₀ h₁ G S : ℝ → ℝ) (p : ℝ × ℝ) :
    ruledBand y₀ y₁ h₀ h₁ G S p 2 = (1 - S p.1) * h₀ p.2 + S p.1 * h₁ p.2 :=
  rfl

/-- A ruled band with smooth data is smooth. -/
theorem contDiff_ruledBand (y₀ y₁ : ℝ) {h₀ h₁ G S : ℝ → ℝ} (hh₀ : ContDiff ℝ ∞ h₀)
    (hh₁ : ContDiff ℝ ∞ h₁) (hG : ContDiff ℝ ∞ G) (hS : ContDiff ℝ ∞ S) :
    ContDiff ℝ ∞ (ruledBand y₀ y₁ h₀ h₁ G S) := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact hG.comp contDiff_fst
  · exact contDiff_const.add ((hS.comp contDiff_fst).mul contDiff_const)
  · exact ((contDiff_const.sub (hS.comp contDiff_fst)).mul (hh₀.comp contDiff_snd)).add
      ((hS.comp contDiff_fst).mul (hh₁.comp contDiff_snd))

/-- A ruled band is an immersion at a point of its core where the level or the weight is not
stationary, if the two transversals are run through upwards and the weight lies in `[0, 1]`. -/
theorem injective_fderiv_ruledBand {y₀ y₁ : ℝ} (hy : y₀ ≠ y₁) {h₀ h₁ G S : ℝ → ℝ}
    (hh₀ : ContDiff ℝ ∞ h₀) (hh₁ : ContDiff ℝ ∞ h₁) (hG : ContDiff ℝ ∞ G)
    (hS : ContDiff ℝ ∞ S) (hd₀ : 0 < deriv h₀ 0) (hd₁ : 0 < deriv h₁ 0) {x : ℝ}
    (hS01 : S x ∈ Icc (0 : ℝ) 1) (hreg : deriv S x = 0 → deriv G x ≠ 0) :
    Injective (fderiv ℝ (ruledBand y₀ y₁ h₀ h₁ G S) (x, 0)) := by
  have hM := (contDiff_ruledBand y₀ y₁ hh₀ hh₁ hG hS).differentiable (by simp) (x, 0)
  have hco : ∀ k : Fin 3, ∀ v : ℝ × ℝ,
      fderiv ℝ (fun p : ℝ × ℝ => ruledBand y₀ y₁ h₀ h₁ G S p k) (x, 0) v =
        (fderiv ℝ (ruledBand y₀ y₁ h₀ h₁ G S) (x, 0) v) k := by
    intro k v
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).hasFDerivAt.comp (x, 0)
      hM.hasFDerivAt
    have h' : HasFDerivAt (fun p : ℝ × ℝ => ruledBand y₀ y₁ h₀ h₁ G S p k)
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).comp
          (fderiv ℝ (ruledBand y₀ y₁ h₀ h₁ G S) (x, 0))) (x, 0) := h
    rw [h'.fderiv]
    rfl
  have hGd : HasDerivAt G (deriv G x) x := (hG.differentiable (by simp) x).hasDerivAt
  have hSd : HasDerivAt S (deriv S x) x := (hS.differentiable (by simp) x).hasDerivAt
  have h0d : HasDerivAt h₀ (deriv h₀ 0) 0 := (hh₀.differentiable (by simp) 0).hasDerivAt
  have h1d : HasDerivAt h₁ (deriv h₁ 0) 0 := (hh₁.differentiable (by simp) 0).hasDerivAt
  have hfst : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ)
      ((x, 0) : ℝ × ℝ) := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((x, 0) : ℝ × ℝ) := hasFDerivAt_snd
  have hG' : HasFDerivAt (fun p : ℝ × ℝ => G p.1)
      ((deriv G x) • ContinuousLinearMap.fst ℝ ℝ ℝ) ((x, 0) : ℝ × ℝ) :=
    (hGd.comp_hasFDerivAt ((x, 0) : ℝ × ℝ) hfst)
  have hS' : HasFDerivAt (fun p : ℝ × ℝ => S p.1)
      ((deriv S x) • ContinuousLinearMap.fst ℝ ℝ ℝ) ((x, 0) : ℝ × ℝ) :=
    (hSd.comp_hasFDerivAt ((x, 0) : ℝ × ℝ) hfst)
  have h0' : HasFDerivAt (fun p : ℝ × ℝ => h₀ p.2)
      ((deriv h₀ 0) • ContinuousLinearMap.snd ℝ ℝ ℝ) ((x, 0) : ℝ × ℝ) :=
    (show HasDerivAt h₀ (deriv h₀ 0) ((fun p : ℝ × ℝ => p.2) ((x, 0) : ℝ × ℝ)) from
      h0d).comp_hasFDerivAt ((x, 0) : ℝ × ℝ) hsnd
  have h1' : HasFDerivAt (fun p : ℝ × ℝ => h₁ p.2)
      ((deriv h₁ 0) • ContinuousLinearMap.snd ℝ ℝ ℝ) ((x, 0) : ℝ × ℝ) :=
    (show HasDerivAt h₁ (deriv h₁ 0) ((fun p : ℝ × ℝ => p.2) ((x, 0) : ℝ × ℝ)) from
      h1d).comp_hasFDerivAt ((x, 0) : ℝ × ℝ) hsnd
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  -- the three coordinates of the image of `v`
  have e0 : deriv G x * v.1 = 0 := by
    have := hco 0 v
    rw [hv] at this
    have h2 : (fun p : ℝ × ℝ => ruledBand y₀ y₁ h₀ h₁ G S p 0) = fun p => G p.1 := rfl
    rw [h2, hG'.fderiv] at this
    simpa using this
  have e1 : deriv S x * v.1 * (y₁ - y₀) = 0 := by
    have := hco 1 v
    rw [hv] at this
    have h2 : (fun p : ℝ × ℝ => ruledBand y₀ y₁ h₀ h₁ G S p 1) =
        fun p => y₀ + S p.1 * (y₁ - y₀) := rfl
    rw [h2, ((hS'.mul_const (y₁ - y₀)).const_add y₀).fderiv] at this
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hv1 : v.1 = 0 := by
    by_contra hne
    have hS0 : deriv S x = 0 := by
      rcases mul_eq_zero.1 e1 with h | h
      · exact (mul_eq_zero.1 h).resolve_right hne
      · exact absurd (sub_eq_zero.1 h).symm hy
    exact hreg hS0 ((mul_eq_zero.1 e0).resolve_right hne)
  have e2 : ((1 - S x) * deriv h₀ 0 + S x * deriv h₁ 0) * v.2 = 0 := by
    have := hco 2 v
    rw [hv] at this
    have h2 : (fun p : ℝ × ℝ => ruledBand y₀ y₁ h₀ h₁ G S p 2) =
        fun p => (1 - S p.1) * h₀ p.2 + S p.1 * h₁ p.2 := rfl
    have h3 : HasFDerivAt (fun p : ℝ × ℝ => (1 - S p.1) * h₀ p.2 + S p.1 * h₁ p.2)
        (((1 - S x) • (deriv h₀ 0 • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          h₀ 0 • (0 - deriv S x • ContinuousLinearMap.fst ℝ ℝ ℝ)) +
          (S x • (deriv h₁ 0 • ContinuousLinearMap.snd ℝ ℝ ℝ) +
            h₁ 0 • (deriv S x • ContinuousLinearMap.fst ℝ ℝ ℝ))) ((x, 0) : ℝ × ℝ) :=
      (((hasFDerivAt_const (1 : ℝ) ((x, 0) : ℝ × ℝ)).sub hS').mul h0').add (hS'.mul h1')
    rw [h2, h3.fderiv] at this
    simp only [add_apply, smul_apply, sub_apply, zero_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, hv1, mul_zero, sub_zero, add_zero,
      PiLp.zero_apply] at this
    linarith
  have hpos : 0 < (1 - S x) * deriv h₀ 0 + S x * deriv h₁ 0 := by
    rcases eq_or_lt_of_le hS01.1 with h | h
    · rw [← h]
      simpa using hd₀
    · have := mul_nonneg (sub_nonneg.2 hS01.2) hd₀.le
      have := mul_pos h hd₁
      linarith
  exact Prod.ext hv1 ((mul_eq_zero.1 e2).resolve_left hpos.ne')

/-- The core of a ruled band is injective on an interval on which the weight does not decrease
and the level is not stationary wherever the weight is. -/
theorem injOn_ruledBand_core {y₀ y₁ : ℝ} (hy : y₀ ≠ y₁) (h₀ h₁ : ℝ → ℝ) {G S : ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) (hS : ContDiff ℝ ∞ S) {x₁ x₂ : ℝ}
    (hmono : ∀ x ∈ Icc x₁ x₂, 0 ≤ deriv S x)
    (hreg : ∀ x ∈ Icc x₁ x₂, deriv S x = 0 → deriv G x ≠ 0) :
    InjOn (fun x => ruledBand y₀ y₁ h₀ h₁ G S (x, 0)) (Icc x₁ x₂) := by
  have hSmono : MonotoneOn S (Icc x₁ x₂) :=
    monotoneOn_of_deriv_nonneg (convex_Icc x₁ x₂) hS.continuous.continuousOn
      (hS.differentiable (by simp)).differentiableOn fun x hx =>
        hmono x (interior_subset hx)
  -- two points of the window with the same image, in order
  have key : ∀ x ∈ Icc x₁ x₂, ∀ x' ∈ Icc x₁ x₂, x < x' →
      ruledBand y₀ y₁ h₀ h₁ G S (x, 0) ≠ ruledBand y₀ y₁ h₀ h₁ G S (x', 0) := by
    intro x hx x' hx' hlt heq
    have hG' : G x = G x' := by
      have := congrFun (congrArg (fun q : EuclideanSpace ℝ (Fin 3) => (q : Fin 3 → ℝ)) heq) 0
      simpa only [ruledBand_apply_zero] using this
    have hS' : S x = S x' := by
      have := congrFun (congrArg (fun q : EuclideanSpace ℝ (Fin 3) => (q : Fin 3 → ℝ)) heq) 1
      simp only [ruledBand_apply_one] at this
      have h2 : (S x - S x') * (y₁ - y₀) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h | h
      · linarith
      · exact absurd (sub_eq_zero.1 h).symm hy
    -- the weight is constant between the two points
    have hconst : ∀ z ∈ Icc x x', S z = S x := by
      intro z hz
      have hzI : z ∈ Icc x₁ x₂ := ⟨hx.1.trans hz.1, hz.2.trans hx'.2⟩
      have h1 := hSmono hx hzI hz.1
      have h2 := hSmono hzI hx' hz.2
      linarith
    obtain ⟨z, hz, hGz⟩ := exists_deriv_eq_zero hlt hG.continuous.continuousOn hG'
    have hzI : z ∈ Icc x₁ x₂ := ⟨hx.1.trans hz.1.le, hz.2.le.trans hx'.2⟩
    have hSz : deriv S z = 0 := by
      have hev : S =ᶠ[𝓝 z] fun _ => S x := by
        filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw
        exact hconst w ⟨hw.1.le, hw.2.le⟩
      rw [hev.deriv_eq, deriv_const]
    exact hreg z hzI hSz hGz
  intro x hx x' hx' heq
  rcases lt_trichotomy x x' with h | h | h
  · exact absurd heq (key x hx x' hx' h)
  · exact h
  · exact absurd heq.symm (key x' hx' x hx h)

/-- The straight line of profiles from `F₀` to `F₁`. -/
def profileLine (F₀ F₁ : ℝ → ℝ) (u : ℝ) (x : ℝ) : ℝ :=
  (1 - u) * F₀ x + u * F₁ x

/-- The straight line of profiles starts at the first profile. -/
@[simp]
theorem profileLine_zero (F₀ F₁ : ℝ → ℝ) : profileLine F₀ F₁ 0 = F₀ := by
  funext x
  simp [profileLine]

/-- The straight line of profiles ends at the second profile. -/
@[simp]
theorem profileLine_one (F₀ F₁ : ℝ → ℝ) : profileLine F₀ F₁ 1 = F₁ := by
  funext x
  simp [profileLine]

/-- The profiles of a straight line between smooth profiles are smooth. -/
theorem contDiff_profileLine {F₀ F₁ : ℝ → ℝ} (h₀ : ContDiff ℝ ∞ F₀) (h₁ : ContDiff ℝ ∞ F₁)
    (u : ℝ) : ContDiff ℝ ∞ (profileLine F₀ F₁ u) :=
  (contDiff_const.mul h₀).add (contDiff_const.mul h₁)

/-- The derivative of a profile of a straight line. -/
theorem deriv_profileLine {F₀ F₁ : ℝ → ℝ} (h₀ : ContDiff ℝ ∞ F₀) (h₁ : ContDiff ℝ ∞ F₁)
    (u x : ℝ) : deriv (profileLine F₀ F₁ u) x = (1 - u) * deriv F₀ x + u * deriv F₁ x := by
  have d₀ : HasDerivAt F₀ (deriv F₀ x) x := (h₀.differentiable (by simp) x).hasDerivAt
  have d₁ : HasDerivAt F₁ (deriv F₁ x) x := (h₁.differentiable (by simp) x).hasDerivAt
  exact ((d₀.const_mul (1 - u)).add (d₁.const_mul u)).deriv

/-- The profiles of a straight line are jointly smooth in the time and the point. -/
theorem contDiff_profileLine_uncurry {F₀ F₁ : ℝ → ℝ} (h₀ : ContDiff ℝ ∞ F₀)
    (h₁ : ContDiff ℝ ∞ F₁) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => profileLine F₀ F₁ q.1 q.2.1 :=
  ((contDiff_const.sub contDiff_fst).mul (h₀.comp contDiff_snd.fst)).add
    (contDiff_fst.mul (h₁.comp contDiff_snd.fst))

/-- On the straight line between two profiles of weights which do not decrease, with levels
which move in the same direction where both weights are stationary, the level is not stationary
wherever the weight is. -/
theorem deriv_profileLine_ne_zero {G₀ G₁ S₀ S₁ : ℝ → ℝ} (hG₀ : ContDiff ℝ ∞ G₀)
    (hG₁ : ContDiff ℝ ∞ G₁) (hS₀ : ContDiff ℝ ∞ S₀) (hS₁ : ContDiff ℝ ∞ S₁) {u x : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hm₀ : 0 ≤ deriv S₀ x) (hm₁ : 0 ≤ deriv S₁ x)
    (hr₀ : deriv S₀ x = 0 → deriv G₀ x ≠ 0) (hr₁ : deriv S₁ x = 0 → deriv G₁ x ≠ 0)
    (hr : deriv S₀ x = 0 → deriv S₁ x = 0 → 0 < deriv G₀ x * deriv G₁ x)
    (h : deriv (profileLine S₀ S₁ u) x = 0) : deriv (profileLine G₀ G₁ u) x ≠ 0 := by
  rw [deriv_profileLine hS₀ hS₁] at h
  rw [deriv_profileLine hG₀ hG₁]
  have hu0 := hu.1
  have hu1 := sub_nonneg.2 hu.2
  have ha := mul_nonneg hu1 hm₀
  have hb := mul_nonneg hu0 hm₁
  have ha0 : (1 - u) * deriv S₀ x = 0 := by linarith
  have hb0 : u * deriv S₁ x = 0 := by linarith
  rcases mul_eq_zero.1 ha0 with h1 | h1
  · -- `u = 1`
    have hu' : u = 1 := by linarith
    subst hu'
    have hS : deriv S₁ x = 0 := by simpa using hb0
    simpa using hr₁ hS
  rcases mul_eq_zero.1 hb0 with h2 | h2
  · subst h2
    simpa using hr₀ h1
  have hpos := hr h1 h2
  intro h3
  rcases lt_trichotomy (deriv G₀ x) 0 with hg | hg | hg
  · have hg1 : deriv G₁ x < 0 := by
      by_contra hcon
      have := mul_nonpos_of_nonpos_of_nonneg hg.le (not_lt.1 hcon)
      linarith
    have e1 := mul_nonpos_of_nonneg_of_nonpos hu1 hg.le
    have e2 := mul_nonpos_of_nonneg_of_nonpos hu0 hg1.le
    have e3 : (1 - u) * deriv G₀ x = 0 := by linarith
    have e4 : u * deriv G₁ x = 0 := by linarith
    rcases mul_eq_zero.1 e3 with h4 | h4
    · rcases mul_eq_zero.1 e4 with h5 | h5
      · linarith
      · linarith
    · linarith
  · rw [hg, zero_mul] at hpos
    exact lt_irrefl _ hpos
  · have hg1 : 0 < deriv G₁ x := by
      by_contra hcon
      have := mul_nonpos_of_nonneg_of_nonpos hg.le (not_lt.1 hcon)
      linarith
    have e1 := mul_nonneg hu1 hg.le
    have e2 := mul_nonneg hu0 hg1.le
    have e3 : (1 - u) * deriv G₀ x = 0 := by linarith
    have e4 : u * deriv G₁ x = 0 := by linarith
    rcases mul_eq_zero.1 e3 with h4 | h4
    · rcases mul_eq_zero.1 e4 with h5 | h5
      · linarith
      · linarith
    · linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}
  {o : Manifold.Orientation I S} {W X : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {k₀ : Fin n ⊕ Fin m}

/-- **A ruled window of a germ is moved along the straight line of profiles.**  Let the band of
the component `k₀` of the germ `(c, a)` be, along a window and in a wall chart, the band ruled
between two vertical lines with the profile `(G₀, S₀)`, and let `(G₁, S₁)` be a profile which
coincides with it off the inner window.  If the weights of both profiles lie in `[0, 1]` and do
not decrease, the level of each is not stationary wherever its weight is, and the two levels
move in the same direction where both weights are stationary, and if the cores of the ruled
bands of the straight line of profiles stay in a set `Q` of the chart which contains no other
point of the cores, then there is a smooth family of germs of tangles from `(c, a)` to a germ
which is the ruled band of the profile `(G₁, S₁)` on the window, and `(c, a)` off the inner
window at all times. -/
theorem exists_implant_ruledBand (hψ : IsWallChart o W e ψ) (hg : IsTangleGerm I X c a)
    {s₀ ℓ x₁ x₂ y₁ y₂ τ : ℝ} (hℓ : 0 < ℓ) (hlt : ℓ * (x₂ - x₁) < 1) (hτ : 0 < τ)
    (hy : x₁ < y₁ ∧ y₁ < y₂ ∧ y₂ < x₂)
    (hwin : Icc (s₀ + ℓ * x₁) (s₀ + ℓ * x₂) ⊆ interior (coreDom (n := n) (m := m) k₀))
    {b₀ b₁ : ℝ} (hb : b₀ ≠ b₁) {h₀ h₁ G₀ S₀ G₁ S₁ : ℝ → ℝ} (hh₀ : ContDiff ℝ ∞ h₀)
    (hh₁ : ContDiff ℝ ∞ h₁) (hd₀ : 0 < deriv h₀ 0) (hd₁ : 0 < deriv h₁ 0)
    (hG₀ : ContDiff ℝ ∞ G₀) (hS₀ : ContDiff ℝ ∞ S₀) (hG₁ : ContDiff ℝ ∞ G₁)
    (hS₁ : ContDiff ℝ ∞ S₁)
    (hstd : ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ →
      Sum.elim c a k₀ (s₀ + ℓ * x, t) = ψ (ruledBand b₀ b₁ h₀ h₁ G₀ S₀ (x, t)))
    (hoff : ∀ x, x ∉ Ioo y₁ y₂ → G₁ x = G₀ x ∧ S₁ x = S₀ x)
    (hS01 : ∀ x ∈ Icc x₁ x₂, S₀ x ∈ Icc (0 : ℝ) 1 ∧ S₁ x ∈ Icc (0 : ℝ) 1)
    (hmono : ∀ x ∈ Icc x₁ x₂, 0 ≤ deriv S₀ x ∧ 0 ≤ deriv S₁ x)
    (hreg : ∀ x ∈ Icc x₁ x₂, (deriv S₀ x = 0 → deriv G₀ x ≠ 0) ∧
      (deriv S₁ x = 0 → deriv G₁ x ≠ 0) ∧
      (deriv S₀ x = 0 → deriv S₁ x = 0 → 0 < deriv G₀ x * deriv G₁ x))
    {Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s ∈ ψ '' Q →
      ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x))
    (hbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc x₁ x₂,
      ruledBand b₀ b₁ h₀ h₁ (profileLine G₀ G₁ u) (profileLine S₀ S₁ u) (x, 0) ∈ Q) :
    ∃ (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ),
      IsTangleGermFamily I X C A ∧ C 0 = c ∧ A 0 = a ∧
      (∀ u, EqOffArc (C u) c (A u) a k₀ (s₀ + ℓ * y₁) (s₀ + ℓ * y₂)) ∧
      ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ / 3 →
        Sum.elim (C 1) (A 1) k₀ (s₀ + ℓ * x, t) = ψ (ruledBand b₀ b₁ h₀ h₁ G₁ S₁ (x, t)) := by
  set M : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun u =>
    ruledBand b₀ b₁ h₀ h₁ (profileLine G₀ G₁ u) (profileLine S₀ S₁ u) with hMdef
  have hM0 : M 0 = ruledBand b₀ b₁ h₀ h₁ G₀ S₀ := by
    simp only [hMdef, profileLine_zero]
  have hM1 : M 1 = ruledBand b₀ b₁ h₀ h₁ G₁ S₁ := by
    simp only [hMdef, profileLine_one]
  have hsub : Icc y₁ y₂ ⊆ Icc x₁ x₂ := Icc_subset_Icc hy.1.le hy.2.2.le
  have hM : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => M q.1 q.2 := by
    rw [contDiff_euclidean]
    intro k
    have hG := contDiff_profileLine_uncurry hG₀ hG₁
    have hS := contDiff_profileLine_uncurry hS₀ hS₁
    fin_cases k
    · exact hG
    · exact contDiff_const.add (hS.mul contDiff_const)
    · exact ((contDiff_const.sub hS).mul (hh₀.comp contDiff_snd.snd)).add
        (hS.mul (hh₁.comp contDiff_snd.snd))
  have hMstd : ∀ u x t, x ∉ Ioo y₁ y₂ → M u (x, t) = ruledBand b₀ b₁ h₀ h₁ G₀ S₀ (x, t) := by
    intro u x t hx
    obtain ⟨h1, h2⟩ := hoff x hx
    have eG : profileLine G₀ G₁ u x = G₀ x := by
      simp only [profileLine, h1]
      ring
    have eS : profileLine S₀ S₁ u x = S₀ x := by
      simp only [profileLine, h2]
      ring
    simp only [hMdef, ruledBand, eG, eS]
  have hregu : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc x₁ x₂,
      deriv (profileLine S₀ S₁ u) x = 0 → deriv (profileLine G₀ G₁ u) x ≠ 0 :=
    fun u hu x hx => deriv_profileLine_ne_zero hG₀ hG₁ hS₀ hS₁ hu (hmono x hx).1 (hmono x hx).2
      (hreg x hx).1 (hreg x hx).2.1 (hreg x hx).2.2
  have hMimm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc y₁ y₂, Injective (fderiv ℝ (M u) (x, 0)) := by
    intro u hu x hx
    have hx' := hsub hx
    refine injective_fderiv_ruledBand hb hh₀ hh₁ (contDiff_profileLine hG₀ hG₁ u)
      (contDiff_profileLine hS₀ hS₁ u) hd₀ hd₁ ?_ (hregu u hu x hx')
    obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hS01 x hx'
    have hu1 := sub_nonneg.2 hu.2
    constructor
    · have := mul_nonneg hu1 a0
      have := mul_nonneg hu.1 b0
      simp only [profileLine]
      linarith
    · have := mul_le_mul_of_nonneg_left a1 hu1
      have := mul_le_mul_of_nonneg_left b1 hu.1
      simp only [profileLine]
      linarith
  have hMinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun x => M u (x, 0)) (Icc x₁ x₂) := by
    intro u hu
    refine injOn_ruledBand_core hb h₀ h₁ (contDiff_profileLine hG₀ hG₁ u)
      (contDiff_profileLine hS₀ hS₁ u) (fun x hx => ?_) (hregu u hu)
    rw [deriv_profileLine hS₀ hS₁]
    have := mul_nonneg (sub_nonneg.2 hu.2) (hmono x hx).1
    have := mul_nonneg hu.1 (hmono x hx).2
    linarith
  obtain ⟨C, A, hfam, hoffarc, hform, hconst⟩ := exists_implant_germ_family hψ hg hℓ hlt hτ hy
    hwin (contDiff_ruledBand b₀ b₁ hh₀ hh₁ hG₀ hS₀) hstd hfree hM hMstd hMimm hMinj hbox
  obtain ⟨hC0, hA0⟩ := hconst 0 fun x t => by rw [hM0]
  refine ⟨C, A, hfam, hC0, hA0, hoffarc, fun x hx t ht => ?_⟩
  rw [hform 1 x hx t ht, hM1]

end Skein.KRel
