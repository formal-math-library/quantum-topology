/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Bridge.SideDet
import Canon.Lemmas.Skein.Bridge.SideModel
import Canon.Lemmas.Skein.ChebyshevFrobenius.Crossing
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.Skein.Kauffman.SlideStandard
import Canon.Lemmas.Skein.Wall.SideSlide

/-!
# The side of the ribbon smoothing

Let a family of flat bands `b` of a manifold cross in the ball of a chart `φ`, let `g` be the
germ of the turned crossing, `b'` the bands of a flat smoothing of the crossing and `g'` the germ
of the ribbon smoothing: a map with the cores of `b'` whose transversals are those of `g` off
the box of the ball and the standing segments of the chart in the box.  This file shows that,
in a thickened surface, along each band of `b'` the transversals of `g'` never point to one of
the two sides of the band: read in oriented charts, the determinant of the two partial
derivatives of `b' i` and of the transversal derivative of `g' i` has a constant sign or
vanishes.  This is the hypothesis under which thin bands of `g'` are isotopic to the bands `b'`
(`Skein.KRel.thinIsotopic_of_sideDet_lift`).

The sign is the side on which the band `b' i` runs around in the plane of the chart.  Near a
parameter the band `b' i` is an old band, run through at a speed `w` and across with a sign `e`,
or a strip of the standard smoothing seen through the chart.  Old bands through the ball are the
two arms of the crossing, which by hypothesis are run through on the same side; so the sign of
`w e`, corrected by the side of the upper arm, and the sign of the planar determinant of a lift
of `b' i` through the chart agree where both make sense.  The side is therefore locally
constant along the core, hence constant.  Where the turned crossing is flat the two
transversals agree up to sign and the determinant vanishes; on the arms the turned band rises
by the sine of the angle of the turn, and in the box the ribbon stands upright.

## Main definitions

* `Skein.Bridge.IsSideSign`: the side of a band at a parameter of its core, relative to old
  bands and to a chart.

## Main results

* `Skein.Bridge.mfderiv_transversal_eq_smul`: the transversal derivative of a band whose
  transversal is that of another band, run through at another speed.
* `Skein.Bridge.ribbon_eq_turned`, `Skein.Bridge.ribbon_eq_standing`: the transversals of the
  ribbon germ over the core points of the old bands and over the plane of the chart.
* `Skein.Bridge.eq_of_eventually_old`, `Skein.Bridge.mul_planarDet_pos_of_old`,
  `Skein.Bridge.IsSideSign.mul_pos`: the side of a band at a parameter is well defined.
* `Skein.Bridge.exists_forall_isSideSign`: the side of a band is constant.
* `Skein.Bridge.exists_lift_of_old`, `Skein.Bridge.exists_lift_of_strip`: the two bands `b' i`
  and `g' i` near a parameter, read through the chart.
* `Skein.Bridge.sideDet_ribbon`: the transversals of the ribbon smoothing stay on one side of
  the bands of the flat smoothing.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.Bridge

open KauffmanSphere KCF

section Ball

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Maps of the plane along a core -/

/-- A property which holds near a point of the core holds at the nearby points of the core. -/
private theorem eventually_apply_core {p : ℝ × ℝ → Prop} {s : ℝ}
    (h : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), p q) : ∀ᶠ s' in 𝓝 s, p (s', 0) :=
  (Continuous.tendsto (by fun_prop : Continuous fun s' : ℝ => ((s', 0) : ℝ × ℝ)) s).eventually h

/-- A property which holds near a point of the core holds near the nearby points of the core. -/
private theorem eventually_eventually_core {p : ℝ × ℝ → Prop} {s : ℝ}
    (h : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), p q) :
    ∀ᶠ s' in 𝓝 s, ∀ᶠ q in 𝓝 ((s', 0) : ℝ × ℝ), p q :=
  eventually_apply_core (eventually_eventually_nhds.2 h)

/-- A property which holds near a point of the core holds, near that point, at the points of
the core below. -/
private theorem eventually_core {p : ℝ × ℝ → Prop} {s : ℝ}
    (h : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), p q) : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), p (q.1, 0) :=
  (Continuous.tendsto (by fun_prop : Continuous fun q : ℝ × ℝ => ((q.1, 0) : ℝ × ℝ))
    ((s, 0) : ℝ × ℝ)).eventually h

/-- A map of period `1` in the first variable is unchanged when the first variable is moved by
an integer. -/
private theorem apply_add_intCast {α : Type*} {f : ℝ × ℝ → α}
    (h : ∀ s t, f (s + 1, t) = f (s, t)) (s t : ℝ) (k : ℤ) : f (s + k, t) = f (s, t) := by
  simpa using (show Function.Periodic (fun s => f (s, t)) 1 from fun s => h s t).int_mul k s

/-- **The transversal derivative from the transversal.**  If the transversal of `g` over a
point of the core is the transversal of `f`, run through at the speed `e`, then the transversal
derivative of `g` there is `e` times that of `f`. -/
theorem mfderiv_transversal_eq_smul {f g : ℝ × ℝ → M} {s e : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J f (s, 0))
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J g (s, 0))
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), g (s, t) = f (s, e * t)) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) J g (s, 0) : ℝ × ℝ →L[ℝ] E) (0, 1) =
      e • (mfderiv 𝓘(ℝ, ℝ × ℝ) J f (s, 0) : ℝ × ℝ →L[ℝ] E) (0, 1) := by
  have hγ : HasFDerivAt (fun t : ℝ => ((s, t) : ℝ × ℝ))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) 0 :=
    (hasFDerivAt_const s (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))
  have hδ : HasFDerivAt (fun t : ℝ => ((s, e * t) : ℝ × ℝ))
      ((0 : ℝ →L[ℝ] ℝ).prod (e • ContinuousLinearMap.id ℝ ℝ)) 0 :=
    (hasFDerivAt_const s (0 : ℝ)).prodMk ((hasFDerivAt_id (0 : ℝ)).const_mul e)
  have hγ' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((s, t) : ℝ × ℝ)) 0 :=
    hγ.differentiableAt.mdifferentiableAt
  have hδ' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((s, e * t) : ℝ × ℝ)) 0 :=
    hδ.differentiableAt.mdifferentiableAt
  have hpt : (fun t : ℝ => ((s, e * t) : ℝ × ℝ)) 0 = (s, 0) := by simp
  have h1 := mfderiv_comp (0 : ℝ) hg hγ'
  have h2 := mfderiv_comp_of_eq hf hδ' hpt
  have hev : (g ∘ fun t : ℝ => ((s, t) : ℝ × ℝ)) =ᶠ[𝓝 0]
      (f ∘ fun t : ℝ => ((s, e * t) : ℝ × ℝ)) := h
  rw [hev.mfderiv_eq] at h1
  have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((s, t) : ℝ × ℝ)) 0 (1 : ℝ) =
      ((0 : ℝ), (1 : ℝ)) := by
    rw [mfderiv_eq_fderiv, hγ.fderiv]
    rfl
  have h4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((s, e * t) : ℝ × ℝ)) 0 (1 : ℝ) =
      e • ((0 : ℝ), (1 : ℝ)) := by
    rw [mfderiv_eq_fderiv, hδ.fderiv]
    show ((0 : ℝ →L[ℝ] ℝ).prod (e • ContinuousLinearMap.id ℝ ℝ)) (1 : ℝ) = e • ((0 : ℝ), (1 : ℝ))
    simp
  have h5 := DFunLike.congr_fun (h1.symm.trans h2) (1 : ℝ)
  change mfderiv 𝓘(ℝ, ℝ × ℝ) J g (s, 0)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((s, t) : ℝ × ℝ)) 0 (1 : ℝ)) =
    mfderiv 𝓘(ℝ, ℝ × ℝ) J f ((fun t : ℝ => ((s, e * t) : ℝ × ℝ)) 0)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((s, e * t) : ℝ × ℝ)) 0 (1 : ℝ)) at h5
  rw [h3, h4, hpt] at h5
  rw [h5]
  exact map_smul (mfderiv 𝓘(ℝ, ℝ × ℝ) J f (s, 0) : ℝ × ℝ →L[ℝ] E) e ((0 : ℝ), (1 : ℝ))

variable [IsManifold J ∞ M] {o : Manifold.Orientation J M} {n n' : ℕ}
  {b g : Fin n → ℝ × ℝ → M} {b' g' : Fin n' → ℝ × ℝ → M} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} {C : Set (EuclideanSpace ℝ (Fin 3))}

/-! ### The transversals of the turned crossing and of the ribbon germ -/

/-- Over a core point of the bands which lies in the plane of the chart, in the cube of
half-side `8 / 3`, the transversal of the turned crossing is the standing segment. -/
theorem turned_eq_standing (hX : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂)
    (hper : ∀ i s t, g i (s + 1, t) = g i (s, t))
    (hgo : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₁ (t₁ + c₁ * x, t) = φ (turnedOver e₁ (x, t)))
    (hgu : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₂ (t₂ + c₂ * y, t) = φ (turnedUnder e₂ (y, t)))
    {j : Fin n} {τ : ℝ} {q : EuclideanSpace ℝ (Fin 3)} (hq : ∀ k, |q k| ≤ 8 / 3) (hq2 : q 2 = 0)
    (hqe : b j (τ, 0) = φ q) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    g j (τ, t) = φ !₂[q 0, q 1, t / 4] := by
  have hqB : q ∈ standardBall := fun k => (hq k).trans (by norm_num)
  have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rcases hX.exists_of_mem_ball h0 ⟨q, hqB, hqe.symm⟩ with
    ⟨hj, x, hx, v, hv, k, hτ, -⟩ | ⟨hj, y, hy, v, hv, k, hτ, -⟩
  · subst hj hτ
    have hbx : b j (t₁ + c₁ * x + k, 0) = φ (overStrip (x, 0)) := by
      rw [hX.bands.apply_add_int]
      have := hX.upper x hx 0 h00
      rwa [mul_zero] at this
    have hqx : overStrip (x, 0) = q :=
      hX.ball.2.2 (overStrip_mem_standardBall ⟨hx, h00⟩) hqB (hbx.symm.trans hqe)
    have hx0 : q 0 = x := by rw [← hqx]; simp
    have hx1 : q 1 = 0 := by rw [← hqx]; simp
    have hhill : hill x = 0 := by
      rw [← hqx] at hq2
      simpa using hq2
    have hxabs : |x| ≤ 8 / 3 := by
      rw [← hx0]
      exact hq 0
    rw [apply_add_intCast (hper j), hgo x hx t ht, turnedOver_of_abs_le e₁ hxabs, hhill,
      zero_add, hx0, hx1]
  · subst hj hτ
    have hby : b j (t₂ + c₂ * y + k, 0) = φ (underStrip (y, 0)) := by
      rw [hX.bands.apply_add_int]
      have := hX.lower y hy 0 h00
      rwa [mul_zero] at this
    have hqy : underStrip (y, 0) = q :=
      hX.ball.2.2 (underStrip_mem_standardBall ⟨hy, h00⟩) hqB (hby.symm.trans hqe)
    have hy0 : q 0 = 0 := by rw [← hqy]; simp
    have hy1 : q 1 = y := by rw [← hqy]; simp
    have hhill : hill y = 0 := by
      rw [← hqy] at hq2
      simpa using hq2
    have hyabs : |y| ≤ 8 / 3 := by
      rw [← hy1]
      exact hq 1
    rw [apply_add_intCast (hper j), hgu y hy t ht, turnedUnder_of_abs_le e₂ hyabs, hhill,
      neg_zero, zero_add, hy0, hy1]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] in
/-- A core point of a smoothing in the ball lies in the plane of the chart. -/
theorem apply_two_eq_zero_of_core (hinj : InjOn φ standardBall)
    (hC : C = zeroArcs ∨ C = inftyArcs)
    (hcore : ∀ x, (∃ i s, b' i (s, 0) = x) ↔
      ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (C ∩ standardBall))
    {i : Fin n'} {s : ℝ} {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standardBall)
    (hqe : φ q = b' i (s, 0)) : q 2 = 0 := by
  rcases (hcore (b' i (s, 0))).1 ⟨i, s, rfl⟩ with ⟨-, hout⟩ | ⟨q', ⟨hq'C, hq'B⟩, hq'e⟩
  · exact absurd ⟨q, hq, hqe⟩ hout
  · obtain rfl : q' = q := hinj hq'B hq (hq'e.trans hqe.symm)
    rcases hC with rfl | rfl
    · exact hq'C.1
    · exact hq'C.1

/-- **The transversals of the ribbon germ.**  Over a core point of a smoothing which is a core
point of the old bands, the transversal of the ribbon germ is the transversal of the turned
crossing. -/
theorem ribbon_eq_turned (hX : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂)
    (hper : ∀ i s t, g i (s + 1, t) = g i (s, t))
    (hgo : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₁ (t₁ + c₁ * x, t) = φ (turnedOver e₁ (x, t)))
    (hgu : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₂ (t₂ + c₂ * y, t) = φ (turnedUnder e₂ (y, t)))
    (hC : C = zeroArcs ∨ C = inftyArcs)
    (hcore : ∀ x, (∃ i s, b' i (s, 0) = x) ↔
      ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (C ∩ standardBall))
    (hoff : ∀ i s, b' i (s, 0) ∉ φ '' crossBox → ∃ j τ, b j (τ, 0) = b' i (s, 0) ∧
      ∀ t, |t| ≤ 1 / 4 → g' i (s, t) = g j (τ, t))
    (hbox : ∀ i s, ∀ q ∈ crossBox, φ q = b' i (s, 0) →
      ∀ t, |t| ≤ 1 / 4 → g' i (s, t) = φ !₂[q 0, q 1, t / 4])
    {i : Fin n'} {s : ℝ} {j : Fin n} {τ : ℝ} (h : b j (τ, 0) = b' i (s, 0)) {t : ℝ}
    (ht : |t| ≤ 1 / 4) : g' i (s, t) = g j (τ, t) := by
  have ht2 : |t| ≤ 1 / 2 := ht.trans (by norm_num)
  by_cases hin : b' i (s, 0) ∈ φ '' crossBox
  · obtain ⟨q, hq, hqe⟩ := hin
    have hq2 : q 2 = 0 :=
      apply_two_eq_zero_of_core hX.ball.2.2 hC hcore (crossBox_subset_standardBall hq) hqe
    rw [hbox i s q hq hqe t ht, turned_eq_standing hX hper hgo hgu
      (fun k => (hq k).trans (by norm_num)) hq2 (h.trans hqe.symm) ht2]
  · obtain ⟨j', τ', hj', hg'⟩ := hoff i s hin
    obtain ⟨hjj, -, k, hk⟩ :=
      hX.bands.2.2.2.1 j' j τ' 0 τ 0 (by norm_num) (by norm_num) (hj'.trans h.symm)
    subst hjj
    rw [hg' t ht, hk, apply_add_intCast (hper j')]

/-- Over a core point of a smoothing which lies in the plane of the chart, in the open cube of
half-side `8 / 3`, the transversal of the ribbon germ is the standing segment. -/
theorem ribbon_eq_standing (hX : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂)
    (hper : ∀ i s t, g i (s + 1, t) = g i (s, t))
    (hgo : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₁ (t₁ + c₁ * x, t) = φ (turnedOver e₁ (x, t)))
    (hgu : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₂ (t₂ + c₂ * y, t) = φ (turnedUnder e₂ (y, t)))
    (hoff : ∀ i s, b' i (s, 0) ∉ φ '' crossBox → ∃ j τ, b j (τ, 0) = b' i (s, 0) ∧
      ∀ t, |t| ≤ 1 / 4 → g' i (s, t) = g j (τ, t))
    (hbox : ∀ i s, ∀ q ∈ crossBox, φ q = b' i (s, 0) →
      ∀ t, |t| ≤ 1 / 4 → g' i (s, t) = φ !₂[q 0, q 1, t / 4])
    {i : Fin n'} {s : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hp : ∀ k, |p k| < 8 / 3)
    (hp2 : p 2 = 0) (hpe : φ p = b' i (s, 0)) {t : ℝ} (ht : |t| ≤ 1 / 4) :
    g' i (s, t) = φ !₂[p 0, p 1, t / 4] := by
  by_cases hin : p ∈ crossBox
  · exact hbox i s p hin hpe t ht
  · have hpB : p ∈ standardBall := fun k => (hp k).le.trans (by norm_num)
    have hnot : b' i (s, 0) ∉ φ '' crossBox := by
      rintro ⟨q, hq, hqe⟩
      have hqp : q = p := hX.ball.2.2 (crossBox_subset_standardBall hq) hpB (hqe.trans hpe.symm)
      exact hin (hqp ▸ hq)
    obtain ⟨j, τ, hj, hg'⟩ := hoff i s hnot
    rw [hg' t ht]
    exact turned_eq_standing hX hper hgo hgu (fun k => (hp k).le) hp2 (hj.trans hpe.symm)
      (ht.trans (by norm_num))

/-! ### The planar determinant of a lift -/

/-- If `κ` and `κ'` have the sign of the same number, their product is positive. -/
private theorem mul_pos_of_mul_pos {κ κ' X : ℝ} (h : 0 < κ * X) (h' : 0 < κ' * X) :
    0 < κ * κ' := by
  have hX : 0 < X * X := mul_self_pos.2 (by rintro rfl; simp at h)
  have h2 : 0 < κ * κ' * (X * X) := by
    have h3 := mul_pos h h'
    rwa [mul_mul_mul_comm] at h3
  exact (pos_iff_pos_of_mul_pos h2).2 hX

/-- If `κ` has the sign of `X Ω` and `Ω`, `Ω'` have opposite signs, then `κ` has the sign
opposite to that of `X Ω'`. -/
private theorem mul_neg_of_mul_pos {κ X Ω Ω' : ℝ} (h : 0 < κ * (X * Ω)) (hs : Ω * Ω' < 0) :
    κ * (X * Ω') < 0 := by
  have h1 : Ω * Ω * (κ * (X * Ω')) = κ * (X * Ω) * (Ω * Ω') := by ring
  have h2 : Ω * Ω * (κ * (X * Ω')) < 0 := h1 ▸ mul_neg_of_pos_of_neg h hs
  exact neg_of_mul_neg_right h2 (mul_self_nonneg Ω)

/-- An open cube about the origin is open. -/
private theorem isOpen_openCube (r : ℝ) :
    IsOpen {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| < r} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun k =>
    isOpen_lt (continuous_abs.comp (EuclideanSpace.proj k).continuous) continuous_const

/-- The planar determinant, with the third basis vector written in coordinates. -/
theorem planarDet_eq_det (σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    planarDet σ s = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![fderiv ℝ σ (s, 0) (1, 0), fderiv ℝ σ (s, 0) (0, 1), !₂[(0 : ℝ), 0, 1]] := by
  have h : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = !₂[(0 : ℝ), 0, 1] := by
    ext k
    fin_cases k <;> simp
  rw [planarDet, h]

/-- The planar determinant of a continuously differentiable map is continuous along the
core. -/
theorem continuousAt_planarDet {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hσ : ContDiffAt ℝ 1 σ (s, 0)) : ContinuousAt (planarDet σ) s := by
  have h1 : ContinuousAt (fun s' : ℝ => fderiv ℝ σ (s', 0)) s :=
    ContinuousAt.comp (f := fun s' : ℝ => ((s', 0) : ℝ × ℝ)) (g := fderiv ℝ σ)
      (hσ.continuousAt_fderiv one_ne_zero) (by fun_prop)
  have h2 : ∀ (v : ℝ × ℝ) (k : Fin 3), ContinuousAt (fun s' : ℝ => fderiv ℝ σ (s', 0) v k) s :=
    fun v k => ((EuclideanSpace.proj k).continuous.continuousAt).comp
      (h1.clm_apply continuousAt_const)
  rw [show planarDet σ = _ from funext (planarDet_eq σ)]
  exact ((h2 _ 0).mul (h2 _ 1)).sub ((h2 _ 1).mul (h2 _ 0))

/-! ### A band along a window of the crossing -/

/-- The lengthwise coordinate of a window in terms of an affine parameter. -/
private theorem window_param {a w s t₀ c x₀ : ℝ} {k : ℤ} (hc : c ≠ 0)
    (hk : a + w * s = t₀ + c * x₀ + k) :
    (a - t₀ - k) / c + w / c * s = x₀ ∧
      ∀ x : ℝ, a + w * x = t₀ + c * ((a - t₀ - k) / c + w / c * x) + k := by
  refine ⟨?_, fun x => ?_⟩
  · field_simp
    linarith
  · field_simp
    ring

/-- Near a parameter of the open window the affine parameter stays in the window. -/
private theorem eventually_mem_window {A v s x₀ : ℝ} (hxs : A + v * s = x₀)
    (hx₀ : x₀ ∈ Ioo (-3 : ℝ) 3) :
    ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), A + v * q.1 ∈ Icc (-3 : ℝ) 3 := by
  have hcont : ContinuousAt (fun q : ℝ × ℝ => A + v * q.1) (s, 0) := by fun_prop
  exact hcont.preimage_mem_nhds (by
    rw [hxs]
    exact Icc_mem_nhds hx₀.1 hx₀.2)

/-- Near a point of the core the transversal parameter is small. -/
private theorem eventually_abs_snd_le (s : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), |q.2| ≤ r := by
  have hmem : {q : ℝ × ℝ | |q.2| < r} ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds (by simpa using hr)
  filter_upwards [hmem] with q hq using le_of_lt hq

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] in
/-- **The flat band at a parameter of a window.**  Let the band `b j` be, along the window
`t₀ + c x`, `|x| ≤ 3`, the strip `strip` seen through the chart `φ`.  If near a point `(s, 0)`
of its core the band `β` is the band `b j` up to an affine change of the lengthwise parameter
and a sign `e` of the transversal one, the point being a parameter of the open window, then
near this point `β` is the strip seen through the chart, up to an affine change of the
lengthwise parameter. -/
theorem eventually_flat_of_window {j : Fin n} {t₀ c ew : ℝ}
    {strip : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hc : c ≠ 0) (hew : |ew| = 1)
    (hbper : ∀ i s t, b i (s + 1, t) = b i (s, t))
    (hflat : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ u ∈ Icc (-1 : ℝ) 1,
      b j (t₀ + c * x, ew * u) = φ (strip (x, u)))
    {β : ℝ × ℝ → M} {s a w e : ℝ} (he : |e| = 1)
    (hloc : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), β q = b j (a + w * q.1, e * q.2))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (-3 : ℝ) 3) {k : ℤ} (hk : a + w * s = t₀ + c * x₀ + k) :
    ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
      β q = φ (strip ((a - t₀ - k) / c + w / c * q.1, ew * e * q.2)) := by
  obtain ⟨hxs, hkey⟩ := window_param hc hk
  have hee : ew * ew = 1 := mul_self_eq_one_of_abs_eq_one hew
  filter_upwards [hloc, eventually_mem_window hxs hx₀, eventually_abs_snd_le s one_pos]
    with q hq hXq htq
  have h1 : e * q.2 = ew * (ew * e * q.2) := by rw [← mul_assoc, ← mul_assoc, hee, one_mul]
  rw [hq, hkey q.1, apply_add_intCast (hbper j), h1]
  refine hflat _ hXq _ (abs_le.1 ?_)
  rwa [abs_mul, abs_mul, hew, he, one_mul, one_mul]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] in
/-- **The ribbon germ at a parameter of a window.**  Let the germ `g j` be, along the window
`t₀ + c x`, `|x| ≤ 3`, the strip `turned` seen through the chart `φ`, and let the transversal
of `γ` over a core point of `β` on the core of `b j` be that of `g j`.  If near a point
`(s, 0)` of its core the band `β` is the band `b j` up to an affine change of the lengthwise
parameter, the point being a parameter of the open window, then near this point `γ` is the
strip `turned` seen through the chart, up to an affine change of the lengthwise parameter. -/
theorem eventually_turned_of_window {j : Fin n} {t₀ c : ℝ}
    {turned : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hc : c ≠ 0)
    (hgper : ∀ i s t, g i (s + 1, t) = g i (s, t))
    (hturn : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 → g j (t₀ + c * x, t) = φ (turned (x, t)))
    {β γ : ℝ × ℝ → M}
    (hA : ∀ s τ : ℝ, b j (τ, 0) = β (s, 0) → ∀ t, |t| ≤ 1 / 4 → γ (s, t) = g j (τ, t))
    {s a w e : ℝ} (hloc : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), β q = b j (a + w * q.1, e * q.2))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (-3 : ℝ) 3) {k : ℤ} (hk : a + w * s = t₀ + c * x₀ + k) :
    ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), γ q = φ (turned ((a - t₀ - k) / c + w / c * q.1, q.2)) := by
  obtain ⟨hxs, hkey⟩ := window_param hc hk
  filter_upwards [eventually_core hloc, eventually_mem_window hxs hx₀,
    eventually_abs_snd_le s (show (0 : ℝ) < 1 / 4 by norm_num)] with q hq hXq htq
  have h1 : b j (a + w * q.1, 0) = β (q.1, 0) := by
    rw [hq]
    simp
  have h2 : γ q = g j (a + w * q.1, q.2) := hA q.1 _ h1 q.2 htq
  rw [h2, hkey q.1, apply_add_intCast (hgper j)]
  exact hturn _ hXq _ (htq.trans (by norm_num))

omit [IsManifold J ∞ M] in
/-- **Two presentations along old bands.**  If near a point of its core a band is in two ways
an old band, up to an affine change of the lengthwise parameter and a sign of the transversal
one, then the two speeds and the two signs are the same. -/
theorem eq_of_eventually_old (hb : IsBandFamily J b) {β : ℝ × ℝ → M} {s : ℝ} {i₀ i₀' : Fin n}
    {a w e a' w' e' : ℝ} (he : |e| = 1) (he' : |e'| = 1)
    (h : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), β q = b i₀ (a + w * q.1, e * q.2))
    (h' : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), β q = b i₀' (a' + w' * q.1, e' * q.2)) :
    w = w' ∧ e = e' := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h.and h')
  have hmem : ∀ x u : ℝ, |x| < r → |u| < r → ((s + x, u) : ℝ × ℝ) ∈ Metric.ball (s, 0) r := by
    intro x u hx hu
    rw [Metric.mem_ball, Prod.dist_eq]
    simpa [Real.dist_eq] using ⟨hx, hu⟩
  have heq : ∀ x u : ℝ, |x| < r → |u| < r →
      b i₀ (a + w * (s + x), e * u) = b i₀' (a' + w' * (s + x), e' * u) := fun x u hx hu =>
    (hball _ (hmem x u hx hu)).1.symm.trans (hball _ (hmem x u hx hu)).2
  have hr0 : |(0 : ℝ)| < r := by simpa using hr
  constructor
  · -- the speeds
    have hint : ∀ x : ℝ, |x| < r → ∃ m : ℤ, a' + w' * (s + x) = a + w * (s + x) + m := by
      intro x hx
      have h1 := heq x 0 hx hr0
      rw [mul_zero, mul_zero] at h1
      exact (hb.2.2.2.1 _ _ _ _ _ _ (by simp) (by simp) h1).2.2
    by_contra hne
    have hd : 0 < |w' - w| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
    obtain ⟨x, hx0, hxr, hx1⟩ : ∃ x : ℝ, 0 < x ∧ x < r ∧ |w' - w| * x < 1 := by
      refine ⟨min (r / 2) (1 / (2 * |w' - w|)), lt_min (half_pos hr) (by positivity),
        (min_le_left _ _).trans_lt (half_lt_self hr), ?_⟩
      calc |w' - w| * min (r / 2) (1 / (2 * |w' - w|))
          ≤ |w' - w| * (1 / (2 * |w' - w|)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hd.le
        _ = 1 / 2 := by field_simp
        _ < 1 := by norm_num
    obtain ⟨m₀, hm₀⟩ := hint 0 hr0
    obtain ⟨m₁, hm₁⟩ := hint x (by rwa [abs_of_pos hx0])
    have hm : (w' - w) * x = ((m₁ - m₀ : ℤ) : ℝ) := by
      push_cast
      linarith
    have habs : |((m₁ - m₀ : ℤ) : ℝ)| < 1 := by
      rw [← hm, abs_mul, abs_of_pos hx0]
      exact hx1
    have hz : m₁ - m₀ = 0 := by
      rw [← Int.cast_abs] at habs
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast habs)
    rw [hz, Int.cast_zero] at hm
    rcases mul_eq_zero.1 hm with h0 | h0
    · exact hne (sub_eq_zero.1 h0).symm
    · exact hx0.ne' h0
  · -- the signs
    obtain ⟨u, hu0, hur, hu1⟩ : ∃ u : ℝ, 0 < u ∧ u < r ∧ u ≤ 1 :=
      ⟨min (r / 2) 1, lt_min (half_pos hr) one_pos, (min_le_left _ _).trans_lt (half_lt_self hr),
        min_le_right _ _⟩
    have hu : |u| < r := by rwa [abs_of_pos hu0]
    have hue : ∀ {ε : ℝ}, |ε| = 1 → |ε * u| ≤ 1 := fun hε => by
      rwa [abs_mul, hε, one_mul, abs_of_pos hu0]
    have h1 := heq 0 u hr0 hu
    exact mul_right_cancel₀ hu0.ne' (hb.2.2.2.1 _ _ _ _ _ _ (hue he) (hue he') h1).2.1

/-- **The planar side of a band along an old band.**  If near a point of its core a band is
an old band, up to an affine change of the lengthwise parameter of speed `w` and a sign `e` of
the transversal one, and if it lifts through the chart to a map `σ` into the open cube, then
the planar determinant of `σ` has the sign of `w e c₁ e₁`. -/
theorem mul_planarDet_pos_of_old (hX : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂)
    (hside : c₁ * e₁ * (c₂ * e₂) < 0) {β : ℝ × ℝ → M} {s : ℝ} {i₀ : Fin n} {a w e : ℝ}
    (he : |e| = 1) (hloc : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), β q = b i₀ (a + w * q.1, e * q.2))
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hσ : ContinuousAt σ (s, 0))
    (hp : ∀ k, |σ (s, 0) k| < 3) (h : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), β q = φ (σ q)) {κ : ℝ}
    (hκ : 0 < κ * (w * e * (c₁ * e₁))) : 0 < κ * planarDet σ s := by
  have hpB : σ (s, 0) ∈ standardBall := fun k => (hp k).le
  have hcore : b i₀ (a + w * s, 0) = φ (σ (s, 0)) := by
    have h1 := hloc.self_of_nhds
    simp only [mul_zero] at h1
    exact h1.symm.trans h.self_of_nhds
  rcases core_mem_ball_cases hX.bands hX.ball.2.2 hX.sign₁ hX.sign₂ hX.upper hX.lower hX.inter
    hpB hcore with ⟨rfl, x, -, m, hm, hpx⟩ | ⟨rfl, y, -, m, hm, hpy⟩
  · have hxI : x ∈ Ioo (-3 : ℝ) 3 := by
      have hx0 : σ (s, 0) 0 = x := by
        rw [hpx]
        simp [overStrip]
      rw [← hx0]
      exact abs_lt.1 (hp 0)
    have hxs := (window_param hX.speed₁ hm).1
    have hflat := eventually_flat_of_window hX.speed₁ hX.sign₁ hX.bands.2.1 hX.upper he hloc hxI hm
    have hσ0 : overStrip ((a - t₁ - m) / c₁ + w / c₁ * s, e₁ * e * 0) = σ (s, 0) := by
      rw [hxs, mul_zero]
      exact hpx.symm
    rw [planarDet_eq_of_lift hX.ball.2.2 hσ
      (differentiableAt_overStrip_affine _ _ _ _).continuousAt hp (by
        show ∀ k, |overStrip ((a - t₁ - m) / c₁ + w / c₁ * s, e₁ * e * 0) k| < 3
        rw [hσ0]
        exact hp) h hflat, planarDet_eq_det, det_overStrip_plane]
    have h1 : κ * (w / c₁ * (e₁ * e) / 4) = κ * (w * e * (c₁ * e₁)) / (4 * (c₁ * c₁)) := by
      have := hX.speed₁
      field_simp
    rw [h1]
    exact div_pos hκ (mul_pos four_pos (mul_self_pos.2 hX.speed₁))
  · have hyI : y ∈ Ioo (-3 : ℝ) 3 := by
      have hy1 : σ (s, 0) 1 = y := by
        rw [hpy]
        simp [underStrip]
      rw [← hy1]
      exact abs_lt.1 (hp 1)
    have hys := (window_param hX.speed₂ hm).1
    have hflat := eventually_flat_of_window hX.speed₂ hX.sign₂ hX.bands.2.1 hX.lower he hloc hyI hm
    have hσ0 : underStrip ((a - t₂ - m) / c₂ + w / c₂ * s, e₂ * e * 0) = σ (s, 0) := by
      rw [hys, mul_zero]
      exact hpy.symm
    rw [planarDet_eq_of_lift hX.ball.2.2 hσ
      (differentiableAt_underStrip_affine _ _ _ _).continuousAt hp (by
        show ∀ k, |underStrip ((a - t₂ - m) / c₂ + w / c₂ * s, e₂ * e * 0) k| < 3
        rw [hσ0]
        exact hp) h hflat, planarDet_eq_det, det_underStrip_plane]
    have h1 : κ * -(w / c₂ * (e₂ * e) / 4) = -(κ * (w * e * (c₂ * e₂))) / (4 * (c₂ * c₂)) := by
      have := hX.speed₂
      field_simp
    rw [h1]
    exact div_pos (neg_pos.2 (mul_neg_of_mul_pos hκ hside))
      (mul_pos four_pos (mul_self_pos.2 hX.speed₂))

/-! ### The side of a band of a smoothing -/

/-- **The side of a band at a parameter.**  The band `β` has the side `κ` at the parameter `s`
of its core, relative to the old bands `b` and to the chart `φ`, if near `(s, 0)` either it is
an old band, up to an affine change of the lengthwise parameter of speed `w` and a sign `e` of
the transversal one, with `κ` of the sign of `w e Ω`, or it lifts through the chart to a
continuously differentiable map into the open cube whose planar determinant has the sign of
`κ`.  Only the sign of `κ` matters; for a crossing, `Ω` is the product `c₁ e₁` of the speed and
the sign of its upper band. -/
def IsSideSign (φ : EuclideanSpace ℝ (Fin 3) → M) (b : Fin n → ℝ × ℝ → M) (β : ℝ × ℝ → M)
    (Ω κ s : ℝ) : Prop :=
  (∃ (i₀ : Fin n) (a w e : ℝ), |e| = 1 ∧ 0 < κ * (w * e * Ω) ∧
      ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), β q = b i₀ (a + w * q.1, e * q.2)) ∨
    ∃ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ContDiffAt ℝ 1 σ (s, 0) ∧ (∀ k, |σ (s, 0) k| < 3) ∧
      (∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), β q = φ (σ q)) ∧ 0 < κ * planarDet σ s

section IsSideSign

variable {β : ℝ × ℝ → M} {Ω κ κ' s : ℝ}

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] in
/-- A side is not zero. -/
theorem IsSideSign.ne_zero (h : IsSideSign φ b β Ω κ s) : κ ≠ 0 := by
  rintro rfl
  rcases h with ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h⟩ <;> simp at h

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] in
/-- Only the sign of a side matters. -/
theorem IsSideSign.of_mul_pos (h : IsSideSign φ b β Ω κ s) (hκ : 0 < κ * κ') :
    IsSideSign φ b β Ω κ' s := by
  rcases h with ⟨i₀, a, w, e, he, hpos, hloc⟩ | ⟨σ, hσ, hp, hloc, hpos⟩
  · refine Or.inl ⟨i₀, a, w, e, he, ?_, hloc⟩
    rw [mul_comm]
    exact mul_pos_of_mul_pos (mul_comm κ _ ▸ hpos) (mul_comm κ κ' ▸ hκ)
  · refine Or.inr ⟨σ, hσ, hp, hloc, ?_⟩
    rw [mul_comm]
    exact mul_pos_of_mul_pos (mul_comm κ _ ▸ hpos) (mul_comm κ κ' ▸ hκ)

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] in
/-- A side at a parameter is a side at the nearby parameters. -/
theorem IsSideSign.eventually (h : IsSideSign φ b β Ω κ s) :
    ∀ᶠ s' in 𝓝 s, IsSideSign φ b β Ω κ s' := by
  rcases h with ⟨i₀, a, w, e, he, hpos, hloc⟩ | ⟨σ, hσ, hp, hloc, hpos⟩
  · exact (eventually_eventually_core hloc).mono fun s' hs' => Or.inl ⟨i₀, a, w, e, he, hpos, hs'⟩
  · have h1 : ∀ᶠ s' in 𝓝 s, ContDiffAt ℝ 1 σ (s', 0) :=
      eventually_apply_core (hσ.eventually (by simp))
    have h2 : ∀ᶠ s' in 𝓝 s, ∀ k, |σ (s', 0) k| < 3 :=
      eventually_apply_core (hσ.continuousAt.preimage_mem_nhds ((isOpen_openCube 3).mem_nhds hp))
    have h3 : ∀ᶠ s' in 𝓝 s, 0 < κ * planarDet σ s' :=
      (continuousAt_const.mul (continuousAt_planarDet hσ)).eventually (lt_mem_nhds hpos)
    filter_upwards [h1, h2, eventually_eventually_core hloc, h3] with s' a1 a2 a3 a4
    exact Or.inr ⟨σ, a1, a2, a3, a4⟩

/-- **The side is well defined.**  Two sides of a band at one parameter, relative to the bands
of a crossing whose two strands are run through on the same side, have the same sign. -/
theorem IsSideSign.mul_pos (hX : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂)
    (hside : c₁ * e₁ * (c₂ * e₂) < 0) (h : IsSideSign φ b β (c₁ * e₁) κ s)
    (h' : IsSideSign φ b β (c₁ * e₁) κ' s) : 0 < κ * κ' := by
  rcases h with ⟨i₀, a, w, e, he, hpos, hloc⟩ | ⟨σ, hσ, hp, hloc, hpos⟩ <;>
    rcases h' with ⟨i₀', a', w', e', he', hpos', hloc'⟩ | ⟨σ', hσ', hp', hloc', hpos'⟩
  · obtain ⟨rfl, rfl⟩ := eq_of_eventually_old hX.bands he he' hloc hloc'
    exact mul_pos_of_mul_pos hpos hpos'
  · exact mul_pos_of_mul_pos
      (mul_planarDet_pos_of_old hX hside he hloc hσ'.continuousAt hp' hloc' hpos) hpos'
  · exact mul_pos_of_mul_pos hpos
      (mul_planarDet_pos_of_old hX hside he' hloc' hσ.continuousAt hp hloc hpos')
  · rw [planarDet_eq_of_lift hX.ball.2.2 hσ.continuousAt hσ'.continuousAt hp hp' hloc hloc']
      at hpos
    exact mul_pos_of_mul_pos hpos hpos'

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] in
/-- The side of a band which is an old band near a parameter. -/
theorem isSideSign_of_old {i₀ : Fin n} {a w e : ℝ} (hw : w ≠ 0) (he : |e| = 1) (hΩ : Ω ≠ 0)
    (hloc : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), β q = b i₀ (a + w * q.1, e * q.2)) :
    IsSideSign φ b β Ω (w * e * Ω) s := by
  have he0 : e ≠ 0 := fun h0 => by simp [h0] at he
  exact Or.inl ⟨i₀, a, w, e, he, mul_self_pos.2 (mul_ne_zero (mul_ne_zero hw he0) hΩ), hloc⟩

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] in
/-- The side of a band which is a strip of a smoothing near a parameter. -/
theorem isSideSign_of_strip {d d' : Fin 4} {θ : ℝ → ℝ} {e : ℝ} (hd : d' = d + 1 ∨ d' = d + 3)
    (he : |e| = 1) (hθ : ContDiffAt ℝ ∞ θ s) (hθ' : deriv θ s ≠ 0)
    (hbox : smoothingStrip (axis d) (axis d') (θ s, 0) ∈ crossBox)
    (hloc : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
      β q = φ (smoothingStrip (axis d) (axis d') (θ q.1, e * q.2))) :
    IsSideSign φ b β Ω (deriv θ s * e) s := by
  have he0 : e ≠ 0 := fun h0 => by simp [h0] at he
  have hσ : ContDiffAt ℝ 1
      (fun q : ℝ × ℝ => smoothingStrip (axis d) (axis d') (θ q.1, e * q.2)) (s, 0) := by
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => θ q.1) (s, 0) :=
      ContDiffAt.comp (f := Prod.fst) (g := θ) (s, 0) hθ contDiffAt_fst
    have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => e * q.2) (s, 0) :=
      contDiffAt_const.mul contDiffAt_snd
    exact ((contDiff_smoothingStrip _ _).contDiffAt.comp (s, 0) (h1.prodMk h2)).of_le
      (by exact_mod_cast le_top)
  refine Or.inr ⟨_, hσ, ?_, hloc, ?_⟩
  · intro k
    show |smoothingStrip (axis d) (axis d') (θ s, e * 0) k| < 3
    rw [mul_zero]
    exact (hbox k).trans_lt (by norm_num)
  · rw [planarDet_eq_det, det_smoothingStrip_plane (hθ.differentiableAt (by simp)),
      ← mul_assoc]
    exact mul_pos (mul_self_pos.2 (mul_ne_zero hθ' he0))
      (det_smoothingStrip_pos hd (by simp))

/-- **The side of a band of a smoothing is constant.**  If a band has a side at every
parameter, relative to the bands of a crossing whose two strands are run through on the same
side, then it has one side at all parameters. -/
theorem exists_forall_isSideSign (hX : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂)
    (hside : c₁ * e₁ * (c₂ * e₂) < 0) (h : ∀ s, ∃ κ, IsSideSign φ b β (c₁ * e₁) κ s) :
    ∃ κ : ℝ, κ ≠ 0 ∧ ∀ s, IsSideSign φ b β (c₁ * e₁) κ s := by
  have hneg : ∀ s, ¬ IsSideSign φ b β (c₁ * e₁) 1 s → IsSideSign φ b β (c₁ * e₁) (-1) s := by
    intro s hs
    obtain ⟨κ, hκ⟩ := h s
    rcases lt_or_gt_of_ne hκ.ne_zero with h0 | h0
    · exact hκ.of_mul_pos (by linarith)
    · exact absurd (hκ.of_mul_pos (by linarith)) hs
  have hclopen : IsClopen {s | IsSideSign φ b β (c₁ * e₁) 1 s} := by
    refine ⟨⟨?_⟩, isOpen_iff_eventually.2 fun s hs => hs.eventually⟩
    refine isOpen_iff_eventually.2 fun s hs => ?_
    filter_upwards [(hneg s hs).eventually] with s' hs' hs1
    have := IsSideSign.mul_pos hX hside hs1 hs'
    norm_num at this
  rcases isClopen_iff.1 hclopen with h0 | h1
  · refine ⟨-1, by norm_num, fun s => hneg s ?_⟩
    exact fun hs => (h0 ▸ hs : s ∈ (∅ : Set ℝ))
  · exact ⟨1, one_ne_zero, fun s => (h1 ▸ mem_univ s : s ∈ {s | IsSideSign φ b β (c₁ * e₁) 1 s})⟩

end IsSideSign

/-! ### The two bands at a parameter -/

/-- Near the two ends of the upper window the turned crossing is the flat band. -/
theorem turned_eq_flat_over (hX : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂)
    (hper : ∀ i s t, g i (s + 1, t) = g i (s, t))
    (hgo : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₁ (t₁ + c₁ * x, t) = φ (turnedOver e₁ (x, t)))
    {x : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3) (hx' : 17 / 6 ≤ |x|) (k : ℤ) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    g i₁ (t₁ + c₁ * x + k, t) = b i₁ (t₁ + c₁ * x + k, t) := by
  have h1 : e₁ * t ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by
    rw [abs_mul, hX.sign₁, one_mul]
    exact ht.trans (by norm_num))
  rw [apply_add_intCast (hper i₁), hX.bands.apply_add_int, hgo x hx t ht,
    turnedOver_of_le_abs e₁ hx' t, ← hX.upper x hx _ h1, ← mul_assoc,
    mul_self_eq_one_of_abs_eq_one hX.sign₁, one_mul]

/-- Near the two ends of the lower window the turned crossing is the flat band. -/
theorem turned_eq_flat_under (hX : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂)
    (hper : ∀ i s t, g i (s + 1, t) = g i (s, t))
    (hgu : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₂ (t₂ + c₂ * y, t) = φ (turnedUnder e₂ (y, t)))
    {y : ℝ} (hy : y ∈ Icc (-3 : ℝ) 3) (hy' : 17 / 6 ≤ |y|) (k : ℤ) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    g i₂ (t₂ + c₂ * y + k, t) = b i₂ (t₂ + c₂ * y + k, t) := by
  have h1 : e₂ * t ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by
    rw [abs_mul, hX.sign₂, one_mul]
    exact ht.trans (by norm_num))
  rw [apply_add_intCast (hper i₂), hX.bands.apply_add_int, hgu y hy t ht,
    turnedUnder_of_le_abs e₂ hy' t, ← hX.lower y hy _ h1, ← mul_assoc,
    mul_self_eq_one_of_abs_eq_one hX.sign₂, one_mul]

/-- **Where the turned crossing is flat.**  If near a point of its core a band of the smoothing
is an old band, up to an affine change of the lengthwise parameter and a sign `e` of the
transversal one, and if over this core point the transversal of the turned crossing is that of
the old band, then the transversal of the ribbon germ there is the transversal of the band of
the smoothing, run through with the sign `e`. -/
theorem eventually_eq_of_flat (hX : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂)
    (hper : ∀ i s t, g i (s + 1, t) = g i (s, t))
    (hgo : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₁ (t₁ + c₁ * x, t) = φ (turnedOver e₁ (x, t)))
    (hgu : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₂ (t₂ + c₂ * y, t) = φ (turnedUnder e₂ (y, t)))
    (hC : C = zeroArcs ∨ C = inftyArcs)
    (hcore : ∀ x, (∃ i s, b' i (s, 0) = x) ↔
      ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (C ∩ standardBall))
    (hoff : ∀ i s, b' i (s, 0) ∉ φ '' crossBox → ∃ j τ, b j (τ, 0) = b' i (s, 0) ∧
      ∀ t, |t| ≤ 1 / 4 → g' i (s, t) = g j (τ, t))
    (hbox : ∀ i s, ∀ q ∈ crossBox, φ q = b' i (s, 0) →
      ∀ t, |t| ≤ 1 / 4 → g' i (s, t) = φ !₂[q 0, q 1, t / 4])
    {i : Fin n'} {s : ℝ} {i₀ : Fin n} {a w e : ℝ} (he : |e| = 1)
    (hloc : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b' i q = b i₀ (a + w * q.1, e * q.2))
    (hflat : ∀ t, |t| ≤ 1 / 2 → g i₀ (a + w * s, t) = b i₀ (a + w * s, t)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), g' i (s, t) = b' i (s, e * t) := by
  have hcore0 : b i₀ (a + w * s, 0) = b' i (s, 0) := by
    have h1 := hloc.self_of_nhds
    simp only [mul_zero] at h1
    exact h1.symm
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), b' i (s, e * t) = b i₀ (a + w * s, e * (e * t)) := by
    have hcont : ContinuousAt (fun t : ℝ => ((s, e * t) : ℝ × ℝ)) 0 := by fun_prop
    have h0 : ((s, e * 0) : ℝ × ℝ) = (s, 0) := by rw [mul_zero]
    exact hcont.eventually (show ∀ᶠ q in 𝓝 ((s, e * 0) : ℝ × ℝ),
      b' i q = b i₀ (a + w * q.1, e * q.2) by rwa [h0])
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), |t| ≤ 1 / 4 := by
    have hmem : {t : ℝ | |t| < 1 / 4} ∈ 𝓝 (0 : ℝ) :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num)
    filter_upwards [hmem] with t ht using le_of_lt ht
  filter_upwards [hev, ht] with t h1 h2
  rw [h1, ← mul_assoc, mul_self_eq_one_of_abs_eq_one he, one_mul,
    ribbon_eq_turned hX hper hgo hgu hC hcore hoff hbox hcore0 h2]
  exact hflat t (h2.trans (by norm_num))

/-- **The two bands along an old band.**  At a parameter near which a band of the smoothing is
an old band, either the transversal of the ribbon germ is the transversal of the band of the
smoothing, up to a sign, or the parameter lies in a window of the crossing: there the band of
the smoothing is a flat band of the standard crossing and the ribbon germ the turned band,
seen through the chart, and the turned band rises on the side of the band of the smoothing
given by its side `κ`. -/
theorem exists_lift_of_old (hX : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂)
    (hside : c₁ * e₁ * (c₂ * e₂) < 0) (hper : ∀ i s t, g i (s + 1, t) = g i (s, t))
    (hout : ∀ i s t, |t| ≤ 1 / 2 → b i (s, 0) ∉ φ '' standardBall → g i (s, t) = b i (s, t))
    (hgo : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₁ (t₁ + c₁ * x, t) = φ (turnedOver e₁ (x, t)))
    (hgu : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₂ (t₂ + c₂ * y, t) = φ (turnedUnder e₂ (y, t)))
    (hC : C = zeroArcs ∨ C = inftyArcs)
    (hcore : ∀ x, (∃ i s, b' i (s, 0) = x) ↔
      ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (C ∩ standardBall))
    (hoff : ∀ i s, b' i (s, 0) ∉ φ '' crossBox → ∃ j τ, b j (τ, 0) = b' i (s, 0) ∧
      ∀ t, |t| ≤ 1 / 4 → g' i (s, t) = g j (τ, t))
    (hbox : ∀ i s, ∀ q ∈ crossBox, φ q = b' i (s, 0) →
      ∀ t, |t| ≤ 1 / 4 → g' i (s, t) = φ !₂[q 0, q 1, t / 4])
    {i : Fin n'} {s : ℝ} {i₀ : Fin n} {a w e : ℝ} (he : |e| = 1)
    (hloc : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b' i q = b i₀ (a + w * q.1, e * q.2)) {κ : ℝ}
    (hκ : 0 < κ * (w * e * (c₁ * e₁))) :
    (∀ᶠ t in 𝓝 (0 : ℝ), g' i (s, t) = b' i (s, e * t)) ∨
      ∃ σ σ' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), DifferentiableAt ℝ σ (s, 0) ∧
        DifferentiableAt ℝ σ' (s, 0) ∧ σ' (s, 0) = σ (s, 0) ∧
        (∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b' i q = φ (σ q)) ∧
        (∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), g' i q = φ (σ' q)) ∧
        0 ≤ κ * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
          ![fderiv ℝ σ (s, 0) (1, 0), fderiv ℝ σ (s, 0) (0, 1), fderiv ℝ σ' (s, 0) (0, 1)] := by
  have hflat := eventually_eq_of_flat hX hper hgo hgu hC hcore hoff hbox he hloc
  have hA : ∀ (j : Fin n) (s' τ : ℝ), b j (τ, 0) = b' i (s', 0) → ∀ t, |t| ≤ 1 / 4 →
      g' i (s', t) = g j (τ, t) :=
    fun j s' τ h t ht => ribbon_eq_turned hX hper hgo hgu hC hcore hoff hbox h ht
  by_cases hin : b i₀ (a + w * s, 0) ∈ φ '' standardBall
  · rcases hX.exists_of_mem_ball (by norm_num : |(0 : ℝ)| ≤ 1) hin with
      ⟨rfl, x, hx, -, -, k, hk, -⟩ | ⟨rfl, y, hy, -, -, k, hk, -⟩
    · by_cases hx' : 17 / 6 ≤ |x|
      · exact Or.inl (hflat fun t ht => by
          rw [hk]
          exact turned_eq_flat_over hX hper hgo hx hx' k ht)
      · have hxI : x ∈ Ioo (-3 : ℝ) 3 := abs_lt.1 ((not_le.1 hx').trans (by norm_num))
        refine Or.inr ⟨fun q => overStrip ((a - t₁ - k) / c₁ + w / c₁ * q.1, e₁ * e * q.2),
          fun q => turnedOver e₁ ((a - t₁ - k) / c₁ + w / c₁ * q.1, q.2),
          differentiableAt_overStrip_affine _ _ _ _, differentiableAt_turnedOver_affine _ _ _ _,
          ?_, eventually_flat_of_window hX.speed₁ hX.sign₁ hX.bands.2.1 hX.upper he hloc hxI hk,
          eventually_turned_of_window hX.speed₁ hper hgo (hA _) hloc hxI hk, ?_⟩
        · show turnedOver e₁ (_, 0) = overStrip (_, e₁ * e * 0)
          rw [turnedOver_zero, mul_zero]
        · rw [det_overStrip_turnedOver]
          have h1 : κ * (w / c₁ * (e₁ * e)) = κ * (w * e * (c₁ * e₁)) / (c₁ * c₁) := by
            have := hX.speed₁
            field_simp
          have h2 : 0 < κ * (w / c₁ * (e₁ * e)) := by
            rw [h1]
            exact div_pos hκ (mul_self_pos.2 hX.speed₁)
          have h3 := mul_nonneg h2.le (sin_angle_nonneg ((a - t₁ - k) / c₁ + w / c₁ * s))
          linarith
    · by_cases hy' : 17 / 6 ≤ |y|
      · exact Or.inl (hflat fun t ht => by
          rw [hk]
          exact turned_eq_flat_under hX hper hgu hy hy' k ht)
      · have hyI : y ∈ Ioo (-3 : ℝ) 3 := abs_lt.1 ((not_le.1 hy').trans (by norm_num))
        refine Or.inr ⟨fun q => underStrip ((a - t₂ - k) / c₂ + w / c₂ * q.1, e₂ * e * q.2),
          fun q => turnedUnder e₂ ((a - t₂ - k) / c₂ + w / c₂ * q.1, q.2),
          differentiableAt_underStrip_affine _ _ _ _,
          differentiableAt_turnedUnder_affine _ _ _ _, ?_,
          eventually_flat_of_window hX.speed₂ hX.sign₂ hX.bands.2.1 hX.lower he hloc hyI hk,
          eventually_turned_of_window hX.speed₂ hper hgu (hA _) hloc hyI hk, ?_⟩
        · show turnedUnder e₂ (_, 0) = underStrip (_, e₂ * e * 0)
          rw [turnedUnder_zero, mul_zero]
        · rw [det_underStrip_turnedUnder]
          have h1 : κ * (w / c₂ * (e₂ * e)) = κ * (w * e * (c₂ * e₂)) / (c₂ * c₂) := by
            have := hX.speed₂
            field_simp
          have h2 : κ * (w / c₂ * (e₂ * e)) < 0 := by
            rw [h1]
            exact div_neg_of_neg_of_pos (mul_neg_of_mul_pos hκ hside) (mul_self_pos.2 hX.speed₂)
          have h3 := mul_nonneg (neg_nonneg.2 h2.le)
            (sin_angle_nonneg ((a - t₂ - k) / c₂ + w / c₂ * s))
          linarith
  · exact Or.inl (hflat fun t ht => hout i₀ _ t ht hin)

/-- **The two bands along a strip of the smoothing.**  At a parameter near which a band of the
smoothing is a strip of the standard smoothing seen through the chart, the ribbon germ is the
standing ribbon over the core of the strip, which rises on the side of the strip given by its
side `κ`. -/
theorem exists_lift_of_strip (hX : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂)
    (hper : ∀ i s t, g i (s + 1, t) = g i (s, t))
    (hgo : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₁ (t₁ + c₁ * x, t) = φ (turnedOver e₁ (x, t)))
    (hgu : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₂ (t₂ + c₂ * y, t) = φ (turnedUnder e₂ (y, t)))
    (hoff : ∀ i s, b' i (s, 0) ∉ φ '' crossBox → ∃ j τ, b j (τ, 0) = b' i (s, 0) ∧
      ∀ t, |t| ≤ 1 / 4 → g' i (s, t) = g j (τ, t))
    (hbox : ∀ i s, ∀ q ∈ crossBox, φ q = b' i (s, 0) →
      ∀ t, |t| ≤ 1 / 4 → g' i (s, t) = φ !₂[q 0, q 1, t / 4])
    {i : Fin n'} {s : ℝ} {d d' : Fin 4} {θ : ℝ → ℝ} {e : ℝ} (hd : d' = d + 1 ∨ d' = d + 3)
    (hθ : ContDiffAt ℝ ∞ θ s)
    (hbox' : smoothingStrip (axis d) (axis d') (θ s, 0) ∈ crossBox)
    (hloc : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
      b' i q = φ (smoothingStrip (axis d) (axis d') (θ q.1, e * q.2)))
    {κ : ℝ} (hκ : 0 < κ * (deriv θ s * e)) :
    ∃ σ σ' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), DifferentiableAt ℝ σ (s, 0) ∧
      DifferentiableAt ℝ σ' (s, 0) ∧ σ' (s, 0) = σ (s, 0) ∧
      (∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b' i q = φ (σ q)) ∧
      (∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), g' i q = φ (σ' q)) ∧
      0 ≤ κ * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![fderiv ℝ σ (s, 0) (1, 0), fderiv ℝ σ (s, 0) (0, 1), fderiv ℝ σ' (s, 0) (0, 1)] := by
  have hd' : DifferentiableAt ℝ θ s := hθ.differentiableAt (by simp)
  refine ⟨fun q => smoothingStrip (axis d) (axis d') (θ q.1, e * q.2),
    fun q => !₂[smoothingStrip (axis d) (axis d') (θ q.1, 0) 0,
      smoothingStrip (axis d) (axis d') (θ q.1, 0) 1, q.2 / 4],
    differentiableAt_smoothingStrip_comp e hd', differentiableAt_standing hd', ?_,
    hloc, ?_, ?_⟩
  · show !₂[smoothingStrip (axis d) (axis d') (θ s, 0) 0,
      smoothingStrip (axis d) (axis d') (θ s, 0) 1, (0 : ℝ) / 4] =
      smoothingStrip (axis d) (axis d') (θ s, e * 0)
    rw [mul_zero]
    exact ext3 (by simp) (by simp) (by simp [smoothingStrip_apply_two])
  · have hcont : ContinuousAt
        (fun q : ℝ × ℝ => smoothingStrip (axis d) (axis d') (θ q.1, 0)) (s, 0) :=
      ContinuousAt.comp (f := fun q : ℝ × ℝ => ((θ q.1, 0) : ℝ × ℝ))
        (contDiff_smoothingStrip _ _).continuous.continuousAt
        ((ContinuousAt.comp (f := Prod.fst) (g := θ) hθ.continuousAt continuousAt_fst).prodMk
          continuousAt_const)
    have hcube : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
        ∀ k, |smoothingStrip (axis d) (axis d') (θ q.1, 0) k| < 8 / 3 :=
      hcont.preimage_mem_nhds ((isOpen_openCube (8 / 3)).mem_nhds
        fun k => (hbox' k).trans_lt (by norm_num))
    filter_upwards [eventually_core hloc, hcube,
      eventually_abs_snd_le s (show (0 : ℝ) < 1 / 4 by norm_num)] with q hq hqc hqt
    have hpe : φ (smoothingStrip (axis d) (axis d') (θ q.1, 0)) = b' i (q.1, 0) := by
      rw [hq, mul_zero]
    exact ribbon_eq_standing hX hper hgo hgu hoff hbox hqc (smoothingStrip_apply_two _ _ _) hpe
      hqt
  · rw [det_smoothingStrip_standing hd']
    have hJ := det_smoothingStrip_pos hd (T := θ s) (t := 0) (by simp)
    have h3 := mul_nonneg hκ.le hJ.le
    linarith

end Ball

/-! ### The side of the ribbon smoothing in a thickened surface -/

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {n n' : ℕ} {b g : Fin n → ℝ × ℝ → S × ℝ} {b' g' : Fin n' → ℝ × ℝ → S × ℝ}
  {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}
  {C : Set (EuclideanSpace ℝ (Fin 3))}

/-- **The side of the ribbon smoothing.**  The transversals of the ribbon smoothing never point
to one of the two sides of the bands of the flat smoothing: the hypothesis of
`Skein.KRel.thinIsotopic_of_sideDet_lift` for the pair `(b', g')`. -/
theorem sideDet_ribbon {o : Manifold.Orientation I S}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hside : c₁ * e₁ * (c₂ * e₂) < 0)
    (hg : IsBandGerm (I.prod 𝓘(ℝ, ℝ)) g)
    (hout : ∀ i s t, |t| ≤ 1 / 2 → b i (s, 0) ∉ φ '' standardBall → g i (s, t) = b i (s, t))
    (hgo : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₁ (t₁ + c₁ * x, t) = φ (turnedOver e₁ (x, t)))
    (hgu : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₂ (t₂ + c₂ * y, t) = φ (turnedUnder e₂ (y, t)))
    (hC : C = zeroArcs ∨ C = inftyArcs) (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b')
    (hcore : ∀ x, (∃ i s, b' i (s, 0) = x) ↔
      ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (C ∩ standardBall))
    (hlocal : ∀ i s, (∃ (i₀ : Fin n) (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b' i q = b i₀ (a + w * q.1, e * q.2)) ∨
      ∃ (d d' : Fin 4) (θ : ℝ → ℝ) (e : ℝ), (d' = d + 1 ∨ d' = d + 3) ∧ |e| = 1 ∧
        ContDiffAt ℝ ∞ θ s ∧ deriv θ s ≠ 0 ∧
        smoothingStrip (axis d) (axis d') (θ s, 0) ∈ crossBox ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
          b' i q = φ (smoothingStrip (axis d) (axis d') (θ q.1, e * q.2)))
    (hg' : IsBandGerm (I.prod 𝓘(ℝ, ℝ)) g') (hcore' : ∀ i s, g' i (s, 0) = b' i (s, 0))
    (hoff : ∀ i s, b' i (s, 0) ∉ φ '' crossBox → ∃ j τ, b j (τ, 0) = b' i (s, 0) ∧
      ∀ t, |t| ≤ 1 / 4 → g' i (s, t) = g j (τ, t))
    (hbox : ∀ i s, ∀ q ∈ crossBox, φ q = b' i (s, 0) →
      ∀ t, |t| ≤ 1 / 4 → g' i (s, t) = φ !₂[q 0, q 1, t / 4]) :
    ∀ i, ∃ ε : ℝ, ε ≠ 0 ∧ ∀ s, ∃ (φ' : EuclideanSpace ℝ (Fin 3) → S × ℝ)
      (σ σ' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (I.prod 𝓘(ℝ, ℝ)) ∞ φ' (σ (s, 0)) ∧
      (Manifold.Orientation.euclidean 3).PreservesAt (thickenedOrientation o) φ' (σ (s, 0)) ∧
      DifferentiableAt ℝ σ (s, 0) ∧ DifferentiableAt ℝ σ' (s, 0) ∧ σ' (s, 0) = σ (s, 0) ∧
      b' i =ᶠ[𝓝 (s, 0)] (fun q => φ' (σ q)) ∧ g' i =ᶠ[𝓝 (s, 0)] (fun q => φ' (σ' q)) ∧
      0 ≤ ε * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![fderiv ℝ σ (s, 0) (1, 0), fderiv ℝ σ (s, 0) (0, 1), fderiv ℝ σ' (s, 0) (0, 1)] := by
  intro i
  have hX : IsCrossing (thickenedOrientation o) φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ :=
    ⟨hφ, hb, hc₁, hc₂, he₁, he₂, hover, hunder, hinter⟩
  have hE : Module.finrank ℝ E = 2 := by
    have h3 := hφ.finrank_eq
    rw [Module.finrank_prod, Module.finrank_self] at h3
    omega
  have hΩ : c₁ * e₁ ≠ 0 := mul_ne_zero hc₁ (fun h0 => by simp [h0] at he₁)
  have hsign : ∀ s, ∃ κ, IsSideSign φ b (b' i) (c₁ * e₁) κ s := by
    intro s
    rcases hlocal i s with ⟨i₀, a, w, e, hw, he, hloc⟩ | ⟨d, d', θ, e, hd, he, hθ, hθ', hbx, hloc⟩
    · exact ⟨_, isSideSign_of_old hw he hΩ hloc⟩
    · exact ⟨_, isSideSign_of_strip hd he hθ hθ' hbx hloc⟩
  obtain ⟨κ, hκ0, hκ⟩ := exists_forall_isSideSign hX hside hsign
  refine ⟨κ, hκ0, fun s => ?_⟩
  rcases hlocal i s with ⟨i₀, a, w, e, hw, he, hloc⟩ | ⟨d, d', θ, e, hd, he, hθ, hθ', hbx, hloc⟩
  · have hpos : 0 < κ * (w * e * (c₁ * e₁)) :=
      IsSideSign.mul_pos hX hside (hκ s) (isSideSign_of_old hw he hΩ hloc)
    rcases exists_lift_of_old hX hside hg.2.1 hout hgo hgu hC hcore hoff hbox he hloc hpos with
      hdeg | ⟨σ, σ', h1, h2, h3, h4, h5, h6⟩
    · have hmf := mfderiv_transversal_eq_smul (J := I.prod 𝓘(ℝ, ℝ))
        ((hb'.1 i).mdifferentiableAt (by simp)) ((hg'.1 i).mdifferentiableAt (by simp)) hdeg
      obtain ⟨φ', σ, σ', c1, c2, c3, c4, c5, c6, c7, c8⟩ := KRel.exists_lift_det_eq_zero hE o
        (hb'.1 i).contMDiffAt (hg'.1 i).contMDiffAt (hb'.2.2.2.2 i s 0 (by simp)) (hcore' i s)
        (α := 0) (β := e) (by
          rw [zero_smul, zero_add]
          exact hmf)
      exact ⟨φ', σ, σ', c1, c2, c3, c4, c5, c6, c7, by rw [c8, mul_zero]⟩
    · exact ⟨φ, σ, σ', hφ.1.contMDiffAt, hφ.2.1 _, h1, h2, h3, h4, h5, h6⟩
  · have hpos : 0 < κ * (deriv θ s * e) :=
      IsSideSign.mul_pos hX hside (hκ s) (isSideSign_of_strip hd he hθ hθ' hbx hloc)
    obtain ⟨σ, σ', h1, h2, h3, h4, h5, h6⟩ :=
      exists_lift_of_strip hX hg.2.1 hgo hgu hoff hbox hd hθ hbx hloc hpos
    exact ⟨φ, σ, σ', hφ.1.contMDiffAt, hφ.2.1 _, h1, h2, h3, h4, h5, h6⟩

end Surface

end Skein.Bridge
