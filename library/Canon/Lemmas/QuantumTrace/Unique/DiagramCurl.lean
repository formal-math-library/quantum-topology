/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.DiagramSplice
import Canon.Lemmas.QuantumTrace.Unique.AngleBand
import Canon.Lemmas.Skein.Wall.CurlShadow
import Canon.Lemmas.Skein.Wall.AffineGerm

/-!
# A curl added to a diagram

Let `κ` be a chart along a window of a curve of a diagram (`Skein.IsWindowChart`): `κ (u, 0)` is
the point of the curve at the time `s₀ + ℓ u`, and the diagram enters the image of the rectangle
of the chart only along this window.  Then the curve can be replaced along the window by the
image under `κ` of the shadow of the explicit curl (`Canon/Lemmas/Skein/Wall/CurlModel.lean`):
the new curves form a diagram again, with one more crossing.  On a closed curve the change is
made with the period `1`.

## Main definitions and results

* `Skein.curlPlane ε`: the plane curve `u ↦ (curlFst u, ε curlSnd u)`.
* `Skein.injective_fderiv_of_planeJac_ne_zero`: a map of the plane to the plane of barycentric
  coordinates with a nonzero Jacobian is an immersion.
* `Skein.IsWindowChart.exists_curl`: the diagram with a curl added in a window chart.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Skein

/-- The shadow of the curl with the sense `ε`, in the coordinates of a window chart:
`u ↦ (curlFst u, ε * curlSnd u)`. -/
def curlPlane (ε u : ℝ) : ℝ × ℝ :=
  (KRel.curlFst u, ε * KRel.curlSnd u)

section CurlPlane

variable {ε u u' : ℝ}

/-- Off the curl the plane curve is the first axis. -/
theorem curlPlane_of_le_abs (h : 3 / 4 ≤ |u|) : curlPlane ε u = (u, 0) := by
  unfold curlPlane
  rw [KRel.curlFst_of_le_abs h, KRel.curlSnd_of_le_abs h, mul_zero]

/-- The plane curve of the curl is smooth. -/
theorem contDiff_curlPlane (ε : ℝ) : ContDiff ℝ ∞ (curlPlane ε) :=
  KRel.contDiff_curlFst.prodMk (contDiff_const.mul KRel.contDiff_curlSnd)

/-- The velocity of the plane curve. -/
theorem hasDerivAt_curlPlane (ε u : ℝ) :
    HasDerivAt (curlPlane ε) (deriv KRel.curlFst u, ε * deriv KRel.curlSnd u) u :=
  (KRel.contDiff_curlFst.differentiable (by simp) u).hasDerivAt.prodMk
    ((KRel.contDiff_curlSnd.differentiable (by simp) u).hasDerivAt.const_mul ε)

/-- The velocity of the plane curve does not vanish. -/
theorem deriv_curlPlane_ne_zero (hε : |ε| = 1) (u : ℝ) :
    (deriv KRel.curlFst u, ε * deriv KRel.curlSnd u) ≠ (0 : ℝ × ℝ) := by
  intro hv
  have hε0 : ε ≠ 0 := by
    rintro rfl
    simp at hε
  have h2 : deriv KRel.curlFst u = 0 := congrArg Prod.fst hv
  have h3 : ε * deriv KRel.curlSnd u = 0 := congrArg Prod.snd hv
  rcases KRel.deriv_curlFst_ne_zero_or_deriv_curlSnd_ne_zero u with h4 | h4
  · exact h4 h2
  · exact h4 ((mul_eq_zero.1 h3).resolve_left hε0)

/-- For `|u| ≤ 2` the plane curve stays in the rectangle `[-2, 2] × [-1, 1]`. -/
theorem curlPlane_mem (hε : |ε| = 1) (h : |u| ≤ 2) :
    |(curlPlane ε u).1| ≤ 2 ∧ |(curlPlane ε u).2| ≤ 1 := by
  constructor
  · exact KRel.abs_curlFst_le h
  · show |ε * KRel.curlSnd u| ≤ 1
    rw [abs_mul, hε, one_mul]
    exact KRel.abs_curlSnd_le _

/-- Two parameters with the same point of the plane curve are equal, or they are the two
parameters of the double point. -/
theorem eq_or_of_curlPlane_eq (hε : |ε| = 1) (h : curlPlane ε u = curlPlane ε u') :
    u = u' ∨ (u ^ 2 = 3 / 16 ∧ u' = -u) := by
  have hε0 : ε ≠ 0 := by
    rintro rfl
    simp at hε
  exact KRel.eq_or_of_curlFst_eq_of_curlSnd_eq (congrArg Prod.fst h)
    (mul_left_cancel₀ hε0 (congrArg Prod.snd h))

/-- The double point of the plane curve. -/
theorem curlPlane_of_sq_eq (ε : ℝ) (h : u ^ 2 = 3 / 16) : curlPlane ε u = (0, ε * (√3 / 4)) := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : (u + √3 / 4) * (u - √3 / 4) = 0 := by nlinarith
  unfold curlPlane
  rcases mul_eq_zero.1 h4 with h5 | h5
  · have h6 : u = -(√3 / 4) := by linarith
    rw [h6, KRel.curlFst_neg_sqrt_three_div_four, KRel.curlSnd_neg_sqrt_three_div_four]
  · have h6 : u = √3 / 4 := by linarith
    rw [h6, KRel.curlFst_sqrt_three_div_four, KRel.curlSnd_sqrt_three_div_four]

/-- The two velocities of the plane curve at its double point are independent. -/
theorem det_deriv_curlPlane_ne_zero (hε : |ε| = 1) (h : u ^ 2 = 3 / 16) :
    deriv KRel.curlFst u * (ε * deriv KRel.curlSnd (-u)) -
      ε * deriv KRel.curlSnd u * deriv KRel.curlFst (-u) ≠ 0 := by
  have hε0 : ε ≠ 0 := by
    rintro rfl
    simp at hε
  have h' : (-u) ^ 2 = 3 / 16 := by rw [neg_sq, h]
  rw [KRel.deriv_curlFst_of_sq_eq h, KRel.deriv_curlFst_of_sq_eq h']
  rcases lt_trichotomy u 0 with h4 | h4 | h4
  · rw [KRel.deriv_curlSnd_of_sq_eq_of_neg h h4,
      KRel.deriv_curlSnd_of_sq_eq_of_pos h' (by linarith)]
    intro h5
    exact hε0 (by linarith)
  · rw [h4] at h
    norm_num at h
  · rw [KRel.deriv_curlSnd_of_sq_eq_of_pos h h4,
      KRel.deriv_curlSnd_of_sq_eq_of_neg h' (by linarith)]
    intro h5
    exact hε0 (by linarith)

end CurlPlane

/-- A map of the plane to the plane of barycentric coordinates with a nonzero Jacobian at a
point has an injective differential there. -/
theorem injective_fderiv_of_planeJac_ne_zero {κ : ℝ × ℝ → Fin 3 → ℝ} {q : ℝ × ℝ}
    (h : planeJac κ q ≠ 0) : Function.Injective (fderiv ℝ κ q) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv' : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have e : fderiv ℝ κ q v = v.1 • fderiv ℝ κ q (1, 0) + v.2 • fderiv ℝ κ q (0, 1) := by
    conv_lhs => rw [hv']
    rw [map_add, map_smul, map_smul]
  rw [e] at hv
  have h1 : v.1 * fderiv ℝ κ q (1, 0) 1 + v.2 * fderiv ℝ κ q (0, 1) 1 = 0 := by
    simpa using congrFun hv 1
  have h2 : v.1 * fderiv ℝ κ q (1, 0) 2 + v.2 * fderiv ℝ κ q (0, 1) 2 = 0 := by
    simpa using congrFun hv 2
  unfold planeJac at h
  have h3 : v.1 * (fderiv ℝ κ q (1, 0) 1 * fderiv ℝ κ q (0, 1) 2 -
      fderiv ℝ κ q (1, 0) 2 * fderiv ℝ κ q (0, 1) 1) = 0 := by
    linear_combination fderiv ℝ κ q (0, 1) 2 * h1 - fderiv ℝ κ q (0, 1) 1 * h2
  have h4 : v.2 * (fderiv ℝ κ q (1, 0) 1 * fderiv ℝ κ q (0, 1) 2 -
      fderiv ℝ κ q (1, 0) 2 * fderiv ℝ κ q (0, 1) 1) = 0 := by
    linear_combination fderiv ℝ κ q (1, 0) 1 * h2 - fderiv ℝ κ q (1, 0) 2 * h1
  exact Prod.ext ((mul_eq_zero.1 h3).resolve_right h) ((mul_eq_zero.1 h4).resolve_right h)

/-- The images of two vectors of the plane with nonzero determinant under an injective linear
map are linearly independent. -/
private theorem linearIndependent_map_pair {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : ℝ × ℝ →L[ℝ] V) (hL : Function.Injective L) {v v' : ℝ × ℝ}
    (hdet : v.1 * v'.2 - v.2 * v'.1 ≠ 0) : LinearIndependent ℝ ![L v, L v'] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h0 : a • v + b • v' = 0 := by
    apply hL
    rw [map_add, map_smul, map_smul, map_zero]
    exact hab
  have h1 : a * v.1 + b * v'.1 = 0 := by simpa using congrArg Prod.fst h0
  have h2 : a * v.2 + b * v'.2 = 0 := by simpa using congrArg Prod.snd h0
  constructor
  · have h3 : a * (v.1 * v'.2 - v.2 * v'.1) = 0 := by linear_combination v'.2 * h1 - v'.1 * h2
    exact (mul_eq_zero.1 h3).resolve_right hdet
  · have h3 : b * (v.1 * v'.2 - v.2 * v'.1) = 0 := by linear_combination v.1 * h2 - v.2 * h1
    exact (mul_eq_zero.1 h3).resolve_right hdet

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {n m : ℕ}
  {lam : Surface.IdealTriangulation S F E} {g : Fin n → F} {y : Fin n → ℝ → Fin 3 → ℝ}
  {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}

/-- **A curl added to a diagram.**  Let `κ` be a chart along a window of the curve `k₀` of a
diagram, about the time `s₀` and of the scale `ℓ`.  Then there is a diagram with the same
curves, except that the curve `k₀` follows, at the times `s₀ + ℓ u`, `|u| ≤ 3`, the image under
`κ` of the shadow `(curlFst u, ε curlSnd u)` of the curl; it is unchanged near the times which
are not points of the inner window `|u| ≤ 2`. -/
theorem IsWindowChart.exists_curl (hd : IsTangleDiagram lam g y f x) {κ : ℝ × ℝ → Fin 3 → ℝ}
    {k₀ : Fin n ⊕ Fin m} {s₀ ℓ : ℝ} (hκ : IsWindowChart y x κ k₀ s₀ ℓ) {ε : ℝ}
    (hε' : ε = 1 ∨ ε = -1) :
    ∃ (y' : Fin n → ℝ → Fin 3 → ℝ) (x' : Fin m → ℝ → Fin 3 → ℝ),
      IsTangleDiagram lam g y' f x' ∧
      (∀ k, k ≠ k₀ → diagramCurve y' x' k = diagramCurve y x k) ∧
      (∀ τ, (¬∃ s' ∈ Icc (s₀ - 2 * ℓ) (s₀ + 2 * ℓ), KRel.SameParam k₀ k₀ τ s') →
        diagramCurve y' x' k₀ =ᶠ[𝓝 τ] diagramCurve y x k₀) ∧
      ∀ u ∈ Icc (-3 : ℝ) 3, diagramCurve y' x' k₀ (s₀ + ℓ * u) =
        κ (KRel.curlFst u, ε * KRel.curlSnd u) := by
  classical
  have hε : |ε| = 1 := by
    rcases hε' with rfl | rfl <;> simp
  have hℓ := hκ.pos_scale
  have hℓ8 : 8 * ℓ < 1 := by linarith [hκ.window.1, hκ.window.2]
  -- the change of the curve along the window
  set Δ : ℝ → Fin 3 → ℝ := fun τ => κ (curlPlane ε ((τ - s₀) / ℓ)) - κ ((τ - s₀) / ℓ, 0) with hΔ
  have hΔsm : ContDiff ℝ ∞ Δ :=
    (hκ.contDiff.comp ((contDiff_curlPlane ε).comp
      ((contDiff_id.sub contDiff_const).div_const ℓ))).sub
      (hκ.contDiff.comp (((contDiff_id.sub contDiff_const).div_const ℓ).prodMk contDiff_const))
  have hΔ0 : ∀ τ, ℓ ≤ |τ - s₀| → Δ τ = 0 := by
    intro τ hτ
    have h2 : 3 / 4 ≤ |(τ - s₀) / ℓ| := by
      rw [abs_div, abs_of_pos hℓ, le_div_iff₀ hℓ]
      linarith
    show κ (curlPlane ε ((τ - s₀) / ℓ)) - κ ((τ - s₀) / ℓ, 0) = 0
    rw [curlPlane_of_le_abs h2, sub_self]
  -- the same change with the period `1`
  obtain ⟨D, hD, hDper, hDeq⟩ := KRel.exists_periodic_one_eq_window
    (D₀ := fun q : ℝ × ℝ => Δ q.1) (s₀ := s₀) (r := ℓ) (hΔsm.comp contDiff_fst) (by linarith)
    (fun s _ hs => hΔ0 s hs)
  set B : ℝ → Fin 3 → ℝ := fun τ => D (τ, 0) with hB
  have hBsm : ContDiff ℝ ∞ B := hD.comp (contDiff_id.prodMk contDiff_const)
  have hBper : Function.Periodic B 1 := fun τ => hDper τ 0
  have hBeq : ∀ τ, |τ - s₀| ≤ 1 / 2 → B τ = Δ τ := fun τ hτ => hDeq τ 0 hτ
  have hBz : ∀ (z : ℤ) (s : ℝ), B s = B (s - z) := fun z s => by
    have := hBper.sub_int_mul_eq z (x := s)
    simpa using this.symm
  have hB0 : ∀ τ, (∀ z : ℤ, ℓ < |τ - z - s₀|) → ∀ᶠ s in 𝓝 τ, B s = 0 := by
    intro τ hτ
    have hmem : τ ∈ {s : ℝ | ∃ z : ℤ, |s - z - s₀| ≤ ℓ}ᶜ := fun ⟨z, hz⟩ =>
      absurd hz (not_le.2 (hτ z))
    filter_upwards [(KRel.isClosed_setOf_exists_int_abs_sub_le s₀ ℓ).isOpen_compl.mem_nhds hmem]
      with s hs
    have h1 : |s - round (s - s₀) - s₀| ≤ 1 / 2 := by
      have e : s - round (s - s₀) - s₀ = s - s₀ - round (s - s₀) := by ring
      rw [e]
      exact abs_sub_round _
    rw [hBz (round (s - s₀)) s, hBeq _ h1]
    refine hΔ0 _ ?_
    by_contra hc
    exact hs ⟨round (s - s₀), (not_le.1 hc).le⟩
  -- the new curves
  set y' : Fin n → ℝ → Fin 3 → ℝ := fun i τ =>
    y i τ + if Sum.inl i = k₀ then B τ else 0 with hy'
  set x' : Fin m → ℝ → Fin 3 → ℝ := fun j τ =>
    x j τ + if Sum.inr j = k₀ then Δ τ else 0 with hx'
  have hne : ∀ k, k ≠ k₀ → diagramCurve y' x' k = diagramCurve y x k := by
    rintro (i | j) hk
    · funext τ
      show y i τ + (if Sum.inl i = k₀ then B τ else 0) = y i τ
      rw [if_neg hk, add_zero]
    · funext τ
      show x j τ + (if Sum.inr j = k₀ then Δ τ else 0) = x j τ
      rw [if_neg hk, add_zero]
  -- the new curve `k₀` along the translates of the window
  have hform : ∀ z : ℤ, (k₀.isRight = true → z = 0) → ∀ s, |s - z - s₀| ≤ 4 * ℓ →
      diagramCurve y' x' k₀ s = κ (curlPlane ε ((s - z - s₀) / ℓ)) := by
    intro z hz s hs
    have hu : (s - z - s₀) / ℓ ∈ Icc (-4 : ℝ) 4 := by
      rw [abs_le] at hs
      exact ⟨by rw [le_div_iff₀ hℓ]; linarith, by rw [div_le_iff₀ hℓ]; linarith⟩
    have e : s₀ + ℓ * ((s - z - s₀) / ℓ) = s - z := by
      field_simp
      ring
    have hax := hκ.axis _ hu
    rw [e] at hax
    rcases k₀ with i | j
    · show y i s + (if Sum.inl i = Sum.inl i then B s else 0) = _
      have hp : Function.Periodic (y i) 1 := (hd.isFaceLoop i).periodic
      have hyz : y i (s - z) = y i s := by
        have := hp.sub_int_mul_eq z (x := s)
        simpa using this
      rw [if_pos rfl, hBz z s, hBeq (s - z) (hs.trans (by linarith)), ← hyz]
      show y i (s - z) + (κ (curlPlane ε ((s - z - s₀) / ℓ)) - κ ((s - z - s₀) / ℓ, 0)) = _
      rw [hax]
      show y i (s - z) + (κ (curlPlane ε ((s - z - s₀) / ℓ)) - y i (s - z)) = _
      abel
    · have hz0 : z = 0 := hz rfl
      subst hz0
      simp only [Int.cast_zero, sub_zero] at hax hs ⊢
      show x j s + (if Sum.inr j = Sum.inr j then Δ s else 0) = _
      rw [if_pos rfl]
      show x j s + (κ (curlPlane ε ((s - s₀) / ℓ)) - κ ((s - s₀) / ℓ, 0)) = _
      rw [hax]
      show x j s + (κ (curlPlane ε ((s - s₀) / ℓ)) - x j s) = _
      abel
  -- near the other times it is unchanged
  have hoffform : ∀ τ, (∀ z : ℤ, (k₀.isRight = true → z = 0) → 2 * ℓ < |τ - z - s₀|) →
      diagramCurve y' x' k₀ =ᶠ[𝓝 τ] diagramCurve y x k₀ := by
    intro τ hτ
    rcases k₀ with i | j
    · filter_upwards [hB0 τ fun z => lt_trans (by linarith) (hτ z (by simp))] with s hs
      show y i s + (if Sum.inl i = Sum.inl i then B s else 0) = y i s
      rw [if_pos rfl, hs, add_zero]
    · have h2 := hτ 0 fun _ => rfl
      simp only [Int.cast_zero, sub_zero] at h2
      have hopen : IsOpen {s : ℝ | ℓ < |s - s₀|} :=
        isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
      filter_upwards [hopen.mem_nhds (show ℓ < |τ - s₀| by linarith)] with s hs
      show x j s + (if Sum.inr j = Sum.inr j then Δ s else 0) = x j s
      rw [if_pos rfl, hΔ0 s (le_of_lt hs), add_zero]
  -- the parameter of the chart and the points of the plane curve along the inner window
  have hu2 : ∀ (z : ℤ) (τ : ℝ), |τ - z - s₀| ≤ 2 * ℓ → |(τ - z - s₀) / ℓ| ≤ 2 := by
    intro z τ h
    rw [abs_div, abs_of_pos hℓ, div_le_iff₀ hℓ]
    exact h
  have hPrect : ∀ u : ℝ, |u| ≤ 2 →
      (curlPlane ε u).1 ∈ Icc (-4 : ℝ) 4 ∧ (curlPlane ε u).2 ∈ Icc (-3 : ℝ) 3 := by
    intro u hu
    obtain ⟨h1, h2⟩ := curlPlane_mem hε hu
    rw [abs_le] at h1 h2
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  have hPmem : ∀ u : ℝ, |u| ≤ 2 → curlPlane ε u ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-3 : ℝ) 3 :=
    fun u hu => ⟨(hPrect u hu).1, (hPrect u hu).2⟩
  have himm : ∀ u : ℝ, |u| ≤ 2 → Function.Injective (fderiv ℝ κ (curlPlane ε u)) := fun u hu =>
    injective_fderiv_of_planeJac_ne_zero
      (hκ.jac_pos _ (hPrect u hu).1 _ (hPrect u hu).2).ne'
  -- the velocity of the new curve along the inner window
  have hder : ∀ z : ℤ, (k₀.isRight = true → z = 0) → ∀ τ, |τ - z - s₀| ≤ 2 * ℓ →
      HasDerivAt (diagramCurve y' x' k₀) (fderiv ℝ κ (curlPlane ε ((τ - z - s₀) / ℓ))
        ((1 / ℓ) • (deriv KRel.curlFst ((τ - z - s₀) / ℓ),
          ε * deriv KRel.curlSnd ((τ - z - s₀) / ℓ)))) τ := by
    intro z hz τ hτ
    have hev : diagramCurve y' x' k₀ =ᶠ[𝓝 τ] fun s => κ (curlPlane ε ((s - z - s₀) / ℓ)) := by
      have hopen : IsOpen {s : ℝ | |s - z - s₀| < 4 * ℓ} :=
        isOpen_lt (continuous_abs.comp
          ((continuous_id.sub continuous_const).sub continuous_const)) continuous_const
      filter_upwards [hopen.mem_nhds (show |τ - z - s₀| < 4 * ℓ by linarith)] with s hs
      exact hform z hz s (le_of_lt hs)
    have hu : HasDerivAt (fun s : ℝ => (s - z - s₀) / ℓ) (1 / ℓ) τ := by
      simpa using (((hasDerivAt_id τ).sub_const (z : ℝ)).sub_const s₀).div_const ℓ
    have hP := (hasDerivAt_curlPlane ε ((τ - z - s₀) / ℓ)).scomp τ hu
    exact ((hκ.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt τ
      hP).congr_of_eventuallyEq hev
  have hvne : ∀ u : ℝ, (1 / ℓ) • (deriv KRel.curlFst u, ε * deriv KRel.curlSnd u) ≠
      (0 : ℝ × ℝ) := fun u =>
    smul_ne_zero (one_div_pos.2 hℓ).ne' (deriv_curlPlane_ne_zero hε u)
  -- sums, signs and regularity of the new curve along the inner window
  have hwsum : ∀ z : ℤ, (k₀.isRight = true → z = 0) → ∀ τ, |τ - z - s₀| ≤ 2 * ℓ →
      diagramCurve y' x' k₀ τ 0 + diagramCurve y' x' k₀ τ 1 + diagramCurve y' x' k₀ τ 2 = 1 := by
    intro z hz τ hτ
    rw [hform z hz τ (hτ.trans (by linarith))]
    exact hκ.sum_eq _ (hPrect _ (hu2 z τ hτ)).1 _ (hPrect _ (hu2 z τ hτ)).2
  have hwpos : ∀ z : ℤ, (k₀.isRight = true → z = 0) → ∀ τ, |τ - z - s₀| ≤ 2 * ℓ →
      ∀ i, 0 < diagramCurve y' x' k₀ τ i := by
    intro z hz τ hτ i
    rw [hform z hz τ (hτ.trans (by linarith))]
    exact hκ.pos _ (hPrect _ (hu2 z τ hτ)).1 _ (hPrect _ (hu2 z τ hτ)).2 i
  have hwreg : ∀ z : ℤ, (k₀.isRight = true → z = 0) → ∀ τ, |τ - z - s₀| ≤ 2 * ℓ →
      ∃ i, deriv (fun s => diagramCurve y' x' k₀ s i) τ ≠ 0 := by
    intro z hz τ hτ
    have h2 := hder z hz τ hτ
    have h3 : fderiv ℝ κ (curlPlane ε ((τ - z - s₀) / ℓ))
        ((1 / ℓ) • (deriv KRel.curlFst ((τ - z - s₀) / ℓ),
          ε * deriv KRel.curlSnd ((τ - z - s₀) / ℓ))) ≠ 0 := fun h4 =>
      hvne _ (himm _ (hu2 z τ hτ) (h4.trans (map_zero _).symm))
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h3
    exact ⟨i, by rw [((hasDerivAt_pi.1 h2) i).deriv]; exact hi⟩
  -- the times of the inner window among the times of the curve
  set W : Set ℝ := {τ | τ ∈ diagramDom n m k₀ ∧
    ∃ z : ℤ, (k₀.isRight = true → z = 0) ∧ |τ - z - s₀| ≤ 2 * ℓ} with hW
  have hinjW : ∀ τ ∈ diagramDom n m k₀, ∀ τ' ∈ diagramDom n m k₀, ∀ z z' : ℤ,
      (k₀.isRight = true → z = 0) → (k₀.isRight = true → z' = 0) →
      (τ - z - s₀) / ℓ = (τ' - z' - s₀) / ℓ → τ = τ' := by
    intro τ hτ τ' hτ' z z' hz hz' he
    have h2 : τ - z - s₀ = τ' - z' - s₀ := (div_left_inj' hℓ.ne').1 he
    rcases k₀ with i | j
    · have h3 : ((z - z' : ℤ) : ℝ) = τ - τ' := by
        push_cast
        linarith
      have h4 : |((z - z' : ℤ) : ℝ)| < 1 := by
        rw [h3, abs_lt]
        exact ⟨by linarith [hτ.1, hτ'.2], by linarith [hτ.2, hτ'.1]⟩
      have h5 : z - z' = 0 := by
        rw [← Int.cast_abs] at h4
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
      rw [h5] at h3
      simp only [Int.cast_zero] at h3
      linarith
    · rw [hz rfl, hz' rfl] at h2
      linarith
  refine ⟨y', x', ?_, hne, fun τ hτ => ?_, fun u hu => ?_⟩
  · refine hd.of_splice (y' := y') (x' := x') (fun i => ?_) (fun j => ?_) (fun j b => ?_) k₀
      (W := W) (U := κ '' {p : ℝ × ℝ | |p.1| ≤ 2 ∧ |p.2| ≤ 1}) ?_ ?_ ?_ ?_ ?_ ?_
    · -- the closed curves
      by_cases hi : Sum.inl i = k₀
      · subst hi
        refine (hd.isFaceLoop i).of_eventuallyEq_or (fun i' => ?_) (fun τ => ?_) (fun τ => ?_)
        · have h2 : (fun τ => y' i τ i') = fun τ => y i τ i' + B τ i' := by
            funext τ
            show (y i τ + if Sum.inl i = Sum.inl i then B τ else 0) i' = _
            rw [if_pos rfl]
            rfl
          rw [h2]
          exact ((hd.isFaceLoop i).contDiff i').add (contDiff_pi.1 hBsm i')
        · show y i (τ + 1) + (if Sum.inl i = Sum.inl i then B (τ + 1) else 0) =
            y i τ + if Sum.inl i = Sum.inl i then B τ else 0
          rw [(hd.isFaceLoop i).periodic, hBper τ]
        · by_cases hτ : ∃ z : ℤ, |τ - z - s₀| ≤ 2 * ℓ
          · obtain ⟨z, hz⟩ := hτ
            exact Or.inr ⟨hwsum z (by simp) τ hz, hwpos z (by simp) τ hz,
              hwreg z (by simp) τ hz⟩
          · push Not at hτ
            exact Or.inl (hoffform τ fun z _ => hτ z)
      · have h2 : y' i = y i := by
          funext τ
          show y i τ + (if Sum.inl i = k₀ then B τ else 0) = y i τ
          rw [if_neg hi, add_zero]
        rw [h2]
        exact hd.isFaceLoop i
    · -- the strands
      by_cases hj : Sum.inr j = k₀
      · subst hj
        obtain ⟨hw0, hw1⟩ := hκ.window
        refine (hd.isFaceStrand j).of_eventuallyEq_or (fun i' => ?_) (fun τ => ?_)
        · have h2 : (fun τ => x' j τ i') = fun τ => x j τ i' + Δ τ i' := by
            funext τ
            show (x j τ + if Sum.inr j = Sum.inr j then Δ τ else 0) i' = _
            rw [if_pos rfl]
            rfl
          rw [h2]
          exact ((hd.isFaceStrand j).contDiff i').add (contDiff_pi.1 hΔsm i')
        · by_cases hτ : |τ - s₀| ≤ 2 * ℓ
          · have hτ' : |τ - ((0 : ℤ) : ℝ) - s₀| ≤ 2 * ℓ := by simpa using hτ
            rw [abs_le] at hτ
            exact Or.inr ⟨by linarith [hτ.1], by linarith [hτ.2], hwsum 0 (fun _ => rfl) τ hτ',
              hwpos 0 (fun _ => rfl) τ hτ', hwreg 0 (fun _ => rfl) τ hτ'⟩
          · refine Or.inl (hoffform τ fun z hz => ?_)
            rw [hz rfl]
            simpa using not_le.1 hτ
      · have h2 : x' j = x j := by
          funext τ
          show x j τ + (if Sum.inr j = k₀ then Δ τ else 0) = x j τ
          rw [if_neg hj, add_zero]
        rw [h2]
        exact hd.isFaceStrand j
    · -- the collars
      obtain ⟨k, t, c, δ, hc, hδ, hcol⟩ := hd.collar j b
      by_cases hj : Sum.inr j = k₀
      · subst hj
        obtain ⟨hw0, hw1⟩ := hκ.window
        refine ⟨k, t, c, min δ (min (s₀ - 4 * ℓ) (1 - (s₀ + 4 * ℓ))), hc,
          lt_min hδ (lt_min hw0 (sub_pos.2 hw1)), fun τ hτ hτb => ?_⟩
        have h2 : x' j τ = x j τ := by
          show x j τ + (if Sum.inr j = Sum.inr j then Δ τ else 0) = x j τ
          rw [if_pos rfl, hΔ0 τ ?_, add_zero]
          have h4 := hτb.trans (min_le_right _ _)
          have h5 : min (s₀ - 4 * ℓ) (1 - (s₀ + 4 * ℓ)) ≤ s₀ - 4 * ℓ := min_le_left _ _
          have h6 : min (s₀ - 4 * ℓ) (1 - (s₀ + 4 * ℓ)) ≤ 1 - (s₀ + 4 * ℓ) := min_le_right _ _
          rw [abs_le] at h4
          cases b
          · have : endParam false = 0 := rfl
            rw [this] at h4
            rw [abs_of_nonpos (by linarith)]
            linarith
          · have : endParam true = 1 := rfl
            rw [this] at h4
            rw [abs_of_nonneg (by linarith)]
            linarith
        rw [h2]
        exact hcol τ hτ (hτb.trans (min_le_left _ _))
      · refine ⟨k, t, c, δ, hc, hδ, fun τ hτ hτb => ?_⟩
        have h2 : x' j τ = x j τ := by
          show x j τ + (if Sum.inr j = k₀ then Δ τ else 0) = x j τ
          rw [if_neg hj, add_zero]
        rw [h2]
        exact hcol τ hτ hτb
    · -- off the window the curves are unchanged
      intro k τ hτ hk
      by_cases hkk : k = k₀
      · subst hkk
        refine hoffform τ fun z hz => ?_
        by_contra hc
        exact hk rfl ⟨hτ, z, hz, not_lt.1 hc⟩
      · rw [hne k hkk]
    · -- the diagram enters the rectangle only along the window
      rintro k τ hτ - ⟨p, hp, hpτ⟩
      obtain ⟨hp1, hp2⟩ := hp
      have hp1' : p.1 ∈ Icc (-4 : ℝ) 4 := by
        rw [abs_le] at hp1
        exact ⟨by linarith [hp1.1], by linarith [hp1.2]⟩
      have hp2' : p.2 ∈ Icc (-3 : ℝ) 3 := by
        rw [abs_le] at hp2
        exact ⟨by linarith [hp2.1], by linarith [hp2.2]⟩
      obtain ⟨-, hk, hpar⟩ := hκ.column k τ hτ p.1 hp1' p.2 hp2' hpτ.symm
      have hℓp : |ℓ * p.1| ≤ 2 * ℓ := by
        rw [abs_mul, abs_of_pos hℓ]
        nlinarith
      refine ⟨hk, hk ▸ hτ, ?_⟩
      rcases hpar with h1 | ⟨hleft, z, hz⟩
      · refine ⟨0, fun _ => rfl, ?_⟩
        have e : τ - ((0 : ℤ) : ℝ) - s₀ = ℓ * p.1 := by
          rw [h1]
          push_cast
          ring
        rw [e]
        exact hℓp
      · refine ⟨-z, fun hr => ?_, ?_⟩
        · rw [hk] at hleft
          rcases k₀ with i | j
          · simp at hr
          · simp at hleft
        · have e : τ - ((-z : ℤ) : ℝ) - s₀ = ℓ * p.1 := by
            push_cast
            linarith
          rw [e]
          exact hℓp
    · -- the new piece stays in the rectangle
      rintro τ ⟨-, z, hz, hτz⟩
      exact ⟨curlPlane ε ((τ - z - s₀) / ℓ), curlPlane_mem hε (hu2 z τ hτz),
        (hform z hz τ (hτz.trans (by linarith))).symm⟩
    · -- one double point
      refine (finite_singleton (κ (0, ε * (√3 / 4)))).subset ?_
      rintro Q ⟨τ, ⟨hτd, z, hz, hτz⟩, τ', ⟨hτd', z', hz', hτz'⟩, hne', hQ, hQ'⟩
      rw [hform z hz τ (hτz.trans (by linarith))] at hQ
      rw [hform z' hz' τ' (hτz'.trans (by linarith))] at hQ'
      have hPP := hκ.injOn (hPmem _ (hu2 z τ hτz)) (hPmem _ (hu2 z' τ' hτz')) (hQ.trans hQ'.symm)
      rcases eq_or_of_curlPlane_eq hε hPP with h2 | ⟨h2, -⟩
      · exact absurd (hinjW τ hτd τ' hτd' z z' hz hz' h2) hne'
      · rw [mem_singleton_iff, ← hQ, curlPlane_of_sq_eq ε h2]
    · -- independent velocities at the double point
      rintro τ ⟨hτd, z, hz, hτz⟩ τ' ⟨hτd', z', hz', hτz'⟩ hne' heq
      rw [hform z hz τ (hτz.trans (by linarith)),
        hform z' hz' τ' (hτz'.trans (by linarith))] at heq
      have hPP := hκ.injOn (hPmem _ (hu2 z τ hτz)) (hPmem _ (hu2 z' τ' hτz')) heq
      rcases eq_or_of_curlPlane_eq hε hPP with h2 | ⟨h2, h3⟩
      · exact absurd (hinjW τ hτd τ' hτd' z z' hz hz' h2) hne'
      · rw [(hder z hz τ hτz).deriv, (hder z' hz' τ' hτz').deriv, ← hPP, h3]
        refine linearIndependent_map_pair _ (himm _ (hu2 z τ hτz)) ?_
        have h4 := det_deriv_curlPlane_ne_zero hε h2
        have hℓ' : (1 / ℓ) ≠ 0 := (one_div_pos.2 hℓ).ne'
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        intro h5
        apply h4
        have h6 : (1 / ℓ) ^ 2 * (deriv KRel.curlFst ((τ - z - s₀) / ℓ) *
            (ε * deriv KRel.curlSnd (-((τ - z - s₀) / ℓ))) -
            ε * deriv KRel.curlSnd ((τ - z - s₀) / ℓ) *
              deriv KRel.curlFst (-((τ - z - s₀) / ℓ))) = 0 := by
          linear_combination h5
        exact (mul_eq_zero.1 h6).resolve_left (pow_ne_zero 2 hℓ')
    · -- no triple point
      rintro τ ⟨hτd, z, hz, hτz⟩ τ' ⟨hτd', z', hz', hτz'⟩ τ'' ⟨hτd'', z'', hz'', hτz''⟩ heq heq'
      rw [hform z hz τ (hτz.trans (by linarith)),
        hform z' hz' τ' (hτz'.trans (by linarith))] at heq
      rw [hform z' hz' τ' (hτz'.trans (by linarith)),
        hform z'' hz'' τ'' (hτz''.trans (by linarith))] at heq'
      have hPP := hκ.injOn (hPmem _ (hu2 z τ hτz)) (hPmem _ (hu2 z' τ' hτz')) heq
      have hPP' := hκ.injOn (hPmem _ (hu2 z' τ' hτz')) (hPmem _ (hu2 z'' τ'' hτz'')) heq'
      rcases eq_or_of_curlPlane_eq hε hPP with h2 | ⟨-, h3⟩
      · exact Or.inl (hinjW τ hτd τ' hτd' z z' hz hz' h2)
      · rcases eq_or_of_curlPlane_eq hε hPP' with h4 | ⟨-, h5⟩
        · exact Or.inr (Or.inl (hinjW τ' hτd' τ'' hτd'' z' z'' hz' hz'' h4))
        · refine Or.inr (Or.inr (hinjW τ hτd τ'' hτd'' z z'' hz hz'' ?_))
          rw [h5, h3, neg_neg]
  · -- near the times off the inner window the curve `k₀` is unchanged
    refine hoffform τ fun z hz => ?_
    by_contra hc
    rw [not_lt, abs_le] at hc
    refine hτ ⟨τ - z, ⟨by linarith [hc.1], by linarith [hc.2]⟩, rfl, ?_⟩
    by_cases hz0 : z = 0
    · left
      rw [hz0]
      simp
    · right
      refine ⟨?_, -z, by push_cast; ring⟩
      rcases k₀ with i | j
      · rfl
      · exact absurd (hz rfl) hz0
  · -- the curl
    have h2 : |s₀ + ℓ * u - ((0 : ℤ) : ℝ) - s₀| ≤ 4 * ℓ := by
      have e : s₀ + ℓ * u - ((0 : ℤ) : ℝ) - s₀ = ℓ * u := by
        push_cast
        ring
      rw [e, abs_mul, abs_of_pos hℓ]
      have : |u| ≤ 3 := abs_le.2 ⟨hu.1, hu.2⟩
      nlinarith
    rw [hform 0 (fun _ => rfl) _ h2]
    have e : (s₀ + ℓ * u - ((0 : ℤ) : ℝ) - s₀) / ℓ = u := by
      push_cast
      field_simp
      ring
    rw [e]
    rfl

end Skein
