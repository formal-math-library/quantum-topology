/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.StripShear
import Canon.Lemmas.Skein.Wall.WallBox

/-!
# The shear in the windows at a wall

Let the bands of a boundary tangle meet the wall over a curve `W` only in finitely many windows
of their lengthwise variable, and let the parameters of a window whose points lie over `W` form
the graph `s = τ t` of a function of the transverse variable, the trace `t ↦ b (τ t, t)` being a
vertical segment run through upwards (`Skein.KRel.IsWallWindows`).  A shear of each window
(`Skein.IsTangleParam.shear`) makes the trace the transversal at the centre of the window, and
the parametrisation is then in vertical position at the wall (`Skein.KRel.IsWallVertical`).

## Main results

* `Skein.KRel.exists_windowShear`: one shear of a strip for finitely many windows, pairwise
  disjoint modulo `1`.
* `Skein.KRel.isVerticalCrossing_shear`: the sheared band crosses the wall vertically where
  the trace has become a transversal.
* `Skein.KRel.exists_isWallVertical_of_traces`: vertical position from straightened traces.
* `Skein.KRel.exists_isWallVertical_of_isWallWindows`: the same, for windows at the wall.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-! ### One shear for finitely many windows -/

/-- **Simultaneous shear of finitely many windows.**  There is a constant `κ > 0` such that,
for finitely many windows `|s - s₀ x| ≤ δ x`, `x ∈ A`, pairwise disjoint modulo `1`, and smooth
functions `g x` with `|g x| < κ δ x` on `[-1, 1]`, there is a smooth function `D` of the strip
with `D (s, t) = s + g x t` for `|s - s₀ x| ≤ δ x / 2` and `D (s, t) = s` outside the open
windows (modulo `1`), which moves by `1` as `s` moves by `1`, increases with `s` for `t` in
`[-1, 1]`, and maps each window into itself. -/
theorem exists_windowShear : ∃ κ : ℝ, 0 < κ ∧ ∀ {Ξ : Type*} (A : Finset Ξ) (s₀ δ : Ξ → ℝ)
    (g : Ξ → ℝ → ℝ), (∀ x, 0 < δ x ∧ δ x < 1 / 2) →
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ z : ℤ, δ x + δ y < |s₀ x - s₀ y - z|) →
    (∀ x, ContDiff ℝ ∞ (g x)) → (∀ x, ∀ t ∈ Icc (-1 : ℝ) 1, |g x t| < κ * δ x) →
    ∃ D : ℝ × ℝ → ℝ, ContDiff ℝ ∞ D ∧ (∀ s t, D (s + 1, t) = D (s, t) + 1) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, ∀ s, 0 < deriv (fun s' => D (s', t)) s) ∧
      (∀ x ∈ A, ∀ s t, |s - s₀ x| ≤ δ x / 2 → D (s, t) = s + g x t) ∧
      (∀ s t, (∀ x ∈ A, ∀ z : ℤ, δ x ≤ |s - s₀ x - z|) → D (s, t) = s) ∧
      ∀ x ∈ A, ∀ s, ∀ t ∈ Icc (-1 : ℝ) 1, (|s - s₀ x| < δ x ↔ |D (s, t) - s₀ x| < δ x) := by
  obtain ⟨M, hM0, hwin⟩ := exists_periodic_window
  refine ⟨1 / M, one_div_pos.2 hM0, ?_⟩
  intro Ξ A s₀ δ g hδ hdisj hg hgκ
  have hex := fun x => hwin (s₀ x) (hδ x).1 (hδ x).2
  choose P hP hPper hP1 hP0 hP' hP'0 using hex
  -- a point of a window is far from the other windows
  have hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ (s : ℝ) (z : ℤ), |s - s₀ x - z| ≤ δ x →
      ∀ z' : ℤ, δ y < |s - s₀ y - z'| := by
    intro x hx y hy hxy s z hs z'
    have h1 := hdisj x hx y hy hxy (z' - z)
    have h2 : s₀ x - s₀ y - ((z' - z : ℤ) : ℝ) = (s - s₀ y - z') - (s - s₀ x - z) := by
      push_cast
      ring
    rw [h2] at h1
    have h3 := abs_sub (s - s₀ y - z') (s - s₀ x - z)
    linarith
  -- the shear
  let D : ℝ × ℝ → ℝ := fun p => p.1 + ∑ x ∈ A, P x p.1 * g x p.2
  have hD : ContDiff ℝ ∞ D :=
    contDiff_fst.add (ContDiff.sum fun x _ =>
      ((hP x).comp contDiff_fst).mul ((hg x).comp contDiff_snd))
  have hDper : ∀ s t, D (s + 1, t) = D (s, t) + 1 := fun s t => by
    show s + 1 + ∑ x ∈ A, P x (s + 1) * g x t = s + ∑ x ∈ A, P x s * g x t + 1
    simp only [hPper]
    ring
  have hDout : ∀ s t, (∀ x ∈ A, ∀ z : ℤ, δ x ≤ |s - s₀ x - z|) → D (s, t) = s := by
    intro s t h
    show s + ∑ x ∈ A, P x s * g x t = s
    rw [Finset.sum_eq_zero fun x hx => by rw [hP0 x s (h x hx), zero_mul], add_zero]
  have hDin : ∀ x ∈ A, ∀ (s : ℝ) (z : ℤ), |s - s₀ x - z| ≤ δ x → ∀ t,
      D (s, t) = s + P x s * g x t := by
    intro x hx s z hs t
    show s + ∑ y ∈ A, P y s * g y t = s + P x s * g x t
    rw [Finset.sum_eq_single_of_mem x hx fun y hy hyx => by
      rw [hP0 y s fun z' => (hsep x hx y hy (Ne.symm hyx) s z hs z').le, zero_mul]]
  have hDpos : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s, 0 < deriv (fun s' => D (s', t)) s := by
    intro t ht s
    have hd : HasDerivAt (fun s' => D (s', t)) (1 + ∑ x ∈ A, deriv (P x) s * g x t) s :=
      (hasDerivAt_id' s).add (HasDerivAt.fun_sum fun x _ =>
        (((hP x).differentiable (by simp) s).hasDerivAt).mul_const (g x t))
    rw [hd.deriv]
    have h1 : |∑ x ∈ A, deriv (P x) s * g x t| < 1 := by
      by_cases h : ∃ x ∈ A, ∃ z : ℤ, |s - s₀ x - z| < δ x
      · obtain ⟨x, hx, z, hz⟩ := h
        rw [Finset.sum_eq_single_of_mem x hx fun y hy hyx => by
          rw [hP'0 y s fun z' => (hsep x hx y hy (Ne.symm hyx) s z hz.le z').le, zero_mul]]
        rw [abs_mul]
        have hδx := (hδ x).1
        calc |deriv (P x) s| * |g x t| ≤ M / δ x * |g x t| :=
              mul_le_mul_of_nonneg_right (hP' x s) (abs_nonneg _)
          _ < M / δ x * (1 / M * δ x) :=
              mul_lt_mul_of_pos_left (hgκ x t ht) (div_pos hM0 hδx)
          _ = 1 := by field_simp
      · rw [Finset.sum_eq_zero fun x hx => by
          rw [hP'0 x s fun z => not_lt.1 fun hz => h ⟨x, hx, z, hz⟩, zero_mul], abs_zero]
        exact one_pos
    linarith [(abs_lt.1 h1).1]
  have hDmono : ∀ t ∈ Icc (-1 : ℝ) 1, StrictMono fun s => D (s, t) := fun t ht =>
    strictMono_of_deriv_pos (hDpos t ht)
  -- the edges of the windows are fixed
  have hedge : ∀ x ∈ A, ∀ t,
      D (s₀ x - δ x, t) = s₀ x - δ x ∧ D (s₀ x + δ x, t) = s₀ x + δ x := by
    intro x hx t
    have hδx := hδ x
    constructor
    · refine hDout _ t fun y hy z => ?_
      by_cases hyx : y = x
      · subst hyx
        have h := le_abs_sub_intCast (δ := δ y) (x := 1 - δ y) (by linarith) le_rfl (z + 1)
        rwa [show 1 - δ y - ((z + 1 : ℤ) : ℝ) = s₀ y - δ y - s₀ y - z by push_cast; ring] at h
      · refine (hsep x hx y hy (Ne.symm hyx) _ 0 ?_ z).le
        rw [Int.cast_zero, sub_zero, show s₀ x - δ x - s₀ x = -δ x by ring, abs_neg,
          abs_of_pos hδx.1]
    · refine hDout _ t fun y hy z => ?_
      by_cases hyx : y = x
      · subst hyx
        have h := le_abs_sub_intCast (δ := δ y) (x := δ y) le_rfl (by linarith) z
        rwa [show δ y - (z : ℝ) = s₀ y + δ y - s₀ y - z by ring] at h
      · refine (hsep x hx y hy (Ne.symm hyx) _ 0 ?_ z).le
        rw [Int.cast_zero, sub_zero, show s₀ x + δ x - s₀ x = δ x by ring, abs_of_pos hδx.1]
  refine ⟨D, hD, hDper, hDpos, fun x hx s t hs => ?_, hDout, fun x hx s t ht => ?_⟩
  · have h0 : |s - s₀ x - ((0 : ℤ) : ℝ)| ≤ δ x := by
      rw [Int.cast_zero, sub_zero]
      linarith [(hδ x).1]
    rw [hDin x hx s 0 h0 t, hP1 x s hs, one_mul]
  · obtain ⟨e1, e2⟩ := hedge x hx t
    have hm := hDmono t ht
    rw [abs_lt, abs_lt]
    constructor
    · rintro ⟨h1, h2⟩
      have e3 : D (s₀ x - δ x, t) < D (s, t) := hm (by linarith)
      have e4 : D (s, t) < D (s₀ x + δ x, t) := hm (by linarith)
      rw [e1] at e3
      rw [e2] at e4
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      have e3 : D (s₀ x - δ x, t) < D (s, t) := by rw [e1]; linarith
      have e4 : D (s, t) < D (s₀ x + δ x, t) := by rw [e2]; linarith
      exact ⟨by linarith [hm.lt_iff_lt.1 e3], by linarith [hm.lt_iff_lt.1 e4]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-! ### Vertical crossings of a sheared band -/

/-- A band which crosses the wall vertically and transversally at a parameter does so at the
parameters which differ from it by an integer along the band, if the band has period `1`. -/
theorem isVerticalCrossing_add_intCast {W : Set S} {b : ℝ × ℝ → S × ℝ}
    (hper : ∀ s t, b (s + 1, t) = b (s, t)) {s t : ℝ} (z : ℤ)
    (h : IsVerticalCrossing I W b (s, t)) : IsVerticalCrossing I W b (s + z, t) := by
  have hz : ∀ s' t', b (s' + z, t') = b (s', t') := fun s' t' =>
    Skein.apply_add_int_of_periodic hper z s' t'
  obtain ⟨h1, h2, U, hU, φ, hφ, hWU, d, hd, hder⟩ := h
  refine ⟨fun t' ht' => ?_, ?_, U, ?_, φ, hφ, hWU, d, hd, ?_⟩
  · show (b (s + z, t')).1 = (b (s + z, t)).1
    rw [hz, hz]
    exact h1 t' ht'
  · have e : (fun t' => (b (s + z, t')).2) = fun t' => (b (s, t')).2 :=
      funext fun t' => by rw [hz]
    show StrictMonoOn (fun t' => (b (s + z, t')).2) (Icc (-1) 1)
    rw [e]
    exact h2
  · show U ∈ 𝓝 (b (s + z, t)).1
    rw [hz]
    exact hU
  · have e : (φ ∘ fun s' => (b (s', t)).1) =
        fun s' => (φ ∘ fun s'' => (b (s'', t)).1) (s' - z) := by
      funext s'
      show φ (b (s', t)).1 = φ (b (s' - z, t)).1
      rw [← hz (s' - z) t, sub_add_cancel]
    show HasDerivAt (φ ∘ fun s' => (b (s', t)).1) d (s + z)
    rw [e]
    refine HasDerivAt.comp_sub_const (s + z) (z : ℝ) ?_
    rw [add_sub_cancel_right]
    exact hder

/-- **Vertical crossing of a sheared band.**  Let the transversal at `s₀` of the band
`p ↦ b (D p, p.2)` be the curve `t ↦ b (τ t, t)`, a vertical segment run through upwards, and
let the lengthwise curve of `b` at the height `t` cross `W` transversally at `τ t`.  If `D`
increases with the lengthwise variable at `(s₀, t)`, the sheared band crosses the wall over `W`
vertically and transversally at `(s₀, t)`. -/
theorem isVerticalCrossing_shear {W : Set S} {b : ℝ × ℝ → S × ℝ} {D : ℝ × ℝ → ℝ} {s₀ : ℝ}
    {τ : ℝ → ℝ} {t : ℝ} (hD : DifferentiableAt ℝ (fun s => D (s, t)) s₀)
    (hD' : deriv (fun s => D (s, t)) s₀ ≠ 0) (hDτ : ∀ t' ∈ Icc (-1 : ℝ) 1, D (s₀, t') = τ t')
    (ht : t ∈ Icc (-1 : ℝ) 1)
    (hconst : ∀ t' ∈ Icc (-1 : ℝ) 1, (b (τ t', t')).1 = (b (τ t, t)).1)
    (hmono : StrictMonoOn (fun t' => (b (τ t', t')).2) (Icc (-1) 1))
    (htr : IsTransverseAtB I W (fun s => (b (s, t)).1) (τ t)) :
    IsVerticalCrossing I W (fun p => b (D p, p.2)) (s₀, t) := by
  refine ⟨fun t' ht' => ?_, ?_, ?_⟩
  · show (b (D (s₀, t'), t')).1 = (b (D (s₀, t), t)).1
    rw [hDτ t' ht', hDτ t ht]
    exact hconst t' ht'
  · refine hmono.congr fun t' ht' => ?_
    show (b (τ t', t')).2 = (b (D (s₀, t'), t')).2
    rw [hDτ t' ht']
  · obtain ⟨U, hU, φ, hφ, hWU, d, hd, hder⟩ := htr
    refine ⟨U, ?_, φ, hφ, hWU, d * deriv (fun s => D (s, t)) s₀, mul_ne_zero hd hD', ?_⟩
    · show U ∈ 𝓝 (b (D (s₀, t), t)).1
      rw [hDτ t ht]
      exact hU
    · have h1 : HasDerivAt (φ ∘ fun s => (b (s, t)).1) d ((fun s => D (s, t)) s₀) := by
        show HasDerivAt (φ ∘ fun s => (b (s, t)).1) d (D (s₀, t))
        rw [hDτ t ht]
        exact hder
      exact h1.comp s₀ hD.hasDerivAt

/-! ### Vertical position -/

/-- **Vertical position from straightened traces.**  There is a constant `κ > 0` with the
following property.  Let a parametrisation of a boundary tangle have finitely many windows
`|s - s₀ x| ≤ δ x` on its bands, pairwise disjoint modulo `1` on each band, such that in the
window `x` the parameters whose point lies over `W` form the graph `s = τ x t` of a smooth
function with `|τ x t - s₀ x| < κ δ x`, the trace `t ↦ b (τ x t, t)` is a vertical segment run
through upwards, and the lengthwise curves cross `W` transversally at the trace.  If every
parameter whose point lies over `W` is in a window (modulo `1`) and the points of the bands over
one component of `W` have distinct heights, then the same tangle, with the same ends, has a
parametrisation in vertical position at the wall, equal to the old one outside the windows. -/
theorem exists_isWallVertical_of_traces : ∃ κ : ℝ, 0 < κ ∧ ∀ {X W : Set S} {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (_ : IsTangleParam I X c a)
    {Ξ : Type*} [Finite Ξ] (k : Ξ → Fin n ⊕ Fin m) (s₀ δ : Ξ → ℝ) (τ : Ξ → ℝ → ℝ)
    (_ : ∀ x, 0 < δ x ∧ δ x < 1 / 2)
    (_ : ∀ x, Icc (s₀ x - δ x) (s₀ x + δ x) ⊆ interior (coreDom (n := n) (m := m) (k x)))
    (_ : ∀ x y, x ≠ y → k x = k y → ∀ z : ℤ, δ x + δ y < |s₀ x - s₀ y - z|)
    (_ : ∀ x, ContDiff ℝ ∞ (τ x))
    (_ : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1, |τ x t - s₀ x| < κ * δ x)
    (_ : ∀ x, ∀ s ∈ Icc (s₀ x - δ x) (s₀ x + δ x), ∀ t ∈ Icc (-1 : ℝ) 1,
      ((Sum.elim c a (k x) (s, t)).1 ∈ W ↔ s = τ x t))
    (_ : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      (Sum.elim c a (k x) (τ x t, t)).1 = (Sum.elim c a (k x) (τ x t', t')).1)
    (_ : ∀ x, StrictMonoOn (fun t => (Sum.elim c a (k x) (τ x t, t)).2) (Icc (-1) 1))
    (_ : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1,
      IsTransverseAtB I W (fun s => (Sum.elim c a (k x) (s, t)).1) (τ x t))
    (_ : ∀ (k' : Fin n ⊕ Fin m), ∀ s ∈ coreDom (n := n) (m := m) k', ∀ t ∈ Icc (-1 : ℝ) 1,
      (Sum.elim c a k' (s, t)).1 ∈ W → ∃ x, k x = k' ∧ ∃ z : ℤ, |s - s₀ x - z| < δ x)
    (_ : ∀ p ∈ bandSystemSet c a, ∀ q ∈ bandSystemSet c a, p.1 ∈ W → q.1 ∈ W →
      connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q),
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ),
      IsTangleParam I X c' a' ∧ IsWallVertical I W c' a' ∧
      bandSystemSet c' a' = bandSystemSet c a ∧
      (∀ σ : Fin m → Bool → ℤˣ, bandEnds a' σ = bandEnds a σ) ∧
      ∀ (k' : Fin n ⊕ Fin m) (s : ℝ), ∀ t ∈ Icc (-1 : ℝ) 1,
        (∀ x, k x = k' → ∀ z : ℤ, δ x ≤ |s - s₀ x - z|) →
        Sum.elim c' a' k' (s, t) = Sum.elim c a k' (s, t) := by
  obtain ⟨κ, hκ, hshear⟩ := exists_windowShear
  refine ⟨κ, hκ, ?_⟩
  intro X W n m c a hp Ξ _ k s₀ δ τ hδ hIcc hdisj hτ hτκ hgraph hconst hmono htr hall hheight
  cases nonempty_fintype Ξ
  -- the shears of the bands: the windows of the band `k'` are sheared by `τ x - s₀ x`
  have hmemA : ∀ {x : Ξ} {k' : Fin n ⊕ Fin m},
      x ∈ Finset.univ.filter (fun x => k x = k') ↔ k x = k' := by
    intro x k'
    simp
  have hex := fun k' : Fin n ⊕ Fin m =>
    hshear (Finset.univ.filter fun x => k x = k') s₀ δ (fun x t => τ x t - s₀ x) hδ
      (fun x hx y hy hxy z => hdisj x y hxy ((hmemA.1 hx).trans (hmemA.1 hy).symm) z)
      (fun x => (hτ x).sub contDiff_const) (fun x t ht => hτκ x t ht)
  choose D hD hDper hDpos hDin hDout hDwin using hex
  have hDmono : ∀ k', ∀ t ∈ Icc (-1 : ℝ) 1, StrictMono fun s => D k' (s, t) := fun k' t ht =>
    strictMono_of_deriv_pos (hDpos k' t ht)
  -- the transversal at the centre of a window is the trace
  have hDτ : ∀ x t, D (k x) (s₀ x, t) = τ x t := by
    intro x t
    have h0 : |s₀ x - s₀ x| ≤ δ x / 2 := by
      rw [sub_self, abs_zero]
      linarith [(hδ x).1]
    rw [hDin (k x) x (hmemA.2 rfl) (s₀ x) t h0]
    ring
  -- the ends of the bands with ends are outside the windows
  have harc : ∀ (j : Fin m) (x : Ξ), k x = Sum.inr j → 0 < s₀ x - δ x ∧ s₀ x + δ x < 1 := by
    intro j x hx
    have h := hIcc x
    rw [hx, coreDom_inr, interior_Icc] at h
    have hδx := (hδ x).1
    exact ⟨(h (left_mem_Icc.2 (by linarith))).1, (h (right_mem_Icc.2 (by linarith))).2⟩
  have hD0 : ∀ j t, D (Sum.inr j) (0, t) = 0 := by
    intro j t
    refine hDout (Sum.inr j) 0 t fun x hx z => ?_
    obtain ⟨e0, e1⟩ := harc j x (hmemA.1 hx)
    have h := le_abs_sub_intCast (δ := δ x) (x := 1 - s₀ x) (by linarith) (by linarith) (z + 1)
    rwa [show 1 - s₀ x - ((z + 1 : ℤ) : ℝ) = 0 - s₀ x - z by push_cast; ring] at h
  have hD1 : ∀ j t, D (Sum.inr j) (1, t) = 1 := by
    intro j t
    refine hDout (Sum.inr j) 1 t fun x hx z => ?_
    obtain ⟨e0, e1⟩ := harc j x (hmemA.1 hx)
    exact le_abs_sub_intCast (by linarith) (by linarith) z
  obtain ⟨hparam, hset, hends⟩ := hp.shear (Dc := fun i => D (Sum.inl i))
    (Da := fun j => D (Sum.inr j)) (fun i => hD _) (fun i => hDper _) (fun i => hDpos _)
    (fun j => hD _) (fun j t _ => hD0 j t) (fun j t _ => hD1 j t) (fun j => hDpos _)
  -- a parameter of the new band in a window whose point lies over `W` is the centre
  have hcore : ∀ (x : Ξ) (s t : ℝ), t ∈ Icc (-1 : ℝ) 1 → |D (k x) (s, t) - s₀ x| < δ x →
      (Sum.elim c a (k x) (D (k x) (s, t), t)).1 ∈ W →
      s = s₀ x ∧ IsVerticalCrossing I W (fun p => Sum.elim c a (k x) (D (k x) p, p.2))
        (s₀ x, t) := by
    intro x s t ht hs hW
    obtain ⟨h1, h2⟩ := abs_lt.1 hs
    have hmem : D (k x) (s, t) ∈ Icc (s₀ x - δ x) (s₀ x + δ x) :=
      ⟨by linarith, by linarith⟩
    have e : D (k x) (s, t) = D (k x) (s₀ x, t) := by
      rw [hDτ x t]
      exact (hgraph x _ hmem t ht).1 hW
    refine ⟨(hDmono (k x) t ht).injective e, ?_⟩
    exact isVerticalCrossing_shear
      (((hD (k x)).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _)
      (hDpos (k x) t ht (s₀ x)).ne' (fun t' _ => hDτ x t') ht
      (fun t' ht' => hconst x t' ht' t ht) (hmono x) (htr x t ht)
  refine ⟨fun i p => c i (D (Sum.inl i) p, p.2), fun j p => a j (D (Sum.inr j) p, p.2), hparam,
    ⟨?_, ?_, fun p hp q hq => hheight p (hset ▸ hp) q (hset ▸ hq)⟩, hset, fun σ => hends σ, ?_⟩
  · -- the closed bands
    rintro i ⟨s, t⟩ ht hW
    have hW' : (c i (D (Sum.inl i) (s, t), t)).1 ∈ W := hW
    obtain ⟨x, hkx, z, hz⟩ := hall (Sum.inl i) (D (Sum.inl i) (s, t)) (mem_univ _) t ht hW'
    have hshift : D (Sum.inl i) (s, t) = D (Sum.inl i) (s - z, t) + z := by
      have h := apply_add_intCast_of_apply_add_one (f := fun s' => D (Sum.inl i) (s', t))
        (ε := 1) (fun s' => by simpa using hDper (Sum.inl i) s' t) z (s - z)
      simpa using h
    have hperc : ∀ u : ℝ, c i (u + z, t) = c i (u, t) := fun u =>
      Skein.apply_add_int_of_periodic (hp.1.1.2.1 i) z u t
    have h := hcore x (s - z) t ht
    rw [hkx] at h
    obtain ⟨e, hv⟩ := h (by rw [show D (Sum.inl i) (s - z, t) - s₀ x =
        D (Sum.inl i) (s, t) - s₀ x - z by rw [hshift]; ring]; exact hz) (by
      show (c i (D (Sum.inl i) (s - z, t), t)).1 ∈ W
      rw [← hperc, ← hshift]
      exact hW')
    have hs : s = s₀ x + z := by linarith
    rw [hs]
    exact isVerticalCrossing_add_intCast (hparam.1.1.2.1 i) z hv
  · -- the bands with ends
    rintro j ⟨s, t⟩ hst hW
    have hs : s ∈ Icc (0 : ℝ) 1 := hst.1
    have ht : t ∈ Icc (-1 : ℝ) 1 := hst.2
    have hW' : (a j (D (Sum.inr j) (s, t), t)).1 ∈ W := hW
    have hm := (hDmono (Sum.inr j) t ht).monotone
    have e0 : D (Sum.inr j) (0, t) ≤ D (Sum.inr j) (s, t) := hm hs.1
    have e1 : D (Sum.inr j) (s, t) ≤ D (Sum.inr j) (1, t) := hm hs.2
    rw [hD0 j t] at e0
    rw [hD1 j t] at e1
    obtain ⟨x, hkx, z, hz⟩ := hall (Sum.inr j) (D (Sum.inr j) (s, t)) ⟨e0, e1⟩ t ht hW'
    obtain ⟨f0, f1⟩ := harc j x hkx
    obtain ⟨g0, g1⟩ := abs_lt.1 hz
    have hδx := (hδ x).2
    have hz0 : z = 0 := by
      rcases lt_trichotomy z 0 with h | h | h
      · have h' : (z : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        linarith
      · exact h
      · have h' : (1 : ℝ) ≤ z := by exact_mod_cast h
        linarith
    rw [hz0, Int.cast_zero, sub_zero] at hz
    have h := hcore x s t ht
    rw [hkx] at h
    obtain ⟨e, hv⟩ := h hz hW'
    rw [e]
    exact hv
  · intro k' s t _ h
    have e : D k' (s, t) = s := hDout k' s t fun x hx z => h x (hmemA.1 hx) z
    rcases k' with i | j
    · show c i (D (Sum.inl i) (s, t), t) = c i (s, t)
      rw [e]
    · show a j (D (Sum.inr j) (s, t), t) = a j (s, t)
      rw [e]

/-- **Vertical position from windows at the wall.**  There is a constant `κ > 0` such that a
parametrisation of a boundary tangle which has windows at the wall over `W` with traces close to
the centres of the windows with respect to `κ` (`Skein.KRel.IsWallWindows`) can be replaced by a
parametrisation of the same tangle, with the same ends, which is in vertical position at the
wall and equal to the old one outside the windows. -/
theorem exists_isWallVertical_of_isWallWindows : ∃ κ : ℝ, 0 < κ ∧ ∀ {X W : Set S} {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (_ : IsTangleParam I X c a)
    {Ξ : Type*} [Finite Ξ] {k : Ξ → Fin n ⊕ Fin m} {s₀ δ : Ξ → ℝ} {τ : Ξ → ℝ → ℝ}
    (_ : IsWallWindows I W c a κ k s₀ δ τ),
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ),
      IsTangleParam I X c' a' ∧ IsWallVertical I W c' a' ∧
      bandSystemSet c' a' = bandSystemSet c a ∧
      (∀ σ : Fin m → Bool → ℤˣ, bandEnds a' σ = bandEnds a σ) ∧
      ∀ (k' : Fin n ⊕ Fin m) (s : ℝ), ∀ t ∈ Icc (-1 : ℝ) 1,
        (∀ x, k x = k' → ∀ z : ℤ, δ x ≤ |s - s₀ x - z|) →
        Sum.elim c' a' k' (s, t) = Sum.elim c a k' (s, t) := by
  obtain ⟨κ, hκ, h⟩ := exists_isWallVertical_of_traces (I := I) (S := S)
  exact ⟨κ, hκ, fun hp _ _ _ _ _ _ hw => h hp _ _ _ _ (fun x => ⟨hw.pos x, hw.lt_half x⟩)
    hw.subset hw.disjoint hw.contDiff hw.small hw.mem_wall_iff hw.fst_eq hw.strictMonoOn
    hw.transverse hw.exists_window hw.eq_of_snd_eq⟩

end Skein.KRel
