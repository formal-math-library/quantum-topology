/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.CurlImplant
import Canon.Lemmas.Skein.Wall.TwistCurlFamilies

/-!
# Twists and curls implanted into a germ of a tangle

The two model germs of `Canon/Lemmas/Skein/Wall/TwistCurl.lean`, the twisted band and the ribbon
of a curl, are implanted into a germ of a tangle which is the standard vertical band along a
window of one core, over a wall chart, with a free box around the window.

## Main results

* `Skein.KRel.twistGerm_eq_add_smul_angleField`, `Skein.KRel.contDiff_twistGerm`,
  `Skein.KRel.injective_fderiv_twistGerm`: the twisted band is the band over the straight core
  with the turning field, smooth and an immersion along its core.
* `Skein.KRel.exists_germ_twistGerm`: the germ with a twist implanted; it has the same cores.
* `Skein.KRel.IsCurl.exists_germ_curlGerm`: the germ with a curl implanted.
* `Skein.KRel.EqOffArc.exists_sameParam_of_core_mem`, `Skein.KRel.exists_sameParam_of_subset`:
  the free box of the window, for a germ which coincides with the given one off an arc of the
  window, and for a shorter window.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-! ### The twisted band as a germ to implant -/

section Twist

variable {ν z₀ : ℝ} {θ : ℝ → ℝ}

/-- The core of the twisted band is the first axis at the height `z₀`. -/
theorem twistGerm_apply_zero (ν : ℝ) (θ : ℝ → ℝ) (z₀ x : ℝ) :
    twistGerm ν θ z₀ (x, 0) = !₂[x, 0, z₀] := by
  simp [twistGerm]

/-- The twisted band is the band over the first axis at the height `z₀` with the turning field
`Skein.KRel.angleField`. -/
theorem twistGerm_eq_add_smul_angleField (ν : ℝ) (θ : ℝ → ℝ) (z₀ : ℝ) :
    twistGerm ν θ z₀ = fun p : ℝ × ℝ => !₂[p.1, 0, z₀] + p.2 • angleField ν (θ p.1) := by
  funext p
  ext i
  fin_cases i <;> simp [twistGerm, angleField]
  ring

/-- The twisted band is smooth. -/
theorem contDiff_twistGerm (hθ : ContDiff ℝ ∞ θ) (ν z₀ : ℝ) :
    ContDiff ℝ ∞ (twistGerm ν θ z₀) := by
  rw [twistGerm_eq_add_smul_angleField]
  exact (contDiff_vec3 contDiff_fst contDiff_const contDiff_const).add
    (contDiff_snd.smul (ContDiff.angleField contDiff_const (hθ.comp contDiff_fst)))

/-- The twisted band is an immersion along its core. -/
theorem injective_fderiv_twistGerm (hθ : ContDiff ℝ ∞ θ) (hν : ν ≠ 0) (z₀ x : ℝ) :
    Injective (fderiv ℝ (twistGerm ν θ z₀) (x, 0)) := by
  rw [twistGerm_eq_add_smul_angleField]
  have hK : HasDerivAt (fun x : ℝ => (!₂[x, 0, z₀] : EuclideanSpace ℝ (Fin 3)))
      !₂[1, 0, 0] x := by
    rw [Knot.hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · exact hasDerivAt_id x
    · exact hasDerivAt_const x (0 : ℝ)
    · exact hasDerivAt_const x z₀
  refine injective_fderiv_add_smul hK.differentiableAt
    ((ContDiff.angleField contDiff_const hθ).differentiable (by simp)).differentiableAt ?_
  rw [hK.deriv]
  exact linearIndependent_pair_of_apply_zero (by simp) (by simp [angleField])
    (angleField_ne_zero hν _)

/-- The core of the twisted band is injective. -/
theorem injective_twistGerm (ν : ℝ) (θ : ℝ → ℝ) (z₀ : ℝ) :
    Injective fun x : ℝ => twistGerm ν θ z₀ (x, 0) := by
  intro x x' h
  simp only [twistGerm_apply_zero] at h
  simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h

end Twist

/-! ### Germs with a twist or a curl implanted -/

section Germs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}
  {o : Manifold.Orientation I S} {W X : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ} {k₀ : Fin n ⊕ Fin m}

/-- A parameter of the arc `[s₀ + ℓ y₁, s₀ + ℓ y₂]` is `s₀ + ℓ x` for an `x` of `[y₁, y₂]`. -/
theorem exists_eq_add_mul_of_mem_Icc {s₀ ℓ y₁ y₂ s : ℝ} (hℓ : 0 < ℓ)
    (hs : s ∈ Icc (s₀ + ℓ * y₁) (s₀ + ℓ * y₂)) : ∃ x ∈ Icc y₁ y₂, s = s₀ + ℓ * x := by
  refine ⟨(s - s₀) / ℓ, ?_, by field_simp; ring⟩
  rw [mem_Icc, le_div_iff₀ hℓ, div_le_iff₀ hℓ]
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

omit [TopologicalSpace S] [ChartedSpace H S] [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- **The free box, for a germ which coincides with the given one off an arc of the window.**
If every parameter of the cores of `(c, a)` whose point lies in `Q` is a parameter of the window
`[x₁, x₂]` of the component `k₀`, the same holds for a germ which coincides with `(c, a)` off an
arc of the window. -/
theorem EqOffArc.exists_sameParam_of_core_mem {s₀ ℓ x₁ x₂ y₁ y₂ : ℝ} (hℓ : 0 < ℓ)
    (hoff : EqOffArc c' c a' a k₀ (s₀ + ℓ * y₁) (s₀ + ℓ * y₂)) (h₁ : x₁ ≤ y₁) (h₂ : y₂ ≤ x₂)
    {Q : Set (S × ℝ)}
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s ∈ Q →
      ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x)) :
    ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c' a' k s ∈ Q →
      ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x) := by
  intro k s hs hQ
  by_cases hin : ∃ s' ∈ Icc (s₀ + ℓ * y₁) (s₀ + ℓ * y₂), SameParam k k₀ s s'
  · obtain ⟨s', hs', hsame⟩ := hin
    obtain ⟨x, hx, rfl⟩ := exists_eq_add_mul_of_mem_Icc hℓ hs'
    exact ⟨x, Icc_subset_Icc h₁ h₂ hx, hsame⟩
  · refine hfree k s hs ?_
    have h := hoff k s hs hin 0
    rw [← core_eq_elim, ← core_eq_elim] at h
    rwa [← h]

/-- **The free box of a shorter window.**  Let every parameter of the cores of a germ of a
tangle whose point lies in the set `ψ '' Q` of a wall chart be a parameter of the window
`[x₁, x₂]` of the component `k₀`, along which the core is `ψ ∘ γ`.  If the points `γ x` of a
subset `Q'` of `Q` have their parameter in `[x₁', x₂']`, every parameter of the cores whose
point lies in `ψ '' Q'` is a parameter of the window `[x₁', x₂']`. -/
theorem exists_sameParam_of_subset (hψ : IsWallChart o W e ψ) (hg : IsTangleGerm I X c a)
    {s₀ ℓ x₁ x₂ x₁' x₂' : ℝ} {Q Q' : Set (EuclideanSpace ℝ (Fin 3))} (hQ : Q' ⊆ Q)
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s ∈ ψ '' Q →
      ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x))
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hcore : ∀ x ∈ Icc x₁ x₂, core c a k₀ (s₀ + ℓ * x) = ψ (γ x))
    (hγ : ∀ x ∈ Icc x₁ x₂, γ x ∈ Q' → x ∈ Icc x₁' x₂') :
    ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s ∈ ψ '' Q' →
      ∃ x ∈ Icc x₁' x₂', SameParam k k₀ s (s₀ + ℓ * x) := by
  intro k s hs hmem
  obtain ⟨x, hx, hsame⟩ := hfree k s hs (image_mono hQ hmem)
  refine ⟨x, hγ x hx ?_, hsame⟩
  obtain ⟨q, hq, hqe⟩ := hmem
  rw [hsame.core_eq hg, hcore x hx] at hqe
  have h1 := congrArg (Fibred.fibreInv ψ) hqe
  rw [hψ.isFibreChart.fibreInv_apply, hψ.isFibreChart.fibreInv_apply] at h1
  rwa [← h1]

/-- **A twist is implanted into a germ of a tangle.**  Let the germ `(c, a)` be standard along a
window of the component `k₀`: `ψ (x, 0, z₀ + t)` at the parameter `s₀ + ℓ x`, `x₁ ≤ x ≤ x₂`,
`|t| ≤ τ`, and let the box `x₁ ≤ x ≤ x₂`, `|y| ≤ 2`, `|z - z₀| ≤ H` of the chart contain no
other point of the cores.  Let `θ` be a smooth angle which is a multiple of the full turn off
the inner window `(y₁, y₂)`.  Then there is a germ of a tangle with the same cores which is the
twisted band `ψ (x, ν t sin θ, z₀ + t cos θ)` on the window, for small `t`, and `(c, a)` off
the inner window. -/
theorem exists_germ_twistGerm (hψ : IsWallChart o W e ψ) (hg : IsTangleGerm I X c a)
    {s₀ ℓ x₁ x₂ y₁ y₂ τ z₀ H ν : ℝ} (hℓ : 0 < ℓ) (hlt : ℓ * (x₂ - x₁) < 1) (hτ : 0 < τ)
    (hH : 0 < H) (hy : x₁ < y₁ ∧ y₁ < y₂ ∧ y₂ < x₂)
    (hwin : Icc (s₀ + ℓ * x₁) (s₀ + ℓ * x₂) ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hstd : ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ →
      Sum.elim c a k₀ (s₀ + ℓ * x, t) = ψ !₂[x, 0, z₀ + t])
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      core c a k s ∈ ψ '' {q | q 0 ∈ Icc x₁ x₂ ∧ |q 1| ≤ 2 ∧ |q 2 - z₀| ≤ H} →
      ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x))
    (hν : ν ≠ 0) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθoff : ∀ x, x ∉ Ioo y₁ y₂ → Real.sin (θ x) = 0 ∧ Real.cos (θ x) = 1) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ) (τ' : ℝ), 0 < τ' ∧
      IsTangleGerm I X c' a' ∧ SameCores c' c a' a ∧
      EqOffArc c' c a' a k₀ (s₀ + ℓ * y₁) (s₀ + ℓ * y₂) ∧
      ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ' →
        Sum.elim c' a' k₀ (s₀ + ℓ * x, t) = ψ (twistGerm ν θ z₀ (x, t)) := by
  have hyx : Icc y₁ y₂ ⊆ Icc x₁ x₂ := Icc_subset_Icc hy.1.le hy.2.2.le
  obtain ⟨c', a', τ', hτ', hg', hoff, hform⟩ := exists_implant_germ hψ hg hℓ hlt hτ hH hy hwin
    hstd hfree (contDiff_twistGerm hθ ν z₀)
    (fun x t hx => twistGerm_of_sin_eq_zero (hθoff x hx).1 (hθoff x hx).2 t)
    (injective_fderiv_twistGerm hθ hν z₀) (injective_twistGerm ν θ z₀) fun x hx => by
      rw [twistGerm_apply_zero]
      exact ⟨by simpa using hx, by simp, by simpa using hH⟩
  refine ⟨c', a', τ', hτ', hg', fun k s hs => ?_, hoff, hform⟩
  by_cases hin : ∃ s' ∈ Icc (s₀ + ℓ * y₁) (s₀ + ℓ * y₂), SameParam k k₀ s s'
  · obtain ⟨s', hs', hsame⟩ := hin
    obtain ⟨x, hx, rfl⟩ := exists_eq_add_mul_of_mem_Icc hℓ hs'
    rw [hsame.core_eq hg', hsame.core_eq hg, core_eq_elim, core_eq_elim,
      hform x (hyx hx) 0 (by simpa using hτ'.le), twistGerm_apply_zero,
      hstd x (hyx hx) 0 (by simpa using hτ.le), add_zero]
  · have h := hoff k s hs hin 0
    rw [← core_eq_elim, ← core_eq_elim] at h
    exact h

/-- **A curl is implanted into a germ of a tangle.**  Let the germ `(c, a)` be standard along a
window of the component `k₀`: `ψ (x, 0, z₀ + t)` at the parameter `s₀ + ℓ x`, `x₁ ≤ x ≤ x₂`,
`|t| ≤ τ`, and let the box `x₁ ≤ x ≤ x₂`, `|y| ≤ 2`, `|z - z₀| ≤ H` of the chart contain no
other point of the cores.  Let `(Xc, Yc, Zc)` be a curl of heights smaller than `H`, placed at
a point `d` with `[d - 2, d + 2]` in the inner window `[y₁, y₂]`.  Then there is a germ of a
tangle which is the ribbon of the curl on the window, for small `t`, and `(c, a)` off the inner
window. -/
theorem IsCurl.exists_germ_curlGerm {Xc Yc Zc : ℝ → ℝ} {sE sW ρ : ℝ}
    (h : IsCurl Xc Yc Zc sE sW ρ) (hψ : IsWallChart o W e ψ) (hg : IsTangleGerm I X c a)
    {s₀ ℓ x₁ x₂ y₁ y₂ τ z₀ H η d : ℝ} (hℓ : 0 < ℓ) (hlt : ℓ * (x₂ - x₁) < 1) (hτ : 0 < τ)
    (hy : x₁ < y₁ ∧ y₁ < y₂ ∧ y₂ < x₂)
    (hwin : Icc (s₀ + ℓ * x₁) (s₀ + ℓ * x₂) ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hstd : ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ →
      Sum.elim c a k₀ (s₀ + ℓ * x, t) = ψ !₂[x, 0, z₀ + t])
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      core c a k s ∈ ψ '' {q | q 0 ∈ Icc x₁ x₂ ∧ |q 1| ≤ 2 ∧ |q 2 - z₀| ≤ H} →
      ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x))
    (hZ : ∀ s, |Zc s| ≤ η) (hηH : η < H) (h₁ : y₁ ≤ d - 2) (h₂ : d + 2 ≤ y₂) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ) (τ' : ℝ), 0 < τ' ∧
      IsTangleGerm I X c' a' ∧ EqOffArc c' c a' a k₀ (s₀ + ℓ * y₁) (s₀ + ℓ * y₂) ∧
      ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ' →
        Sum.elim c' a' k₀ (s₀ + ℓ * x, t) = ψ (curlGerm Xc Yc Zc z₀ d (x, t)) :=
  exists_implant_germ hψ hg hℓ hlt hτ (lt_of_le_of_lt ((abs_nonneg _).trans (hZ 0)) hηH) hy
    hwin hstd hfree (h.contDiff_curlGerm z₀ d)
    (fun _ t hx => h.curlGerm_eq_of_notMem_Ioo z₀ h₁ h₂ hx t) (h.injective_fderiv_curlGerm z₀ d)
    (h.injective_curlGerm z₀ d) (h.curlGerm_mem_box hZ hηH z₀ h₁ h₂)

end Germs

end Skein.KRel
