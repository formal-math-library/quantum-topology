/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.ImplantIsotopy
import Canon.Lemmas.Skein.Wall.TwistCurlFields

/-!
# Families of framed curves implanted off the wall

A *framed curve* of `ℝ³` is a curve `K` with a field `F` along it which is nowhere a multiple
of the velocity; it gives the band `(x, t) ↦ K x + t • F x`, an immersion along its core.  A
smooth family of framed curves which are the first axis with the vertical field outside an
interval is the data which `Skein.KRel.exists_implant_germ_family` implants, through a fibre
chart, into a germ of a tangle.  If the window of the implantation lies on one side of the
wall, the thin bands of the two ends of the family are equivalent under the moves of the wall
presentation.

## Main definitions

* `Skein.KRel.IsFramedFamily`: a smooth family of framed curves, standard outside an interval,
  injective and in a box at the times of `[0, 1]`.

## Main results

* `Skein.KRel.IsFramedFamily.contDiff`, `Skein.KRel.IsFramedFamily.apply_of_notMem`,
  `Skein.KRel.IsFramedFamily.injective_fderiv`, `Skein.KRel.IsFramedFamily.injective_core`,
  `Skein.KRel.IsFramedFamily.core_mem_box`: the bands of the family satisfy the hypotheses of
  the implantation; nothing here mentions a wall.
* `Skein.KRel.IsFramedFamily.exists_thinWallEquiv`: a germ which is the beginning of the
  family along a window off the wall has thin bands equivalent to those of a germ which is
  its end there, and which has again all the properties asked of the given germ.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-- The curves `K u` of `ℝ³` with the velocities `K' u` and the fields `F u` are a *family of
framed curves* which is standard off the interval `(y₁, y₂)`, at the height `z₀`, and stays in
the box of height `H`: the curves and the fields depend smoothly on the time `u` and the
parameter; outside `(y₁, y₂)` the curve is the first axis at the height `z₀` and the field is
vertical; and at the times of `[0, 1]` the field is nowhere a multiple of the velocity, the
curve is injective, and over `[y₁, y₂]` it stays in the box `y₁ ≤ x ≤ y₂`, `|y| < 2`,
`|z - z₀| < H`. -/
structure IsFramedFamily (y₁ y₂ z₀ H : ℝ) (K F K' : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) :
    Prop where
  /-- The curves depend smoothly on the time and the parameter. -/
  contDiff_core : ContDiff ℝ ∞ fun q : ℝ × ℝ => K q.1 q.2
  /-- The fields depend smoothly on the time and the parameter. -/
  contDiff_field : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 q.2
  /-- The velocities of the curves. -/
  hasDerivAt : ∀ u x, HasDerivAt (K u) (K' u x) x
  /-- Outside the interval the curve is the first axis at the height `z₀`. -/
  core_eq : ∀ u x, x ∉ Ioo y₁ y₂ → K u x = !₂[x, 0, z₀]
  /-- Outside the interval the field is vertical. -/
  field_eq : ∀ u x, x ∉ Ioo y₁ y₂ → F u x = EuclideanSpace.single 2 1
  /-- The field is nowhere a multiple of the velocity. -/
  linearIndependent : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, LinearIndependent ℝ ![K' u x, F u x]
  /-- The curves are injective. -/
  injective : ∀ u ∈ Icc (0 : ℝ) 1, Injective (K u)
  /-- Over the closed interval the curves stay in the box. -/
  mem_box : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc y₁ y₂,
    K u x 0 ∈ Icc y₁ y₂ ∧ |K u x 1| < 2 ∧ |K u x 2 - z₀| < H

namespace IsFramedFamily

variable {y₁ y₂ z₀ H : ℝ} {K F K' : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}

/-! ### The bands of a family of framed curves -/

/-- The bands `(x, t) ↦ K u x + t • F u x` of a family of framed curves depend smoothly on the
time and the point. -/
theorem contDiff (h : IsFramedFamily y₁ y₂ z₀ H K F K') :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => K q.1 q.2.1 + q.2.2 • F q.1 q.2.1 := by
  have e1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.1) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  exact (h.contDiff_core.comp e1).add
    ((contDiff_snd.comp contDiff_snd).smul (h.contDiff_field.comp e1))

/-- Outside the interval the bands of a family of framed curves are the vertical band over the
first axis. -/
theorem apply_of_notMem (h : IsFramedFamily y₁ y₂ z₀ H K F K') (u : ℝ) {x : ℝ}
    (hx : x ∉ Ioo y₁ y₂) (t : ℝ) : K u x + t • F u x = !₂[x, 0, z₀ + t] := by
  rw [h.core_eq u x hx, h.field_eq u x hx]
  ext i
  fin_cases i <;> simp

/-- At the times of `[0, 1]` the bands of a family of framed curves are immersions along their
cores. -/
theorem injective_fderiv (h : IsFramedFamily y₁ y₂ z₀ H K F K') {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    Injective (fderiv ℝ (fun p : ℝ × ℝ => K u p.1 + p.2 • F u p.1) (x, 0)) := by
  have hF : DifferentiableAt ℝ (F u) x :=
    ((h.contDiff_field.comp (contDiff_const.prodMk contDiff_id :
      ContDiff ℝ ∞ fun x : ℝ => (u, x))).differentiable (by simp)).differentiableAt
  refine injective_fderiv_add_smul (h.hasDerivAt u x).differentiableAt hF ?_
  rw [(h.hasDerivAt u x).deriv]
  exact h.linearIndependent u hu x

/-- At the times of `[0, 1]` the cores of the bands of a family of framed curves are
injective. -/
theorem injective_core (h : IsFramedFamily y₁ y₂ z₀ H K F K') {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : Injective fun x : ℝ => K u x + (0 : ℝ) • F u x := by
  intro x x' hxx
  simp only [zero_smul, add_zero] at hxx
  exact h.injective u hu hxx

/-- At the times of `[0, 1]` the cores of a family of framed curves stay, along every window
which contains the interval, in the closed box over the window. -/
theorem core_mem_box (h : IsFramedFamily y₁ y₂ z₀ H K F K') (hH : 0 ≤ H) {x₁ x₂ : ℝ}
    (h₁ : x₁ ≤ y₁) (h₂ : y₂ ≤ x₂) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Icc x₁ x₂) :
    K u x + (0 : ℝ) • F u x ∈
      {q : EuclideanSpace ℝ (Fin 3) | q 0 ∈ Icc x₁ x₂ ∧ |q 1| ≤ 2 ∧ |q 2 - z₀| ≤ H} := by
  rw [zero_smul, add_zero, mem_ofPred_eq]
  by_cases hxy : x ∈ Ioo y₁ y₂
  · obtain ⟨b0, b1, b2⟩ := h.mem_box u hu x (Ioo_subset_Icc_self hxy)
    exact ⟨Icc_subset_Icc h₁ h₂ b0, b1.le, b2.le⟩
  · rw [h.core_eq u x hxy]
    simpa using ⟨hx, hH⟩

/-! ### A family of framed curves along a window off the wall -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H' S] [IsManifold I ∞ S] {n m : ℕ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {k₀ : Fin n ⊕ Fin m}

/-- **A family of framed curves off the wall.**  Let the germ of a tangle `(c, a)`, with cores
in good position and exactly vertical at the wall, be the beginning of a family of framed
curves along a window of the component `k₀` over a wall chart: `ψ (K 0 x + t • F 0 x)` at the
parameter `s₀ + ℓ x`, `x₁ ≤ x ≤ x₂`, for `|t| ≤ τ`; let the window not contain `0`, the
position of the wall, and let the box `x₁ ≤ x ≤ x₂`, `|y| ≤ 2`, `|z - z₀| ≤ H` contain no
other point of the cores.  Then there is a germ of a tangle which is the end
`ψ (K 1 x + t • F 1 x)` of the family along the window, for `|t| ≤ τ / 3`, and `(c, a)` off
the inner window, whose thin bands are equivalent to those of `(c, a)`; it has again good
cores, it is exactly vertical at the wall, and the box contains no other point of its cores. -/
theorem exists_thinWallEquiv [T2Space S] (hfam : IsFramedFamily y₁ y₂ z₀ H K F K')
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {W : Set S}
    (hW : IsWallCurve I W) {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I (I.boundary S) c a) (hgood : IsCoreGood o W c a) {τe : ℝ}
    (hτe : 0 < τe) (hex : IsExactAtWall W c a τe) {s₀ ℓ x₁ x₂ τ : ℝ} (hℓ : 0 < ℓ)
    (hlt : ℓ * (x₂ - x₁) < 1) (hτ : 0 < τ) (hH : 0 ≤ H) (hy : x₁ < y₁ ∧ y₁ < y₂ ∧ y₂ < x₂)
    (h0 : (0 : ℝ) ∉ Icc x₁ x₂)
    (hwin : Icc (s₀ + ℓ * x₁) (s₀ + ℓ * x₂) ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hstd : ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ →
      Sum.elim c a k₀ (s₀ + ℓ * x, t) = ψ (K 0 x + t • F 0 x))
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      core c a k s ∈ ψ '' {q | q 0 ∈ Icc x₁ x₂ ∧ |q 1| ≤ 2 ∧ |q 2 - z₀| ≤ H} →
      ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x)) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ),
      IsTangleGerm I (I.boundary S) c' a' ∧ IsCoreGood o W c' a' ∧ IsExactAtWall W c' a' τe ∧
      EqOffArc c' c a' a k₀ (s₀ + ℓ * y₁) (s₀ + ℓ * y₂) ∧
      (∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ / 3 →
        Sum.elim c' a' k₀ (s₀ + ℓ * x, t) = ψ (K 1 x + t • F 1 x)) ∧
      (∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
        core c' a' k s ∈ ψ '' {q | q 0 ∈ Icc x₁ x₂ ∧ |q 1| ≤ 2 ∧ |q 2 - z₀| ≤ H} →
        ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x)) ∧
      ThinWallEquiv o W c c' a a' :=
  exists_thinWallEquiv_of_implant_family hE o hW hψ hg hgood hτe hex hℓ hlt hτ hy hwin
    (M := fun u p => K u p.1 + p.2 • F u p.1) hfam.contDiff hstd
    (fun _ hq hq0 => h0 (hq0 ▸ hq.1)) hfree
    (fun u _ t hx => (hfam.apply_of_notMem u hx t).trans (hfam.apply_of_notMem 0 hx t).symm)
    (fun _ hu x _ => hfam.injective_fderiv hu x) (fun _ hu => (hfam.injective_core hu).injOn)
    fun _ hu _ hx => hfam.core_mem_box hH hy.1.le hy.2.2.le hu hx

end IsFramedFamily

end Skein.KRel
