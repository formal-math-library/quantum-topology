/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.AffineWindow
import Canon.Lemmas.Skein.Wall.OffWall
import Canon.Lemmas.Skein.Wall.WallSlide
import Canon.Lemmas.Skein.Wall.WallTrace

/-!
# A band which is standard along a window through the wall

A germ of a tangle is *standard* along a window `|s - s₀| ≤ δ` of one of its cores about a wall
parameter `s₀`, in a wall chart `ψ`, if there it is the vertical band `ψ (s - s₀, 0, z₀ + t)`
over a straight segment across the wall.  This file reads off the core of such a germ along the
window: it lies over the domain of the base chart, its first chart coordinate is `s - s₀`, with
derivative `1` up to the two ends of the window, and the centre of the window is its only wall
parameter.  These are the hypotheses under which a germ is made affine along a window, or its
transversal field is changed there.

## Main results

* `Skein.KRel.core_eq_of_standard`, `Skein.KRel.IsWallChart.fibreInv_core_of_standard`: the core
  along a standard window, and its coordinates in the wall chart.
* `Skein.KRel.IsWallChart.core_mem_source_of_standard`,
  `Skein.KRel.IsWallChart.core_mem_wall_iff_of_standard`,
  `Skein.KRel.IsWallChart.deriv_chart_core_of_standard`: the window lies over the chart, has one
  wall parameter, and the shadow of the core is transverse to the lines parallel to the wall.
* `Skein.KRel.not_exists_sameParam_Icc`: a parameter of a window off a smaller window is not a
  point of the smaller window.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Skein.KRel

/-! ### Vectors of the chart and functions on the line -/

/-- The vertical vector of `ℝ³` is not zero. -/
theorem single_two_ne_zero : (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) ≠ 0 :=
  fun h => one_ne_zero (α := ℝ) (by simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h)

/-- A point of the vertical line through a point of the plane `y = 0`. -/
theorem vec_add_smul_single (x z t : ℝ) :
    (!₂[x, 0, z] + t • EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) =
      !₂[x, 0, z + t] := by
  ext i
  fin_cases i <;> simp

/-- A function on the line which is differentiable at a point of a nondegenerate interval, on
which it is a translation, has derivative `1` there. -/
theorem deriv_eq_one_of_forall_mem_Icc {f : ℝ → ℝ} {p q s₀ s : ℝ} (hpq : p < q)
    (hs : s ∈ Icc p q) (hf : DifferentiableAt ℝ f s) (heq : ∀ s' ∈ Icc p q, f s' = s' - s₀) :
    deriv f s = 1 := by
  have h1 : HasDerivWithinAt f (deriv f s) (Icc p q) s := hf.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt f 1 (Icc p q) s :=
    ((hasDerivAt_id s).sub_const s₀).hasDerivWithinAt.congr (fun x hx => heq x hx) (heq s hs)
  exact (uniqueDiffOn_Icc hpq s hs).eq_deriv _ h1 h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}
  {o : Manifold.Orientation I S} {W X : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ} {k₀ : Fin n ⊕ Fin m}

/-! ### Parameters off a window -/

/-- A parameter of a component at a distance more than `η` and at most `δ` from `s₀`, with
`η + δ < 1`, is not the same point of the tangle as a parameter within `η` of `s₀`. -/
theorem not_exists_sameParam_Icc {k : Fin n ⊕ Fin m} {s s₀ η δ : ℝ} (hηδ : η + δ < 1)
    (hs : |s - s₀| ≤ δ) (hsη : η < |s - s₀|) :
    ¬∃ s' ∈ Icc (s₀ - η) (s₀ + η), SameParam k k s s' := by
  rintro ⟨s', hs', -, rfl | ⟨-, z, rfl⟩⟩
  · exact absurd (abs_sub_le_iff_mem_Icc.2 hs') (not_le.2 hsη)
  · have h1 := abs_le.1 hs
    have hz : |(z : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    have hz0 : z = 0 := by
      have : |z| < 1 := by exact_mod_cast hz
      exact Int.abs_lt_one_iff.1 this
    subst hz0
    simp only [Int.cast_zero, add_zero] at hs'
    exact absurd (abs_sub_le_iff_mem_Icc.2 hs') (not_le.2 hsη)

/-! ### A standard window -/

section Standard

variable {s₀ δ τ z₀ : ℝ}

omit [TopologicalSpace S] [ChartedSpace H S] [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Along a standard window the core is the straight segment `ψ (s - s₀, 0, z₀)`. -/
theorem core_eq_of_standard (hτ : 0 ≤ τ)
    (hstd : ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ →
      Sum.elim c a k₀ (s, t) = ψ !₂[s - s₀, 0, z₀ + t]) {s : ℝ} (hs : |s - s₀| ≤ δ) :
    core c a k₀ s = ψ !₂[s - s₀, 0, z₀] := by
  rw [core_eq_elim, hstd s 0 hs (by simpa using hτ), add_zero]

/-- Along a standard window the core, read in the wall chart, is `(s - s₀, 0, z₀)`. -/
theorem IsWallChart.fibreInv_core_of_standard (hψ : IsWallChart o W e ψ) (hτ : 0 ≤ τ)
    (hstd : ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ →
      Sum.elim c a k₀ (s, t) = ψ !₂[s - s₀, 0, z₀ + t]) {s : ℝ} (hs : |s - s₀| ≤ δ) :
    Fibred.fibreInv ψ (core c a k₀ s) = !₂[s - s₀, 0, z₀] := by
  rw [core_eq_of_standard hτ hstd hs, hψ.isFibreChart.fibreInv_apply]

/-- A standard window lies over the domain of the base chart. -/
theorem IsWallChart.core_mem_source_of_standard (hψ : IsWallChart o W e ψ) (hτ : 0 ≤ τ)
    (hstd : ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ →
      Sum.elim c a k₀ (s, t) = ψ !₂[s - s₀, 0, z₀ + t]) {s : ℝ}
    (hs : s ∈ Icc (s₀ - δ) (s₀ + δ)) : (core c a k₀ s).1 ∈ e.source := by
  rw [core_eq_of_standard hτ hstd (abs_sub_le_iff_mem_Icc.2 hs)]
  exact hψ.isFibreChart.proj_mem_source _

/-- On a standard window the only wall parameter is its centre. -/
theorem IsWallChart.core_mem_wall_iff_of_standard (hψ : IsWallChart o W e ψ) (hτ : 0 ≤ τ)
    (hstd : ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ →
      Sum.elim c a k₀ (s, t) = ψ !₂[s - s₀, 0, z₀ + t]) {s : ℝ}
    (hs : s ∈ Icc (s₀ - δ) (s₀ + δ)) : (core c a k₀ s).1 ∈ W ↔ s = s₀ := by
  rw [core_eq_of_standard hτ hstd (abs_sub_le_iff_mem_Icc.2 hs), hψ.fst_mem_wall_iff]
  simp [sub_eq_zero]

/-- Along a standard window the first coordinate of the shadow of the core, read in the base
chart, has derivative `1`, the two ends of the window included. -/
theorem IsWallChart.deriv_chart_core_of_standard (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I X c a) (hδ : 0 < δ) (hτ : 0 ≤ τ)
    (hwin : Icc (s₀ - δ) (s₀ + δ) ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hstd : ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ →
      Sum.elim c a k₀ (s, t) = ψ !₂[s - s₀, 0, z₀ + t]) {s : ℝ}
    (hs : s ∈ Icc (s₀ - δ) (s₀ + δ)) :
    deriv (fun s' => e (core c a k₀ s').1 0) s = 1 := by
  have hd : DifferentiableAt ℝ (fun s' => e (core c a k₀ s').1) s :=
    hψ.differentiableAt_chart_core hg (interior_subset (hwin hs))
      (hψ.core_mem_source_of_standard hτ hstd hs)
  refine deriv_eq_one_of_forall_mem_Icc (p := s₀ - δ) (q := s₀ + δ) (s₀ := s₀) (by linarith) hs
    (differentiableAt_euclidean.1 hd 0) fun s' hs' => ?_
  rw [core_eq_of_standard hτ hstd (abs_sub_le_iff_mem_Icc.2 hs'), hψ.isFibreChart.chart_proj,
    Reidemeister.shadowL_apply_zero]
  simp

end Standard

end Skein.KRel
