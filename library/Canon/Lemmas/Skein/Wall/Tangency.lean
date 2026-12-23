/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.WallChartChange
import Canon.Lemmas.Skein.Wall.WallGap

/-!
# Tangencies of the cores of a family of germs of tangles with a wall

The cores of a family of germs of tangles (`Skein.KRel.IsTangleGermFamily`) are read in a wall
chart (`Skein.KRel.IsWallChart`), in which the wall is the line `x = 0`.  A core is tangent to
the wall where the first coordinate of its shadow and the derivative of this coordinate along
the core vanish.

## Main definitions

* `Skein.KRel.IsTangentAt e C A u k s`: at the time `u` the core of the component `k` is tangent
  to the wall at the parameter `s`, in the chart `e`.
* `Skein.KRel.IsTangencyEvent e C A u₀ k s₀`: a nondegenerate tangency at an interior time and
  an interior parameter, where the core is neither horizontal nor vertical.

## Main results

* `Skein.KRel.IsWallChart.contDiffAt_fibreInv_core`: the coordinates in a wall chart of the
  cores of a family are smooth functions of the time and the parameter.
* `Skein.KRel.IsWallChart.fibreInv_apply_zero`,
  `Skein.KRel.IsWallChart.fibreInv_apply_two`: the first of these coordinates is the first
  coordinate of the shadow in the base chart, the third is the height.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {S : Type*} [TopologicalSpace S]

/-- At the time `u` the core of the component `k` of the family is tangent to the wall at the
parameter `s`, read in the chart `e` in which the wall is the line `x = 0`: the point lies over
the domain of `e`, on the wall, and the first coordinate of the shadow of the core has
derivative zero there. -/
def IsTangentAt (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))) {n m : ℕ}
    (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ) (u : ℝ)
    (k : Fin n ⊕ Fin m) (s : ℝ) : Prop :=
  (core (C u) (A u) k s).1 ∈ e.source ∧ e (core (C u) (A u) k s).1 0 = 0 ∧
    deriv (fun s' => e (core (C u) (A u) k s').1 0) s = 0

/-- At the time `u₀`, strictly between `0` and `1`, the core of the component `k` of the family
has a nondegenerate tangency with the wall at the interior parameter `s₀`, read in the chart
`e`: the second derivative along the core of the first coordinate of the shadow is not zero,
the core is neither horizontal nor vertical there, and the point crosses the wall with nonzero
speed in time. -/
structure IsTangencyEvent (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))) {n m : ℕ}
    (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ) (u₀ : ℝ)
    (k : Fin n ⊕ Fin m) (s₀ : ℝ) : Prop where
  /-- The event is strictly inside the family. -/
  mem : u₀ ∈ Ioo (0 : ℝ) 1
  /-- The parameter of the tangency is an interior parameter of the core. -/
  mem_dom : s₀ ∈ interior (coreDom (n := n) (m := m) k)
  /-- The core is tangent to the wall. -/
  tangent : IsTangentAt e C A u₀ k s₀
  /-- The tangency is nondegenerate along the core. -/
  deriv2 : deriv (deriv fun s => e (core (C u₀) (A u₀) k s).1 0) s₀ ≠ 0
  /-- The core is not horizontal at the tangency. -/
  slope : deriv (fun s => (core (C u₀) (A u₀) k s).2) s₀ ≠ 0
  /-- The core is not vertical at the tangency: its shadow moves along the wall. -/
  shadow : deriv (fun s => e (core (C u₀) (A u₀) k s).1 1) s₀ ≠ 0
  /-- The core crosses the wall with nonzero speed in time. -/
  speed : deriv (fun u => e (core (C u) (A u) k s₀).1 0) u₀ ≠ 0

/-- Tangency to the wall does not depend on the parameter chosen for a point of a closed core:
for a core of period `1`, the parameters `s + z`, `z` an integer, and `s` are tangent to the
wall together. -/
theorem isTangentAt_add_intCast {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {n m : ℕ} {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ} {u : ℝ}
    {k : Fin n ⊕ Fin m} (hper : ∀ s, core (C u) (A u) k (s + 1) = core (C u) (A u) k s)
    (z : ℤ) (s : ℝ) : IsTangentAt e C A u k (s + z) ↔ IsTangentAt e C A u k s := by
  have hper' : Function.Periodic (core (C u) (A u) k) 1 := hper
  have hz : ∀ s', core (C u) (A u) k (s' + z) = core (C u) (A u) k s' := fun s' => by
    simpa using (hper'.int_mul z) s'
  have hd : deriv (fun s' => e (core (C u) (A u) k s').1 0) (s + z) =
      deriv (fun s' => e (core (C u) (A u) k s').1 0) s := by
    rw [← deriv_comp_add_const (fun s' => e (core (C u) (A u) k s').1 0) (z : ℝ) s]
    congr 1
    funext s'
    rw [hz]
  unfold IsTangentAt
  rw [hz s, hd]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H S] [FiniteDimensional ℝ E] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {W X : Set S} {n m : ℕ}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-- **The coordinates of the cores in a wall chart are smooth.**  The point of the wall chart
which is carried to the point of the core of a family of germs of tangles is a smooth function
of the time and the parameter, at the interior parameters whose point lies over the domain of
the base chart. -/
theorem IsWallChart.contDiffAt_fibreInv_core (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I X C A) {k : Fin n ⊕ Fin m} {u s : ℝ}
    (hs : s ∈ interior (coreDom (n := n) (m := m) k))
    (hsrc : (core (C u) (A u) k s).1 ∈ e.source) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Fibred.fibreInv ψ (core (C p.1) (A p.1) k p.2)) (u, s) :=
  contMDiffAt_iff_contDiffAt.1
    (ContMDiffAt.comp (g := Fibred.fibreInv ψ) (u, s)
      (hψ.isFibreChart.contMDiffAt_fibreInv (hψ.mem_range_iff.2 hsrc))
      (hG.contMDiffAt_core k hs (u := u)))

/-- The first coordinate of the shadow of a point over the domain of the base chart of a wall
chart is the first coordinate of the point of the wall chart carried to it. -/
theorem IsWallChart.fibreInv_apply_zero (hψ : IsWallChart o W e ψ) {x : S × ℝ}
    (hx : x.1 ∈ e.source) : Fibred.fibreInv ψ x 0 = e x.1 0 :=
  (hψ.chart_fst_apply_zero hx).symm

/-- The second coordinate of the shadow of a point over the domain of the base chart of a wall
chart is the second coordinate of the point of the wall chart carried to it. -/
theorem IsWallChart.fibreInv_apply_one (hψ : IsWallChart o W e ψ) {x : S × ℝ}
    (hx : x.1 ∈ e.source) : Fibred.fibreInv ψ x 1 = e x.1 1 := by
  rw [hψ.isFibreChart.chart_proj_fibreInv (hψ.mem_range_iff.2 hx),
    Reidemeister.shadowL_apply_one]

/-- The height of a point over the domain of the base chart of a wall chart is the third
coordinate of the point of the wall chart carried to it. -/
theorem IsWallChart.fibreInv_apply_two (hψ : IsWallChart o W e ψ) {x : S × ℝ}
    (hx : x.1 ∈ e.source) : Fibred.fibreInv ψ x 2 = x.2 := by
  have h := hψ.height (Fibred.fibreInv ψ x)
  rw [hψ.isFibreChart.apply_fibreInv (hψ.mem_range_iff.2 hx)] at h
  exact h.symm

end Skein.KRel
