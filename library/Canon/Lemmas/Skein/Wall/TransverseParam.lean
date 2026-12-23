/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Moves
import Canon.Lemmas.Skein.Wall.WallComponents

/-!
# Parametrisations in vertical position at a wall

A stated tangle is transverse to the wall over a wall curve `W`
(`Skein.StatedTangle.IsWallTransverse`) when it has a parametrisation by bands which crosses the
wall vertically and transversally, with distinct heights over each connected component of `W`.
This file names that property of a parametrisation, so that constructions can carry it along
with the parametrisation, and records that a crossing of the wall is a crossing of the wall over
the connected component of the crossing point.

## Main definitions and results

* `Skein.KRel.IsWallVertical I W c a`: the bands `c`, `a` cross the wall over `W` vertically and
  transversally, and their points over one connected component of `W` have distinct heights.
* `Skein.KRel.isTransverseAtB_connectedComponentIn`: a curve which crosses a wall curve
  transversally crosses the connected component of the crossing point transversally.
* `Skein.KRel.IsWallVertical.isWallTransverse`: the stated tangle of a parametrisation in
  vertical position is transverse to the wall.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {W : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
  {a : Fin m → ℝ × ℝ → S × ℝ}

variable (I) in
/-- The bands parametrised by `c` and `a` are in *vertical position* at the wall over `W`: they
cross `W × ℝ` vertically and transversally (`Skein.IsVerticalCrossing`) at every parameter whose
point lies over `W`, and two different points of the bands over one connected component of `W`
have different heights. -/
def IsWallVertical (W : Set S) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) : Prop :=
  (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (c i p).1 ∈ W → IsVerticalCrossing I W (c i) p) ∧
  (∀ j, ∀ p ∈ bandRect, (a j p).1 ∈ W → IsVerticalCrossing I W (a j) p) ∧
  ∀ p ∈ bandSystemSet c a, ∀ q ∈ bandSystemSet c a, p.1 ∈ W → q.1 ∈ W →
    connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q

/-- A curve which crosses a wall curve transversally at a point crosses the connected component
of that point transversally. -/
theorem isTransverseAtB_connectedComponentIn (hE : Module.finrank ℝ E = 2)
    (hW : IsWallCurve I W) {γ : ℝ → S} {t : ℝ} (h : IsTransverseAtB I W γ t) (x : S)
    (hx : γ t ∈ connectedComponentIn W x) :
    IsTransverseAtB I (connectedComponentIn W x) γ t := by
  obtain ⟨U, hU, φ, hφ, hWU, d, hd, hder⟩ := h
  obtain ⟨V, hV, hWV⟩ := hW.exists_isOpen_inter_eq_connectedComponentIn hE x
  have hγV : γ t ∈ V := by
    have h1 : γ t ∈ W ∩ V := hWV ▸ hx
    exact h1.2
  refine ⟨U ∩ V, Filter.inter_mem hU (hV.mem_nhds hγV), φ, hφ.mono inter_subset_left, ?_,
    d, hd, hder⟩
  ext z
  constructor
  · rintro ⟨hz, hzU, hzV⟩
    have h1 : z ∈ {z ∈ U | φ z = 0} := hWU ▸ ⟨connectedComponentIn_subset W x hz, hzU⟩
    exact ⟨⟨hzU, hzV⟩, h1.2⟩
  · rintro ⟨⟨hzU, hzV⟩, hz0⟩
    have h1 : z ∈ W ∩ U := hWU ▸ (⟨hzU, hz0⟩ : z ∈ {z ∈ U | φ z = 0})
    have h2 : z ∈ W ∩ V := ⟨h1.1, hzV⟩
    rw [hWV] at h2
    exact ⟨h2, hzU, hzV⟩

/-- A band which crosses the wall over a wall curve vertically and transversally at a parameter
crosses the wall over the connected component of its point vertically and transversally. -/
theorem isVerticalCrossing_connectedComponentIn (hE : Module.finrank ℝ E = 2)
    (hW : IsWallCurve I W) {b : ℝ × ℝ → S × ℝ} {p : ℝ × ℝ} (h : IsVerticalCrossing I W b p)
    (x : S) (hx : (b p).1 ∈ connectedComponentIn W x) :
    IsVerticalCrossing I (connectedComponentIn W x) b p :=
  ⟨h.1, h.2.1, isTransverseAtB_connectedComponentIn hE hW h.2.2 x hx⟩

omit [FiniteDimensional ℝ E] in
/-- **Vertical position gives transversality to the wall.**  The stated tangle of a
parametrisation which is in vertical position at the wall over `W` is transverse to the
wall. -/
theorem IsWallVertical.isWallTransverse (h : IsWallVertical I W c a)
    (hp : IsTangleParam I (I.boundary S) c a) (σ : Fin m → Bool → ℤˣ) :
    (StatedTangle.ofParam hp σ).IsWallTransverse W :=
  ⟨n, m, c, a, σ, hp, rfl, h.1, h.2.1, h.2.2⟩

end Skein.KRel
