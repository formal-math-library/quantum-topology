/-
The vertical shifts of the lenses of the polygon of a normal form.
-/
import Canon.Lemmas.Vassiliev.LensFamily.Polygon

/-!
# The vertical shifts of the lenses

The lens `l` of the polygon of a normal form shifts the vertices in the window of the first
parameter of the `l`-th double point through the other branch (`Vassiliev.lensD`). This file
locates the edges of a lens and the points of its curtain by their parameters.
-/

open scoped Manifold ContDiff

namespace Vassiliev

open PolyLink Knot

variable {k : ℕ}

/-- The vertical shift of the lens `l` at the vertices `v j` of a polygon with `N` vertices in a
period: the vertex `v j` is shifted by `-2 ζ l (2πj/N)` if `up l` and by `2 ζ l (2πj/N)`
otherwise; other points are not shifted. -/
noncomputable def lensD (N : ℕ) (v : ℤ → R3) (ζ : Fin k → ℝ → ℝ) (up : Fin k → Bool) (l : Fin k)
    (p : R3) : ℝ := by
  classical
  exact if h : ∃ j : ℤ, v j = p then
    -2 * (if up l then 1 else -1) * ζ l (2 * Real.pi * (h.choose : ℝ) / N) else 0

namespace IsLensPolygon

variable {κ : ℝ → R3} {ζ : Fin k → ℝ → ℝ} {a b : Fin k → ℝ} {up : Fin k → Bool} {η μ : ℝ}
  {x y : Fin k → R3} {N : ℕ} {P : PolyLink 1} {v : ℤ → R3} {ρ e ν ρ₃ : ℝ}

/-- The shift of the lens `l` at a vertex. -/
theorem lensD_apply (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃) (l : Fin k) (j : ℤ) :
    lensD N v ζ up l (v j) = -2 * (if up l then 1 else -1) * ζ l (2 * Real.pi * j / N) := by
  have hex : ∃ j' : ℤ, v j' = v j := ⟨j, rfl⟩
  unfold lensD
  rw [dif_pos hex]
  have h1 : polyPath N v (2 * Real.pi * (hex.choose : ℝ) / N) =
      polyPath N v (2 * Real.pi * j / N) := by
    rw [polyPath_vertex h.pos, polyPath_vertex h.pos]
    exact hex.choose_spec
  obtain ⟨m, hm⟩ := h.inj _ _ h1
  have h2 : 2 * Real.pi * (hex.choose : ℝ) / N = 2 * Real.pi * j / N + m * (2 * Real.pi) := by
    linarith
  rw [h2]
  have hp : Function.Periodic (ζ l) (2 * Real.pi) := h.bumps.periodic l
  rw [hp.int_mul m]

/-- A point that is shifted by a lens is a vertex. -/
theorem exists_of_lensD_ne (l : Fin k) {p : R3} (hp : lensD N v ζ up l p ≠ 0) :
    ∃ j : ℤ, v j = p := by
  by_contra hne
  exact hp (by unfold lensD; rw [dif_neg hne])

/-- A vertex that is shifted by the lens `l` has its parameter in the window of half-width `η`
of `a l`. -/
theorem nearMod_of_lensD_ne (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃) {l : Fin k}
    {j : ℤ} (hj : lensD N v ζ up l (v j) ≠ 0) : NearMod η (a l) (2 * Real.pi * j / N) := by
  rw [h.lensD_apply] at hj
  exact h.bumps.support l _ fun h0 => hj (by rw [h0, mul_zero])

/-- **The window of a lens edge.** The points of an edge with an end point shifted by the lens
`l` are points of the path at parameters in the window of half-width `3η/2` of `a l`. -/
theorem exists_param_of_lens (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃) {l : Fin k}
    {j : ℤ} (hj : lensD N v ζ up l (v j) ≠ 0 ∨ lensD N v ζ up l (v (j + 1)) ≠ 0) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ∃ t, |t - a l| ≤ 3 / 2 * η ∧
      polyPath N v t = AffineMap.lineMap (v j) (v (j + 1)) s := by
  have hmesh := h.mesh
  have hmp := h.mesh_pos
  have hη := h.windowed.eta_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast h.pos
  have key : ∃ m : ℤ, |2 * Real.pi * j / N + s * (2 * Real.pi / N) - m * (2 * Real.pi) - a l| ≤
      3 / 2 * η := by
    rcases hj with hj | hj
    · obtain ⟨m, hm⟩ := h.nearMod_of_lensD_ne hj
      refine ⟨m, ?_⟩
      rw [abs_le] at hm ⊢
      constructor <;> nlinarith [hm.1, hm.2]
    · obtain ⟨m, hm⟩ := h.nearMod_of_lensD_ne hj
      have e1 : 2 * Real.pi * ((j + 1 : ℤ) : ℝ) / N = 2 * Real.pi * j / N + 2 * Real.pi / N := by
        push_cast
        field_simp
      rw [e1] at hm
      refine ⟨m, ?_⟩
      rw [abs_le] at hm ⊢
      constructor <;> nlinarith [hm.1, hm.2]
  obtain ⟨m, hm⟩ := key
  refine ⟨2 * Real.pi * j / N + s * (2 * Real.pi / N) - m * (2 * Real.pi), hm, ?_⟩
  rw [polyPath_sub_int_mul h.periodic, lineMap_eq_polyPath h.pos v j h0 h1]

/-- The points of an edge of the polygonal knot are points of the path. -/
theorem exists_param_of_mem_segment (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃)
    {ed : R3 × R3} (he : ed ∈ P.edges) {p : R3} (hp : p ∈ segment ℝ ed.1 ed.2) :
    ∃ j : ℤ, ed = (v j, v (j + 1)) ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      p = AffineMap.lineMap (v j) (v (j + 1)) s ∧
      p = polyPath N v (2 * Real.pi * j / N + s * (2 * Real.pi / N)) := by
  obtain ⟨j, rfl⟩ := (h.edges ed).1 he
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨s, ⟨h0, h1⟩, rfl⟩ := hp
  exact ⟨j, rfl, s, h0, h1, rfl, lineMap_eq_polyPath h.pos v j h0 h1⟩

/-- The points of the path are points of the polygonal knot. -/
theorem polyPath_mem_carrier (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃) (t : ℝ) :
    polyPath N v t ∈ P.carrier := by
  refine ⟨(v ⌊N * t / (2 * Real.pi)⌋, v (⌊N * t / (2 * Real.pi)⌋ + 1)), (h.edges _).2 ⟨_, rfl⟩,
    ?_⟩
  rw [polyPath_eq_lineMap, segment_eq_image_lineMap]
  exact ⟨_, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩

/-- The points of a curtain are on vertical lines through points of the path at parameters in
the window of half-width `3η/2` of `a l`. -/
theorem exists_param_of_mem_curtain (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃)
    {l : Fin k} {p : R3} (hp : p ∈ P.curtain (lensD N v ζ up) l) :
    ∃ (ed : R3 × R3) (t : ℝ), ed ∈ P.edges ∧
      (lensD N v ζ up l ed.1 ≠ 0 ∨ lensD N v ζ up l ed.2 ≠ 0) ∧ |t - a l| ≤ 3 / 2 * η ∧
      polyPath N v t ∈ segment ℝ ed.1 ed.2 ∧ SameProj p (polyPath N v t) := by
  obtain ⟨ed, he, hl, s, ⟨h0, h1⟩, τ, -, rfl⟩ := hp
  obtain ⟨j, rfl⟩ := (h.edges ed).1 he
  obtain ⟨t, ht, hpt⟩ := h.exists_param_of_lens hl h0 h1
  refine ⟨_, t, he, hl, ht, ?_, ?_⟩
  · rw [hpt, segment_eq_image_lineMap]
    exact ⟨s, ⟨h0, h1⟩, rfl⟩
  · rw [hpt]
    exact sameProj_withHeight _ _

end IsLensPolygon

end Vassiliev
