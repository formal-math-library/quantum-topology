/-
Transversality and angles of the marked crossings of the polygon of a normal form.
-/
import Canon.Lemmas.Vassiliev.LensFamily.Center

/-!
# Transversality and angles of the marked crossings

The edges of the polygon of a normal form through the two points of a marked crossing cross
with the sign of the double point, and the marked crossings are at pairwise different angles.
-/

open scoped Manifold ContDiff

namespace Vassiliev

open PolyLink Knot

variable {k : ℕ}

namespace IsLensPolygon

variable {κ : ℝ → R3} {ζ : Fin k → ℝ → ℝ} {a b : Fin k → ℝ} {up : Fin k → Bool} {η μ : ℝ}
  {x y : Fin k → R3} {N : ℕ} {P : PolyLink 1} {v : ℤ → R3} {ρ e ν ρ₃ : ℝ} {S T : Fin k → ℝ}

/-- An edge through a point of the path near a parameter `c` joins two points of the path at
parameters near `c`, a mesh apart. -/
theorem exists_edge_params (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃) {τ c : ℝ}
    (hτ : |τ - c| ≤ 4 * e) {j : ℤ} (hmem : polyPath N v τ ∈ segment ℝ (v j) (v (j + 1))) :
    ∃ t₀ : ℝ, c - ν ≤ t₀ ∧ t₀ + 2 * Real.pi / N ≤ c + ν ∧ polyPath N v t₀ = v j ∧
      polyPath N v (t₀ + 2 * Real.pi / N) = v (j + 1) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast h.pos
  have hmp := h.mesh_pos
  have henu := h.e_nu
  rw [segment_eq_image_lineMap] at hmem
  obtain ⟨s, ⟨h0, h1⟩, hs⟩ := hmem
  rw [lineMap_eq_polyPath h.pos v j h0 h1] at hs
  obtain ⟨m, hm⟩ := h.inj _ _ hs
  have e1 : 2 * Real.pi * ((j + 1 : ℤ) : ℝ) / N = 2 * Real.pi * j / N + 2 * Real.pi / N := by
    push_cast
    field_simp
  rw [abs_le] at hτ
  refine ⟨2 * Real.pi * j / N - m * (2 * Real.pi), ?_, ?_, ?_, ?_⟩
  · nlinarith [hτ.1, hτ.2]
  · nlinarith [hτ.1, hτ.2]
  · rw [polyPath_sub_int_mul h.periodic, polyPath_vertex h.pos]
  · rw [show 2 * Real.pi * j / N - m * (2 * Real.pi) + 2 * Real.pi / N =
      2 * Real.pi * ((j + 1 : ℤ) : ℝ) / N - m * (2 * Real.pi) by rw [e1]; ring,
      polyPath_sub_int_mul h.periodic, polyPath_vertex h.pos]

/-- The direction of an edge through a point of the path near `a l`. -/
theorem rate_edge_a (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃) {l : Fin k} {τ : ℝ}
    (hτ : |τ - a l| ≤ 4 * e) {j : ℤ} (hmem : polyPath N v τ ∈ segment ℝ (v j) (v (j + 1))) :
    3 / 4 * (2 * Real.pi / N) ≤ dot2 (x l) (v (j + 1) - v j) ∧
      |dot2 (y l) (v (j + 1) - v j)| ≤ 1 / 4 * (2 * Real.pi / N) := by
  have hη := h.windowed.eta_pos
  have hν := h.nu_le
  have hmp := h.mesh_pos
  obtain ⟨t₀, h1, h2, e0, e1⟩ := h.exists_edge_params hτ hmem
  have hr := h.rate_a l t₀ (t₀ + 2 * Real.pi / N) (by linarith) (by linarith) (by linarith)
  rw [e0, e1, ← dot2_sub, ← dot2_sub, show t₀ + 2 * Real.pi / N - t₀ = 2 * Real.pi / N by ring]
    at hr
  exact ⟨hr.1, hr.2.2⟩

/-- The direction of an edge through a point of the path near `b l`. -/
theorem rate_edge_b (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃) {l : Fin k} {τ : ℝ}
    (hτ : |τ - b l| ≤ 4 * e) {j : ℤ} (hmem : polyPath N v τ ∈ segment ℝ (v j) (v (j + 1))) :
    3 / 4 * (2 * Real.pi / N) ≤ dot2 (y l) (v (j + 1) - v j) ∧
      |dot2 (x l) (v (j + 1) - v j)| ≤ 1 / 4 * (2 * Real.pi / N) := by
  have hη := h.windowed.eta_pos
  have hν := h.nu_le
  have hmp := h.mesh_pos
  obtain ⟨t₀, h1, h2, e0, e1⟩ := h.exists_edge_params hτ hmem
  have hr := h.rate_b l t₀ (t₀ + 2 * Real.pi / N) (by linarith) (by linarith) (by linarith)
  rw [e0, e1, ← dot2_sub, ← dot2_sub, show t₀ + 2 * Real.pi / N - t₀ = 2 * Real.pi / N by ring]
    at hr
  exact ⟨hr.1, hr.2.2⟩

/-- **The edges through the two points of a marked crossing cross with the sign `up l`.** -/
theorem det_crossing (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃)
    (hc : IsCrossingParams N v a b η e S T) (l : Fin k) {ed : R3 × R3} (he : ed ∈ P.edges)
    (hX : polyPath N v (S l) ∈ segment ℝ ed.1 ed.2) {ed' : R3 × R3} (he' : ed' ∈ P.edges)
    (hY : polyPath N v (T l) ∈ segment ℝ ed'.1 ed'.2) :
    0 < (if up l then 1 else -1 : ℝ) * cross2 (ed.2 - ed.1) (ed'.2 - ed'.1) := by
  obtain ⟨j, rfl⟩ := (h.edges ed).1 he
  obtain ⟨j', rfl⟩ := (h.edges ed').1 he'
  have hmp := h.mesh_pos
  obtain ⟨r1, r2⟩ := h.rate_edge_a (hc l).1 hX
  obtain ⟨r3, r4⟩ := h.rate_edge_b (hc l).2.1 hY
  rw [abs_le] at r2 r4
  have hdet : 0 < cross2 (x l) (y l) * cross2 (v (j + 1) - v j) (v (j' + 1) - v j') := by
    rw [cross2_mul_cross2]
    nlinarith [r2.1, r2.2, r4.1, r4.2, mul_pos hmp hmp]
  have hup := h.windowed.up_iff l
  have hu : (if up l then 1 else -1 : ℝ) * (if up l then 1 else -1 : ℝ) = 1 := by
    split_ifs <;> norm_num
  have h3 : 0 < ((if up l then 1 else -1 : ℝ) * cross2 (x l) (y l)) *
      ((if up l then 1 else -1 : ℝ) * cross2 (v (j + 1) - v j) (v (j' + 1) - v j')) := by
    have e' : ((if up l then 1 else -1 : ℝ) * cross2 (x l) (y l)) *
        ((if up l then 1 else -1 : ℝ) * cross2 (v (j + 1) - v j) (v (j' + 1) - v j')) =
        ((if up l then 1 else -1 : ℝ) * (if up l then 1 else -1 : ℝ)) *
          (cross2 (x l) (y l) * cross2 (v (j + 1) - v j) (v (j' + 1) - v j')) := by ring
    rw [e', hu, one_mul]
    exact hdet
  exact (mul_pos_iff_of_pos_left hup).1 h3

/-- **The marked crossings are at pairwise different angles.** -/
theorem cross2_crossing_ne (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃)
    (hc : IsCrossingParams N v a b η e S T) {l l' : Fin k} (hne : l ≠ l') :
    cross2 (polyPath N v (T l)) (polyPath N v (T l')) ≠ 0 := by
  have hmp := h.mesh_pos
  have henu := h.e_nu
  have hρ := h.rho_le'
  have key : ∀ l : Fin k, |polyPath N v (T l) 0 - κ (a l) 0| ≤ ρ₃ ∧
      |polyPath N v (T l) 1 - κ (a l) 1| ≤ ρ₃ := by
    intro l
    obtain ⟨n0, n1⟩ := h.near (T l)
    obtain ⟨m0, m1⟩ := h.near_b l (T l) ((hc l).2.1.trans (by linarith))
    rw [h.windowed.double l]
    constructor
    · calc |polyPath N v (T l) 0 - κ (b l) 0|
          = |(polyPath N v (T l) 0 - κ (T l) 0) + (κ (T l) 0 - κ (b l) 0)| := by ring_nf
        _ ≤ |polyPath N v (T l) 0 - κ (T l) 0| + |κ (T l) 0 - κ (b l) 0| := abs_add_le _ _
        _ ≤ ρ₃ := by linarith
    · calc |polyPath N v (T l) 1 - κ (b l) 1|
          = |(polyPath N v (T l) 1 - κ (T l) 1) + (κ (T l) 1 - κ (b l) 1)| := by ring_nf
        _ ≤ |polyPath N v (T l) 1 - κ (T l) 1| + |κ (T l) 1 - κ (b l) 1| := abs_add_le _ _
        _ ≤ ρ₃ := by linarith
  exact h.cross_ne l l' hne _ _ (key l).1 (key l).2 (key l').1 (key l').2

end IsLensPolygon

end Vassiliev
