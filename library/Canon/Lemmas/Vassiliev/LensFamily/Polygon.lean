/-
The polygon of a lens family and its key properties.
-/
import Canon.Lemmas.Vassiliev.LensFamily.PolyPath

/-!
# The polygon of a lens family

The data of a polygonal knot inscribed in the base corner of a singular curve in normal form
(`Vassiliev.IsLensPolygon`), and its key properties: a point of the polygon over a point of the
piece around a double point lies in one of the two windows of the double point, and the two
pieces of the polygon in these windows cross exactly once.
-/

open scoped Manifold ContDiff

namespace Vassiliev

open PolyLink Knot

variable {k : ℕ}

/-- The data of the polygonal approximation of the corners of a normal form: the polygonal knot
`P` with the vertices `v j`, `N` of them in a period, inscribed in the base corner of the curve
`κ` with the bumps `ζ`, within the tolerances `ρ`, `e`, `ν`, `ρ₃`. -/
structure IsLensPolygon (κ : ℝ → R3) (ζ : Fin k → ℝ → ℝ) (a b : Fin k → ℝ) (up : Fin k → Bool)
    (η μ : ℝ) (x y : Fin k → R3) (N : ℕ) (P : PolyLink 1) (v : ℤ → R3) (ρ e ν ρ₃ : ℝ) :
    Prop where
  /-- The curve has windows. -/
  windowed : IsWindowed κ a b up η μ x y
  /-- The bumps. -/
  bumps : IsBumpSystem ζ a η
  /-- There are vertices. -/
  pos : 0 < N
  /-- The edges of the polygonal knot join consecutive vertices. -/
  edges : ∀ e, e ∈ P.edges ↔ ∃ j : ℤ, e = (v j, v (j + 1))
  /-- The sequence of vertices is periodic. -/
  periodic : ∀ j : ℤ, v (j + N) = v j
  /-- The polygon is simple. -/
  inj : ∀ s t, polyPath N v s = polyPath N v t → ∃ m : ℤ, s - t = m * (2 * Real.pi)
  /-- The heights of the vertices are those of the base corner. -/
  height : ∀ j : ℤ, v j 2 = κ (2 * Real.pi * j / N) 2 +
    ∑ l, (if up l then 1 else -1) * ζ l (2 * Real.pi * j / N)
  /-- The mesh is small. -/
  mesh : 2 * Real.pi / N ≤ η / 2
  /-- The polygon is horizontally close to the curve. -/
  near : ∀ t, |polyPath N v t 0 - κ t 0| ≤ ρ ∧ |polyPath N v t 1 - κ t 1| ≤ ρ
  /-- The rates of the coordinates on the window of `a l`. -/
  rate_a : ∀ l s t, a l - 7 / 2 * η ≤ s → s ≤ t → t ≤ a l + 7 / 2 * η →
    3 / 4 * (t - s) ≤ dot2 (x l) (polyPath N v t) - dot2 (x l) (polyPath N v s) ∧
    dot2 (x l) (polyPath N v t) - dot2 (x l) (polyPath N v s) ≤ 5 / 4 * (t - s) ∧
    |dot2 (y l) (polyPath N v t) - dot2 (y l) (polyPath N v s)| ≤ 1 / 4 * (t - s)
  /-- The rates of the coordinates on the window of `b l`. -/
  rate_b : ∀ l s t, b l - 7 / 2 * η ≤ s → s ≤ t → t ≤ b l + 7 / 2 * η →
    3 / 4 * (t - s) ≤ dot2 (y l) (polyPath N v t) - dot2 (y l) (polyPath N v s) ∧
    dot2 (y l) (polyPath N v t) - dot2 (y l) (polyPath N v s) ≤ 5 / 4 * (t - s) ∧
    |dot2 (x l) (polyPath N v t) - dot2 (x l) (polyPath N v s)| ≤ 1 / 4 * (t - s)
  /-- The edges that start in the windows run counterclockwise. -/
  cross_pos : ∀ l (j : ℤ), (|2 * Real.pi * j / N - a l| ≤ 7 / 2 * η ∨
    |2 * Real.pi * j / N - b l| ≤ 7 / 2 * η) → 0 < cross2 (v j) (v (j + 1))
  /-- The horizontal tolerance is small against the separation. -/
  rho_le : 8 * ρ ≤ μ
  /-- The tolerance of the crossings. -/
  e_le : ∀ l, 2 * ρ * (|x l 0| + |x l 1|) ≤ e ∧ 2 * ρ * (|y l 0| + |y l 1|) ≤ e
  /-- The radius of control is positive. -/
  nu_pos : 0 < ν
  /-- The radius of control is at most the half-width of the bumps. -/
  nu_le : ν ≤ η
  /-- The crossings and the edges through them are within the radius of control. -/
  e_nu : 4 * e + 2 * Real.pi / N ≤ ν
  /-- A bump is large near its parameter. -/
  bump_ge : ∀ l t, |t - a l| ≤ ν → 3 / 4 ≤ ζ l t
  /-- The height of the curve near `a l`. -/
  height_a : ∀ l t, |t - a l| ≤ ν → |κ t 2 - κ (a l) 2| ≤ 1 / 8
  /-- The height of the curve near `b l`. -/
  height_b : ∀ l t, |t - b l| ≤ ν → |κ t 2 - κ (b l) 2| ≤ 1 / 8
  /-- The projection of the curve near `b l`. -/
  near_b : ∀ l t, |t - b l| ≤ ν →
    |κ t 0 - κ (b l) 0| ≤ ρ₃ / 2 ∧ |κ t 1 - κ (b l) 1| ≤ ρ₃ / 2
  /-- The horizontal tolerance is small against the angles. -/
  rho_le' : ρ ≤ ρ₃ / 2
  /-- Points near two double points are at different angles. -/
  cross_ne : ∀ l l', l ≠ l' → ∀ z z' : R3, |z 0 - κ (a l) 0| ≤ ρ₃ → |z 1 - κ (a l) 1| ≤ ρ₃ →
    |z' 0 - κ (a l') 0| ≤ ρ₃ → |z' 1 - κ (a l') 1| ≤ ρ₃ → cross2 z z' ≠ 0

namespace IsLensPolygon

variable {κ : ℝ → R3} {ζ : Fin k → ℝ → ℝ} {a b : Fin k → ℝ} {up : Fin k → Bool} {η μ : ℝ}
  {x y : Fin k → R3} {N : ℕ} {P : PolyLink 1} {v : ℤ → R3} {ρ e ν ρ₃ : ℝ}

/-- The tolerances are not negative. -/
theorem rho_nonneg (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃) : 0 ≤ ρ :=
  (abs_nonneg _).trans (h.near 0).1

/-- The mesh is positive. -/
theorem mesh_pos (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃) :
    0 < 2 * Real.pi / N :=
  div_pos Real.two_pi_pos (by exact_mod_cast h.pos)

/-- **Separation.** A point of the polygon on a vertical line with a point of the piece around
`a l` has its parameter in the window of `a l` or of `b l`. -/
theorem nearMod_of_sameProj (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃) {l : Fin k}
    {t t' : ℝ} (ht : |t - a l| ≤ 2 * η) (hs : SameProj (polyPath N v t) (polyPath N v t')) :
    NearMod (3 * η) (a l) t' ∨ NearMod (3 * η) (b l) t' := by
  by_contra hne
  rw [not_or] at hne
  have h1 := h.windowed.sep l t t' ht hne.1 hne.2
  have hμ := h.windowed.mu_pos
  have hρ := h.rho_le
  obtain ⟨n0, n1⟩ := h.near t
  obtain ⟨n0', n1'⟩ := h.near t'
  have e0 : |κ t 0 - κ t' 0| ≤ 2 * ρ := by
    have e : κ t 0 - κ t' 0 = -(polyPath N v t 0 - κ t 0) + (polyPath N v t' 0 - κ t' 0) := by
      rw [hs.1]
      ring
    rw [e]
    calc |-(polyPath N v t 0 - κ t 0) + (polyPath N v t' 0 - κ t' 0)|
        ≤ |-(polyPath N v t 0 - κ t 0)| + |polyPath N v t' 0 - κ t' 0| := abs_add_le _ _
      _ ≤ 2 * ρ := by rw [abs_neg]; linarith
  have e1 : |κ t 1 - κ t' 1| ≤ 2 * ρ := by
    have e : κ t 1 - κ t' 1 = -(polyPath N v t 1 - κ t 1) + (polyPath N v t' 1 - κ t' 1) := by
      rw [hs.2]
      ring
    rw [e]
    calc |-(polyPath N v t 1 - κ t 1) + (polyPath N v t' 1 - κ t' 1)|
        ≤ |-(polyPath N v t 1 - κ t 1)| + |polyPath N v t' 1 - κ t' 1| := abs_add_le _ _
      _ ≤ 2 * ρ := by rw [abs_neg]; linarith
  linarith

/-- The covectors of a window are independent. -/
theorem cross2_ne (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃) (l : Fin k) :
    cross2 (x l) (y l) ≠ 0 := by
  intro h0
  have := h.windowed.up_iff l
  rw [h0, mul_zero] at this
  exact lt_irrefl _ this

/-- **The projection is injective on the window of `a l`.** -/
theorem eq_of_sameProj_a (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃) {l : Fin k}
    {s t : ℝ} (hs : |s - a l| ≤ 7 / 2 * η) (ht : |t - a l| ≤ 7 / 2 * η)
    (hp : SameProj (polyPath N v s) (polyPath N v t)) : s = t := by
  have key : ∀ s t : ℝ, |s - a l| ≤ 7 / 2 * η → |t - a l| ≤ 7 / 2 * η → s ≤ t →
      SameProj (polyPath N v s) (polyPath N v t) → s = t := by
    intro s t hs ht hst hp
    have h1 := (h.rate_a l s t (by linarith [(abs_le.1 hs).1]) hst
      (by linarith [(abs_le.1 ht).2])).1
    have h2 : dot2 (x l) (polyPath N v t) = dot2 (x l) (polyPath N v s) := by
      simp [dot2, hp.1, hp.2]
    rw [h2, sub_self] at h1
    linarith
  rcases le_total s t with hst | hst
  · exact key s t hs ht hst hp
  · exact (key t s ht hs hst hp.symm).symm

/-- **The two pieces of the polygon around a double point cross exactly once.** -/
theorem exists_crossing (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃) (l : Fin k) :
    ∃ s t, |s - a l| ≤ 4 * e ∧ |t - b l| ≤ 4 * e ∧
      SameProj (polyPath N v s) (polyPath N v t) ∧
      ∀ s' t', |s' - a l| ≤ 7 / 2 * η → |t' - b l| ≤ 7 / 2 * η →
        SameProj (polyPath N v s') (polyPath N v t') → s' = s ∧ t' = t := by
  have hmesh := h.mesh_pos
  have hη := h.windowed.eta_pos
  have hr : 8 * e ≤ 7 / 2 * η := by
    have := h.e_nu
    have := h.nu_le
    linarith
  obtain ⟨n0, n1⟩ := h.near (a l)
  obtain ⟨n0', n1'⟩ := h.near (b l)
  have hd := h.windowed.double l
  have c0 : |(polyPath N v (a l) - polyPath N v (b l)) 0| ≤ 2 * ρ := by
    have e' : (polyPath N v (a l) - polyPath N v (b l)) 0 =
        (polyPath N v (a l) 0 - κ (a l) 0) + -(polyPath N v (b l) 0 - κ (b l) 0) := by
      rw [PiLp.sub_apply, hd]
      ring
    rw [e']
    calc _ ≤ |polyPath N v (a l) 0 - κ (a l) 0| + |-(polyPath N v (b l) 0 - κ (b l) 0)| :=
          abs_add_le _ _
      _ ≤ 2 * ρ := by rw [abs_neg]; linarith
  have c1 : |(polyPath N v (a l) - polyPath N v (b l)) 1| ≤ 2 * ρ := by
    have e' : (polyPath N v (a l) - polyPath N v (b l)) 1 =
        (polyPath N v (a l) 1 - κ (a l) 1) + -(polyPath N v (b l) 1 - κ (b l) 1) := by
      rw [PiLp.sub_apply, hd]
      ring
    rw [e']
    calc _ ≤ |polyPath N v (a l) 1 - κ (a l) 1| + |-(polyPath N v (b l) 1 - κ (b l) 1)| :=
          abs_add_le _ _
      _ ≤ 2 * ρ := by rw [abs_neg]; linarith
  have h0x : |dot2 (x l) (polyPath N v (a l)) - dot2 (x l) (polyPath N v (b l))| ≤ e := by
    rw [← dot2_sub]
    refine (abs_dot2_le _ _ c0 c1).trans ?_
    have := (h.e_le l).1
    linarith
  have h0y : |dot2 (y l) (polyPath N v (a l)) - dot2 (y l) (polyPath N v (b l))| ≤ e := by
    rw [← dot2_sub]
    refine (abs_dot2_le _ _ c0 c1).trans ?_
    have := (h.e_le l).2
    linarith
  exact exists_unique_crossing (h.cross2_ne l) hr (h.rate_a l) (h.rate_b l) h0x h0y

end IsLensPolygon

end Vassiliev
