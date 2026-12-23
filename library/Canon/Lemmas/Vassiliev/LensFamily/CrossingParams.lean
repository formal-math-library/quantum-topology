/-
The crossings of the lenses of the polygon of a normal form.
-/
import Canon.Lemmas.Vassiliev.LensFamily.Curtain

/-!
# The crossings of the lenses

The parameters of the crossings of the two pieces of the polygon of a normal form around its
double points (`Vassiliev.IsCrossingParams`), and the points in which the polygon meets the
curtain of a lens: the edges of the lens and the lower point of the crossing.
-/

open scoped Manifold ContDiff

namespace Vassiliev

open PolyLink Knot

variable {k : ℕ}

/-- The height of a point of a segment. -/
theorem lineMap_apply_two (A B : R3) (s : ℝ) :
    (AffineMap.lineMap A B s : R3) 2 = (1 - s) * A 2 + s * B 2 := by
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- A convex combination of two numbers that are at least `c` is at least `c`. -/
theorem le_convex {c p q s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hp : c ≤ p) (hq : c ≤ q) :
    c ≤ (1 - s) * p + s * q := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hp), mul_nonneg h0 (sub_nonneg.2 hq)]

/-- A convex combination of two numbers that are at most `c` is at most `c`. -/
theorem convex_le {c p q s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hp : p ≤ c) (hq : q ≤ c) :
    (1 - s) * p + s * q ≤ c := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hp), mul_nonneg h0 (sub_nonneg.2 hq)]

/-- The parameters `S l`, `T l` are those of the crossings of the two pieces of the polygon
around the double points: the points of the path at `S l`, near `a l`, and at `T l`, near `b l`,
are on one vertical line, and they are the only such points in the windows. -/
def IsCrossingParams (N : ℕ) (v : ℤ → R3) (a b : Fin k → ℝ) (η e : ℝ) (S T : Fin k → ℝ) : Prop :=
  ∀ l, |S l - a l| ≤ 4 * e ∧ |T l - b l| ≤ 4 * e ∧
    SameProj (polyPath N v (S l)) (polyPath N v (T l)) ∧
    ∀ s' t', |s' - a l| ≤ 7 / 2 * η → |t' - b l| ≤ 7 / 2 * η →
      SameProj (polyPath N v s') (polyPath N v t') → s' = S l ∧ t' = T l

namespace IsLensPolygon

variable {κ : ℝ → R3} {ζ : Fin k → ℝ → ℝ} {a b : Fin k → ℝ} {up : Fin k → Bool} {η μ : ℝ}
  {x y : Fin k → R3} {N : ℕ} {P : PolyLink 1} {v : ℤ → R3} {ρ e ν ρ₃ : ℝ} {S T : Fin k → ℝ}

/-- The crossing parameters exist. -/
theorem exists_isCrossingParams (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃) :
    ∃ S T : Fin k → ℝ, IsCrossingParams N v a b η e S T := by
  choose S T hST using h.exists_crossing
  exact ⟨S, T, hST⟩

/-- **The polygonal knot meets a curtain only in the lens and in the lower point of the
crossing.** -/
theorem mem_curtain_cases (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃)
    (hc : IsCrossingParams N v a b η e S T) {l : Fin k} {p : R3} (hp : p ∈ P.carrier)
    (hpc : p ∈ P.curtain (lensD N v ζ up) l) :
    p = polyPath N v (T l) ∨ ∃ ed ∈ P.edges,
      (lensD N v ζ up l ed.1 ≠ 0 ∨ lensD N v ζ up l ed.2 ≠ 0) ∧ p ∈ segment ℝ ed.1 ed.2 := by
  have hη := h.windowed.eta_pos
  obtain ⟨ed₁, t, he₁, hl₁, ht, hmem, hpt⟩ := h.exists_param_of_mem_curtain hpc
  obtain ⟨ed, he, hseg⟩ := hp
  obtain ⟨j, -, s, h0, h1, -, rfl⟩ := h.exists_param_of_mem_segment he hseg
  rcases h.nearMod_of_sameProj (ht.trans (by linarith)) hpt.symm with ⟨m, hm⟩ | ⟨m, hm⟩
  · right
    refine ⟨ed₁, he₁, hl₁, ?_⟩
    have e1 : t = 2 * Real.pi * j / N + s * (2 * Real.pi / N) - m * (2 * Real.pi) :=
      h.eq_of_sameProj_a (ht.trans (by linarith))
        (by
          rw [show 2 * Real.pi * j / N + s * (2 * Real.pi / N) - m * (2 * Real.pi) - a l =
            2 * Real.pi * j / N + s * (2 * Real.pi / N) - a l - m * (2 * Real.pi) by ring]
          exact hm.trans (by linarith))
        (by rw [polyPath_sub_int_mul h.periodic]; exact hpt.symm)
    rw [← polyPath_sub_int_mul h.periodic _ m, ← e1]
    exact hmem
  · left
    have h2 := (hc l).2.2.2 t (2 * Real.pi * j / N + s * (2 * Real.pi / N) - m * (2 * Real.pi))
      (ht.trans (by linarith))
      (by
        rw [show 2 * Real.pi * j / N + s * (2 * Real.pi / N) - m * (2 * Real.pi) - b l =
          2 * Real.pi * j / N + s * (2 * Real.pi / N) - b l - m * (2 * Real.pi) by ring]
        exact hm.trans (by linarith))
      (by rw [polyPath_sub_int_mul h.periodic]; exact hpt.symm)
    rw [← h2.2, polyPath_sub_int_mul h.periodic]

/-- The bumps of the other lenses vanish in the window of `a l`. -/
theorem bump_eq_zero_a (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃) {l l' : Fin k}
    (hne : l' ≠ l) {t : ℝ} (ht : |t - a l| ≤ ν) : ζ l' t = 0 := by
  by_contra h0
  have hη := h.windowed.eta_pos
  have hν := h.nu_le
  exact h.windowed.sep_aa l l' (Ne.symm hne) t (nearMod_of_abs_le (ht.trans (by linarith)))
    ((h.bumps.support l' t h0).mono (by linarith))

/-- The bumps vanish in the window of `b l`. -/
theorem bump_eq_zero_b (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃) (l l' : Fin k)
    {t : ℝ} (ht : |t - b l| ≤ ν) : ζ l' t = 0 := by
  by_contra h0
  have hη := h.windowed.eta_pos
  have hν := h.nu_le
  exact h.windowed.sep_ab l' l t ((h.bumps.support l' t h0).mono (by linarith))
    (nearMod_of_abs_le (ht.trans (by linarith)))

/-- The height of a vertex in the window of `a l`. -/
theorem height_a_vertex (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃) {l : Fin k}
    {j : ℤ} (ht : |2 * Real.pi * j / N - a l| ≤ ν) :
    v j 2 = κ (2 * Real.pi * j / N) 2 + (if up l then 1 else -1) * ζ l (2 * Real.pi * j / N) := by
  rw [h.height j, Finset.sum_eq_single l]
  · intro l' _ hne
    rw [h.bump_eq_zero_a hne ht, mul_zero]
  · intro hl
    exact absurd (Finset.mem_univ l) hl

/-- The height of a vertex in the window of `b l`. -/
theorem height_b_vertex (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃) {l : Fin k}
    {j : ℤ} (ht : |2 * Real.pi * j / N - b l| ≤ ν) : v j 2 = κ (2 * Real.pi * j / N) 2 := by
  rw [h.height j, Finset.sum_eq_zero, add_zero]
  intro l' _
  rw [h.bump_eq_zero_b l l' ht, mul_zero]

/-- The two ends of the edge of a point of the path near a parameter are near the parameter. -/
theorem abs_floor_sub_le (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃) {t c : ℝ}
    (ht : |t - c| ≤ 4 * e) :
    |2 * Real.pi * (⌊N * t / (2 * Real.pi)⌋ : ℝ) / N - c| ≤ ν ∧
      |2 * Real.pi * ((⌊N * t / (2 * Real.pi)⌋ + 1 : ℤ) : ℝ) / N - c| ≤ ν := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast h.pos
  have h1 := floor_mul_le h.pos t
  have h2 := h.e_nu
  have e1 : 2 * Real.pi * ((⌊N * t / (2 * Real.pi)⌋ + 1 : ℤ) : ℝ) / N =
      2 * Real.pi * (⌊N * t / (2 * Real.pi)⌋ : ℝ) / N + 2 * Real.pi / N := by
    push_cast
    field_simp
  have e2 : 2 * Real.pi * ((⌊N * t / (2 * Real.pi)⌋ : ℝ) + 1) / N =
      2 * Real.pi * (⌊N * t / (2 * Real.pi)⌋ : ℝ) / N + 2 * Real.pi / N := by
    field_simp
  rw [e2] at h1
  rw [e1]
  rw [abs_le] at ht
  constructor
  · rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, ht.1, ht.2]
  · rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, ht.1, ht.2]

end IsLensPolygon

end Vassiliev
