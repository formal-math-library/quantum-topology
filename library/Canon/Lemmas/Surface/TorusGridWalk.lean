/-
Walks on the grid of the torus: shortest closed walks, and the points of an edge of the grid on
two meridians.
-/
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Walks on the grid of the torus

The torus `Circle × Circle` carries, for each mesh number `N`, the grid whose vertices are the
images of the points `Surface.TorusEven.gridPoint N v`, `v : ℤ × ℤ`, of the plane and whose
edges are the images of the segments between neighbouring points.  Two vertices of the plane
give the same vertex of the torus when they differ by a multiple of `N`.

## Main definitions and results

* `Surface.TorusEven.gridPoint`, `Surface.TorusEven.gridEdge`, `Surface.TorusEven.IsUnitStep`:
  the points, the edges and the steps of the grid.
* `Surface.TorusEven.exists_walk_forall_ne`: a shortest walk from a point to a translate of it by
  a non-zero multiple of `N` visits no two points that differ by a multiple of `N`.
* `Surface.TorusEven.finite_two_meridians_inter_gridEdge`: for an even mesh number `N ≥ 4`, an
  edge of the grid meets the two meridians `Circle × {1}` and `Circle × {-1}` in finitely many
  points.
-/

open Set

namespace Surface.TorusEven

/-! ### A shortest closed walk with a non-zero class does not revisit a vertex -/

/-- Among the walks `f 0, …, f n` in `ℤ × ℤ` along a relation `ok` which end at a translate
`f 0 + N • c`, `c ≠ 0`, of their starting point, a shortest one visits no two points that differ
by a multiple of `N`. -/
theorem exists_walk_forall_ne {N : ℤ} {ok : ℤ × ℤ → ℤ × ℤ → Prop}
    (hex : ∃ (n : ℕ) (f : ℕ → ℤ × ℤ) (c : ℤ × ℤ), c ≠ 0 ∧ f n = f 0 + N • c ∧
      ∀ k < n, ok (f k) (f (k + 1))) :
    ∃ (n : ℕ) (f : ℕ → ℤ × ℤ) (c : ℤ × ℤ), c ≠ 0 ∧ f n = f 0 + N • c ∧
      (∀ k < n, ok (f k) (f (k + 1))) ∧
      ∀ j k, j < k → k < n → ∀ d : ℤ × ℤ, f k ≠ f j + N • d := by
  classical
  obtain ⟨f, c, hc, hclosed, hstep⟩ := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, ¬ ∃ (g : ℕ → ℤ × ℤ) (e : ℤ × ℤ), e ≠ 0 ∧
      g m = g 0 + N • e ∧ ∀ k < m, ok (g k) (g (k + 1)) := fun m hm => Nat.find_min hex hm
  refine ⟨Nat.find hex, f, c, hc, hclosed, hstep, fun j k hjk hkn d hd => ?_⟩
  by_cases hd0 : d = 0
  · -- the walk returns to the same point: cut the part between `j` and `k` out
    have hfk : f k = f j := by rw [hd, hd0, smul_zero, add_zero]
    refine hmin (Nat.find hex - (k - j)) (by omega)
      ⟨fun t => if t ≤ j then f t else f (t + (k - j)), c, hc, ?_, fun t ht => ?_⟩
    · have h1 : ¬ Nat.find hex - (k - j) ≤ j := by omega
      have h2 : Nat.find hex - (k - j) + (k - j) = Nat.find hex := by omega
      simp only [h1, if_false, Nat.zero_le, if_true, h2]
      exact hclosed
    · rcases lt_trichotomy t j with htj | htj | htj
      · have h1 : t ≤ j := htj.le
        have h2 : t + 1 ≤ j := htj
        simp only [h1, h2, if_true]
        exact hstep t (by omega)
      · have h2 : ¬ t + 1 ≤ j := by omega
        have h3 : t + 1 + (k - j) = k + 1 := by omega
        simp only [htj.le, if_true, h2, if_false, h3]
        rw [htj, ← hfk]
        exact hstep k hkn
      · have h1 : ¬ t ≤ j := by omega
        have h2 : ¬ t + 1 ≤ j := by omega
        have h3 : t + 1 + (k - j) = t + (k - j) + 1 := by omega
        simp only [h1, h2, if_false, h3]
        exact hstep (t + (k - j)) (by omega)
  · -- the part between `j` and `k` is a shorter walk with a non-zero class
    refine hmin (k - j) (by omega) ⟨fun t => f (j + t), d, hd0, ?_, fun t ht => ?_⟩
    · have h1 : j + (k - j) = k := by omega
      simp only [h1, add_zero]
      exact hd
    · have h1 : j + (t + 1) = j + t + 1 := by omega
      simp only [h1]
      exact hstep (j + t) (by omega)

/-! ### The grid -/

/-- The point of the plane over the vertex `v` of the grid of mesh `2π / N`, shifted by half a
mesh in the second coordinate. -/
noncomputable def gridPoint (N : ℕ) (v : ℤ × ℤ) : ℝ × ℝ :=
  (2 * Real.pi * v.1 / N, 2 * Real.pi * v.2 / N + Real.pi / N)

/-- The edge of the torus grid between the vertices `v` and `w`: the image of the segment
between their points in the plane. -/
noncomputable def gridEdge (N : ℕ) (v w : ℤ × ℤ) : Set (Circle × Circle) :=
  Prod.map Circle.exp Circle.exp '' segment ℝ (gridPoint N v) (gridPoint N w)

/-- The four unit steps of the grid. -/
def IsUnitStep (d : ℤ × ℤ) : Prop :=
  d = (1, 0) ∨ d = (-1, 0) ∨ d = (0, 1) ∨ d = (0, -1)

/-! ### An edge of the grid meets the two meridians in finitely many points -/

/-- A real number whose image on the circle is `1` or `-1` is an integer multiple of `π`. -/
private theorem exists_int_mul_pi_of_exp {y : ℝ} (h : Circle.exp y = 1 ∨ Circle.exp y = -1) :
    ∃ m : ℤ, (m : ℝ) * Real.pi = y := by
  have him : ((Circle.exp y : Circle) : ℂ).im = 0 := by
    rcases h with h | h <;> simp [h]
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at him
  exact Real.sin_eq_zero_iff.1 him

/-- The second coordinate of a point of the segment between two points of the grid. -/
private theorem snd_combo (N : ℕ) (v w : ℤ × ℤ) (a b : ℝ) :
    (a • gridPoint N v + b • gridPoint N w).2 =
      a * (2 * Real.pi * v.2 / N + Real.pi / N) + b * (2 * Real.pi * w.2 / N + Real.pi / N) := by
  simp [gridPoint]

/-- For an even mesh number `N ≥ 4` an edge of the torus grid meets the two meridians
`Circle × {1}`, `Circle × {-1}` in finitely many points. -/
theorem finite_two_meridians_inter_gridEdge {N : ℕ} (hN : 4 ≤ N) (hNe : Even N) {v w : ℤ × ℤ}
    (h : IsUnitStep (w - v)) :
    ({p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} ∩ gridEdge N v w).Finite := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  -- the integer multiple of `π` at a point of the edge on the meridians
  have key : ∀ a b : ℝ, a + b = 1 →
      ((Prod.map Circle.exp Circle.exp (a • gridPoint N v + b • gridPoint N w)).2 = 1 ∨
        (Prod.map Circle.exp Circle.exp (a • gridPoint N v + b • gridPoint N w)).2 = -1) →
      ∃ m : ℤ, (m : ℝ) * N = 2 * v.2 + 1 + 2 * b * ((w.2 : ℝ) - v.2) := by
    intro a b hab hp
    obtain ⟨m, hm⟩ := exists_int_mul_pi_of_exp hp
    refine ⟨m, ?_⟩
    replace hm := hm.trans (snd_combo N v w a b)
    have ha : a = 1 - b := by linarith
    rw [ha] at hm
    have h2 : Real.pi * ((m : ℝ) * N) =
        Real.pi * (2 * v.2 + 1 + 2 * b * ((w.2 : ℝ) - v.2)) := by
      rw [mul_left_comm, ← mul_assoc, hm]
      field_simp
      ring
    exact mul_left_cancel₀ hpi h2
  apply Set.Subsingleton.finite
  rintro p ⟨hp, q, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩ p' ⟨hp', q', ⟨a', b', ha', hb', hab', rfl⟩, rfl⟩
  obtain ⟨m, hm⟩ := key a b hab hp
  obtain ⟨m', hm'⟩ := key a' b' hab' hp'
  have hb1 : b ≤ 1 := by linarith
  have hb1' : b' ≤ 1 := by linarith
  -- the two coordinates of the step
  have h1 : w.1 - v.1 = (w - v).1 := rfl
  have h2 : w.2 - v.2 = (w - v).2 := rfl
  have hhor : w.2 - v.2 = 0 → False := by
    intro h0
    have h0' : (w.2 : ℝ) - v.2 = 0 := by exact_mod_cast h0
    rw [h0', mul_zero, add_zero] at hm
    have hmZ : m * (N : ℤ) = 2 * v.2 + 1 := by exact_mod_cast hm
    obtain ⟨r, hr⟩ := hNe
    rw [hr] at hmZ
    push_cast at hmZ
    have h3 : 2 * (m * (r : ℤ)) = 2 * v.2 + 1 := by linarith
    generalize m * (r : ℤ) = s at h3
    omega
  have hver : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → (w.2 : ℝ) - v.2 = ε →
      Prod.map Circle.exp Circle.exp (a • gridPoint N v + b • gridPoint N w) =
        Prod.map Circle.exp Circle.exp (a' • gridPoint N v + b' • gridPoint N w) := by
    intro ε hε hwv
    rw [hwv] at hm hm'
    have hdiff : ((m - m' : ℤ) : ℝ) * N = 2 * ε * (b - b') := by
      push_cast
      linarith
    have habs : |((m - m' : ℤ) : ℝ)| * N ≤ 2 := by
      have h3 : |((m - m' : ℤ) : ℝ)| * N = |((m - m' : ℤ) : ℝ) * N| := by
        rw [abs_mul, abs_of_pos hN0]
      rw [h3, hdiff]
      rcases hε with rfl | rfl
      · rw [abs_le]
        constructor <;> linarith
      · rw [abs_le]
        constructor <;> linarith
    have hlt : |((m - m' : ℤ) : ℝ)| < 1 := by
      by_contra hge
      have hge' := not_lt.1 hge
      nlinarith
    have hzero : m - m' = 0 := by
      have : |m - m'| < 1 := by exact_mod_cast hlt
      exact Int.abs_lt_one_iff.1 this
    rw [hzero] at hdiff
    have hbb : b = b' := by
      have h4 : ε * (b - b') = 0 := by
        have : 2 * ε * (b - b') = 0 := by rw [← hdiff]; simp
        linarith
      rcases hε with rfl | rfl <;> linarith
    have haa : a = a' := by linarith
    rw [hbb, haa]
  rcases h with h | h | h | h
  · exact (hhor (by rw [h2, h])).elim
  · exact (hhor (by rw [h2, h])).elim
  · refine hver 1 (Or.inl rfl) ?_
    have : w.2 - v.2 = 1 := by rw [h2, h]
    exact_mod_cast this
  · refine hver (-1) (Or.inr rfl) ?_
    have : w.2 - v.2 = -1 := by rw [h2, h]
    exact_mod_cast this

end Surface.TorusEven
