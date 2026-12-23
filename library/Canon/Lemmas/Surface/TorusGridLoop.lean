/-
A closed walk of the torus grid without repeated vertices runs along an embedded loop.
-/
import Canon.Lemmas.Knot.PolyPath
import Canon.Lemmas.Manifold.ClosedCurveVelocity
import Canon.Lemmas.Surface.TorusGridWalk
import Canon.Lemmas.Topology.TorusLoop

/-!
# Closed walks of the torus grid as embedded loops

The torus `Circle × Circle` carries the grid of mesh `2π / N` whose vertices are the images of
the points `Surface.TorusEven.gridPoint N v`, `v : ℤ × ℤ`.  A walk `f 0, …, f n` in `ℤ × ℤ` by
unit steps which ends at the translate `f 0 + N • c` of its starting point closes up on the
torus.  If `c ≠ 0` and no two of the vertices `f 0, …, f (n - 1)` agree modulo `N`, the walk runs
once along an injective loop whose class in `ℤ²` is `c`.

## Main statements

* `Surface.TorusEven.exists_loop_of_walk`: the loop of a closed walk without repeated vertices.

The proof extends the walk to all integers (`Surface.TorusEven.walkExt`), takes the polygon
through the corresponding points of the plane (`Knot.polyPath`), and checks that two points of
this polygon have the same image on the torus only if their parameters differ by a period.
-/

open Set

noncomputable section

namespace Surface.TorusEven

/-- The extension to all integers of a walk `f 0, …, f n` with `f n = f 0 + N • c`: the index
`r + n m` with `0 ≤ r < n` goes to `f r + (N m) • c`. -/
def walkExt (f : ℕ → ℤ × ℤ) (n N : ℕ) (c : ℤ × ℤ) (k : ℤ) : ℤ × ℤ :=
  f (k % n).toNat + ((N : ℤ) * (k / n)) • c

variable {f : ℕ → ℤ × ℤ} {n N : ℕ} {c : ℤ × ℤ}

/-- The extended walk at the index `r + n m`, for `r < n`. -/
theorem walkExt_add_mul {r : ℕ} (hr : r < n) (m : ℤ) :
    walkExt f n N c (r + n * m) = f r + ((N : ℤ) * m) • c := by
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.zero_lt_of_lt hr
  have hr' : (r : ℤ) < n := by exact_mod_cast hr
  have h1 : ((r : ℤ) + n * m) % n = r := by
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg r) hr']
  have h2 : ((r : ℤ) + n * m) / n = m := by
    rw [Int.add_mul_ediv_left _ _ hn.ne', Int.ediv_eq_zero_of_lt (Int.natCast_nonneg r) hr',
      zero_add]
  rw [walkExt, h1, h2, Int.toNat_natCast]

/-- Every integer is of the form `r + n m` with `r < n`. -/
theorem exists_eq_add_mul (hn : 0 < n) (k : ℤ) : ∃ r < n, ∃ m : ℤ, k = r + n * m := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  refine ⟨(k % n).toNat, ?_, k / n, ?_⟩
  · have h := Int.emod_lt_of_pos k hn'
    have h0 := Int.emod_nonneg k hn'.ne'
    omega
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg k hn'.ne'), Int.emod_add_mul_ediv]

/-- The extended walk at the index `r + n m + 1`, for `r < n`. -/
theorem walkExt_add_mul_add_one (hclosed : f n = f 0 + (N : ℤ) • c) {r : ℕ} (hr : r < n)
    (m : ℤ) : walkExt f n N c (r + n * m + 1) = f (r + 1) + ((N : ℤ) * m) • c := by
  rcases Nat.lt_or_ge (r + 1) n with h | h
  · have h1 : (r : ℤ) + n * m + 1 = ((r + 1 : ℕ) : ℤ) + n * m := by push_cast; ring
    rw [h1, walkExt_add_mul h]
  · have hrn : r + 1 = n := by omega
    have h1 : (r : ℤ) + n * m + 1 = ((0 : ℕ) : ℤ) + n * (m + 1) := by
      rw [← hrn]
      push_cast
      ring
    rw [h1, walkExt_add_mul (Nat.zero_lt_of_lt hr), hrn, hclosed]
    module

/-- The extended walk moves by `N • c` when the index grows by `n`. -/
theorem walkExt_add_period (hn : 0 < n) (k : ℤ) :
    walkExt f n N c (k + n) = walkExt f n N c k + (N : ℤ) • c := by
  obtain ⟨r, hr, m, rfl⟩ := exists_eq_add_mul hn k
  have h1 : (r : ℤ) + n * m + n = r + n * (m + 1) := by ring
  rw [h1, walkExt_add_mul hr, walkExt_add_mul hr]
  module

/-- The extended walk of a walk by unit steps moves by unit steps. -/
theorem isUnitStep_walkExt (hn : 0 < n) (hclosed : f n = f 0 + (N : ℤ) • c)
    (hstep : ∀ k < n, IsUnitStep (f (k + 1) - f k)) (k : ℤ) :
    IsUnitStep (walkExt f n N c (k + 1) - walkExt f n N c k) := by
  obtain ⟨r, hr, m, rfl⟩ := exists_eq_add_mul hn k
  rw [walkExt_add_mul_add_one hclosed hr, walkExt_add_mul hr]
  have h1 : f (r + 1) + ((N : ℤ) * m) • c - (f r + ((N : ℤ) * m) • c) = f (r + 1) - f r := by
    module
  rw [h1]
  exact hstep r hr

/-- If no two of the vertices `f 0, …, f (n - 1)` agree modulo `N`, two values of the extended
walk agree modulo `N` only at indices that agree modulo `n`. -/
theorem exists_eq_add_mul_of_walkExt_eq (hn : 0 < n)
    (hsimple : ∀ j k, j < k → k < n → ∀ d : ℤ × ℤ, f k ≠ f j + (N : ℤ) • d) {i j : ℤ}
    {d : ℤ × ℤ} (h : walkExt f n N c i = walkExt f n N c j + (N : ℤ) • d) :
    ∃ m : ℤ, i = j + n * m := by
  obtain ⟨r, hr, m, rfl⟩ := exists_eq_add_mul hn i
  obtain ⟨r', hr', m', rfl⟩ := exists_eq_add_mul hn j
  rw [walkExt_add_mul hr, walkExt_add_mul hr'] at h
  have hrr : r = r' := by
    rcases lt_trichotomy r r' with hlt | heq | hgt
    · exfalso
      refine hsimple r r' hlt hr' (m • c - m' • c - d) ?_
      have h2 : f r' = f r + ((N : ℤ) * m) • c - ((N : ℤ) * m') • c - (N : ℤ) • d := by
        rw [h]
        module
      rw [h2]
      module
    · exact heq
    · exfalso
      refine hsimple r' r hgt hr (m' • c + d - m • c) ?_
      have h2 : f r = f r' + ((N : ℤ) * m') • c + (N : ℤ) • d - ((N : ℤ) * m) • c := by
        rw [← h]
        module
      rw [h2]
      module
  refine ⟨m - m', ?_⟩
  rw [hrr]
  ring

/-- **Coincidences of two points on edges of the grid.**  Let `A + s d` and `B + s' d'` be points
on two edges of the grid, with unit steps `d`, `d'` and `0 ≤ s, s' < 1`, that agree modulo `N`.
Then either `s = s'` and `A`, `B` agree modulo `N`, or `s + s' = 1` and the two edges are the
same edge modulo `N` run in opposite directions. -/
theorem eq_or_of_isUnitStep {A B d d' m : ℤ × ℤ} (hd : IsUnitStep d) (hd' : IsUnitStep d')
    {s s' : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hs0' : 0 ≤ s') (hs1' : s' < 1)
    (h1 : (A.1 : ℝ) + s * d.1 = B.1 + s' * d'.1 + N * m.1)
    (h2 : (A.2 : ℝ) + s * d.2 = B.2 + s' * d'.2 + N * m.2) :
    (s = s' ∧ A = B + (N : ℤ) • m) ∨
      (s + s' = 1 ∧ A + d = B + (N : ℤ) • m ∧ A = B + d' + (N : ℤ) • m) := by
  obtain ⟨a₁, a₂⟩ := A
  obtain ⟨b₁, b₂⟩ := B
  obtain ⟨m₁, m₂⟩ := m
  have e1 : ((a₁ - b₁ - N * m₁ : ℤ) : ℝ) = s' * d'.1 - s * d.1 := by
    push_cast
    linarith
  have e2 : ((a₂ - b₂ - N * m₂ : ℤ) : ℝ) = s' * d'.2 - s * d.2 := by
    push_cast
    linarith
  generalize hz₁ : a₁ - b₁ - N * m₁ = z₁ at e1
  generalize hz₂ : a₂ - b₂ - N * m₂ = z₂ at e2
  have hb1 : (-2 : ℝ) < z₁ ∧ (z₁ : ℝ) < 2 := by
    rcases hd with rfl | rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl | rfl <;>
      simp only [Int.cast_one, Int.cast_zero, Int.cast_neg, mul_one, mul_zero, mul_neg] at e1 <;>
      constructor <;> linarith
  have hb2 : (-2 : ℝ) < z₂ ∧ (z₂ : ℝ) < 2 := by
    rcases hd with rfl | rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl | rfl <;>
      simp only [Int.cast_one, Int.cast_zero, Int.cast_neg, mul_one, mul_zero, mul_neg] at e2 <;>
      constructor <;> linarith
  have hc1 : z₁ = -1 ∨ z₁ = 0 ∨ z₁ = 1 := by
    have h3 : -2 < z₁ := by exact_mod_cast hb1.1
    have h4 : z₁ < 2 := by exact_mod_cast hb1.2
    omega
  have hc2 : z₂ = -1 ∨ z₂ = 0 ∨ z₂ = 1 := by
    have h3 : -2 < z₂ := by exact_mod_cast hb2.1
    have h4 : z₂ < 2 := by exact_mod_cast hb2.2
    omega
  rcases hd with rfl | rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl | rfl <;>
    simp only [Int.cast_one, Int.cast_zero, Int.cast_neg, mul_one, mul_zero, mul_neg] at e1 e2 <;>
    rcases hc1 with h | h | h <;> rcases hc2 with h' | h' | h' <;>
    simp only [h, h', Int.cast_one, Int.cast_zero, Int.cast_neg] at e1 e2 <;>
    first
      | (exfalso; linarith)
      | (left
         refine ⟨by linarith, ?_⟩
         simp only [Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
         constructor <;> linarith)
      | (right
         refine ⟨by linarith, ?_, ?_⟩ <;>
         simp only [Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] <;>
         constructor <;> linarith)

/-- The grid point of the translate of a vertex by a multiple of `N` is the translate of its
grid point by a vector of the lattice `2πℤ²`. -/
theorem gridPoint_add_smul (hN : 0 < N) (w e : ℤ × ℤ) :
    gridPoint N (w + (N : ℤ) • e) = gridPoint N w + (2 * Real.pi * e.1, 2 * Real.pi * e.2) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  refine Prod.ext ?_ ?_
  · simp only [gridPoint, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    push_cast
    field_simp
  · simp only [gridPoint, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    push_cast
    field_simp
    ring

/-- Translating a point of the plane by a vector of the lattice `2πℤ²` does not change its image
on the torus. -/
theorem map_exp_add (x : ℝ × ℝ) (e : ℤ × ℤ) :
    Prod.map Circle.exp Circle.exp (x + (2 * Real.pi * e.1, 2 * Real.pi * e.2)) =
      Prod.map Circle.exp Circle.exp x := by
  refine Prod.ext ?_ ?_
  · exact Circle.exp_eq_exp.2 ⟨e.1, by change x.1 + 2 * Real.pi * e.1 = _; ring⟩
  · exact Circle.exp_eq_exp.2 ⟨e.2, by change x.2 + 2 * Real.pi * e.2 = _; ring⟩

/-- The edge between two vertices of the torus grid does not change when both vertices are
translated by the same multiple of `N`. -/
theorem gridEdge_add_smul (hN : 0 < N) (v w e : ℤ × ℤ) :
    gridEdge N (v + (N : ℤ) • e) (w + (N : ℤ) • e) = gridEdge N v w := by
  unfold gridEdge
  rw [gridPoint_add_smul hN, gridPoint_add_smul hN, add_comm (gridPoint N v),
    add_comm (gridPoint N w), ← segment_translate_image, image_image]
  refine image_congr fun x _ => ?_
  rw [add_comm]
  exact map_exp_add x e

/-- The polygon of the plane through the grid points of the extended walk: it passes the `k`-th
point at the parameter `2πk/n`. -/
def walkPath (f : ℕ → ℤ × ℤ) (n N : ℕ) (c : ℤ × ℤ) : ℝ → ℝ × ℝ :=
  Knot.polyPath n fun k => gridPoint N (walkExt f n N c k)

/-- The polygon of a walk is continuous. -/
theorem continuous_walkPath (hn : 0 < n) : Continuous (walkPath f n N c) :=
  (Knot.isPLPath_polyPath hn _).continuous
    (div_pos Real.two_pi_pos (by exact_mod_cast hn))

/-- The polygon of a walk on the edge from its `k`-th to its `(k + 1)`-st point. -/
theorem walkPath_of_mem_Icc (hn : 0 < n) (k : ℤ) {θ : ℝ} (h1 : 2 * Real.pi * k / n ≤ θ)
    (h2 : θ ≤ 2 * Real.pi * (k + 1) / n) :
    walkPath f n N c θ = gridPoint N (walkExt f n N c k) +
      ((θ - 2 * Real.pi * k / n) / (2 * Real.pi / n)) •
        (gridPoint N (walkExt f n N c (k + 1)) - gridPoint N (walkExt f n N c k)) :=
  Knot.polyPath_of_mem_Icc hn _ k h1 h2

/-- After one period `2π` the polygon of a walk has moved by the vector `2π c`. -/
theorem walkPath_add_two_pi (hn : 0 < n) (hN : 0 < N) (θ : ℝ) :
    walkPath f n N c (θ + 2 * Real.pi) =
      walkPath f n N c θ + (2 * Real.pi * c.1, 2 * Real.pi * c.2) := by
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have e : (n : ℝ) * (θ + 2 * Real.pi) / (2 * Real.pi) = n * θ / (2 * Real.pi) + n := by
    field_simp
  have hv : ∀ k : ℤ, gridPoint N (walkExt f n N c (k + n)) =
      gridPoint N (walkExt f n N c k) + (2 * Real.pi * c.1, 2 * Real.pi * c.2) := fun k => by
    rw [walkExt_add_period hn, gridPoint_add_smul hN]
  unfold walkPath Knot.polyPath
  rw [e, Int.floor_add_natCast, Int.fract_add_natCast]
  beta_reduce
  rw [hv, show ⌊(n : ℝ) * θ / (2 * Real.pi)⌋ + (n : ℤ) + 1 =
    ⌊(n : ℝ) * θ / (2 * Real.pi)⌋ + 1 + n by ring, hv]
  module

/-- The coordinates of the polygon of a walk on the edge from its `k`-th to its `(k + 1)`-st
point, in units of the mesh. -/
theorem walkPath_coord (hn : 0 < n) (hN : 0 < N) (k : ℤ) {θ : ℝ}
    (h1 : 2 * Real.pi * k / n ≤ θ) (h2 : θ ≤ 2 * Real.pi * (k + 1) / n) :
    (walkPath f n N c θ).1 = 2 * Real.pi / N * ((walkExt f n N c k).1 +
        (θ - 2 * Real.pi * k / n) / (2 * Real.pi / n) *
          (walkExt f n N c (k + 1) - walkExt f n N c k).1) ∧
      (walkPath f n N c θ).2 = 2 * Real.pi / N * ((walkExt f n N c k).2 +
        (θ - 2 * Real.pi * k / n) / (2 * Real.pi / n) *
          (walkExt f n N c (k + 1) - walkExt f n N c k).2) + Real.pi / N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [walkPath_of_mem_Icc hn k h1 h2]
  constructor
  · simp only [gridPoint, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    push_cast
    field_simp
  · simp only [gridPoint, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    push_cast
    field_simp
    ring

/-- **Two parameters of the polygon of a walk with the same image on the torus differ by a
multiple of the period.**  Here the walk has at least three steps, ends at the translate of its
starting point by `N • c`, and no two of its vertices `f 0, …, f (n - 1)` agree modulo `N`. -/
theorem exists_eq_add_of_map_walkPath_eq (hN : 0 < N) (hn : 3 ≤ n)
    (hclosed : f n = f 0 + (N : ℤ) • c) (hstep : ∀ k < n, IsUnitStep (f (k + 1) - f k))
    (hsimple : ∀ j k, j < k → k < n → ∀ d : ℤ × ℤ, f k ≠ f j + (N : ℤ) • d) {a b : ℝ}
    (h : Prod.map Circle.exp Circle.exp (walkPath f n N c a) =
      Prod.map Circle.exp Circle.exp (walkPath f n N c b)) :
    ∃ m : ℤ, a = b + m * (2 * Real.pi) := by
  have hn0 : 0 < n := by omega
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hmesh : (0 : ℝ) < 2 * Real.pi / n := div_pos hπ hn'
  obtain ⟨k, hk1, hk2⟩ := Knot.exists_vertex_le_lt hn0 a
  obtain ⟨k', hk1', hk2'⟩ := Knot.exists_vertex_le_lt hn0 b
  have hedge : ∀ j : ℤ, 2 * Real.pi * (j + 1) / n = 2 * Real.pi * j / n + 2 * Real.pi / n :=
    fun j => by ring
  obtain ⟨e1, e2⟩ := walkPath_coord (f := f) (c := c) hn0 hN k hk1 hk2.le
  obtain ⟨e1', e2'⟩ := walkPath_coord (f := f) (c := c) hn0 hN k' hk1' hk2'.le
  generalize hs : (a - 2 * Real.pi * k / n) / (2 * Real.pi / n) = s at e1 e2
  generalize hs' : (b - 2 * Real.pi * k' / n) / (2 * Real.pi / n) = s' at e1' e2'
  have hs0 : 0 ≤ s := by
    rw [← hs]
    exact div_nonneg (by linarith) hmesh.le
  have hs1 : s < 1 := by
    rw [← hs, div_lt_one hmesh]
    linarith [hedge k]
  have hs0' : 0 ≤ s' := by
    rw [← hs']
    exact div_nonneg (by linarith) hmesh.le
  have hs1' : s' < 1 := by
    rw [← hs', div_lt_one hmesh]
    linarith [hedge k']
  have ha : a = 2 * Real.pi * k / n + s * (2 * Real.pi / n) := by
    rw [← hs, div_mul_cancel₀ _ hmesh.ne']
    ring
  have hb : b = 2 * Real.pi * k' / n + s' * (2 * Real.pi / n) := by
    rw [← hs', div_mul_cancel₀ _ hmesh.ne']
    ring
  have h1 : Circle.exp (walkPath f n N c a).1 = Circle.exp (walkPath f n N c b).1 :=
    congrArg Prod.fst h
  have h2 : Circle.exp (walkPath f n N c a).2 = Circle.exp (walkPath f n N c b).2 :=
    congrArg Prod.snd h
  obtain ⟨m₁, hm₁⟩ := Circle.exp_eq_exp.1 h1
  obtain ⟨m₂, hm₂⟩ := Circle.exp_eq_exp.1 h2
  rw [e1, e1'] at hm₁
  rw [e2, e2'] at hm₂
  have hscale : (0 : ℝ) < 2 * Real.pi / N := div_pos hπ hN'
  have E1 : ((walkExt f n N c k).1 : ℝ) +
      s * (walkExt f n N c (k + 1) - walkExt f n N c k).1 =
      (walkExt f n N c k').1 + s' * (walkExt f n N c (k' + 1) - walkExt f n N c k').1 +
        N * (m₁, m₂).1 := by
    refine mul_left_cancel₀ hscale.ne' ?_
    rw [hm₁]
    field_simp
  have E2 : ((walkExt f n N c k).2 : ℝ) +
      s * (walkExt f n N c (k + 1) - walkExt f n N c k).2 =
      (walkExt f n N c k').2 + s' * (walkExt f n N c (k' + 1) - walkExt f n N c k').2 +
        N * (m₁, m₂).2 := by
    refine mul_left_cancel₀ hscale.ne' ?_
    have h3 := hm₂
    field_simp at h3 ⊢
    linarith
  rcases eq_or_of_isUnitStep (isUnitStep_walkExt hn0 hclosed hstep k)
    (isUnitStep_walkExt hn0 hclosed hstep k') hs0 hs1 hs0' hs1' E1 E2 with
    ⟨hss, hAB⟩ | ⟨-, hAB1, hAB2⟩
  · obtain ⟨m₀, hm₀⟩ := exists_eq_add_mul_of_walkExt_eq hn0 hsimple hAB
    refine ⟨m₀, ?_⟩
    rw [ha, hb, hss, hm₀]
    push_cast
    field_simp
    ring
  · exfalso
    rw [add_sub_cancel] at hAB1
    rw [add_sub_cancel] at hAB2
    obtain ⟨x, hx⟩ := exists_eq_add_mul_of_walkExt_eq hn0 hsimple hAB1
    obtain ⟨y, hy⟩ := exists_eq_add_mul_of_walkExt_eq hn0 hsimple hAB2
    have h6 : (n : ℤ) * (x - y) = 2 := by linarith
    have h7 : (n : ℤ) ∣ 2 := ⟨x - y, h6.symm⟩
    have h8 := Int.le_of_dvd (by norm_num) h7
    omega

/-- A walk by unit steps from a point to its translate by `N • c`, `c ≠ 0`, has at least `N`
steps. -/
theorem le_of_walk (hc : c ≠ 0) (hclosed : f n = f 0 + (N : ℤ) • c)
    (hstep : ∀ k < n, IsUnitStep (f (k + 1) - f k)) : N ≤ n := by
  have key : ∀ k ≤ n, |(f k).1 - (f 0).1 + ((f k).2 - (f 0).2)| ≤ k ∧
      |(f k).1 - (f 0).1 - ((f k).2 - (f 0).2)| ≤ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [abs_le] at h1 h2
      have hu := hstep k (by omega)
      rcases hu with h | h | h | h <;>
      · have e1 := congrArg Prod.fst h
        have e2 := congrArg Prod.snd h
        simp only [Prod.fst_sub, Prod.snd_sub] at e1 e2
        constructor <;> rw [abs_le] <;> constructor <;> push_cast <;> omega
  obtain ⟨h1, h2⟩ := key n le_rfl
  rw [hclosed] at h1 h2
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    add_sub_cancel_left] at h1 h2
  by_contra hlt
  have hlt' : (n : ℤ) < N := by exact_mod_cast not_le.1 hlt
  have hN0 : (0 : ℤ) ≤ N := Int.natCast_nonneg N
  have hzero : ∀ u : ℤ, |(N : ℤ) * u| ≤ n → u = 0 := by
    intro u hu
    by_contra hne
    have h3 : 1 ≤ |u| := Int.one_le_abs hne
    rw [abs_mul, abs_of_nonneg hN0] at hu
    nlinarith
  have hA : c.1 + c.2 = 0 := hzero _ (by rwa [mul_add])
  have hB : c.1 - c.2 = 0 := hzero _ (by rwa [mul_sub])
  exact hc (Prod.ext (by simp only [Prod.fst_zero]; omega) (by simp only [Prod.snd_zero]; omega))

/-- A closed walk on the torus grid of mesh number `N ≥ 4` which ends at the translate of its
starting point by `N • c`, `c ≠ 0`, and visits no two points that differ by a multiple of `N`,
runs once along an injective loop of class `c`. -/
theorem exists_loop_of_walk {N : ℕ} (hN : 4 ≤ N) {n : ℕ} {f : ℕ → ℤ × ℤ} {c : ℤ × ℤ}
    (hc : c ≠ 0) (hclosed : f n = f 0 + (N : ℤ) • c)
    (hstep : ∀ k < n, IsUnitStep (f (k + 1) - f k))
    (hsimple : ∀ j k, j < k → k < n → ∀ d : ℤ × ℤ, f k ≠ f j + (N : ℤ) • d) :
    ∃ γ : C(Circle, Circle × Circle), Function.Injective γ ∧
      range γ = ⋃ k ∈ Finset.range n, gridEdge N (f k) (f (k + 1)) ∧
      Torus.loopClass γ = ![c.1, c.2] := by
  have hN0 : 0 < N := by omega
  have hnN : N ≤ n := le_of_walk hc hclosed hstep
  have hn0 : 0 < n := by omega
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hpc : Continuous (walkPath f n N c) := continuous_walkPath hn0
  have hper : ∀ θ, walkPath f n N c (θ + 2 * Real.pi) =
      walkPath f n N c θ + (2 * Real.pi * c.1, 2 * Real.pi * c.2) :=
    walkPath_add_two_pi hn0 hN0
  -- the loop, first as a periodic map of the line
  let G : C(ℝ, Circle × Circle) :=
    ⟨fun θ => Prod.map Circle.exp Circle.exp (walkPath f n N c θ),
      (Circle.exp.continuous.prodMap Circle.exp.continuous).comp hpc⟩
  have hGdef : ∀ θ, G θ = Prod.map Circle.exp Circle.exp (walkPath f n N c θ) := fun θ => rfl
  have hGper : Function.Periodic G (2 * Real.pi) := fun θ => by
    rw [hGdef, hGdef, hper, map_exp_add]
  have hfac : Function.FactorsThrough G Circle.exp := by
    intro a b hab
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hab
    rw [hm]
    exact hGper.int_mul m b
  let γ : C(Circle, Circle × Circle) := Manifold.isQuotientMap_circleExp.lift G hfac
  have hγ : ∀ θ, γ (Circle.exp θ) = G θ := fun θ =>
    ContinuousMap.congr_fun (Manifold.isQuotientMap_circleExp.lift_comp G hfac) θ
  refine ⟨γ, ?_, ?_, ?_⟩
  · -- the loop is injective
    intro x y hxy
    rw [← Circle.exp_arg x, ← Circle.exp_arg y, hγ, hγ, hGdef, hGdef] at hxy
    obtain ⟨m, hm⟩ := exists_eq_add_of_map_walkPath_eq hN0 (by omega) hclosed hstep hsimple hxy
    rw [← Circle.exp_arg x, ← Circle.exp_arg y]
    exact Circle.exp_eq_exp.2 ⟨m, hm⟩
  · -- its range is the union of the edges of the walk
    ext y
    simp only [mem_range, mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨x, rfl⟩
      rw [← Circle.exp_arg x, hγ, hGdef]
      obtain ⟨k, hk1, hk2⟩ := Knot.exists_vertex_le_lt hn0 (x : ℂ).arg
      obtain ⟨r, hr, m, rfl⟩ := exists_eq_add_mul hn0 k
      refine ⟨r, hr, ?_⟩
      rw [← gridEdge_add_smul hN0 (f r) (f (r + 1)) (m • c), ← mul_smul,
        ← walkExt_add_mul hr m, ← walkExt_add_mul_add_one hclosed hr m]
      refine ⟨_, ?_, rfl⟩
      rw [walkPath_of_mem_Icc hn0 _ hk1 hk2.le, segment_eq_image']
      refine ⟨_, ⟨div_nonneg (by linarith) (div_pos hπ hn').le, ?_⟩, rfl⟩
      rw [div_le_one (div_pos hπ hn')]
      have h3 : 2 * Real.pi * (((r : ℤ) + n * m : ℤ) + 1) / n =
          2 * Real.pi * ((r : ℤ) + n * m : ℤ) / n + 2 * Real.pi / n := by ring
      linarith
    · rintro ⟨r, hr, x, hx, rfl⟩
      rw [segment_eq_image'] at hx
      obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hx
      have hmesh : (0 : ℝ) < 2 * Real.pi / n := div_pos hπ hn'
      have e0 : walkExt f n N c (r : ℤ) = f r := by
        have h3 := walkExt_add_mul (f := f) (N := N) (c := c) hr 0
        simpa using h3
      have e1 : walkExt f n N c ((r : ℤ) + 1) = f (r + 1) := by
        have h3 := walkExt_add_mul_add_one (f := f) (N := N) (c := c) hclosed hr 0
        simpa using h3
      refine ⟨Circle.exp (2 * Real.pi * (r : ℤ) / n + s * (2 * Real.pi / n)), ?_⟩
      rw [hγ, hGdef]
      congr 1
      rw [walkPath_of_mem_Icc hn0 (r : ℤ) (by nlinarith) (by
        have h3 : 2 * Real.pi * (((r : ℤ) : ℝ) + 1) / n =
            2 * Real.pi * ((r : ℤ) : ℝ) / n + 2 * Real.pi / n := by ring
        rw [h3]
        nlinarith), e0, e1]
      congr 2
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hmesh.ne']
  · -- its class is `c`
    have h1 : Circle.degree (ContinuousMap.fst.comp γ) = c.1 :=
      Circle.degree_eq_of_lift (F := fun θ => (walkPath f n N c θ).1)
        (continuous_fst.comp hpc) (fun θ => by
          rw [ContinuousMap.comp_apply, hγ, hGdef]
          rfl) (t := 0) (by
          rw [hper]
          simp only [Prod.fst_add]
          ring)
    have h2 : Circle.degree (ContinuousMap.snd.comp γ) = c.2 :=
      Circle.degree_eq_of_lift (F := fun θ => (walkPath f n N c θ).2)
        (continuous_snd.comp hpc) (fun θ => by
          rw [ContinuousMap.comp_apply, hγ, hGdef]
          rfl) (t := 0) (by
          rw [hper]
          simp only [Prod.snd_add]
          ring)
    rw [Torus.loopClass, h1, h2]

end Surface.TorusEven
