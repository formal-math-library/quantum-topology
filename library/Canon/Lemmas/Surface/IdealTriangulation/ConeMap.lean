/-
The cones from a point of the ideal triangle over the sides of the triangle.
-/
import Canon.Lemmas.Surface.IdealRealization.Quotient
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation

/-!
# The cones from a point of the ideal triangle over its sides

Let `x₀` be a point of the ideal triangle.  For a vertex `j` at which `x₀` has a positive
barycentric coordinate, the *cone map* of `j` is the affine map of the plane of barycentric
coordinates which fixes the two other vertices and sends the vertex `j` to `x₀`: it maps the
triangle onto the cone from `x₀` over the side opposite to `j`.  These cones, two of them if
`x₀` lies on a side and three otherwise, triangulate the triangle with `x₀` as a further
vertex; this is what subdivides a face of an ideal triangulation when a point of the face is
removed from the surface.

## Main definitions

* `Surface.coneVec x₀ j`: the cone map, on barycentric coordinates.
* `Surface.planeCone x₀ j`, `Surface.coneLinear x₀ j`: the cone map read in the plane through
  `Surface.planeToTriangle`, and its linear part.

## Main statements

* `Surface.coneVec_mem`, `Surface.coneVec_injective`, `Surface.coneVec_ne`: a cone map carries
  the ideal triangle into itself, injectively, and misses `x₀`.
* `Surface.exists_coneVec_eq`: the cones cover the ideal triangle minus `x₀`.
* `Surface.coneVec_eq_coneVec_add_one_iff`: two cones meet along their common side only.
* `Surface.coneVec_eq_zero_iff`: the points of a cone on the sides of the triangle.
* `Surface.isClosed_insert_image_coneVec`: the image of a closed set under a cone map is closed
  up to the point `x₀`.
* `Surface.det_coneLinear`: the linear part of the cone map of `j` has determinant `x₀ j`.
-/

open Set Topology
open scoped ContDiff

namespace Surface

/-- The cone from the point `x₀` over the side opposite to the vertex `j`, as an affine map of
the plane of barycentric coordinates: it fixes the two other vertices and sends the vertex `j`
to `x₀`. -/
def coneVec (x₀ : Fin 3 → ℝ) (j : Fin 3) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => if i = j then y j * x₀ j else y i + y j * x₀ i

variable {x₀ y y' u : Fin 3 → ℝ} {j : Fin 3}

/-- The coordinate of a value of the cone map at the vertex `j`. -/
theorem coneVec_self (x₀ : Fin 3 → ℝ) (j : Fin 3) (y : Fin 3 → ℝ) :
    coneVec x₀ j y j = y j * x₀ j := by
  simp [coneVec]

/-- The coordinate of a value of the cone map at the vertex `j + 1`. -/
theorem coneVec_add_one (x₀ : Fin 3 → ℝ) (j : Fin 3) (y : Fin 3 → ℝ) :
    coneVec x₀ j y (j + 1) = y (j + 1) + y j * x₀ (j + 1) := by
  have h : j + 1 ≠ j := by fin_cases j <;> decide
  simp [coneVec, h]

/-- The coordinate of a value of the cone map at the vertex `j + 2`. -/
theorem coneVec_add_two (x₀ : Fin 3 → ℝ) (j : Fin 3) (y : Fin 3 → ℝ) :
    coneVec x₀ j y (j + 2) = y (j + 2) + y j * x₀ (j + 2) := by
  have h : j + 2 ≠ j := by fin_cases j <;> decide
  simp [coneVec, h]

/-- The coordinate of a value of the cone map at a vertex other than `j`. -/
theorem coneVec_of_ne (x₀ : Fin 3 → ℝ) (y : Fin 3 → ℝ) {i j : Fin 3} (h : i ≠ j) :
    coneVec x₀ j y i = y i + y j * x₀ i := by
  simp [coneVec, h]

/-- A point whose coordinate at the vertex `j` vanishes is fixed by the cone map. -/
theorem coneVec_eq_self (x₀ : Fin 3 → ℝ) (h : y j = 0) : coneVec x₀ j y = y := by
  funext i
  by_cases hi : i = j
  · subst hi
    rw [coneVec_self, h, zero_mul]
  · rw [coneVec_of_ne _ _ hi, h, zero_mul, add_zero]

/-- An index of `Fin 3` is `j`, `j + 1` or `j + 2`. -/
theorem fin3_cases (j m : Fin 3) : m = j ∨ m = j + 1 ∨ m = j + 2 := by
  fin_cases j <;> fin_cases m <;> simp

/-- A point of the plane of barycentric coordinates with non-negative coordinates smaller than
one is a point of the ideal triangle, in cyclic form. -/
theorem mem_idealTriangle_of_cyclic {x : Fin 3 → ℝ} (k : Fin 3) (h0 : 0 ≤ x k)
    (h1 : 0 ≤ x (k + 1)) (h2 : 0 ≤ x (k + 2)) (hs : x k + x (k + 1) + x (k + 2) = 1)
    (l0 : x k < 1) (l1 : x (k + 1) < 1) (l2 : x (k + 2) < 1) : x ∈ idealTriangle := by
  have hall : ∀ P : Fin 3 → Prop, P k → P (k + 1) → P (k + 2) → ∀ i, P i := fun P a b c i => by
    rcases fin3_cases k i with rfl | rfl | rfl
    exacts [a, b, c]
  refine mem_idealTriangle_iff.2 ⟨hall _ h0 h1 h2, ?_, hall _ l0.ne l1.ne l2.ne⟩
  fin_cases k <;> simp at hs <;> linarith

/-- The cone map carries the ideal triangle into itself, when the coordinate of `x₀` at the
vertex `j` is positive. -/
theorem coneVec_mem (hx₀ : x₀ ∈ idealTriangle) (hj : 0 < x₀ j) (hy : y ∈ idealTriangle) :
    coneVec x₀ j y ∈ idealTriangle := by
  have a0 := idealTriangle_nonneg hx₀ j
  have a1 := idealTriangle_nonneg hx₀ (j + 1)
  have a2 := idealTriangle_nonneg hx₀ (j + 2)
  have as := idealTriangle_sum hx₀ j
  have b0 := idealTriangle_nonneg hy j
  have b1 := idealTriangle_nonneg hy (j + 1)
  have b2 := idealTriangle_nonneg hy (j + 2)
  have bs := idealTriangle_sum hy j
  have c0 := idealTriangle_lt_one hy j
  have c1 := idealTriangle_lt_one hy (j + 1)
  have c2 := idealTriangle_lt_one hy (j + 2)
  have d0 := idealTriangle_lt_one hx₀ j
  have p1 := mul_nonneg b0 a1
  have p2 := mul_nonneg b0 a2
  have p0 := mul_nonneg b0 a0
  have hsum : coneVec x₀ j y j + coneVec x₀ j y (j + 1) + coneVec x₀ j y (j + 2) = 1 := by
    rw [coneVec_self, coneVec_add_one, coneVec_add_two]
    linear_combination bs + y j * as
  refine mem_idealTriangle_of_cyclic j ?_ ?_ ?_ hsum ?_ ?_ ?_
  · rw [coneVec_self]; exact p0
  · rw [coneVec_add_one]; linarith
  · rw [coneVec_add_two]; linarith
  · rw [coneVec_self]; nlinarith
  · rw [coneVec_self, coneVec_add_one, coneVec_add_two] at hsum
    rw [coneVec_add_one]
    by_contra hcon
    have h1 : y j * x₀ j = 0 := by nlinarith
    have h2 : y j = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd h hj.ne'
    rw [h2] at hcon
    linarith
  · rw [coneVec_self, coneVec_add_one, coneVec_add_two] at hsum
    rw [coneVec_add_two]
    by_contra hcon
    have h1 : y j * x₀ j = 0 := by nlinarith
    have h2 : y j = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd h hj.ne'
    rw [h2] at hcon
    linarith

/-- The cone map is injective, when the coordinate of `x₀` at the vertex `j` is positive. -/
theorem coneVec_injective (hj : 0 < x₀ j) : Function.Injective (coneVec x₀ j) := by
  intro y y' h
  have h0 : y j = y' j := by
    have := congrFun h j
    rw [coneVec_self, coneVec_self] at this
    exact mul_right_cancel₀ hj.ne' this
  refine fin3_ext_cyclic j h0 ?_ ?_
  · have := congrFun h (j + 1)
    rw [coneVec_add_one, coneVec_add_one, h0] at this
    linarith
  · have := congrFun h (j + 2)
    rw [coneVec_add_two, coneVec_add_two, h0] at this
    linarith

/-- The cone map does not take the value `x₀` on the ideal triangle. -/
theorem coneVec_ne (hj : 0 < x₀ j) (hy : y ∈ idealTriangle) : coneVec x₀ j y ≠ x₀ := by
  intro h
  have := congrFun h j
  rw [coneVec_self] at this
  have h1 : y j = 1 := by
    have : (y j - 1) * x₀ j = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hj.ne'
  exact (idealTriangle_lt_one hy j).ne h1

/-- **The cones from `x₀` cover the triangle.**  Every point `u ≠ x₀` of the ideal triangle lies
in the cone from `x₀` over one of the sides: it is the image, under the cone map of a vertex `j`
at which `x₀` has a positive coordinate, of a point of the ideal triangle. -/
theorem exists_coneVec_eq (hx₀ : x₀ ∈ idealTriangle) (hu : u ∈ idealTriangle) (hne : u ≠ x₀) :
    ∃ j, 0 < x₀ j ∧ ∃ y ∈ idealTriangle, coneVec x₀ j y = u := by
  classical
  -- a vertex `j` with `x₀ j > 0` at which the ratio `u j / x₀ j` is least
  have hne' : (Finset.univ.filter fun j : Fin 3 => 0 < x₀ j).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hcon
    have h0 := idealTriangle_sum hx₀ 0
    have := hcon (Finset.mem_univ (0 : Fin 3))
    have := hcon (Finset.mem_univ ((0 : Fin 3) + 1))
    have := hcon (Finset.mem_univ ((0 : Fin 3) + 2))
    have := idealTriangle_nonneg hx₀ 0
    have := idealTriangle_nonneg hx₀ ((0 : Fin 3) + 1)
    have := idealTriangle_nonneg hx₀ ((0 : Fin 3) + 2)
    linarith
  obtain ⟨j, hjmem, hjmin⟩ := Finset.exists_min_image _ (fun j => u j / x₀ j) hne'
  have hj : 0 < x₀ j := (Finset.mem_filter.1 hjmem).2
  have hcross : ∀ i, u j * x₀ i ≤ u i * x₀ j := by
    intro i
    rcases (idealTriangle_nonneg hx₀ i).eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact mul_nonneg (idealTriangle_nonneg hu i) hj.le
    · have := hjmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      rwa [div_le_div_iff₀ hj h] at this
  refine ⟨j, hj, ?_⟩
  set t : ℝ := u j / x₀ j with ht
  have htx : t * x₀ j = u j := div_mul_cancel₀ _ hj.ne'
  have ht0 : 0 ≤ t := div_nonneg (idealTriangle_nonneg hu j) hj.le
  have hle : ∀ i, t * x₀ i ≤ u i := by
    intro i
    have h := hcross i
    rw [ht, div_mul_eq_mul_div, div_le_iff₀ hj]
    exact h
  set y : Fin 3 → ℝ := fun i => if i = j then t else u i - t * x₀ i with hy
  have hyj : y j = t := by simp [hy]
  have hy1 : y (j + 1) = u (j + 1) - t * x₀ (j + 1) := by
    have h : j + 1 ≠ j := by fin_cases j <;> decide
    simp [hy, h]
  have hy2 : y (j + 2) = u (j + 2) - t * x₀ (j + 2) := by
    have h : j + 2 ≠ j := by fin_cases j <;> decide
    simp [hy, h]
  have hcone : coneVec x₀ j y = u := by
    refine fin3_ext_cyclic j ?_ ?_ ?_
    · rw [coneVec_self, hyj, htx]
    · rw [coneVec_add_one, hy1, hyj]; ring
    · rw [coneVec_add_two, hy2, hyj]; ring
  have as := idealTriangle_sum hx₀ j
  have us := idealTriangle_sum hu j
  have hsum : y j + y (j + 1) + y (j + 2) = 1 := by
    rw [hyj, hy1, hy2]
    linear_combination us - t * as + htx
  have n1 : 0 ≤ y (j + 1) := by rw [hy1]; linarith [hle (j + 1)]
  have n2 : 0 ≤ y (j + 2) := by rw [hy2]; linarith [hle (j + 2)]
  have n0 : 0 ≤ y j := by rw [hyj]; exact ht0
  refine ⟨y, mem_idealTriangle_of_cyclic j n0 n1 n2 hsum ?_ ?_ ?_, hcone⟩
  · -- `y j = 1` would give `u = x₀`
    by_contra hcon
    have h0 : y j = 1 := by linarith
    have h1 : y (j + 1) = 0 := by linarith
    have h2 : y (j + 2) = 0 := by linarith
    apply hne
    rw [← hcone]
    refine fin3_ext_cyclic j ?_ ?_ ?_
    · rw [coneVec_self, h0, one_mul]
    · rw [coneVec_add_one, h1, h0]; ring
    · rw [coneVec_add_two, h2, h0]; ring
  · by_contra hcon
    have h1 : y (j + 1) = 1 := by linarith
    have h0 : y j = 0 := by linarith
    have h := congrFun hcone (j + 1)
    rw [coneVec_add_one, h1, h0] at h
    exact (idealTriangle_lt_one hu (j + 1)).ne (by linarith)
  · by_contra hcon
    have h2 : y (j + 2) = 1 := by linarith
    have h0 : y j = 0 := by linarith
    have h := congrFun hcone (j + 2)
    rw [coneVec_add_two, h2, h0] at h
    exact (idealTriangle_lt_one hu (j + 2)).ne (by linarith)

/-- **Two cones meet along their common side.**  The cones from `x₀` over the sides opposite to
the vertices `j` and `j + 1` have the same value at `y` and at `y'` exactly when `y` lies on the
side `j + 2` of the triangle, `y'` lies on the side `j + 1`, and the two points correspond under
the affine bijection of these sides which exchanges their ends. -/
theorem coneVec_eq_coneVec_add_one_iff (hj : 0 < x₀ j) (hj' : 0 < x₀ (j + 1))
    (hy : y ∈ idealTriangle) (hy' : y' ∈ idealTriangle) :
    coneVec x₀ j y = coneVec x₀ (j + 1) y' ↔
      y (j + 1) = 0 ∧ y' j = 0 ∧ y' (j + 1) = y j ∧ y' (j + 2) = y (j + 2) := by
  have e2 : j + 1 + 2 = j := by fin_cases j <;> rfl
  have e1 : j + 1 + 1 = j + 2 := by fin_cases j <;> rfl
  have c0 : coneVec x₀ (j + 1) y' j = y' j + y' (j + 1) * x₀ j := by
    have := coneVec_add_two x₀ (j + 1) y'
    rwa [e2] at this
  have c1 : coneVec x₀ (j + 1) y' (j + 1) = y' (j + 1) * x₀ (j + 1) := coneVec_self _ _ _
  have c2 : coneVec x₀ (j + 1) y' (j + 2) = y' (j + 2) + y' (j + 1) * x₀ (j + 2) := by
    have := coneVec_add_one x₀ (j + 1) y'
    rwa [e1] at this
  constructor
  · intro h
    have h0 := congrFun h j
    have h1 := congrFun h (j + 1)
    have h2 := congrFun h (j + 2)
    rw [coneVec_self, c0] at h0
    rw [coneVec_add_one, c1] at h1
    rw [coneVec_add_two, c2] at h2
    have n1 := idealTriangle_nonneg hy (j + 1)
    have n0' := idealTriangle_nonneg hy' j
    -- `y' j = (y j - y' (j + 1)) x₀ j ≥ 0` and `y (j + 1) = (y' (j + 1) - y j) x₀ (j + 1) ≥ 0`
    have ha : 0 ≤ (y j - y' (j + 1)) * x₀ j := by linarith
    have hb : 0 ≤ (y' (j + 1) - y j) * x₀ (j + 1) := by linarith
    have ha' : 0 ≤ y j - y' (j + 1) := nonneg_of_mul_nonneg_left ha hj
    have hb' : 0 ≤ y' (j + 1) - y j := nonneg_of_mul_nonneg_left hb hj'
    have heq : y' (j + 1) = y j := by linarith
    rw [heq] at h0 h1 h2
    exact ⟨by linarith, by linarith, heq, by linarith⟩
  · rintro ⟨h1, h0', heq, h2⟩
    refine fin3_ext_cyclic j ?_ ?_ ?_
    · rw [coneVec_self, c0, h0', heq, zero_add]
    · rw [coneVec_add_one, c1, h1, heq, zero_add]
    · rw [coneVec_add_two, c2, h2, heq]

/-- A value of a cone map has a vanishing coordinate exactly in two cases: at the vertex `j`
itself, when the point lies on the side opposite to that vertex; at another vertex, when both
the point and `x₀` have a vanishing coordinate there. -/
theorem coneVec_eq_zero_iff (hx₀ : x₀ ∈ idealTriangle) (hj : 0 < x₀ j)
    (hy : y ∈ idealTriangle) (m : Fin 3) :
    coneVec x₀ j y m = 0 ↔ (m = j ∧ y j = 0) ∨ (m ≠ j ∧ y m = 0 ∧ x₀ m = 0) := by
  by_cases hm : m = j
  · subst hm
    rw [coneVec_self]
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · exact Or.inl ⟨rfl, h⟩
      · exact absurd h hj.ne'
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · rw [h, zero_mul]
      · exact absurd rfl h
  · rw [coneVec_of_ne _ _ hm]
    have n1 := idealTriangle_nonneg hy m
    have n2 := idealTriangle_nonneg hy j
    have n3 := idealTriangle_nonneg hx₀ m
    have n4 := mul_nonneg n2 n3
    constructor
    · intro h
      have hym : y m = 0 := by linarith
      have hprod : y j * x₀ m = 0 := by linarith
      refine Or.inr ⟨hm, hym, ?_⟩
      rcases mul_eq_zero.1 hprod with h' | h'
      · -- two vanishing coordinates: a vertex
        exfalso
        have hs := idealTriangle_sum hy j
        have l1 := idealTriangle_lt_one hy (j + 1)
        have l2 := idealTriangle_lt_one hy (j + 2)
        have hmm : m = j + 1 ∨ m = j + 2 := by
          fin_cases m <;> fin_cases j <;> simp at hm ⊢
        rcases hmm with rfl | rfl
        · linarith
        · linarith
      · exact h'
    · rintro (⟨h, -⟩ | ⟨-, h1, h2⟩)
      · exact absurd h hm
      · rw [h1, h2, mul_zero, add_zero]

/-- The cone map is continuous. -/
theorem continuous_coneVec (x₀ : Fin 3 → ℝ) (j : Fin 3) : Continuous (coneVec x₀ j) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i = j
  · simp only [coneVec, hi, if_true]
    exact (continuous_apply j).mul continuous_const
  · simp only [coneVec, hi, if_false]
    exact (continuous_apply i).add ((continuous_apply j).mul continuous_const)

/-- The cone map sends the vertex `j` to `x₀`. -/
theorem coneVec_single_self (x₀ : Fin 3 → ℝ) (j : Fin 3) :
    coneVec x₀ j (Pi.single j 1) = x₀ := by
  funext i
  by_cases hi : i = j
  · subst hi
    simp [coneVec]
  · simp [coneVec, hi]

/-- A point of the closed triangle which is not a point of the ideal triangle is a vertex. -/
theorem eq_single_of_mem_stdSimplex_of_notMem {d : Fin 3 → ℝ} (hd : d ∈ stdSimplex ℝ (Fin 3))
    (h : d ∉ idealTriangle) : ∃ i, d = Pi.single i 1 := by
  have hi : ∃ i, d i = 1 := by
    by_contra hcon
    exact h ⟨hd, fun i hi => hcon ⟨i, hi⟩⟩
  obtain ⟨i, hi⟩ := hi
  refine ⟨i, ?_⟩
  have hs := hd.2
  rw [Fin.sum_univ_three] at hs
  have n0 := hd.1 0
  have n1 := hd.1 1
  have n2 := hd.1 2
  funext m
  fin_cases i <;> fin_cases m <;> simp at hi ⊢ <;> linarith

/-- **The image of a closed set under a cone map is closed up to the apex.**  Let `C` be a closed
subset of the ideal triangle.  Its image under the cone map from `x₀` over a side, together with
the point `x₀`, is closed in the ideal triangle. -/
theorem isClosed_insert_image_coneVec (x₀ : Fin 3 → ℝ) (j : Fin 3)
    {C : Set idealTriangle} (hC : IsClosed C) :
    IsClosed {v : idealTriangle | (v : Fin 3 → ℝ) = x₀ ∨
      ∃ c ∈ C, (v : Fin 3 → ℝ) = coneVec x₀ j c} := by
  obtain ⟨D, hD, rfl⟩ := isClosed_induced_iff.1 hC
  have hK : IsCompact (D ∩ stdSimplex ℝ (Fin 3)) :=
    (isCompact_stdSimplex ℝ (Fin 3)).inter_left hD
  have hL : IsClosed (coneVec x₀ j '' (D ∩ stdSimplex ℝ (Fin 3))) :=
    (hK.image (continuous_coneVec x₀ j)).isClosed
  have h1 : IsClosed {v : idealTriangle | (v : Fin 3 → ℝ) = x₀} :=
    isClosed_eq continuous_subtype_val continuous_const
  convert h1.union (hL.preimage continuous_subtype_val) using 1
  ext v
  simp only [mem_ofPred_eq, mem_union, mem_preimage, mem_image, mem_inter_iff]
  constructor
  · rintro (h | ⟨c, hc, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨c, ⟨hc, c.2.1⟩, h.symm⟩
  · rintro (h | ⟨d, ⟨hdD, hdΔ⟩, h⟩)
    · exact Or.inl h
    · by_cases hd : d ∈ idealTriangle
      · exact Or.inr ⟨⟨d, hd⟩, hdD, h.symm⟩
      · obtain ⟨i, rfl⟩ := eq_single_of_mem_stdSimplex_of_notMem hdΔ hd
        by_cases hi : i = j
        · subst hi
          rw [coneVec_single_self] at h
          exact Or.inl h.symm
        · exfalso
          have h0 : (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j = 0 := by
            simp [Ne.symm hi]
          rw [coneVec_eq_self x₀ h0] at h
          exact hd (h ▸ v.2)

/-! ### The cone maps in the plane -/

/-- The cone map read in the plane through `Surface.planeToTriangle`. -/
noncomputable def planeCone (x₀ : Fin 3 → ℝ) (j : Fin 3) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[coneVec x₀ j (planeToTriangle p) 1, coneVec x₀ j (planeToTriangle p) 2]

/-- The plane cone map is the cone map in barycentric coordinates. -/
theorem planeToTriangle_planeCone (hx₀ : x₀ 0 + x₀ 1 + x₀ 2 = 1) (j : Fin 3)
    (p : EuclideanSpace ℝ (Fin 2)) :
    planeToTriangle (planeCone x₀ j p) = coneVec x₀ j (planeToTriangle p) := by
  funext i
  fin_cases i <;> fin_cases j <;> simp [planeCone, planeToTriangle, coneVec]
  · linear_combination (p 0 + p 1 - 1) * hx₀
  · linear_combination (-p 0) * hx₀
  · linear_combination (-p 1) * hx₀

/-- The matrix of the linear part of the plane cone map. -/
noncomputable def coneMatrix (x₀ : Fin 3 → ℝ) (j : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b => planeCone x₀ j (EuclideanSpace.single b 1) a - planeCone x₀ j 0 a

/-- The linear part of the plane cone map. -/
noncomputable def coneLinear (x₀ : Fin 3 → ℝ) (j : Fin 3) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 (coneMatrix x₀ j))

/-- The plane cone map is affine. -/
theorem planeCone_eq (x₀ : Fin 3 → ℝ) (j : Fin 3) (p : EuclideanSpace ℝ (Fin 2)) :
    planeCone x₀ j p = planeCone x₀ j 0 + coneLinear x₀ j p := by
  ext a
  fin_cases a <;> fin_cases j <;>
    simp [coneLinear, coneMatrix, planeCone, planeToTriangle, coneVec, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The determinant of the linear part of the plane cone map over the side opposite to the
vertex `j` is the coordinate of `x₀` at that vertex. -/
theorem det_coneLinear (hx₀ : x₀ 0 + x₀ 1 + x₀ 2 = 1) (j : Fin 3) :
    (coneLinear x₀ j).det = x₀ j := by
  rw [coneLinear, ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap,
    Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, Matrix.det_fin_two]
  fin_cases j <;> simp [coneMatrix, planeCone, planeToTriangle, coneVec]
  linear_combination (-1 : ℝ) * hx₀

/-- The plane cone map has its linear part as derivative. -/
theorem hasFDerivAt_planeCone (x₀ : Fin 3 → ℝ) (j : Fin 3) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (planeCone x₀ j) (coneLinear x₀ j) p := by
  have h : planeCone x₀ j = fun p => planeCone x₀ j 0 + coneLinear x₀ j p :=
    funext (planeCone_eq x₀ j)
  rw [h]
  exact (coneLinear x₀ j).hasFDerivAt.const_add _

/-- The plane cone map is smooth. -/
theorem contDiff_planeCone (x₀ : Fin 3 → ℝ) (j : Fin 3) : ContDiff ℝ ∞ (planeCone x₀ j) := by
  have h : planeCone x₀ j = fun p => planeCone x₀ j 0 + coneLinear x₀ j p :=
    funext (planeCone_eq x₀ j)
  rw [h]
  exact contDiff_const.add (coneLinear x₀ j).contDiff

end Surface
