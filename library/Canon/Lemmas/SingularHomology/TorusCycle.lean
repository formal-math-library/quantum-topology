/-
The fundamental cycle of the torus and its non-vanishing in homology.
-/
import Canon.Lemmas.SingularHomology.CircleCup

/-!
# A triangulation of the torus and its fundamental class

The torus `S¹ × S¹` is cut into eight triangles: the square `[0, 2] × [0, 2]`, wrapped onto the
torus by `(s, t) ↦ (e^{iπs}, e^{iπt})`, is cut into four unit squares and each unit square into
two triangles by its diagonal.  With the sign `+` on the triangles below the diagonals and `-`
on those above, the sum of the triangles is a cycle, and the cup product of the two coordinate
projections takes the value `4π²` on it.  So its class in `H₂(S¹ × S¹; ℤ)` is not zero.

## Main definitions and results

* `AlgebraicTopology.torusTriangle i`, `AlgebraicTopology.torusSign i`: the eight triangles and
  their signs, indexed by `Fin 2 × Fin 2 × Bool`.
* `AlgebraicTopology.injective_torusTriangle`, `AlgebraicTopology.iUnion_range_torusTriangle`,
  `AlgebraicTopology.disjoint_torusTriangle`: the triangles are embedded and cover the torus, and
  the interior of each of them meets no other.
* `AlgebraicTopology.torusTriangle_comp_stdFace_eq_or_disjoint`: two edges of the triangles are
  the same path or the interior of the first misses the second.
* `AlgebraicTopology.d_sum_torusTriangle`: the signed sum of the triangles is a cycle.
* `AlgebraicTopology.exists_torus_cycle`: its homology class is not zero.
-/

open CategoryTheory

namespace AlgebraicTopology

/-- The triangle of the torus below the diagonal of the unit square with lower left corner
`(a, b)`: its vertices are the images of `(a, b)`, `(a + 1, b)`, `(a + 1, b + 1)`. -/
noncomputable def torusUpper (a b : ℝ) : C(stdSimplex ℝ (Fin 3), Circle × Circle) where
  toFun x := (Circle.exp (Real.pi * (a + x 1 + x 2)), Circle.exp (Real.pi * (b + x 2)))
  continuous_toFun := by
    have h : ∀ k : Fin 3, Continuous fun x : stdSimplex ℝ (Fin 3) => x k := fun k =>
      (continuous_apply k).comp continuous_subtype_val
    exact (Circle.exp.continuous.comp (continuous_const.mul
      ((continuous_const.add (h 1)).add (h 2)))).prodMk
      (Circle.exp.continuous.comp (continuous_const.mul (continuous_const.add (h 2))))

/-- The triangle of the torus above the diagonal of the unit square with lower left corner
`(a, b)`: its vertices are the images of `(a, b)`, `(a, b + 1)`, `(a + 1, b + 1)`. -/
noncomputable def torusLower (a b : ℝ) : C(stdSimplex ℝ (Fin 3), Circle × Circle) where
  toFun x := (Circle.exp (Real.pi * (a + x 2)), Circle.exp (Real.pi * (b + x 1 + x 2)))
  continuous_toFun := by
    have h : ∀ k : Fin 3, Continuous fun x : stdSimplex ℝ (Fin 3) => x k := fun k =>
      (continuous_apply k).comp continuous_subtype_val
    exact (Circle.exp.continuous.comp (continuous_const.mul (continuous_const.add (h 2)))).prodMk
      (Circle.exp.continuous.comp (continuous_const.mul
        ((continuous_const.add (h 1)).add (h 2))))

/-- The eight triangles of the torus: for each of the four unit squares of `[0, 2] × [0, 2]`
the triangle below the diagonal (`true`) and the triangle above it (`false`). -/
noncomputable def torusTriangle (i : Fin 2 × Fin 2 × Bool) :
    C(stdSimplex ℝ (Fin 3), Circle × Circle) :=
  if i.2.2 then torusUpper (i.1 : ℕ) (i.2.1 : ℕ) else torusLower (i.1 : ℕ) (i.2.1 : ℕ)

/-- The signs of the eight triangles of the torus: `+` below the diagonal, `-` above. -/
def torusSign (i : Fin 2 × Fin 2 × Bool) : ℤˣ :=
  if i.2.2 then 1 else -1

theorem torusUpper_apply (a b : ℝ) (x : stdSimplex ℝ (Fin 3)) :
    torusUpper a b x =
      (Circle.exp (Real.pi * (a + x 1 + x 2)), Circle.exp (Real.pi * (b + x 2))) := rfl

theorem torusLower_apply (a b : ℝ) (x : stdSimplex ℝ (Fin 3)) :
    torusLower a b x =
      (Circle.exp (Real.pi * (a + x 2)), Circle.exp (Real.pi * (b + x 1 + x 2))) := rfl

/-- The three barycentric coordinates of a point of the triangle add up to one. -/
theorem stdSimplex_three_sum (x : stdSimplex ℝ (Fin 3)) : x 0 + x 1 + x 2 = 1 := by
  have h := x.2.2
  rwa [Fin.sum_univ_three] at h

/-- A point of the triangle is determined by its last two barycentric coordinates. -/
theorem stdSimplex_three_ext {x y : stdSimplex ℝ (Fin 3)} (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  have hx := stdSimplex_three_sum x
  have hy := stdSimplex_three_sum y
  ext k
  fin_cases k
  · show x 0 = y 0
    linarith
  · exact h1
  · exact h2

/-- On a closed interval of length `1` the map `r ↦ e^{iπr}` is injective. -/
theorem exp_pi_mul_injOn (a : ℝ) {s s' : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hs' : s' ∈ Set.Icc (0 : ℝ) 1)
    (h : Circle.exp (Real.pi * (a + s)) = Circle.exp (Real.pi * (a + s'))) : s = s' := by
  have hpi := Real.pi_pos
  have hinj := Circle.exp_injOn_Icc (a := Real.pi * a) (b := Real.pi * a + Real.pi)
    (by linarith)
  have h1 : Real.pi * (a + s) ∈ Set.Icc (Real.pi * a) (Real.pi * a + Real.pi) :=
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have h2 : Real.pi * (a + s') ∈ Set.Icc (Real.pi * a) (Real.pi * a + Real.pi) :=
    ⟨by nlinarith [hs'.1], by nlinarith [hs'.2]⟩
  have h3 := hinj h1 h2 h
  have h4 : a + s = a + s' := mul_left_cancel₀ hpi.ne' h3
  linarith

theorem injective_torusUpper (a b : ℝ) : Function.Injective (torusUpper a b) := by
  intro x y h
  rw [torusUpper_apply, torusUpper_apply, Prod.mk.injEq] at h
  have hx := stdSimplex_three_sum x
  have hy := stdSimplex_three_sum y
  have hx0 := stdSimplex.zero_le x
  have hy0 := stdSimplex.zero_le y
  have h2 : x 2 = y 2 := exp_pi_mul_injOn b ⟨hx0 2, by linarith [hx0 0, hx0 1]⟩
    ⟨hy0 2, by linarith [hy0 0, hy0 1]⟩ h.2
  have h12 : x 1 + x 2 = y 1 + y 2 := exp_pi_mul_injOn a
    ⟨by linarith [hx0 1, hx0 2], by linarith [hx0 0]⟩
    ⟨by linarith [hy0 1, hy0 2], by linarith [hy0 0]⟩
    (by rw [← add_assoc, ← add_assoc]; exact h.1)
  exact stdSimplex_three_ext (by linarith) h2

theorem injective_torusLower (a b : ℝ) : Function.Injective (torusLower a b) := by
  intro x y h
  rw [torusLower_apply, torusLower_apply, Prod.mk.injEq] at h
  have hx := stdSimplex_three_sum x
  have hy := stdSimplex_three_sum y
  have hx0 := stdSimplex.zero_le x
  have hy0 := stdSimplex.zero_le y
  have h2 : x 2 = y 2 := exp_pi_mul_injOn a ⟨hx0 2, by linarith [hx0 0, hx0 1]⟩
    ⟨hy0 2, by linarith [hy0 0, hy0 1]⟩ h.1
  have h12 : x 1 + x 2 = y 1 + y 2 := exp_pi_mul_injOn b
    ⟨by linarith [hx0 1, hx0 2], by linarith [hx0 0]⟩
    ⟨by linarith [hy0 1, hy0 2], by linarith [hy0 0]⟩
    (by rw [← add_assoc, ← add_assoc]; exact h.2)
  exact stdSimplex_three_ext (by linarith) h2

/-- Each of the eight triangles of the torus is embedded. -/
theorem injective_torusTriangle (i : Fin 2 × Fin 2 × Bool) :
    Function.Injective (torusTriangle i) := by
  unfold torusTriangle
  split_ifs
  · exact injective_torusUpper _ _
  · exact injective_torusLower _ _

/-- The vertical edge of the torus from the image of `(c, b)` to the image of `(c, b + 1)`. -/
noncomputable def torusEdgeV (c b : ℝ) : C(stdSimplex ℝ (Fin 2), Circle × Circle) where
  toFun y := (Circle.exp (Real.pi * c), Circle.exp (Real.pi * (b + y 1)))
  continuous_toFun := by
    have h : ∀ k : Fin 2, Continuous fun x : stdSimplex ℝ (Fin 2) => x k := fun k =>
      (continuous_apply k).comp continuous_subtype_val
    exact continuous_const.prodMk
      (Circle.exp.continuous.comp (continuous_const.mul (continuous_const.add (h 1))))

/-- The horizontal edge of the torus from the image of `(a, c)` to the image of `(a + 1, c)`. -/
noncomputable def torusEdgeH (a c : ℝ) : C(stdSimplex ℝ (Fin 2), Circle × Circle) where
  toFun y := (Circle.exp (Real.pi * (a + y 1)), Circle.exp (Real.pi * c))
  continuous_toFun := by
    have h : ∀ k : Fin 2, Continuous fun x : stdSimplex ℝ (Fin 2) => x k := fun k =>
      (continuous_apply k).comp continuous_subtype_val
    exact (Circle.exp.continuous.comp (continuous_const.mul (continuous_const.add (h 1)))).prodMk
      continuous_const

/-- The diagonal edge of the torus from the image of `(a, b)` to the image of
`(a + 1, b + 1)`. -/
noncomputable def torusEdgeD (a b : ℝ) : C(stdSimplex ℝ (Fin 2), Circle × Circle) where
  toFun y := (Circle.exp (Real.pi * (a + y 1)), Circle.exp (Real.pi * (b + y 1)))
  continuous_toFun := by
    have h : ∀ k : Fin 2, Continuous fun x : stdSimplex ℝ (Fin 2) => x k := fun k =>
      (continuous_apply k).comp continuous_subtype_val
    exact (Circle.exp.continuous.comp (continuous_const.mul (continuous_const.add (h 1)))).prodMk
      (Circle.exp.continuous.comp (continuous_const.mul (continuous_const.add (h 1))))

/-- The coordinates of the points of the three faces of the triangle. -/
theorem stdFace_zero_coords (y : stdSimplex ℝ (Fin 2)) :
    (stdFace 0 y) 0 = 0 ∧ (stdFace 0 y) 1 = y 0 ∧ (stdFace 0 y) 2 = y 1 :=
  ⟨stdFace_apply_self 0 y, stdFace_apply_succAbove (0 : Fin 3) y 0,
    stdFace_apply_succAbove (0 : Fin 3) y 1⟩

theorem stdFace_one_coords (y : stdSimplex ℝ (Fin 2)) :
    (stdFace 1 y) 0 = y 0 ∧ (stdFace 1 y) 1 = 0 ∧ (stdFace 1 y) 2 = y 1 :=
  ⟨stdFace_apply_succAbove (1 : Fin 3) y 0, stdFace_apply_self 1 y,
    stdFace_apply_succAbove (1 : Fin 3) y 1⟩

theorem stdFace_two_coords (y : stdSimplex ℝ (Fin 2)) :
    (stdFace 2 y) 0 = y 0 ∧ (stdFace 2 y) 1 = y 1 ∧ (stdFace 2 y) 2 = 0 :=
  ⟨stdFace_apply_succAbove (2 : Fin 3) y 0, stdFace_apply_succAbove (2 : Fin 3) y 1,
    stdFace_apply_self 2 y⟩

theorem torusUpper_comp_stdFace_zero (a b : ℝ) :
    (torusUpper a b).comp (stdFace 0) = torusEdgeV (a + 1) b := by
  ext1 y
  obtain ⟨-, h1, h2⟩ := stdFace_zero_coords y
  have hy := stdSimplex.add_eq_one y
  show torusUpper a b (stdFace 0 y) = _
  rw [torusUpper_apply, h1, h2, add_assoc, hy]
  rfl

theorem torusUpper_comp_stdFace_one (a b : ℝ) :
    (torusUpper a b).comp (stdFace 1) = torusEdgeD a b := by
  ext1 y
  obtain ⟨-, h1, h2⟩ := stdFace_one_coords y
  show torusUpper a b (stdFace 1 y) = _
  rw [torusUpper_apply, h1, h2, add_zero]
  rfl

theorem torusUpper_comp_stdFace_two (a b : ℝ) :
    (torusUpper a b).comp (stdFace 2) = torusEdgeH a b := by
  ext1 y
  obtain ⟨-, h1, h2⟩ := stdFace_two_coords y
  show torusUpper a b (stdFace 2 y) = _
  rw [torusUpper_apply, h1, h2, add_zero, add_zero]
  rfl

theorem torusLower_comp_stdFace_zero (a b : ℝ) :
    (torusLower a b).comp (stdFace 0) = torusEdgeH a (b + 1) := by
  ext1 y
  obtain ⟨-, h1, h2⟩ := stdFace_zero_coords y
  have hy := stdSimplex.add_eq_one y
  show torusLower a b (stdFace 0 y) = _
  rw [torusLower_apply, h1, h2, add_assoc, hy]
  rfl

theorem torusLower_comp_stdFace_one (a b : ℝ) :
    (torusLower a b).comp (stdFace 1) = torusEdgeD a b := by
  ext1 y
  obtain ⟨-, h1, h2⟩ := stdFace_one_coords y
  show torusLower a b (stdFace 1 y) = _
  rw [torusLower_apply, h1, h2, add_zero]
  rfl

theorem torusLower_comp_stdFace_two (a b : ℝ) :
    (torusLower a b).comp (stdFace 2) = torusEdgeV a b := by
  ext1 y
  obtain ⟨-, h1, h2⟩ := stdFace_two_coords y
  show torusLower a b (stdFace 2 y) = _
  rw [torusLower_apply, h1, h2, add_zero, add_zero]
  rfl

/-- The edges of the torus are periodic of period `2` in each coordinate. -/
theorem exp_pi_mul_two : Circle.exp (Real.pi * 2) = Circle.exp (Real.pi * 0) := by
  rw [mul_zero, Circle.exp_zero, mul_comm, Circle.exp_two_pi]

theorem torusEdgeV_two (b : ℝ) : torusEdgeV 2 b = torusEdgeV 0 b := by
  ext1 y
  show (Circle.exp (Real.pi * 2), _) = (Circle.exp (Real.pi * 0), _)
  rw [exp_pi_mul_two]

theorem torusEdgeH_two (a : ℝ) : torusEdgeH a 2 = torusEdgeH a 0 := by
  ext1 y
  show (_, Circle.exp (Real.pi * 2)) = (_, Circle.exp (Real.pi * 0))
  rw [exp_pi_mul_two]

theorem d_simplexChain_torusUpper (a b : ℝ) :
    ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Circle × Circle))).d 2 1).hom
        (simplexChain (torusUpper a b)) =
      simplexChain (torusEdgeV (a + 1) b) - simplexChain (torusEdgeD a b) +
        simplexChain (torusEdgeH a b) := by
  rw [d_simplexChain, Fin.sum_univ_three, torusUpper_comp_stdFace_zero,
    torusUpper_comp_stdFace_one, torusUpper_comp_stdFace_two]
  simp [sub_eq_add_neg]

theorem d_simplexChain_torusLower (a b : ℝ) :
    ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Circle × Circle))).d 2 1).hom
        (simplexChain (torusLower a b)) =
      simplexChain (torusEdgeH a (b + 1)) - simplexChain (torusEdgeD a b) +
        simplexChain (torusEdgeV a b) := by
  rw [d_simplexChain, Fin.sum_univ_three, torusLower_comp_stdFace_zero,
    torusLower_comp_stdFace_one, torusLower_comp_stdFace_two]
  simp [sub_eq_add_neg]

/-- The signed sum of the eight triangles of the torus is a cycle. -/
theorem d_sum_torusTriangle :
    ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Circle × Circle))).d 2 1).hom
        (∑ i, ((torusSign i : ℤˣ) : ℤ) • simplexChain (torusTriangle i)) = 0 := by
  rw [map_sum]
  simp only [map_zsmul, Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, torusSign,
    torusTriangle, if_true, Bool.false_eq_true, if_false, d_simplexChain_torusUpper,
    d_simplexChain_torusLower, Units.val_one, Units.val_neg, one_smul,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_add, one_add_one_eq_two,
    torusEdgeV_two, torusEdgeH_two]
  abel

/-- A point of the triangle with prescribed last two barycentric coordinates. -/
theorem exists_stdSimplex_three {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    ∃ x : stdSimplex ℝ (Fin 3), x 1 = p ∧ x 2 = q := by
  refine ⟨⟨![1 - p - q, p, q], ?_, ?_⟩, rfl, rfl⟩
  · intro k
    fin_cases k
    · show 0 ≤ 1 - p - q
      linarith
    · exact hp
    · exact hq
  · rw [Fin.sum_univ_three]
    show 1 - p - q + p + q = 1
    ring

/-- Every point of the circle is `e^{iπ(a + s)}` with `a ∈ {0, 1}` and `0 ≤ s ≤ 1`. -/
theorem exists_exp_pi_mul (u : Circle) :
    ∃ (a : Fin 2) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 ∧
      u = Circle.exp (Real.pi * (((a : ℕ) : ℝ) + s)) := by
  have hpi := Real.pi_pos
  have h1 : -Real.pi < Complex.arg (u : ℂ) := Complex.neg_pi_lt_arg _
  have h2 : Complex.arg (u : ℂ) ≤ Real.pi := Complex.arg_le_pi _
  have hu : Circle.exp (Complex.arg (u : ℂ)) = u := Circle.exp_arg u
  by_cases h0 : 0 ≤ Complex.arg (u : ℂ)
  · refine ⟨0, Complex.arg (u : ℂ) / Real.pi, ⟨div_nonneg h0 hpi.le, ?_⟩, ?_⟩
    · rw [div_le_one hpi]
      exact h2
    · rw [Fin.val_zero, Nat.cast_zero, zero_add, mul_div_cancel₀ _ hpi.ne', hu]
  · push Not at h0
    refine ⟨1, Complex.arg (u : ℂ) / Real.pi + 1, ⟨?_, ?_⟩, ?_⟩
    · have : -1 < Complex.arg (u : ℂ) / Real.pi := by
        rw [lt_div_iff₀ hpi]
        linarith
      linarith
    · have : Complex.arg (u : ℂ) / Real.pi < 0 := div_neg_of_neg_of_pos h0 hpi
      linarith
    · have e : Real.pi * ((((1 : Fin 2) : ℕ) : ℝ) + (Complex.arg (u : ℂ) / Real.pi + 1)) =
          Complex.arg (u : ℂ) + 2 * Real.pi := by
        rw [Fin.val_one, Nat.cast_one]
        field_simp
        ring
      rw [e, Circle.exp_add_two_pi, hu]

/-- The eight triangles cover the torus. -/
theorem iUnion_range_torusTriangle : (⋃ i, Set.range (torusTriangle i)) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  rintro ⟨u, v⟩
  obtain ⟨a, s, hs, rfl⟩ := exists_exp_pi_mul u
  obtain ⟨b, t, ht, rfl⟩ := exists_exp_pi_mul v
  rw [Set.mem_iUnion]
  rcases le_total t s with hts | hst
  · obtain ⟨x, hx1, hx2⟩ := exists_stdSimplex_three (p := s - t) (q := t) (by linarith) ht.1
      (by linarith [hs.2])
    refine ⟨(a, b, true), x, ?_⟩
    show torusUpper _ _ x = _
    rw [torusUpper_apply, hx1, hx2, add_assoc, sub_add_cancel]
  · obtain ⟨x, hx1, hx2⟩ := exists_stdSimplex_three (p := t - s) (q := s) (by linarith) hs.1
      (by linarith [ht.2])
    refine ⟨(a, b, false), x, ?_⟩
    show torusLower _ _ x = _
    rw [torusLower_apply, hx1, hx2, add_assoc, sub_add_cancel]

/-- The normal form of a point of one of the eight triangles: it is the image of
`(a + s, b + t)` with `0 ≤ s, t ≤ 1`, where `t ≤ s` in a triangle below the diagonal and `s ≤ t`
in a triangle above it. -/
theorem torusTriangle_apply (i : Fin 2 × Fin 2 × Bool) (x : stdSimplex ℝ (Fin 3)) :
    ∃ s t : ℝ, s ∈ Set.Icc (0 : ℝ) 1 ∧ t ∈ Set.Icc (0 : ℝ) 1 ∧ (i.2.2 = true → t ≤ s) ∧
      (i.2.2 = false → s ≤ t) ∧
      torusTriangle i x = (Circle.exp (Real.pi * (((i.1 : ℕ) : ℝ) + s)),
        Circle.exp (Real.pi * (((i.2.1 : ℕ) : ℝ) + t))) := by
  have h0 : ∀ k, 0 ≤ x k := stdSimplex.zero_le x
  have hsum := stdSimplex_three_sum x
  obtain ⟨a, b, c⟩ := i
  cases c
  · refine ⟨x 2, x 1 + x 2, ⟨h0 2, by linarith [h0 0, h0 1]⟩,
      ⟨by linarith [h0 1, h0 2], by linarith [h0 0]⟩, fun h => absurd h (by simp),
      fun _ => by linarith [h0 1], ?_⟩
    show torusLower _ _ x = _
    rw [torusLower_apply, add_assoc]
  · refine ⟨x 1 + x 2, x 2, ⟨by linarith [h0 1, h0 2], by linarith [h0 0]⟩,
      ⟨h0 2, by linarith [h0 0, h0 1]⟩, fun _ => by linarith [h0 1],
      fun h => absurd h (by simp), ?_⟩
    show torusUpper _ _ x = _
    rw [torusUpper_apply, add_assoc]

/-- The normal form of a point in the interior of one of the eight triangles: it is the image
of `(a + s, b + t)` with `0 < s, t < 1`, where `t < s` in a triangle below the diagonal and
`s < t` in a triangle above it. -/
theorem torusTriangle_apply_of_ne_zero (i : Fin 2 × Fin 2 × Bool) (x : stdSimplex ℝ (Fin 3))
    (hx : ∀ a, x.1 a ≠ 0) :
    ∃ s t : ℝ, s ∈ Set.Ioo (0 : ℝ) 1 ∧ t ∈ Set.Ioo (0 : ℝ) 1 ∧ (i.2.2 = true → t < s) ∧
      (i.2.2 = false → s < t) ∧
      torusTriangle i x = (Circle.exp (Real.pi * (((i.1 : ℕ) : ℝ) + s)),
        Circle.exp (Real.pi * (((i.2.1 : ℕ) : ℝ) + t))) := by
  have h0 : ∀ k, 0 < x k := fun k => lt_of_le_of_ne (stdSimplex.zero_le x k) (Ne.symm (hx k))
  have hsum := stdSimplex_three_sum x
  obtain ⟨a, b, c⟩ := i
  cases c
  · refine ⟨x 2, x 1 + x 2, ⟨h0 2, by linarith [h0 0, h0 1]⟩,
      ⟨by linarith [h0 1, h0 2], by linarith [h0 0]⟩, fun h => absurd h (by simp),
      fun _ => by linarith [h0 1], ?_⟩
    show torusLower _ _ x = _
    rw [torusLower_apply, add_assoc]
  · refine ⟨x 1 + x 2, x 2, ⟨by linarith [h0 1, h0 2], by linarith [h0 0]⟩,
      ⟨h0 2, by linarith [h0 0, h0 1]⟩, fun _ => by linarith [h0 1],
      fun h => absurd h (by simp), ?_⟩
    show torusUpper _ _ x = _
    rw [torusUpper_apply, add_assoc]

/-- The points `e^{iπx}` and `e^{iπy}` of the circle agree exactly when `x` and `y` differ by an
even integer. -/
theorem exp_pi_mul_eq_iff {x y : ℝ} :
    Circle.exp (Real.pi * x) = Circle.exp (Real.pi * y) ↔ ∃ k : ℤ, x = y + 2 * k := by
  rw [Circle.exp_eq_exp]
  refine exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : Real.pi * x = Real.pi * (y + 2 * k) := by rw [h]; ring
    exact mul_left_cancel₀ Real.pi_pos.ne' h1
  · rw [h]; ring

/-- If `e^{iπ(n + u)} = e^{iπ(m + u')}` with integers `n`, `m` and `0 < u < 1`, `0 ≤ u' ≤ 1`,
then `u = u'` and `n - m` is even. -/
theorem eq_of_exp_pi_mul_intCast_add_eq {n m : ℤ} {u u' : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hu' : u' ∈ Set.Icc (0 : ℝ) 1)
    (h : Circle.exp (Real.pi * ((n : ℝ) + u)) = Circle.exp (Real.pi * ((m : ℝ) + u'))) :
    u = u' ∧ ∃ k : ℤ, n = m + 2 * k := by
  obtain ⟨k, hk⟩ := exp_pi_mul_eq_iff.1 h
  have h2 : ((n - m - 2 * k : ℤ) : ℝ) = u' - u := by push_cast; linarith
  have h3 : ((n - m - 2 * k : ℤ) : ℝ) < 1 := by rw [h2]; linarith [hu.1, hu'.2]
  have h4 : (-1 : ℝ) < ((n - m - 2 * k : ℤ) : ℝ) := by rw [h2]; linarith [hu.2, hu'.1]
  have h5 : n - m - 2 * k < 1 := by exact_mod_cast h3
  have h6 : -1 < n - m - 2 * k := by exact_mod_cast h4
  have h7 : n - m - 2 * k = 0 := by omega
  refine ⟨?_, k, by omega⟩
  rw [h7, Int.cast_zero] at h2
  linarith

/-- For integers `n`, `m` and `0 < u < 1` the points `e^{iπ(n + u)}` and `e^{iπm}` of the circle
are different. -/
theorem exp_pi_mul_intCast_add_ne {n m : ℤ} {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Circle.exp (Real.pi * ((n : ℝ) + u)) ≠ Circle.exp (Real.pi * (m : ℝ)) := by
  intro h
  have h1 := (eq_of_exp_pi_mul_intCast_add_eq (m := m) (u' := 0) hu ⟨le_rfl, zero_le_one⟩
    (by rwa [add_zero])).1
  exact hu.1.ne' h1

/-- The interior of each of the eight triangles of the torus meets no other triangle. -/
theorem disjoint_torusTriangle (i j : Fin 2 × Fin 2 × Bool) (hij : i ≠ j) :
    Disjoint (torusTriangle i '' {x | ∀ a, x.1 a ≠ 0}) (Set.range (torusTriangle j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hxy⟩
  obtain ⟨s, t, hs, ht, hst, hst', e⟩ := torusTriangle_apply_of_ne_zero i x hx
  obtain ⟨s', t', hs', ht', hts, hts', e'⟩ := torusTriangle_apply j y
  rw [e, e', Prod.mk.injEq] at hxy
  obtain ⟨h1, k, hk⟩ := eq_of_exp_pi_mul_intCast_add_eq (n := ((i.1 : ℕ) : ℤ))
    (m := ((j.1 : ℕ) : ℤ)) hs hs' (by push_cast; exact hxy.1.symm)
  obtain ⟨h2, l, hl⟩ := eq_of_exp_pi_mul_intCast_add_eq (n := ((i.2.1 : ℕ) : ℤ))
    (m := ((j.2.1 : ℕ) : ℤ)) ht ht' (by push_cast; exact hxy.2.symm)
  apply hij
  have ha : i.1 = j.1 := by
    have h3 := i.1.2
    have h4 := j.1.2
    exact Fin.ext (by omega)
  have hb : i.2.1 = j.2.1 := by
    have h3 := i.2.1.2
    have h4 := j.2.1.2
    exact Fin.ext (by omega)
  have hc : i.2.2 = j.2.2 := by
    subst h1 h2
    cases hi : i.2.2 <;> cases hj : j.2.2
    · rfl
    · linarith [hst' hi, hts hj]
    · linarith [hst hi, hts' hj]
    · rfl
  exact Prod.ext ha (Prod.ext hb hc)

/-- The second barycentric coordinate of a point of the open segment lies strictly between `0`
and `1`. -/
theorem stdSimplex_two_mem_Ioo {y : stdSimplex ℝ (Fin 2)} (hy : ∀ c, y.1 c ≠ 0) :
    y 1 ∈ Set.Ioo (0 : ℝ) 1 := by
  have h0 : ∀ k, 0 < y k := fun k => lt_of_le_of_ne (stdSimplex.zero_le y k) (Ne.symm (hy k))
  have hsum := stdSimplex.add_eq_one y
  exact ⟨h0 1, by linarith [h0 0]⟩

/-- The second barycentric coordinate of a point of the segment lies between `0` and `1`. -/
theorem stdSimplex_two_mem_Icc (y : stdSimplex ℝ (Fin 2)) : y 1 ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 := stdSimplex.zero_le y
  have hsum := stdSimplex.add_eq_one y
  exact ⟨h0 1, by linarith [h0 0]⟩

theorem torusEdgeV_apply (c b : ℝ) (y : stdSimplex ℝ (Fin 2)) :
    torusEdgeV c b y = (Circle.exp (Real.pi * c), Circle.exp (Real.pi * (b + y 1))) := rfl

theorem torusEdgeH_apply (a c : ℝ) (y : stdSimplex ℝ (Fin 2)) :
    torusEdgeH a c y = (Circle.exp (Real.pi * (a + y 1)), Circle.exp (Real.pi * c)) := rfl

theorem torusEdgeD_apply (a b : ℝ) (y : stdSimplex ℝ (Fin 2)) :
    torusEdgeD a b y =
      (Circle.exp (Real.pi * (a + y 1)), Circle.exp (Real.pi * (b + y 1))) := rfl

/-- The map `x ↦ e^{iπx}` has the even integers as periods. -/
theorem exp_pi_mul_add_two_mul (x : ℝ) (k : ℤ) :
    Circle.exp (Real.pi * (x + 2 * k)) = Circle.exp (Real.pi * x) :=
  exp_pi_mul_eq_iff.2 ⟨k, rfl⟩

/-- The edges of the torus do not change when their corners move by even integers. -/
theorem torusEdgeV_add_two_mul (c b : ℝ) (k l : ℤ) :
    torusEdgeV (c + 2 * k) (b + 2 * l) = torusEdgeV c b := by
  ext1 y
  rw [torusEdgeV_apply, torusEdgeV_apply, exp_pi_mul_add_two_mul, add_right_comm b,
    exp_pi_mul_add_two_mul]

theorem torusEdgeH_add_two_mul (a c : ℝ) (k l : ℤ) :
    torusEdgeH (a + 2 * k) (c + 2 * l) = torusEdgeH a c := by
  ext1 y
  rw [torusEdgeH_apply, torusEdgeH_apply, exp_pi_mul_add_two_mul, add_right_comm a,
    exp_pi_mul_add_two_mul]

theorem torusEdgeD_add_two_mul (a b : ℝ) (k l : ℤ) :
    torusEdgeD (a + 2 * k) (b + 2 * l) = torusEdgeD a b := by
  ext1 y
  rw [torusEdgeD_apply, torusEdgeD_apply, add_right_comm a, exp_pi_mul_add_two_mul,
    add_right_comm b, exp_pi_mul_add_two_mul]

/-- Two edges of the torus with integer corners, vertical, horizontal or diagonal, either are
the same path or the interior of the first misses the second. -/
theorem torusEdge_eq_or_disjoint {e e' : C(stdSimplex ℝ (Fin 2), Circle × Circle)}
    (he : ∃ n m : ℤ, e = torusEdgeV n m ∨ e = torusEdgeH n m ∨ e = torusEdgeD n m)
    (he' : ∃ n m : ℤ, e' = torusEdgeV n m ∨ e' = torusEdgeH n m ∨ e' = torusEdgeD n m) :
    e = e' ∨ Disjoint (e '' {y | ∀ c, y.1 c ≠ 0}) (Set.range e') := by
  obtain ⟨n, m, he⟩ := he
  obtain ⟨n', m', he'⟩ := he'
  rw [or_iff_not_imp_right, Set.not_disjoint_iff]
  rintro ⟨_, ⟨y, hy, rfl⟩, ⟨y', hyy'⟩⟩
  have hu := stdSimplex_two_mem_Ioo hy
  have hu' := stdSimplex_two_mem_Icc y'
  rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl
  · -- vertical, vertical
    rw [torusEdgeV_apply, torusEdgeV_apply, Prod.mk.injEq] at hyy'
    obtain ⟨k, hk⟩ := exp_pi_mul_eq_iff.1 hyy'.1.symm
    obtain ⟨-, l, hl⟩ := eq_of_exp_pi_mul_intCast_add_eq hu hu' hyy'.2.symm
    rw [hk, hl]
    push_cast
    exact torusEdgeV_add_two_mul _ _ k l
  · -- vertical, horizontal
    rw [torusEdgeV_apply, torusEdgeH_apply, Prod.mk.injEq] at hyy'
    exact absurd hyy'.2.symm (exp_pi_mul_intCast_add_ne hu)
  · -- vertical, diagonal
    rw [torusEdgeV_apply, torusEdgeD_apply, Prod.mk.injEq] at hyy'
    obtain ⟨h1, -⟩ := eq_of_exp_pi_mul_intCast_add_eq hu hu' hyy'.2.symm
    exact absurd hyy'.1 (exp_pi_mul_intCast_add_ne (h1 ▸ hu))
  · -- horizontal, vertical
    rw [torusEdgeH_apply, torusEdgeV_apply, Prod.mk.injEq] at hyy'
    exact absurd hyy'.1.symm (exp_pi_mul_intCast_add_ne hu)
  · -- horizontal, horizontal
    rw [torusEdgeH_apply, torusEdgeH_apply, Prod.mk.injEq] at hyy'
    obtain ⟨-, k, hk⟩ := eq_of_exp_pi_mul_intCast_add_eq hu hu' hyy'.1.symm
    obtain ⟨l, hl⟩ := exp_pi_mul_eq_iff.1 hyy'.2.symm
    rw [hk, hl]
    push_cast
    exact torusEdgeH_add_two_mul _ _ k l
  · -- horizontal, diagonal
    rw [torusEdgeH_apply, torusEdgeD_apply, Prod.mk.injEq] at hyy'
    obtain ⟨h1, -⟩ := eq_of_exp_pi_mul_intCast_add_eq hu hu' hyy'.1.symm
    exact absurd hyy'.2 (exp_pi_mul_intCast_add_ne (h1 ▸ hu))
  · -- diagonal, vertical
    rw [torusEdgeD_apply, torusEdgeV_apply, Prod.mk.injEq] at hyy'
    exact absurd hyy'.1.symm (exp_pi_mul_intCast_add_ne hu)
  · -- diagonal, horizontal
    rw [torusEdgeD_apply, torusEdgeH_apply, Prod.mk.injEq] at hyy'
    exact absurd hyy'.2.symm (exp_pi_mul_intCast_add_ne hu)
  · -- diagonal, diagonal
    rw [torusEdgeD_apply, torusEdgeD_apply, Prod.mk.injEq] at hyy'
    obtain ⟨-, k, hk⟩ := eq_of_exp_pi_mul_intCast_add_eq hu hu' hyy'.1.symm
    obtain ⟨-, l, hl⟩ := eq_of_exp_pi_mul_intCast_add_eq hu hu' hyy'.2.symm
    rw [hk, hl]
    push_cast
    exact torusEdgeD_add_two_mul _ _ k l

/-- Each edge of each of the eight triangles of the torus is a vertical, horizontal or diagonal
edge with integer corners. -/
theorem exists_torusEdge (i : Fin 2 × Fin 2 × Bool) (a : Fin 3) :
    ∃ n m : ℤ, (torusTriangle i).comp (stdFace a) = torusEdgeV n m ∨
      (torusTriangle i).comp (stdFace a) = torusEdgeH n m ∨
      (torusTriangle i).comp (stdFace a) = torusEdgeD n m := by
  obtain ⟨p, q, c⟩ := i
  cases c <;> fin_cases a
  · exact ⟨(p : ℕ), (q : ℕ) + 1, Or.inr (Or.inl (by
      show (torusLower _ _).comp (stdFace 0) = _
      rw [torusLower_comp_stdFace_zero]; push_cast; rfl))⟩
  · exact ⟨(p : ℕ), (q : ℕ), Or.inr (Or.inr (by
      show (torusLower _ _).comp (stdFace 1) = _
      rw [torusLower_comp_stdFace_one]; push_cast; rfl))⟩
  · exact ⟨(p : ℕ), (q : ℕ), Or.inl (by
      show (torusLower _ _).comp (stdFace 2) = _
      rw [torusLower_comp_stdFace_two]; push_cast; rfl)⟩
  · exact ⟨(p : ℕ) + 1, (q : ℕ), Or.inl (by
      show (torusUpper _ _).comp (stdFace 0) = _
      rw [torusUpper_comp_stdFace_zero]; push_cast; rfl)⟩
  · exact ⟨(p : ℕ), (q : ℕ), Or.inr (Or.inr (by
      show (torusUpper _ _).comp (stdFace 1) = _
      rw [torusUpper_comp_stdFace_one]; push_cast; rfl))⟩
  · exact ⟨(p : ℕ), (q : ℕ), Or.inr (Or.inl (by
      show (torusUpper _ _).comp (stdFace 2) = _
      rw [torusUpper_comp_stdFace_two]; push_cast; rfl))⟩

/-- Two edges of the eight triangles of the torus either are the same path or the interior of
the first misses the second. -/
theorem torusTriangle_comp_stdFace_eq_or_disjoint (i j : Fin 2 × Fin 2 × Bool) (a b : Fin 3) :
    (torusTriangle i).comp (stdFace a) = (torusTriangle j).comp (stdFace b) ∨
      Disjoint ((torusTriangle i).comp (stdFace a) '' {y | ∀ c, y.1 c ≠ 0})
        (Set.range ((torusTriangle j).comp (stdFace b))) :=
  torusEdge_eq_or_disjoint (exists_torusEdge i a) (exists_torusEdge j b)

/-- The cup product of the two coordinate projections of the torus takes the value `π²` on
each triangle below a diagonal. -/
theorem circleCup_torusUpper (a b : ℝ) :
    circleCup (ContinuousMap.fst : C(Circle × Circle, Circle)) ContinuousMap.snd
      (torusUpper a b) = Real.pi * Real.pi := by
  have h : ∀ k : Fin 3, Continuous fun x : stdSimplex ℝ (Fin 3) => x k := fun k =>
    (continuous_apply k).comp continuous_subtype_val
  rw [circleCup_eq _ _ (torusUpper a b) (θ₁ := fun x => Real.pi * (a + x 1 + x 2))
    (θ₂ := fun x => Real.pi * (b + x 2))
    (continuous_const.mul ((continuous_const.add (h 1)).add (h 2)))
    (continuous_const.mul (continuous_const.add (h 2))) (fun x => rfl) (fun x => rfl)]
  simp only [stdSimplex.vertex_coe, Pi.single_apply]
  simp
  ring

/-- The cup product of the two coordinate projections of the torus vanishes on each triangle
above a diagonal. -/
theorem circleCup_torusLower (a b : ℝ) :
    circleCup (ContinuousMap.fst : C(Circle × Circle, Circle)) ContinuousMap.snd
      (torusLower a b) = 0 := by
  have h : ∀ k : Fin 3, Continuous fun x : stdSimplex ℝ (Fin 3) => x k := fun k =>
    (continuous_apply k).comp continuous_subtype_val
  rw [circleCup_eq _ _ (torusLower a b) (θ₁ := fun x => Real.pi * (a + x 2))
    (θ₂ := fun x => Real.pi * (b + x 1 + x 2))
    (continuous_const.mul (continuous_const.add (h 2)))
    (continuous_const.mul ((continuous_const.add (h 1)).add (h 2))) (fun x => rfl) (fun x => rfl)]
  simp only [stdSimplex.vertex_coe, Pi.single_apply]
  simp

/-- The signed sum of the eight triangles of the torus is the underlying chain of a cycle whose
homology class is not zero: the fundamental class of the torus. -/
theorem exists_torus_cycle :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Circle × Circle))).cycles 2,
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Circle × Circle))).iCycles 2).hom z =
          ∑ i, ((torusSign i : ℤˣ) : ℤ) • simplexChain (torusTriangle i) ∧
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Circle × Circle))).homologyπ 2).hom z ≠
          0 := by
  obtain ⟨z, hz⟩ : ∃ z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Circle × Circle))).cycles 2,
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Circle × Circle))).iCycles 2).hom z =
          ∑ i, ((torusSign i : ℤˣ) : ℤ) • simplexChain (torusTriangle i) :=
    exists_cycles_of_d_eq_zero _ d_sum_torusTriangle
  refine ⟨z, hz, fun h0 => ?_⟩
  obtain ⟨Φ, hΦ⟩ := exists_circleCup_homology
    (ContinuousMap.fst : C(Circle × Circle, Circle)) ContinuousMap.snd
  have h1 := hΦ z torusTriangle (fun i => ((torusSign i : ℤˣ) : ℤ)) hz
  have h2 : Φ (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Circle × Circle))).homologyπ 2).hom z) =
        0 := (congrArg Φ h0).trans (map_zero Φ)
  rw [h2] at h1
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, torusSign,
    torusTriangle, if_true, Bool.false_eq_true, if_false, circleCup_torusUpper,
    circleCup_torusLower, mul_zero, add_zero, Units.val_one, Int.cast_one, one_mul] at h1
  have hpi := Real.pi_pos
  nlinarith

end AlgebraicTopology
