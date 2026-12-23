/-
The lens space `L(4, 1)` glued from one tetrahedron.
-/
import Canon.Lemmas.Links3.Triangulation.DoubledSphere
import Canon.Lemmas.Manifold3.LensSpace.Covering
import Canon.Manifold3.LensSpace

/-!
# The lens space `L(4, 1)` as a tetrahedron with its sides glued

The rotation `0 ↦ 1 ↦ 2 ↦ 3 ↦ 0` of the vertices of a tetrahedron takes the sides opposite to `0`
and `2` to those opposite to `1` and `3`.  When the first two sides are glued to the other two by
it, the space obtained is the lens space `L(4, 1)`: the tetrahedron is mapped to the part of the
sphere `S³ ⊂ ℂ²` on which the second coordinate has nonnegative real and imaginary part, a
fundamental domain of the rotation `(z, w) ↦ (i z, i w)`, which then induces the gluing.

## Main definition

* `Published3.LensTetrahedron.homeomorph`: the homeomorphism from the glued space onto `L(4, 1)`.
-/

noncomputable section

open Complex Manifold3 Set TuraevViro

namespace Published3.LensTetrahedron

open DoubledSphere (abs_sub_add_two_mul_min compactSpace_tetrahedron eq_of_sub_eq_of_min_eq
  max_add_sub_max_add min_max_add_max_add)

/-- The two pairs of sides that are glued: the side opposite to `0` to that opposite to `1`, and the
side opposite to `2` to that opposite to `3`. -/
def side : Fin 2 × Bool ≃ Unit × Fin 4 where
  toFun p := ((), ![![0, 1], ![2, 3]] p.1 (if p.2 then 1 else 0))
  invFun q := ![(0, false), (0, true), (1, false), (1, true)] q.2
  left_inv := by decide
  right_inv := by decide

/-- The space obtained from one tetrahedron by gluing both pairs of sides by the rotation
`0 ↦ 1 ↦ 2 ↦ 3 ↦ 0` of the vertices. -/
abbrev Space : Type :=
  GluedSpace side (fun _ => finRotate 4) fun _ _ => False

/-- The vector of `ℂ²` attached to a point of the tetrahedron. -/
def vector (x : Fin 4 → ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![⟨x 0 - x 2, x 1 - x 3⟩, ⟨min (x 1) (x 3), min (x 0) (x 2)⟩]

/-- A homogeneous function on `ℂ²` that is `1` on the vectors of the points of the tetrahedron. -/
def size (v : EuclideanSpace ℂ (Fin 2)) : ℝ :=
  |(v 0).re| + |(v 0).im| + 2 * (|(v 1).re| + |(v 1).im|)

/-- The size is positively homogeneous. -/
theorem size_smul {c : ℝ} (hc : 0 ≤ c) (v : EuclideanSpace ℂ (Fin 2)) :
    size ((c : ℂ) • v) = c * size v := by
  simp only [size, PiLp.smul_apply, smul_eq_mul, re_ofReal_mul, im_ofReal_mul, abs_mul,
    abs_of_nonneg hc]
  ring

/-- Multiplication by `i` does not change the size. -/
theorem size_I_smul (v : EuclideanSpace ℂ (Fin 2)) : size (I • v) = size v := by
  simp only [size, PiLp.smul_apply, smul_eq_mul, I_mul_re, I_mul_im, abs_neg]
  ring

/-- Multiplication by a power of `i` does not change the size. -/
theorem size_I_pow_smul (k : ℕ) (v : EuclideanSpace ℂ (Fin 2)) : size (I ^ k • v) = size v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_smul, size_I_smul, ih]

/-- The vectors of the points of the tetrahedron have size one. -/
theorem size_vector {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) : size (vector x) = 1 := by
  have h0 := hx.1 0
  have h1 := hx.1 1
  have h2 := hx.1 2
  have h3 := hx.1 3
  have hs := hx.2
  rw [Fin.sum_univ_four] at hs
  have e := abs_sub_add_two_mul_min (x 0) (x 2)
  have e' := abs_sub_add_two_mul_min (x 1) (x 3)
  have p : 0 ≤ min (x 0) (x 2) := le_min h0 h2
  have p' : 0 ≤ min (x 1) (x 3) := le_min h1 h3
  simp only [size, vector]
  change |x 0 - x 2| + |x 1 - x 3| + 2 * (|min (x 1) (x 3)| + |min (x 0) (x 2)|) = 1
  rw [abs_of_nonneg p, abs_of_nonneg p']
  linarith

/-- The vector of a point is not zero. -/
theorem vector_ne_zero {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) : vector x ≠ 0 := by
  intro h
  have := size_vector hx
  rw [h] at this
  simp [size] at this

/-- The point of the unit sphere of `ℂ²` in the direction of a nonzero vector. -/
def direction (v : EuclideanSpace ℂ (Fin 2)) (hv : v ≠ 0) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩

/-- The number `exp (2πi/4)` is `i`. -/
theorem exp_two_pi_div_four : (Circle.exp (2 * Real.pi / (4 : ℕ)) : ℂ) = I := by
  rw [Circle.coe_exp]
  convert exp_pi_div_two_mul_I using 2
  push_cast
  ring

/-- Every integer power of `i` is a natural one. -/
theorem exists_pow_I_eq (k : ℤ) : ∃ n : ℕ, (I : ℂ) ^ k = I ^ n := by
  refine ⟨(k % 4).toNat, ?_⟩
  have h : ((k % 4).toNat : ℤ) = k % 4 := Int.toNat_of_nonneg (Int.emod_nonneg k (by norm_num))
  conv_lhs => rw [← Int.mul_ediv_add_emod k 4, zpow_add₀ I_ne_zero, zpow_mul, ← h]
  have h4 : (I : ℂ) ^ (4 : ℤ) = 1 := by exact_mod_cast I_pow_four
  rw [h4, one_zpow, one_mul, zpow_natCast]

/-- The fibres of the projection onto `L(4, 1)` are the orbits of the multiplication by `i`. -/
theorem mk_eq_mk_iff (x y : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    LensSpace.mk 4 1 x = LensSpace.mk 4 1 y ↔ ∃ k : ℕ, y.1 = (I : ℂ) ^ k • x.1 := by
  have h : LensSpace.mk 4 1 x = LensSpace.mk 4 1 y ↔ _ := Quotient.eq (r := lensSetoid 4 1)
  rw [h]
  constructor
  · rintro ⟨k, h₀, h₁⟩
    obtain ⟨n, hn⟩ := exists_pow_I_eq k
    rw [one_mul] at h₁
    rw [Circle.coe_zpow, exp_two_pi_div_four, hn] at h₀ h₁
    refine ⟨n, ?_⟩
    ext i
    fin_cases i
    · exact h₀
    · exact h₁
  · rintro ⟨k, h⟩
    refine ⟨k, ?_, ?_⟩
    · rw [Circle.coe_zpow, exp_two_pi_div_four, h, zpow_natCast]
      rfl
    · rw [one_mul, Circle.coe_zpow, exp_two_pi_div_four, h, zpow_natCast]
      rfl

/-- Vectors of size one have the same image in `L(4, 1)` when they differ by a power of `i`. -/
theorem mk_direction_eq_iff {v w : EuclideanSpace ℂ (Fin 2)} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : size v = 1) (h' : size w = 1) :
    LensSpace.mk 4 1 (direction v hv) = LensSpace.mk 4 1 (direction w hw) ↔
      ∃ k : ℕ, w = (I : ℂ) ^ k • v := by
  rw [mk_eq_mk_iff]
  refine exists_congr fun k => ?_
  change ((‖w‖⁻¹ : ℝ) : ℂ) • w = (I : ℂ) ^ k • ((‖v‖⁻¹ : ℝ) : ℂ) • v ↔ _
  constructor
  · intro e
    have hs := congrArg size e
    rw [size_smul (by positivity), size_I_pow_smul, size_smul (by positivity), h, h'] at hs
    rw [mul_one, mul_one] at hs
    have hn : ((‖v‖⁻¹ : ℝ) : ℂ) ≠ 0 := by simpa using hv
    rw [hs, smul_comm] at e
    exact smul_right_injective _ hn e
  · rintro rfl
    rw [norm_smul, norm_pow, norm_I, one_pow, one_mul, smul_comm]

/-- A point is determined by its vector. -/
theorem vector_injective {x y : Fin 4 → ℝ} (h : vector x = vector y) : x = y := by
  have h0 : (⟨x 0 - x 2, x 1 - x 3⟩ : ℂ) = ⟨y 0 - y 2, y 1 - y 3⟩ := congrArg (fun v => v 0) h
  have h1 : (⟨min (x 1) (x 3), min (x 0) (x 2)⟩ : ℂ) = ⟨min (y 1) (y 3), min (y 0) (y 2)⟩ :=
    congrArg (fun v => v 1) h
  rw [Complex.ext_iff] at h0 h1
  obtain ⟨e0, e2⟩ := eq_of_sub_eq_of_min_eq h0.1 h1.2
  obtain ⟨e1, e3⟩ := eq_of_sub_eq_of_min_eq h0.2 h1.1
  funext i
  fin_cases i
  exacts [e0, e1, e2, e3]

/-- The rotation of a point on one of the first two sides multiplies its vector by `i`. -/
theorem vector_comp_rotate {x : Fin 4 → ℝ} (h : min (x 0) (x 2) = 0) :
    vector (x ∘ (finRotate 4).symm) = (I : ℂ) • vector x := by
  have e0 : (finRotate 4).symm 0 = 3 := by decide
  have e1 : (finRotate 4).symm 1 = 0 := by decide
  have e2 : (finRotate 4).symm 2 = 1 := by decide
  have e3 : (finRotate 4).symm 3 = 2 := by decide
  ext i
  fin_cases i
  · refine Complex.ext ?_ ?_ <;> simp [vector, e0, e1, e2, e3]
  · refine Complex.ext ?_ ?_ <;> simp [vector, e0, e1, e2, e3, h, min_comm]

/-- The vectors of two points differ by the factor `i` exactly when the first point lies on one of
the first two sides and is rotated to the second. -/
theorem vector_eq_I_smul_iff {x y : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4))
    (hy : y ∈ stdSimplex ℝ (Fin 4)) :
    vector y = (I : ℂ) • vector x ↔ min (x 0) (x 2) = 0 ∧ y = x ∘ (finRotate 4).symm := by
  constructor
  · intro h
    have h1 : (⟨min (y 1) (y 3), min (y 0) (y 2)⟩ : ℂ) =
        I * ⟨min (x 1) (x 3), min (x 0) (x 2)⟩ := congrArg (fun v => v 1) h
    have h2 := congrArg re h1
    rw [I_mul_re] at h2
    change min (y 1) (y 3) = -min (x 0) (x 2) at h2
    have h3 : 0 ≤ min (y 1) (y 3) := le_min (hy.1 1) (hy.1 3)
    have h4 : 0 ≤ min (x 0) (x 2) := le_min (hx.1 0) (hx.1 2)
    have h5 : min (x 0) (x 2) = 0 := by linarith
    exact ⟨h5, vector_injective (h.trans (vector_comp_rotate h5).symm)⟩
  · rintro ⟨h, rfl⟩
    exact vector_comp_rotate h

/-- The points of the tetrahedron before the gluing. -/
abbrev Piece : Type :=
  Σ _ : Unit, truncatedTetrahedron fun _ : Fin 4 => False

/-- Two points are glued when their vectors differ by the factor `i`. -/
theorem glueStep_iff (p q : Piece) :
    GlueStep side (fun _ => finRotate 4) (fun _ _ => False) p q ↔
      vector q.2 = (I : ℂ) • vector p.2 := by
  rw [vector_eq_I_smul_iff p.2.2.1 q.2.2.1]
  constructor
  · rintro ⟨f, -, h, -, e⟩
    refine ⟨?_, e⟩
    fin_cases f
    · exact (min_eq_left (by rw [show (p.2 : Fin 4 → ℝ) 0 = 0 from h]; exact p.2.2.1.1 2)).trans h
    · exact (min_eq_right (by rw [show (p.2 : Fin 4 → ℝ) 2 = 0 from h]; exact p.2.2.1.1 0)).trans h
  · rintro ⟨h, e⟩
    rcases min_choice ((p.2 : Fin 4 → ℝ) 0) ((p.2 : Fin 4 → ℝ) 2) with h' | h'
    · exact ⟨0, rfl, h'.symm.trans h, rfl, e⟩
    · exact ⟨1, rfl, h'.symm.trans h, rfl, e⟩

/-- The map from the tetrahedron to the lens space. -/
def toLens (p : Piece) : LensSpace 4 1 :=
  LensSpace.mk 4 1 (direction (vector p.2) (vector_ne_zero p.2.2.1))

/-- Two points have the same image in `L(4, 1)` when their vectors differ by a power of `i`. -/
theorem toLens_eq_iff (p q : Piece) :
    toLens p = toLens q ↔ ∃ k : ℕ, vector q.2 = (I : ℂ) ^ k • vector p.2 :=
  mk_direction_eq_iff _ _ (size_vector p.2.2.1) (size_vector q.2.2.1)

/-- Glued points have the same image in `L(4, 1)`. -/
theorem toLens_eq_of_glueStep {p q : Piece}
    (h : GlueStep side (fun _ => finRotate 4) (fun _ _ => False) p q) : toLens p = toLens q :=
  (toLens_eq_iff p q).2 ⟨1, by rw [pow_one]; exact (glueStep_iff p q).1 h⟩

/-- The rotation maps the tetrahedron to itself. -/
theorem rotate_mem {x : Fin 4 → ℝ} (hx : x ∈ truncatedTetrahedron fun _ : Fin 4 => False) :
    x ∘ (finRotate 4).symm ∈ truncatedTetrahedron fun _ : Fin 4 => False :=
  ⟨⟨fun _ => hx.1.1 _, (Equiv.sum_comp (finRotate 4).symm x).trans hx.1.2⟩, fun _ h => h.elim⟩

/-- Points with the same image in `L(4, 1)` are glued. -/
theorem mk_eq_mk_of_toLens_eq {p q : Piece} (h : toLens p = toLens q) :
    (Quot.mk _ p : Space) = Quot.mk _ q := by
  obtain ⟨k, hk⟩ := (toLens_eq_iff p q).1 h
  have hI : (I : ℂ) ^ k = I ^ (k % 4) := by
    conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, I_pow_four, one_pow, one_mul]
  rw [hI] at hk
  have hlt := Nat.mod_lt k (show 0 < 4 by norm_num)
  interval_cases k % 4
  · rw [pow_zero, one_smul] at hk
    obtain ⟨⟨⟩, p⟩ := p
    obtain ⟨⟨⟩, q⟩ := q
    rw [show p = q from Subtype.ext (vector_injective hk.symm)]
  · rw [pow_one] at hk
    exact Quot.sound ((glueStep_iff p q).2 hk)
  · rw [I_sq] at hk
    have hmin : min ((p.2 : Fin 4 → ℝ) 0) ((p.2 : Fin 4 → ℝ) 2) = 0 := by
      have h1 : (⟨min ((q.2 : Fin 4 → ℝ) 1) ((q.2 : Fin 4 → ℝ) 3),
          min ((q.2 : Fin 4 → ℝ) 0) ((q.2 : Fin 4 → ℝ) 2)⟩ : ℂ) =
          -1 * ⟨min ((p.2 : Fin 4 → ℝ) 1) ((p.2 : Fin 4 → ℝ) 3),
            min ((p.2 : Fin 4 → ℝ) 0) ((p.2 : Fin 4 → ℝ) 2)⟩ := congrArg (fun v => v 1) hk
      have h2 := congrArg im h1
      rw [neg_one_mul, neg_im] at h2
      change min ((q.2 : Fin 4 → ℝ) 0) ((q.2 : Fin 4 → ℝ) 2) =
        -min ((p.2 : Fin 4 → ℝ) 0) ((p.2 : Fin 4 → ℝ) 2) at h2
      have h3 : 0 ≤ min ((q.2 : Fin 4 → ℝ) 0) ((q.2 : Fin 4 → ℝ) 2) :=
        le_min (q.2.2.1.1 0) (q.2.2.1.1 2)
      have h4 : 0 ≤ min ((p.2 : Fin 4 → ℝ) 0) ((p.2 : Fin 4 → ℝ) 2) :=
        le_min (p.2.2.1.1 0) (p.2.2.1.1 2)
      linarith
    let m : Piece := ⟨(), ⟨_, rotate_mem p.2.2⟩⟩
    have hm : vector m.2 = (I : ℂ) • vector p.2 := vector_comp_rotate hmin
    refine (Quot.sound ((glueStep_iff p m).2 hm)).trans (Quot.sound ((glueStep_iff m q).2 ?_))
    rw [hm, hk, smul_smul, I_mul_I]
  · refine (Quot.sound ((glueStep_iff q p).2 ?_)).symm
    rw [hk, smul_smul, ← pow_succ', I_pow_four, one_smul]

/-- Every vector of size one whose second coordinate lies in the first quadrant comes from a point
of the tetrahedron. -/
theorem exists_vector_eq {v : EuclideanSpace ℂ (Fin 2)} (h : size v = 1) (hr : 0 ≤ (v 1).re)
    (hi : 0 ≤ (v 1).im) : ∃ x ∈ stdSimplex ℝ (Fin 4), vector x = v := by
  refine ⟨![max (v 0).re 0 + (v 1).im, max (v 0).im 0 + (v 1).re, max (-(v 0).re) 0 + (v 1).im,
    max (-(v 0).im) 0 + (v 1).re], ⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    exacts [add_nonneg (le_max_right _ _) hi, add_nonneg (le_max_right _ _) hr,
      add_nonneg (le_max_right _ _) hi, add_nonneg (le_max_right _ _) hr]
  · rw [size, abs_of_nonneg hr, abs_of_nonneg hi, ← max_zero_add_max_neg_zero_eq_abs_self (v 0).re,
      ← max_zero_add_max_neg_zero_eq_abs_self (v 0).im] at h
    rw [Fin.sum_univ_four]
    change max (v 0).re 0 + (v 1).im + (max (v 0).im 0 + (v 1).re) +
      (max (-(v 0).re) 0 + (v 1).im) + (max (-(v 0).im) 0 + (v 1).re) = 1
    linarith
  · ext i
    fin_cases i
    · exact Complex.ext (max_add_sub_max_add _ _) (max_add_sub_max_add _ _)
    · exact Complex.ext (min_max_add_max_add _ _) (min_max_add_max_add _ _)

/-- A power of `i` moves a complex number to the first quadrant. -/
theorem exists_pow_I_mul_nonneg (w : ℂ) : ∃ k : ℕ, 0 ≤ (I ^ k * w).re ∧ 0 ≤ (I ^ k * w).im := by
  rcases le_total 0 w.re with hr | hr <;> rcases le_total 0 w.im with hi | hi
  · exact ⟨0, by simpa using ⟨hr, hi⟩⟩
  · exact ⟨1, by simpa using ⟨hi, hr⟩⟩
  · exact ⟨3, by rw [I_pow_three]; simpa using ⟨hi, hr⟩⟩
  · exact ⟨2, by rw [I_sq]; simpa using ⟨hr, hi⟩⟩

/-- The tetrahedron covers the lens space. -/
theorem toLens_surjective : Function.Surjective toLens := by
  intro l
  obtain ⟨s, rfl⟩ : ∃ s, LensSpace.mk 4 1 s = l := Quotient.exists_rep l
  obtain ⟨k, hr, hi⟩ := exists_pow_I_mul_nonneg (s.1 1)
  have hs : s.1 ≠ 0 := fun h => by simpa [h] using s.2
  have hpos : 0 < size s.1 := by
    refine lt_of_le_of_ne (by unfold size; positivity) fun h => hs ?_
    have h0 : |(s.1 0).re| = 0 ∧ |(s.1 0).im| = 0 ∧ |(s.1 1).re| = 0 ∧ |(s.1 1).im| = 0 := by
      have := abs_nonneg (s.1 0).re
      have := abs_nonneg (s.1 0).im
      have := abs_nonneg (s.1 1).re
      have := abs_nonneg (s.1 1).im
      unfold size at h
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    simp only [abs_eq_zero] at h0
    ext i
    fin_cases i
    · exact Complex.ext h0.1 h0.2.1
    · exact Complex.ext h0.2.2.1 h0.2.2.2
  have hc : 0 ≤ (size s.1)⁻¹ := by positivity
  obtain ⟨x, hx, hv⟩ := exists_vector_eq (v := (((size s.1)⁻¹ : ℝ) : ℂ) • (I : ℂ) ^ k • s.1)
    (by rw [size_smul hc, size_I_pow_smul, inv_mul_cancel₀ hpos.ne'])
    (by simpa only [PiLp.smul_apply, smul_eq_mul, re_ofReal_mul] using mul_nonneg hc hr)
    (by simpa only [PiLp.smul_apply, smul_eq_mul, im_ofReal_mul] using mul_nonneg hc hi)
  refine ⟨⟨(), x, hx, fun _ h => h.elim⟩, ((mk_eq_mk_iff _ _).2 ⟨k, ?_⟩).symm⟩
  change ((‖vector x‖⁻¹ : ℝ) : ℂ) • vector x = _
  have hnorm : ‖s.1‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
  rw [hv, norm_smul, norm_smul, norm_pow, norm_I, one_pow, one_mul, hnorm, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hc, inv_inv, smul_smul, ← ofReal_mul,
    mul_inv_cancel₀ hpos.ne', ofReal_one, one_smul]

/-- The map to the lens space is continuous. -/
theorem continuous_toLens : Continuous toLens := by
  have hv : Continuous fun p : Piece => vector p.2 := by
    have hc : ∀ i, Continuous fun p : Piece => (p.2 : Fin 4 → ℝ) i := fun i =>
      continuous_sigma fun _ => (continuous_apply i).comp continuous_subtype_val
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        (((hc 0).sub (hc 2)).prodMk ((hc 1).sub (hc 3)))
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        (((hc 1).min (hc 3)).prodMk ((hc 0).min (hc 2)))
  refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
  exact (continuous_ofReal.comp (hv.norm.inv₀ fun p => norm_ne_zero_iff.2
    (vector_ne_zero p.2.2.1))).smul hv

/-- The lens space `L(4, 1)` is Hausdorff. -/
theorem t2Space : T2Space (LensSpace 4 1) :=
  ComplexSphere.t2Space_of_cyclic (f := LensSpace.mk 4 1) isQuotientMap_quotient_mk'
    (Circle.exp_two_pi_div_pow_self 4) (by norm_num) fun _ _ => Quotient.eq (r := lensSetoid 4 1)

/-- The **homeomorphism onto the lens space** `L(4, 1)` from the space obtained from one tetrahedron
by gluing the sides opposite to `0` and `2` to those opposite to `1` and `3` by the rotation
`0 ↦ 1 ↦ 2 ↦ 3 ↦ 0` of the vertices. -/
def homeomorph : Space ≃ₜ LensSpace 4 1 :=
  haveI := t2Space
  haveI := compactSpace_tetrahedron
  haveI : CompactSpace Space := Quot.compactSpace
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (Quot.lift toLens fun _ _ => toLens_eq_of_glueStep)
      ⟨fun p q => Quot.induction_on₂ p q fun _ _ => mk_eq_mk_of_toLens_eq,
        fun l => (toLens_surjective l).imp' (Quot.mk _) fun _ h => h⟩)
    (continuous_quot_lift _ continuous_toLens)

end Published3.LensTetrahedron
