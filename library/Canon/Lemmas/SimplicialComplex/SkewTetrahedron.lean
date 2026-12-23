/-
A projective self-map of the boundary of the tetrahedron: a homeomorphism that is not piecewise
linear.
-/
import Canon.Lemmas.SimplicialComplex.StellarTetrahedron
import Mathlib.Algebra.Polynomial.Roots

/-!
# A homeomorphism of the boundary of the tetrahedron that is not piecewise linear

The map `x ↦ (2 x₀, x₁, x₂, x₃) / (1 + x₀)` takes the boundary of the tetrahedron with vertices
`e₀, e₁, e₂, e₃` in `ℕ → ℝ` homeomorphically onto itself, preserving each face. Along the edge
from `e₀` to `e₁` its second coordinate is `t ↦ t / (2 - t)`, which is affine on no infinite set
of parameters, so the map is affine on no subdivision of the edge.

* `mem_space_coarse`: the polyhedron of the boundary of the tetrahedron in coordinates.
* `skew`, `unskew`, `skewHomeo`: the map, its inverse, and the homeomorphism.
* `not_isPLMap_of_forall_eq_skew`: the map, read in `ℝ⁴`, is not piecewise linear.
-/

open Set

namespace Geometry.SimplicialComplex.StellarTetra

open scoped Classical

/-! ### The polyhedron in coordinates -/

/-- The coordinates of `toSeq n y` of index at least `n` are `0`. -/
theorem toSeq_apply_of_le (n : ℕ) (y : Fin n →₀ ℝ) {i : ℕ} (hi : n ≤ i) : toSeq n y i = 0 := by
  simp only [toSeq, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Finset.sum_apply,
    Pi.smul_apply, Pi.single_apply, smul_eq_mul, zero_smul, implies_true]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [if_neg (by have := j.2; omega), mul_zero]

/-- The polyhedron of the boundary of the tetrahedron in `ℕ → ℝ`: the sequences with nonnegative
entries, supported on the first four places, with sum `1` and some of the first four entries
zero. -/
theorem mem_space_coarse {x : ℕ → ℝ} :
    x ∈ coarse.space ↔ (∀ i, 0 ≤ x i) ∧ (∀ i, 4 ≤ i → x i = 0) ∧ x 0 + x 1 + x 2 + x 3 = 1 ∧
      (x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0 ∨ x 3 = 0) := by
  rw [space_coarse]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h0, h1, i, hi⟩ := (mem_space_stdSimplexBoundary 3 y).1 hy
    rw [Fin.sum_univ_four] at h1
    have e0 : toSeq 4 y 0 = y 0 := toSeq_apply 4 y 0
    have e1 : toSeq 4 y 1 = y 1 := toSeq_apply 4 y 1
    have e2 : toSeq 4 y 2 = y 2 := toSeq_apply 4 y 2
    have e3 : toSeq 4 y 3 = y 3 := toSeq_apply 4 y 3
    refine ⟨fun j => ?_, fun j hj => toSeq_apply_of_le 4 y hj, by rw [e0, e1, e2, e3]; exact h1, ?_⟩
    · rcases lt_or_ge j 4 with hj | hj
      · have := toSeq_apply 4 y ⟨j, hj⟩
        rw [show ((⟨j, hj⟩ : Fin 4) : ℕ) = j from rfl] at this
        rw [this]
        exact h0 _
      · rw [toSeq_apply_of_le 4 y hj]
    · rw [e0, e1, e2, e3]
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr (Or.inl hi))
      · exact Or.inr (Or.inr (Or.inr hi))
  · rintro ⟨h0, h4, h1, hz⟩
    refine ⟨ofSeq 4 x, (mem_space_stdSimplexBoundary 3 _).2 ⟨fun i => ?_, ?_, ?_⟩, ?_⟩
    · rw [ofSeq_apply]
      exact h0 _
    · rw [Fin.sum_univ_four, ofSeq_apply, ofSeq_apply, ofSeq_apply, ofSeq_apply]
      exact h1
    · rcases hz with h | h | h | h
      · exact ⟨0, by rw [ofSeq_apply]; exact h⟩
      · exact ⟨1, by rw [ofSeq_apply]; exact h⟩
      · exact ⟨2, by rw [ofSeq_apply]; exact h⟩
      · exact ⟨3, by rw [ofSeq_apply]; exact h⟩
    · funext j
      rcases lt_or_ge j 4 with hj | hj
      · have := toSeq_apply 4 (ofSeq 4 x) ⟨j, hj⟩
        rw [show ((⟨j, hj⟩ : Fin 4) : ℕ) = j from rfl] at this
        rw [this, ofSeq_apply]
      · rw [toSeq_apply_of_le 4 _ hj, h4 j hj]

/-! ### The projective map -/

/-- The projective map `x ↦ (2 x₀, x₁, x₂, …) / (1 + x₀)`. -/
noncomputable def skew (x : ℕ → ℝ) : ℕ → ℝ :=
  (1 + x 0)⁻¹ • (x + x 0 • vertex 0)

/-- The inverse projective map `z ↦ (z₀, 2 z₁, 2 z₂, …) / (2 - z₀)`. -/
noncomputable def unskew (z : ℕ → ℝ) : ℕ → ℝ :=
  (2 - z 0)⁻¹ • ((2 : ℝ) • z - z 0 • vertex 0)

/-- The coordinate of index `0` of `skew x` is `2 x₀ / (1 + x₀)`. -/
theorem skew_apply_zero (x : ℕ → ℝ) : skew x 0 = 2 * x 0 / (1 + x 0) := by
  simp only [skew, Pi.smul_apply, Pi.add_apply, vertex_apply, if_true, smul_eq_mul]
  ring

/-- The coordinate of index `i ≠ 0` of `skew x` is `xᵢ / (1 + x₀)`. -/
theorem skew_apply_of_ne (x : ℕ → ℝ) {i : ℕ} (hi : i ≠ 0) : skew x i = x i / (1 + x 0) := by
  simp only [skew, Pi.smul_apply, Pi.add_apply, vertex_apply, if_neg hi, smul_eq_mul]
  ring

/-- The coordinate of index `0` of `unskew z` is `z₀ / (2 - z₀)`. -/
theorem unskew_apply_zero (z : ℕ → ℝ) : unskew z 0 = z 0 / (2 - z 0) := by
  simp only [unskew, Pi.smul_apply, Pi.sub_apply, vertex_apply, if_true, smul_eq_mul]
  ring

/-- The coordinate of index `i ≠ 0` of `unskew z` is `2 zᵢ / (2 - z₀)`. -/
theorem unskew_apply_of_ne (z : ℕ → ℝ) {i : ℕ} (hi : i ≠ 0) :
    unskew z i = 2 * z i / (2 - z 0) := by
  simp only [unskew, Pi.smul_apply, Pi.sub_apply, vertex_apply, if_neg hi, smul_eq_mul]
  ring

/-- The map `skew` takes the polyhedron of `coarse` into itself. -/
theorem skew_mem_space {x : ℕ → ℝ} (hx : x ∈ coarse.space) : skew x ∈ coarse.space := by
  obtain ⟨h0, h4, h1, hz⟩ := mem_space_coarse.1 hx
  have hpos : 0 < 1 + x 0 := by linarith [h0 0]
  refine mem_space_coarse.2 ⟨fun i => ?_, fun i hi => ?_, ?_, ?_⟩
  · rcases eq_or_ne i 0 with rfl | hi
    · rw [skew_apply_zero]
      exact div_nonneg (by linarith [h0 0]) hpos.le
    · rw [skew_apply_of_ne x hi]
      exact div_nonneg (h0 i) hpos.le
  · rw [skew_apply_of_ne x (by omega), h4 i hi, zero_div]
  · rw [skew_apply_zero, skew_apply_of_ne x one_ne_zero, skew_apply_of_ne x two_ne_zero,
      skew_apply_of_ne x three_ne_zero]
    field_simp
    linarith
  · rw [skew_apply_zero, skew_apply_of_ne x one_ne_zero, skew_apply_of_ne x two_ne_zero,
      skew_apply_of_ne x three_ne_zero]
    rcases hz with h | h | h | h
    · exact Or.inl (by rw [h]; simp)
    · exact Or.inr (Or.inl (by rw [h]; simp))
    · exact Or.inr (Or.inr (Or.inl (by rw [h]; simp)))
    · exact Or.inr (Or.inr (Or.inr (by rw [h]; simp)))

/-- The map `unskew` takes the polyhedron of `coarse` into itself. -/
theorem unskew_mem_space {z : ℕ → ℝ} (hz : z ∈ coarse.space) : unskew z ∈ coarse.space := by
  obtain ⟨h0, h4, h1, hzero⟩ := mem_space_coarse.1 hz
  have hpos : 0 < 2 - z 0 := by linarith [h0 1, h0 2, h0 3]
  refine mem_space_coarse.2 ⟨fun i => ?_, fun i hi => ?_, ?_, ?_⟩
  · rcases eq_or_ne i 0 with rfl | hi
    · rw [unskew_apply_zero]
      exact div_nonneg (h0 0) hpos.le
    · rw [unskew_apply_of_ne z hi]
      exact div_nonneg (by linarith [h0 i]) hpos.le
  · rw [unskew_apply_of_ne z (by omega), h4 i hi, mul_zero, zero_div]
  · rw [unskew_apply_zero, unskew_apply_of_ne z one_ne_zero, unskew_apply_of_ne z two_ne_zero,
      unskew_apply_of_ne z three_ne_zero]
    field_simp
    linarith
  · rw [unskew_apply_zero, unskew_apply_of_ne z one_ne_zero, unskew_apply_of_ne z two_ne_zero,
      unskew_apply_of_ne z three_ne_zero]
    rcases hzero with h | h | h | h
    · exact Or.inl (by rw [h]; simp)
    · exact Or.inr (Or.inl (by rw [h]; simp))
    · exact Or.inr (Or.inr (Or.inl (by rw [h]; simp)))
    · exact Or.inr (Or.inr (Or.inr (by rw [h]; simp)))

/-- On the polyhedron of `coarse`, `unskew` is a left inverse of `skew`. -/
theorem unskew_skew {x : ℕ → ℝ} (hx : x ∈ coarse.space) : unskew (skew x) = x := by
  obtain ⟨h0, -, -, -⟩ := mem_space_coarse.1 hx
  have hpos : 0 < 1 + x 0 := by linarith [h0 0]
  funext i
  rcases eq_or_ne i 0 with rfl | hi
  · rw [unskew_apply_zero, skew_apply_zero]
    field_simp
    ring
  · rw [unskew_apply_of_ne _ hi, skew_apply_zero, skew_apply_of_ne x hi]
    field_simp
    ring

/-- On the polyhedron of `coarse`, `unskew` is a right inverse of `skew`. -/
theorem skew_unskew {z : ℕ → ℝ} (hz : z ∈ coarse.space) : skew (unskew z) = z := by
  obtain ⟨h0, -, h1, -⟩ := mem_space_coarse.1 hz
  have hpos : 0 < 2 - z 0 := by linarith [h0 1, h0 2, h0 3]
  funext i
  rcases eq_or_ne i 0 with rfl | hi
  · rw [skew_apply_zero, unskew_apply_zero]
    field_simp
    ring
  · rw [skew_apply_of_ne _ hi, unskew_apply_zero, unskew_apply_of_ne z hi]
    field_simp
    ring

/-- The map `skew` is continuous on the polyhedron of `coarse`. -/
theorem continuous_skew_val : Continuous fun x : coarse.space => skew (x : ℕ → ℝ) := by
  have h0 : Continuous fun x : coarse.space => (x : ℕ → ℝ) 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  refine Continuous.smul (Continuous.inv₀ (continuous_const.add h0) fun x => ?_)
    (continuous_subtype_val.add (h0.smul continuous_const))
  have h := (mem_space_coarse.1 x.2).1 0
  exact (by linarith : (0 : ℝ) < 1 + (x : ℕ → ℝ) 0).ne'

/-- The projective map as a homeomorphism of the boundary of the tetrahedron. -/
noncomputable def skewHomeo : coarse.space ≃ₜ coarse.space :=
  haveI : CompactSpace coarse.space :=
    isCompact_iff_compactSpace.1 (isCompact_space_of_finite_faces isCombinatorialManifold_coarse.1)
  Continuous.homeoOfEquivCompactToT2
    (f := { toFun := fun x => ⟨skew x, skew_mem_space x.2⟩
            invFun := fun z => ⟨unskew z, unskew_mem_space z.2⟩
            left_inv := fun x => Subtype.ext (unskew_skew x.2)
            right_inv := fun z => Subtype.ext (skew_unskew z.2) })
    (continuous_skew_val.subtype_mk _)

/-- The homeomorphism `skewHomeo` takes a point `x` to `skew x`. -/
theorem skewHomeo_apply (x : coarse.space) : (skewHomeo x : ℕ → ℝ) = skew x :=
  rfl

/-! ### The projective map is not piecewise linear -/

/-- The point of parameter `t` on the line through the vertices `e₀` and `e₁` has the coordinate `1
- t` at index `0`, `t` at index `1`, and `0` elsewhere. -/
theorem lineMap_vertex_apply (t : ℝ) (j : ℕ) :
    AffineMap.lineMap (vertex 0) (vertex 1) t j =
      (1 - t) * (if j = 0 then 1 else 0) + t * (if j = 1 then 1 else 0) := by
  simp [AffineMap.lineMap_apply_module, vertex_apply]

/-- The points of the edge from `e₀` to `e₁` lie on the boundary of the tetrahedron. -/
theorem lineMap_vertex_mem_space {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap (vertex 0) (vertex 1) t ∈ coarse.space :=
  coarse.convexHull_subset_space edge_mem_faces_coarse
    ((convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (Finset.mem_coe.2 vertex_zero_mem_edge))
      (subset_convexHull ℝ _ (Finset.mem_coe.2 vertex_one_mem_edge))
      (segment_eq_image_lineMap ℝ (vertex 0) (vertex 1) ▸ mem_image_of_mem _ ht))

/-- Along the edge from `e₀` to `e₁` the second coordinate of the projective map is
`t ↦ t / (2 - t)`. -/
theorem skew_lineMap_apply_one (t : ℝ) :
    skew (AffineMap.lineMap (vertex 0) (vertex 1) t) 1 = t / (2 - t) := by
  rw [skew_apply_of_ne _ one_ne_zero, lineMap_vertex_apply, lineMap_vertex_apply]
  norm_num
  ring_nf

/-- An affine function of one real variable is `t ↦ t * a + b`. -/
theorem affineMap_real_apply (φ : ℝ →ᵃ[ℝ] ℝ) (t : ℝ) : φ t = t * φ.linear 1 + φ 0 := by
  have h := congrFun φ.decomp t
  simp only [Pi.add_apply] at h
  rw [h, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- The projective map, read in `ℝ⁴`, is not piecewise linear on the boundary of the
tetrahedron: on each piece of a subdivision it would be affine along infinitely many points of
the edge from `e₀` to `e₁`, where its second coordinate is `t ↦ t / (2 - t)`. -/
theorem not_isPLMap_of_forall_eq_skew {f : coarse.space → EuclideanSpace ℝ (Fin 4)}
    (hf : ∀ x : coarse.space, f x = seqToR4 (skew x)) : ¬ coarse.IsPLMap f := by
  rintro ⟨-, T, hT, hTspace, hTaff⟩
  obtain ⟨s, hs, hinf⟩ : ∃ s ∈ T.faces, (Icc (0 : ℝ) 1 ∩
      {t | AffineMap.lineMap (vertex 0) (vertex 1) t ∈
        convexHull ℝ (s : Set (ℕ → ℝ))}).Infinite := by
    by_contra hcon
    simp only [not_exists, not_and, not_infinite] at hcon
    refine Icc_infinite (zero_lt_one' ℝ) ((hT.biUnion hcon).subset fun t ht => ?_)
    have hmem := lineMap_vertex_mem_space ht
    rw [← hTspace] at hmem
    obtain ⟨s, hs, hts⟩ := mem_space_iff.1 hmem
    exact mem_biUnion hs ⟨ht, hts⟩
  obtain ⟨g, hg⟩ := hTaff s hs
  let ψ : EuclideanSpace ℝ (Fin 4) →ᵃ[ℝ] ℝ :=
    (LinearMap.proj (1 : Fin 4) ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toLinearMap).toAffineMap
  let φ : ℝ →ᵃ[ℝ] ℝ := ψ.comp (g.comp (AffineMap.lineMap (vertex 0) (vertex 1)))
  have hroot : ∀ t ∈ Icc (0 : ℝ) 1 ∩ {t | AffineMap.lineMap (vertex 0) (vertex 1) t ∈
      convexHull ℝ (s : Set (ℕ → ℝ))}, t = (t * φ.linear 1 + φ 0) * (2 - t) := by
    rintro t ⟨ht, hts⟩
    have h1 := hg ⟨_, lineMap_vertex_mem_space ht⟩ hts
    rw [hf] at h1
    have h2 : skew (AffineMap.lineMap (vertex 0) (vertex 1) t) 1 = φ t := congrArg ψ h1
    rw [skew_lineMap_apply_one, affineMap_real_apply φ] at h2
    have hne : (2 : ℝ) - t ≠ 0 := by linarith [ht.2]
    rw [← h2, div_mul_cancel₀ _ hne]
  let q : Polynomial ℝ := Polynomial.X -
    (Polynomial.C (φ.linear 1) * Polynomial.X + Polynomial.C (φ 0)) *
      (Polynomial.C 2 - Polynomial.X)
  have hq : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q (hinf.mono fun t ht => by
    have h := hroot t ht
    simp only [q, mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
    linarith)
  have h2 := congrArg (Polynomial.eval 2) hq
  simp [q] at h2

end Geometry.SimplicialComplex.StellarTetra
