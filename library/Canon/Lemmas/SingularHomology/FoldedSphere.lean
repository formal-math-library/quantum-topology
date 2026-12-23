/-
A sphere covered by two folded triangles whose difference bounds.
-/
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.TorusCycle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Two folded triangles that cover the sphere

A triangulation of a surface has to embed its triangles.  Here two maps of the triangle to the unit
sphere of `ℝ³` cover the upper and the lower half of it, the interior of each misses the other one,
and their six edges are one and the same path; but that path runs along the equator and back, the
maps are not injective, and their difference is the boundary of a chain.

* `AlgebraicTopology.FoldedSphere.triangle e`: the two maps, for `e = 1` and `e = -1`.
* `AlgebraicTopology.FoldedSphere.exists_cycle_eq_zero`: their properties together.
-/

open CategoryTheory Real

noncomputable section

namespace AlgebraicTopology.FoldedSphere

/-- The least barycentric coordinate of a point of the triangle. -/
def least (x : stdSimplex ℝ (Fin 3)) : ℝ :=
  min (x 0) (min (x 1) (x 2))

/-- The greatest barycentric coordinate of a point of the triangle. -/
def greatest (x : stdSimplex ℝ (Fin 3)) : ℝ :=
  max (x 0) (max (x 1) (x 2))

/-- The barycentric coordinates are continuous. -/
theorem continuous_coord (k : Fin 3) : Continuous fun x : stdSimplex ℝ (Fin 3) => x k :=
  (continuous_apply k).comp continuous_subtype_val

/-- The map of the triangle to the plane that gives longitude and latitude: the longitude grows with
the middle coordinate, and the latitude, `e` times the distance from the edges, is `0` there. -/
def planeTriangle (e : ℝ) : C(stdSimplex ℝ (Fin 3), ℝ × ℝ) where
  toFun x := (8 * π * (1 - greatest x - 2 * least x) - π, e * (π / 2 * min 1 (6 * least x)))
  continuous_toFun := by
    have h0 := continuous_coord 0
    have h1 := continuous_coord 1
    have h2 := continuous_coord 2
    have hl : Continuous least := h0.min (h1.min h2)
    have hg : Continuous greatest := h0.max (h1.max h2)
    fun_prop

/-- The point of the unit sphere with a longitude and a latitude. -/
def globe : C(ℝ × ℝ, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun p := ⟨!₂[cos p.2 * cos p.1, cos p.2 * sin p.1, sin p.2], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp only [Matrix.cons_val, norm_eq_abs, sq_abs]
    linear_combination (cos p.2 ^ 2) * sin_sq_add_cos_sq p.1 + sin_sq_add_cos_sq p.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (continuous_cos.comp continuous_snd).mul (continuous_cos.comp continuous_fst)
    · exact (continuous_cos.comp continuous_snd).mul (continuous_sin.comp continuous_fst)
    · exact continuous_sin.comp continuous_snd

/-- The triangle folded over the upper half of the sphere for `e = 1` and over the lower half for
`e = -1`. -/
def triangle (e : ℝ) : C(stdSimplex ℝ (Fin 3), Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  globe.comp (planeTriangle e)

/-- All edges of the two triangles of the plane are the same path. -/
theorem planeTriangle_comp_stdFace (e : ℝ) (a : Fin 3) (s : stdSimplex ℝ (Fin 2)) :
    planeTriangle e (stdFace a s) = (8 * π * (1 - max (s 0) (s 1)) - π, 0) := by
  have h0 := stdSimplex.zero_le s 0
  have h1 := stdSimplex.zero_le s 1
  have key : least (stdFace a s) = 0 ∧ greatest (stdFace a s) = max (s 0) (s 1) := by
    unfold least greatest
    fin_cases a
    · obtain ⟨e0, e1, e2⟩ := stdFace_zero_coords s
      simp only [Fin.zero_eta, e0, e1, e2]
      exact ⟨min_eq_left (le_min h0 h1), max_eq_right (h0.trans (le_max_left _ _))⟩
    · obtain ⟨e0, e1, e2⟩ := stdFace_one_coords s
      simp only [Fin.mk_one, e0, e1, e2]
      exact ⟨by rw [min_eq_left h1, min_eq_right h0], by rw [max_eq_right h1]⟩
    · obtain ⟨e0, e1, e2⟩ := stdFace_two_coords s
      simp only [Fin.reduceFinMk, e0, e1, e2]
      exact ⟨by rw [min_eq_right h1, min_eq_right h0], by rw [max_eq_left h1]⟩
  show (8 * π * (1 - greatest (stdFace a s) - 2 * least (stdFace a s)) - π,
    e * (π / 2 * min 1 (6 * least (stdFace a s)))) = _
  rw [key.1, key.2]
  simp

/-- The difference of the two triangles of the plane is a cycle. -/
theorem d_sub_planeTriangle :
    ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (ℝ × ℝ))).d 2 1).hom
        (simplexChain (planeTriangle 1) - simplexChain (planeTriangle (-1))) = 0 := by
  rw [map_sub, d_simplexChain, d_simplexChain, sub_eq_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  ext1 s
  exact (planeTriangle_comp_stdFace 1 a s).trans (planeTriangle_comp_stdFace (-1) a s).symm

/-- The two triangles cover the sphere. -/
theorem exists_triangle_eq (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ x, triangle 1 x = p ∨ triangle (-1) x = p := by
  obtain ⟨p, hp⟩ := p
  have hp' : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one,
      Fin.sum_univ_three] at hp
    simpa only [norm_eq_abs, sq_abs] using hp
  set z : ℂ := ⟨p 0, p 1⟩ with hz
  -- the latitude
  set φ := arcsin |p 2| with hφ
  have h2 : |p 2| ≤ 1 := abs_le_one_iff_mul_self_le_one.2
    (by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)])
  have hφ0 : 0 ≤ φ := arcsin_nonneg.2 (abs_nonneg _)
  have hφ1 : φ ≤ π / 2 := arcsin_le_pi_div_two _
  have hsin : sin φ = |p 2| := sin_arcsin (by linarith [abs_nonneg (p 2)]) h2
  have hcos : cos φ = ‖z‖ := by
    rw [hφ, cos_arcsin, sq_abs, Complex.norm_eq_sqrt_sq_add_sq]
    congr 1
    show 1 - p 2 ^ 2 = p 0 ^ 2 + p 1 ^ 2
    linear_combination -hp'
  -- the point of the triangle over the longitude `z.arg` and this latitude
  have hpi := pi_pos
  set m := φ / (3 * π) with hm
  set u := (z.arg + π) / (8 * π) with hu
  have hm0 : 0 ≤ m := by positivity
  have hm1 : m ≤ 1 / 6 := by rw [hm, div_le_iff₀ (by positivity)]; linarith
  have hu0 : 0 ≤ u := div_nonneg (by linarith [Complex.neg_pi_lt_arg z]) (by positivity)
  have hu1 : u ≤ 1 / 4 := by
    rw [hu, div_le_iff₀ (by positivity)]
    linarith [Complex.arg_le_pi z]
  let x : stdSimplex ℝ (Fin 3) := ⟨![m, m + u, 1 - 2 * m - u], fun k => by
    fin_cases k
    · exact hm0
    · exact add_nonneg hm0 hu0
    · show 0 ≤ 1 - 2 * m - u
      linarith, by
    rw [Fin.sum_univ_three]
    show m + (m + u) + (1 - 2 * m - u) = 1
    ring⟩
  have hl : least x = m := by
    show min m (min (m + u) (1 - 2 * m - u)) = m
    exact min_eq_left (le_min (by linarith) (by linarith))
  have hg : greatest x = 1 - 2 * m - u := by
    show max m (max (m + u) (1 - 2 * m - u)) = _
    rw [max_eq_right (by linarith : m + u ≤ 1 - 2 * m - u), max_eq_right (by linarith)]
  have hx : ∀ e : ℝ, planeTriangle e x = (z.arg, e * φ) := fun e => by
    show (8 * π * (1 - greatest x - 2 * least x) - π, e * (π / 2 * min 1 (6 * least x))) = _
    rw [hl, hg, min_eq_right (by linarith)]
    refine Prod.ext ?_ ?_
    · show 8 * π * (1 - (1 - 2 * m - u) - 2 * m) - π = z.arg
      rw [hu]
      field_simp
      ring
    · show e * (π / 2 * (6 * m)) = e * φ
      rw [hm]
      field_simp
      ring
  have hre : ‖z‖ * cos z.arg = p 0 := Complex.norm_mul_cos_arg z
  have him : ‖z‖ * sin z.arg = p 1 := Complex.norm_mul_sin_arg z
  refine ⟨x, (le_total 0 (p 2)).imp (fun h => ?_) fun h => ?_⟩ <;>
    refine Subtype.ext (PiLp.ext fun i => ?_)
  · show (globe (planeTriangle 1 x)).1 i = p i
    rw [hx, one_mul]
    fin_cases i
    · show cos φ * cos z.arg = p 0
      rw [hcos, hre]
    · show cos φ * sin z.arg = p 1
      rw [hcos, him]
    · show sin φ = p 2
      rw [hsin, abs_of_nonneg h]
  · show (globe (planeTriangle (-1) x)).1 i = p i
    rw [hx, neg_one_mul]
    fin_cases i
    · show cos (-φ) * cos z.arg = p 0
      rw [cos_neg, hcos, hre]
    · show cos (-φ) * sin z.arg = p 1
      rw [cos_neg, hcos, him]
    · show sin (-φ) = p 2
      rw [sin_neg, hsin, abs_of_nonpos h, neg_neg]

/-- The height of a point of the two triangles. -/
theorem triangle_two (e : ℝ) (x : stdSimplex ℝ (Fin 3)) :
    (triangle e x).1 2 = sin (e * (π / 2 * min 1 (6 * least x))) :=
  rfl

/-- The interior of each of the two triangles misses the other triangle. -/
theorem triangle_ne {x y : stdSimplex ℝ (Fin 3)} (hx : ∀ a, x.1 a ≠ 0) (e : ℝ)
    (he : e = 1 ∨ e = -1) : triangle e x ≠ triangle (-e) y := by
  intro h
  have h2 := congrArg (fun p => p.1 2) h
  simp only [triangle_two] at h2
  have hx0 : 0 < least x :=
    lt_min ((stdSimplex.zero_le x 0).lt_of_ne' (hx 0)) (lt_min
      ((stdSimplex.zero_le x 1).lt_of_ne' (hx 1)) ((stdSimplex.zero_le x 2).lt_of_ne' (hx 2)))
  have hy0 : 0 ≤ least y :=
    le_min (stdSimplex.zero_le y 0) (le_min (stdSimplex.zero_le y 1) (stdSimplex.zero_le y 2))
  have hpi := pi_pos
  have h3 : 0 < sin (π / 2 * min 1 (6 * least x)) := by
    refine sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) (lt_min one_pos (by linarith))) ?_
    nlinarith [min_le_left 1 (6 * least x)]
  have h4 : 0 ≤ sin (π / 2 * min 1 (6 * least y)) := by
    refine sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg (by positivity) (le_min zero_le_one (by linarith))) ?_
    nlinarith [min_le_left 1 (6 * least y)]
  rcases he with rfl | rfl
  · rw [one_mul, neg_one_mul, sin_neg] at h2
    linarith
  · rw [neg_neg, one_mul, neg_one_mul, sin_neg] at h2
    linarith

/-- There are two triangles in the sphere that cover it, such that the interior of each misses the
other one, all edges are the same path, and their difference is a cycle of class `0`. -/
theorem exists_cycle_eq_zero :
    ∃ (σ : Fin 2 → C(stdSimplex ℝ (Fin 3), Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (ε : Fin 2 → ℤˣ), (⋃ i, Set.range (σ i)) = Set.univ ∧
      (∀ i j, i ≠ j → Disjoint (σ i '' {x | ∀ a, x.1 a ≠ 0}) (Set.range (σ j))) ∧
      (∀ (i j : Fin 2) (a b : Fin 3), (σ i).comp (stdFace a) = (σ j).comp (stdFace b)) ∧
      ∃ z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
            (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).cycles 2,
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
            (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).iCycles _).hom z =
            ∑ i, ((ε i : ℤˣ) : ℤ) • simplexChain (σ i) ∧
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
            (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).homologyπ _).hom z =
              0 := by
  obtain ⟨z, hz⟩ := exists_cycles_of_d_eq_zero _ d_sub_planeTriangle
  refine ⟨![triangle 1, triangle (-1)], ![1, -1], ?_, ?_, ?_,
    (HomologicalComplex.cyclesMap (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom globe)) 2).hom z, ?_, ?_⟩
  · refine Set.eq_univ_of_forall fun p => ?_
    obtain ⟨x, h | h⟩ := exists_triangle_eq p
    exacts [Set.mem_iUnion.2 ⟨0, x, h⟩, Set.mem_iUnion.2 ⟨1, x, h⟩]
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy⟩
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact triangle_ne hx 1 (Or.inl rfl) hy.symm
    · exact triangle_ne hx (-1) (Or.inr rfl) (by rw [neg_neg]; exact hy.symm)
    · exact hij rfl
  · intro i j a b
    ext1 s
    have h : ∀ e e' : ℝ, triangle e (stdFace a s) = triangle e' (stdFace b s) := fun e e' =>
      congrArg globe ((planeTriangle_comp_stdFace e a s).trans
        (planeTriangle_comp_stdFace e' b s).symm)
    fin_cases i <;> fin_cases j <;> exact h _ _
  · have h1 := congrArg (fun g => g.hom z) (HomologicalComplex.cyclesMap_i
      (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom globe)) 2)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    rw [h1, hz, map_sub, map_simplexChain, map_simplexChain, Fin.sum_univ_two, sub_eq_add_neg]
    simp [triangle]
  · have h1 := congrArg (fun g => g.hom z) (HomologicalComplex.homologyπ_naturality
      (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom globe)) 2)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    have h0 := subsingleton_singularHomology_of_contractibleSpace
      (ModuleCat.of ℤ (ULift.{0} ℤ)) two_ne_zero (ℝ × ℝ)
    exact h1.symm.trans ((congrArg _ (h0.elim _ 0)).trans (map_zero _))

end AlgebraicTopology.FoldedSphere
