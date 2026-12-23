/-
The class of a point of the two-sphere, pulled back to a transverse plane.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.OriginValue
import Canon.Lemmas.GromovWitten.ChernClass.PlaneClass
import Canon.Lemmas.Manifold.SphereFundamentalCycle

/-!
# The class of a point of the two-sphere on a transverse plane

Let `p` be a point of the unit sphere of `ℝ³` and let `L` map the complex plane to `ℝ³` so that
`p`, `L 1`, `L i` is a positive basis. The radial projection of the plane `p + L ℂ` carries the
class of degree two of the sphere relative to the complement of `p`, whose value on the fundamental
class is one, to the class of the complex orientation.

## Main definitions

* `SeibergWitten.PlaneField.radial`: the radial projection of a map that misses the origin.

## Main results

* `SeibergWitten.PlaneField.map_radial_plane`.
-/

open AlgebraicTopology ComparisonTheorems.FramingNumber CategoryTheory Manifold Module OpenCochains Set
open AlgebraicTopology.relativeCohomology ModuliIntersectionData Simplicial

noncomputable section

namespace SeibergWitten.PlaneField

/-- The determinant of three vectors of `ℝ³` for the standard basis. -/
def det (a b c : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![a, b, c]

/-- The determinant in coordinates. -/
theorem det_eq (a b c : EuclideanSpace ℝ (Fin 3)) :
    det a b c = a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2 + a 1 * b 2 * c 0 +
      a 2 * b 0 * c 1 - a 2 * b 1 * c 0 := by
  rw [det, Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply]
  ring

/-- The coefficients of a vanishing combination of vectors with a determinant other than zero. -/
theorem eq_zero_of_det_ne_zero {a b c : EuclideanSpace ℝ (Fin 3)} (h : det a b c ≠ 0) {r s t : ℝ}
    (h0 : r • a + s • b + t • c = 0) : r = 0 ∧ s = 0 ∧ t = 0 := by
  have hi := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det.2
    (isUnit_iff_ne_zero.2 h)).1
  have := Fintype.linearIndependent_iff.1 hi ![r, s, t] (by simpa [Fin.sum_univ_three] using h0)
  exact ⟨this 0, this 1, this 2⟩

variable {X : Type} [TopologicalSpace X]

/-- The radial projection to the unit sphere of a map to `ℝ³` that misses the origin. -/
def radial (f : C(X, EuclideanSpace ℝ (Fin 3))) (hf : ∀ x, f x ≠ 0) :
    C(X, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨fun x => ⟨‖f x‖⁻¹ • f x, inv_norm_smul_mem_sphere (hf x)⟩,
    Continuous.subtype_mk ((f.continuous.norm.inv₀ fun x => norm_ne_zero_iff.2 (hf x)).smul
      f.continuous) _⟩

/-- The map points in the direction `p` exactly where it is a positive multiple of `p`. -/
theorem radial_eq_iff {f : C(X, EuclideanSpace ℝ (Fin 3))} {hf : ∀ x, f x ≠ 0} {x : X}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    radial f hf x = p ↔ ∃ r : ℝ, 0 < r ∧ f x = r • (p : EuclideanSpace ℝ (Fin 3)) := by
  have h0 : 0 < ‖f x‖ := norm_pos_iff.2 (hf x)
  constructor
  · rintro rfl
    exact ⟨‖f x‖, h0, (smul_inv_smul₀ h0.ne' _).symm⟩
  · rintro ⟨r, hr, h⟩
    refine Subtype.ext ?_
    change ‖f x‖⁻¹ • f x = p
    rw [h, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le,
      inv_smul_smul₀ hr.ne']

/-! ### A tetrahedron with one face in the plane -/

section Tetrahedron

variable {p a b : EuclideanSpace ℝ (Fin 3)}

/-- The vertices of a tetrahedron round the origin: one opposite to `p`, the others in the plane
through `p` that `a` and `b` span. -/
def vertex (p a b : EuclideanSpace ℝ (Fin 3)) : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![-p, p + a, p + b, p - a - b]

/-- The determinant of the face in the plane. -/
theorem det_vertex : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
    (vertex p a b ∘ Fin.succAbove 0) = 3 * det p a b := by
  have h : vertex p a b ∘ Fin.succAbove 0 = ![p + a, p + b, p - a - b] := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  change det _ _ _ = _
  rw [det_eq, det_eq]
  simp only [PiLp.add_apply, PiLp.sub_apply]
  ring

/-- The tetrahedron surrounds the origin. -/
theorem surrounds_vertex (h : 0 < det p a b) : Surrounds (vertex p a b) := by
  refine ⟨⟨![3, 1, 1, 1], fun i => by fin_cases i <;> simp, ?_⟩, ?_⟩
  · rw [Fin.sum_univ_four]
    simp only [vertex, Matrix.cons_val]
    module
  · have h1 := ((Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (v := vertex p a b ∘ Fin.succAbove 0)).2
        (by rw [det_vertex]; exact (mul_pos three_pos h).ne'.isUnit)).2
    exact top_le_iff.1 (h1.ge.trans (Submodule.span_mono (range_comp_subset_range _ _)))

/-- The faces of the tetrahedron miss the origin. -/
theorem toMap_vertex_ne_zero (h : 0 < det p a b) (j : Fin 4) (t : stdSimplex ℝ (Fin 3)) :
    SingularSimplex.toMap (affSimplex (vertex p a b ∘ j.succAbove)) t ≠ 0 := by
  rw [toMap_affSimplex]
  exact (surrounds_vertex h).sum_smul_succAbove_ne_zero finrank_euclideanSpace_fin j t

/-- The faces through the vertex opposite to `p` miss the direction of `p`. -/
theorem toMap_vertex_ne_smul (h : 0 < det p a b) (j : Fin 3) (t : stdSimplex ℝ (Fin 3)) {r : ℝ}
    (hr : 0 < r) :
    SingularSimplex.toMap (affSimplex (vertex p a b ∘ j.succ.succAbove)) t ≠ r • p := by
  intro h0
  rw [toMap_affSimplex, Fin.sum_univ_three] at h0
  have e1 : Fin.succAbove (1 : Fin 4) (1 : Fin 3) = 2 ∧ Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 :=
    ⟨rfl, rfl⟩
  have e2 : Fin.succAbove (2 : Fin 4) (1 : Fin 3) = 1 ∧ Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 :=
    ⟨rfl, rfl⟩
  have e3 : Fin.succAbove (3 : Fin 4) (1 : Fin 3) = 1 ∧ Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 :=
    ⟨rfl, rfl⟩
  have ht := t.2.1 0
  have key (x y z : ℝ) (hx : x • p + y • a + z • b = 0) : x = 0 ∧ y = 0 ∧ z = 0 :=
    eq_zero_of_det_ne_zero h.ne' hx
  rw [← sub_eq_zero] at h0
  fin_cases j
  · simp only [Function.comp_apply, vertex, e1, Fin.succ_zero_eq_one, Fin.zero_eta] at h0
    obtain ⟨h1, h2, h3⟩ := key (-t.1 0 + t.1 1 + t.1 2 - r) (-t.1 2) (t.1 1 - t.1 2) (by
      rw [← h0]
      simp
      module)
    linarith
  · obtain ⟨h1, h2, h3⟩ := key (-t.1 0 + t.1 1 + t.1 2 - r) (t.1 1 - t.1 2) (-t.1 2) (by
      rw [← h0]
      simp [vertex, e2]
      module)
    linarith
  · obtain ⟨h1, h2, h3⟩ := key (-t.1 0 + t.1 1 + t.1 2 - r) (t.1 1) (t.1 2) (by
      rw [← h0]
      simp [vertex, e3]
      module)
    linarith

/-- A face of the tetrahedron, projected to the sphere. -/
def face (h : 0 < det p a b) (j : Fin 4) :
    (TopCat.toSSet.obj (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) _⦋2⦌ :=
  radialSimplex (affSimplex (vertex p a b ∘ j.succAbove)) (toMap_vertex_ne_zero h j)

/-- The faces are a fundamental cycle of the sphere. -/
theorem isFundamentalCycle_face (h : 0 < det p a b) : IsFundamentalCycle (sphereOrientation 2)
    (Finsupp.single (face h 0) 1 +
      ∑ j : Fin 3, Finsupp.single (face h j.succ) ((-1) ^ (j.succ : ℕ))) := by
  have h1 := isFundamentalCycle_sphereBoundaryChain 2 (surrounds_vertex h)
    (det_vertex ▸ mul_pos three_pos h)
  rwa [sphereBoundaryChain_eq_sum _ (toMap_vertex_ne_zero h), Fin.sum_univ_succ] at h1

end Tetrahedron

/-- A cocycle relative to the complement of a point of the sphere whose absolute class has the value
one on the fundamental class has the value one on the face through the point. -/
theorem apply_face {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {a b : EuclideanSpace ℝ (Fin 3)} (h : 0 < det p a b)
    {m : singularCocyclesB ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 2}
    (hm : ∀ z, IsFundamentalCycle (sphereOrientation 2) z → Finsupp.linearCombination ℤ m.1 z = 1)
    {χ : relativeCocycles ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ {p}ᶜ 2}
    (hχ : forget ℤ _ ℤ {p}ᶜ 2 (Submodule.Quotient.mk χ) = Submodule.Quotient.mk m) :
    χ.1 (face h 0) = 1 := by
  have hz := isFundamentalCycle_face h
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1
    ((singularCohomologyB.mk_eq_mk_iff (φ := ⟨χ.1, χ.2.2⟩)).1 hχ)
  have h1 := congrArg (Finsupp.linearCombination ℤ · (Finsupp.single (face h 0) 1 +
    ∑ j : Fin 3, Finsupp.single (face h j.succ) ((-1) ^ (j.succ : ℕ)))) hη
  have h0 (j : Fin 3) : χ.1 (face h j.succ) = 0 := by
    refine mem_relativeCochains_iff_forall.1 χ.2.1 _ fun t ht => ?_
    have hy := norm_pos_iff.2 (toMap_vertex_ne_zero h j.succ t)
    refine toMap_vertex_ne_smul h j t hy ((smul_inv_smul₀ hy.ne' _).symm.trans (congrArg _ ?_))
    rw [← toMap_radialSimplex _ (toMap_vertex_ne_zero h j.succ)]
    exact congrArg Subtype.val ht
  replace h1 : Finsupp.linearCombination ℤ η (singularChainBoundary _ 2 _) =
    Finsupp.linearCombination ℤ (χ.1 - m.1) _ :=
      (linearCombination_singularCoboundary_eq (R := ℤ) 1 η _).symm.trans h1
  rw [hz.boundary_eq_zero, map_zero, linearCombination_sub_cochain, hm _ hz, eq_comm, sub_eq_zero,
    map_add, map_sum] at h1
  simpa [Finsupp.linearCombination_single, h0] using h1

/-! ### The pull-back to the plane -/

/-- A class of degree two of the line `ℂ^1` relative to the numbers other than zero is a multiple of
the class of the complex orientation. -/
theorem exists_eq_smul_complexGenerator
    (c : relativeCohomology ℤ (Fin 1 → ℂ) ℤ ({0}ᶜ : Set (Fin 1 → ℂ)) 2) :
    ∃ k : ℤ, c = k • complexGenerator 1 := by
  have hl : MapsTo (⟨fun z _ => z, by fun_prop⟩ : C(ℂ, Fin 1 → ℂ)) ({0}ᶜ : Set ℂ)
    ({0}ᶜ : Set (Fin 1 → ℂ)) := fun z hz h => hz (congrFun h 0)
  obtain ⟨k, hk⟩ := GromovWitten.exists_eq_smul_complexClass (map ℤ ℤ 2 _ hl c)
  refine ⟨k, ?_⟩
  rw [complexGenerator_one, ← map_smul, ← hk]
  exact (map_map_of_comp_eq_id ℤ ℤ 2 _ oneCoord hl mapsTo_oneCoord (ContinuousMap.ext fun z =>
    funext fun i => by rw [Subsingleton.elim i 0]; rfl) c).symm

variable {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
  {L : (Fin 1 → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3)}

/-- A combination of `p` and a vector of the plane with a positive coefficient at the vector is zero
or a multiple of `p` at the origin only. -/
theorem eq_zero_of_eq_smul (h : ∀ z : Fin 1 → ℂ, z ≠ 0 → 0 < det p (L z) (L (Complex.I • z)))
    {r s t : ℝ} {z : Fin 1 → ℂ} (hs : s ≠ 0)
    (h0 : r • (p : EuclideanSpace ℝ (Fin 3)) + s • L z = t • p) : z = 0 := by
  by_contra hz
  exact hs (eq_zero_of_det_ne_zero (h z hz).ne' (r := r - t) (s := s) (t := 0) (by
    rw [← sub_eq_zero] at h0
    refine Eq.trans ?_ h0
    module)).2.1

variable (p L) in
/-- The plane through `p` in the directions of `L`. -/
def plane : C(Fin 1 → ℂ, EuclideanSpace ℝ (Fin 3)) := ⟨fun z => p + L z, by fun_prop⟩

/-- The points of the plane are not zero. -/
theorem plane_ne_zero (h : ∀ z : Fin 1 → ℂ, z ≠ 0 → 0 < det p (L z) (L (Complex.I • z)))
    (z : Fin 1 → ℂ) : plane p L z ≠ 0 := by
  intro h0
  have hz := eq_zero_of_eq_smul h (r := 1) one_ne_zero (t := 0)
    (by rw [one_smul, one_smul, zero_smul]; exact h0)
  rw [hz] at h0
  exact ne_zero_of_mem_unit_sphere p (by simpa [plane] using h0)

/-- The vertices of a positive triangle round the origin of the plane. -/
def corner : Fin 3 → (Fin 1 → ℂ) :=
  ![fun _ => 1 / 2, fun _ => Complex.I / 2, fun _ => -(1 + Complex.I) / 2]

/-- The triangle is positive. -/
theorem isPositiveSimplexAtZero_corner : IsPositiveSimplexAtZero (d := 1) corner := by
  refine ⟨fun j => ?_, ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp, ?_⟩, ?_⟩
  · rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    intro i
    have h : ‖Complex.I + 1‖ < 2 := by
      refine lt_of_pow_lt_pow_left₀ 2 two_pos.le ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      norm_num
    fin_cases j
    · simp [corner]
      norm_num
    · simp [corner]
      norm_num
    · simp [corner]
      rw [← neg_add, norm_neg]
      linarith
  · refine (Fin.sum_univ_three _).trans (funext fun i => ?_)
    simp [corner]
    ring
  · refine lt_of_lt_of_eq ?_ (Matrix.det_fin_two _).symm
    simp [corner]
    norm_num

/-- The pull-back along the radial projection of the plane `p + L ℂ`. -/
theorem map_radial_plane (h : ∀ z : Fin 1 → ℂ, z ≠ 0 → 0 < det p (L z) (L (Complex.I • z)))
    {m : singularCocyclesB ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 2}
    (hm : ∀ z, IsFundamentalCycle (sphereOrientation 2) z → Finsupp.linearCombination ℤ m.1 z = 1)
    {w : relativeCohomology ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ {p}ᶜ 2}
    (hw : forget ℤ _ ℤ {p}ᶜ 2 w = Submodule.Quotient.mk m)
    (hp : MapsTo (radial (plane p L) (plane_ne_zero h)) {0}ᶜ {p}ᶜ) :
    map ℤ ℤ 2 _ hp w = complexGenerator 1 := by
  obtain ⟨χ, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  obtain ⟨k, hk⟩ := exists_eq_smul_complexGenerator (map ℤ ℤ 2 _ hp (Submodule.Quotient.mk χ))
  have hd : 0 < det p (L (corner 0)) (L (corner 1)) := by
    have h0 : corner 0 ≠ 0 := fun h0 => by simpa [corner] using congrFun h0 0
    have h1 : Complex.I • corner 0 = corner 1 := by
      funext i
      simp [corner, div_eq_mul_inv]
    exact h1 ▸ h _ h0
  have hs : singularSimplexMap 2 (radial _ (plane_ne_zero h)) (affSimplex corner) = face hd 0 := by
    refine SingularSimplex.ext_toMap fun t => Subtype.ext ?_
    have e : plane p L (SingularSimplex.toMap (affSimplex corner) t) =
        SingularSimplex.toMap (affSimplex (vertex p (L (corner 0)) (L (corner 1)) ∘
          (0 : Fin 4).succAbove)) t := by
      have ht : t.1 0 + t.1 1 + t.1 2 = 1 := (Fin.sum_univ_three _).symm.trans t.2.2
      have h2 : corner 2 = -(corner 0) - corner 1 := by
        funext i
        simp [corner]
        ring
      rw [toMap_affSimplex, toMap_affSimplex, Fin.sum_univ_three, Fin.sum_univ_three, h2]
      change (p : EuclideanSpace ℝ (Fin 3)) + L _ = t.1 0 • (_ + _) + t.1 1 • (_ + _) +
        t.1 2 • (_ - _ - _)
      rw [map_add, map_add, map_smul, map_smul, map_smul, map_sub, map_neg]
      nth_rw 1 [← one_smul ℝ (p : EuclideanSpace ℝ (Fin 3)), ← ht]
      module
    rw [face, toMap_radialSimplex, ← e]
    rfl
  have hb := singularChainBoundary_single_mem_of_isPositiveSimplexAtZero
    isPositiveSimplexAtZero_corner (s := affSimplex corner) fun t => rfl
  have h1 := congrArg (evalChain ℤ ℤ _ hb) hk
  have h2 := evalChain_complexGenerator_single (m := 0) isPositiveSimplexAtZero_corner
    (s := affSimplex corner) (fun t => rfl) hb
  have h3 : evalChain ℤ ℤ _ hb (map ℤ ℤ 2 _ hp (Submodule.Quotient.mk χ)) =
      χ.1 (singularSimplexMap 2 (radial _ (plane_ne_zero h)) (affSimplex corner)) := by
    rw [map_mk, evalChain_mk, Finsupp.linearCombination_single, one_smul]
    rfl
  rw [h3, hs, apply_face hd hm hw] at h1
  have h4 : (1 : ℤ) = k :=
    h1.trans ((map_smul _ k _).trans ((congrArg (k • ·) h2).trans (mul_one k)))
  rw [hk, ← h4, one_smul]

end SeibergWitten.PlaneField
