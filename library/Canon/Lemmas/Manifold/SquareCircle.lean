/-
The circle triangulated by the boundary of a square.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.SphereTriangulation
import Canon.Lemmas.Manifold.OneManifold.Oriented
import Canon.Lemmas.Manifold.SphereConnected

/-!
# The circle triangulated by the boundary of a square

## Main definitions and results

* `TriangulationB.isOfClass_ofHomeomorph_radial`: a triangulation of a sphere by radial projection
  from a complex whose simplices are embedded linearly is of class `C¹`.
* `AbstractSimplicialComplex.square`: the boundary of a square.
* `AbstractSimplicialComplex.exists_homeomorph_square`: it triangulates the circle.
-/

open AbstractSimplicialComplex Manifold Metric Set
open scoped ContDiff

noncomputable section

/-- **A triangulation of a sphere by radial projection is of class `C¹`** if the linear map before
the projection is injective on the cone over each simplex. -/
theorem TriangulationB.isOfClass_ofHomeomorph_radial {n m : ℕ}
    {K : AbstractSimplicialComplex (Fin n)} (A : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (hA : ∀ s ∈ K.faces, ∀ v : Fin n → ℝ, (∀ i, i ∉ s → v i = 0) → A v = 0 → v = 0)
    (e : K.stdRealization ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (he : ∀ y, (e y : EuclideanSpace ℝ (Fin (m + 1))) = ‖A y‖⁻¹ • A y) :
    (TriangulationB.ofHomeomorph K e).IsOfClass (𝓡 m) 1 := by
  have hne (s) (hs : s ∈ K.faces) (y) (hy : y ∈ closedFace s) : A y ≠ 0 := fun h => by
    have h1 := hy.1.2
    rw [hA s hs y hy.2 h] at h1
    simp at h1
  let g (y : Fin n → ℝ) : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    SphereCone.radial ⟨EuclideanSpace.single 0 1, by simp⟩ (A y)
  have hg (s) (hs : s ∈ K.faces) (y) (hy : y ∈ closedFace s) :
      (g y : EuclideanSpace ℝ (Fin (m + 1))) = ‖A y‖⁻¹ • A y :=
    SphereCone.coe_radial _ (hne s hs y hy)
  refine ⟨le_rfl, fun s hs => ⟨g, fun y hy => Subtype.ext ((hg s hs y hy).trans (he y).symm), ?_,
    fun y hy L hL v hv hsum hLv => ?_⟩⟩
  · have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (m + 1))
    exact (((SphereCone.contMDiffOn_radial (n := m) _).of_le (by simp)).comp
      A.contMDiff.contMDiffOn fun y hy => hy).mono fun y hy => hne s hs y hy
  · have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (m + 1))
    have hd := (differentiableAt_norm_inv_smul A (hne s hs y hy)).hasFDerivAt
    obtain ⟨ν, hν⟩ := exists_eq_smul_add_of_hasFDerivAt_norm_inv_smul A (hne s hs y hy) hd v
    rw [← mvfderiv_coe_sphere_apply_of_sum_eq_zero (n := m) hL (hg s hs) hd.hasFDerivWithinAt hy hv
      hsum, hLv, map_zero, smul_zero, add_zero, ← map_smul, ← sub_eq_zero, ← map_sub] at hν
    have h0 : v - ν • y = 0 := hA s hs _ (fun i hi => by
      show v i - ν * y i = 0
      rw [hv i hi, hy.2 i hi, mul_zero, sub_zero]) hν
    have h1 : ν = 0 := by
      have h2 : ∑ j, (v - ν • y) j = -ν := by
        show ∑ j, (v j - ν * y j) = -ν
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hy.1.2, mul_one, zero_sub]
      rw [h0] at h2
      simpa using h2
    rwa [h1, zero_smul, sub_zero] at h0

namespace AbstractSimplicialComplex

/-- The boundary of a square, whose diagonals are `{0, 1}` and `{2, 3}`. -/
def square : AbstractSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty ∧ ¬({0, 1} ⊆ s) ∧ ¬({2, 3} ⊆ s)}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, fun h => hs.2.1 (h.trans hts), fun h => hs.2.2 (h.trans hts)⟩⟩
  singleton_mem := by
    intro i
    refine ⟨Finset.singleton_nonempty i, ?_⟩
    revert i
    decide

instance : DecidablePred (· ∈ square.faces) := fun s => by
  show Decidable (s.Nonempty ∧ ¬({0, 1} ⊆ s) ∧ ¬({2, 3} ⊆ s))
  infer_instance

theorem mem_stdRealization_square {y : Fin 4 → ℝ} :
    y ∈ square.stdRealization ↔ y ∈ stdSimplex ℝ (Fin 4) ∧ y 0 * y 1 = 0 ∧ y 2 * y 3 = 0 := by
  have key (s : Finset (Fin 4)) (i j) : ¬({i, j} ⊆ s) ↔ i ∉ s ∨ j ∉ s := by
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, not_and_or]
  constructor
  · intro h
    obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 h
    exact ⟨hy.1, ((key s 0 1).1 hs.2.1).elim (fun h => by rw [hy.2 _ h, zero_mul])
      fun h => by rw [hy.2 _ h, mul_zero], ((key s 2 3).1 hs.2.2).elim
      (fun h => by rw [hy.2 _ h, zero_mul]) fun h => by rw [hy.2 _ h, mul_zero]⟩
  · rintro ⟨h, h₁, h₂⟩
    refine mem_iUnion₂.2 ⟨Finset.univ.filter fun i => y i ≠ 0, ⟨?_, (key _ _ _).2 ?_,
      (key _ _ _).2 ?_⟩, h, fun i hi => by simpa using hi⟩
    · by_contra h'
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h'
      have := h.2
      simp only [Finset.sum_eq_zero fun i hi => not_not.1 (h' hi)] at this
      exact zero_ne_one this
    · simpa using mul_eq_zero.1 h₁
    · simpa using mul_eq_zero.1 h₂

/-- The square in the plane. -/
def squarePoint : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => !₂[y 0 - y 1, y 2 - y 3]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring }

theorem squarePoint_apply (y : Fin 4 → ℝ) : squarePoint y = !₂[y 0 - y 1, y 2 - y 3] := rfl

theorem eq_zero_of_squarePoint_eq_zero {y : Fin 4 → ℝ} (h₁ : y 0 * y 1 = 0) (h₂ : y 2 * y 3 = 0)
    (h : squarePoint y = 0) : y = 0 := by
  have h0 : y 0 - y 1 = 0 := congrArg (fun p => p 0) h
  have h1 : y 2 - y 3 = 0 := congrArg (fun p => p 1) h
  rw [sub_eq_zero] at h0 h1
  rw [h0, mul_self_eq_zero] at h₁
  rw [h1, mul_self_eq_zero] at h₂
  funext i
  fin_cases i <;> simp [*]

/-- The positive and negative parts of the coordinates of a point of the plane. -/
def squareParts (p : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  ![max (p 0) 0, max (-p 0) 0, max (p 1) 0, max (-p 1) 0]

theorem squareParts_smul {r : ℝ} (hr : 0 ≤ r) (p : EuclideanSpace ℝ (Fin 2)) :
    squareParts (r • p) = r • squareParts p := by
  funext i
  fin_cases i <;> simp [squareParts, mul_max_of_nonneg _ _ hr]

theorem squarePoint_squareParts (p : EuclideanSpace ℝ (Fin 2)) :
    squarePoint (squareParts p) = p := by
  have key (a : ℝ) : max a 0 - max (-a) 0 = a := by
    rcases le_total 0 a with h | h <;> simp [h]
  ext i
  fin_cases i
  · exact key (p 0)
  · exact key (p 1)

theorem squareParts_squarePoint {y : Fin 4 → ℝ} (hy : y ∈ square.stdRealization) :
    squareParts (squarePoint y) = y := by
  obtain ⟨h, h₁, h₂⟩ := mem_stdRealization_square.1 hy
  have key {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b = 0) :
      max (a - b) 0 = a ∧ max (-(a - b)) 0 = b := by
    rcases mul_eq_zero.1 hab with rfl | rfl <;> simp [ha, hb]
  obtain ⟨h0, h1⟩ := key (h.1 0) (h.1 1) h₁
  obtain ⟨h2, h3⟩ := key (h.1 2) (h.1 3) h₂
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- **The boundary of a square triangulates the circle.** -/
theorem exists_homeomorph_square :
    ∃ e : square.stdRealization ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ y, (e y : EuclideanSpace ℝ (Fin 2)) = ‖squarePoint y‖⁻¹ • squarePoint y := by
  have hne (y : square.stdRealization) : squarePoint y ≠ 0 := fun h => by
    have := (mem_stdRealization_square.1 y.2).1.2
    rw [← squareParts_squarePoint y.2, h] at this
    simp [squareParts, Fin.sum_univ_four] at this
  let f (y : square.stdRealization) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨‖squarePoint y‖⁻¹ • squarePoint y, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne y))]⟩
  have hf : Continuous f := Continuous.subtype_mk (((squarePoint.continuous.comp
    continuous_subtype_val).norm.inv₀ fun y => norm_ne_zero_iff.2 (hne y)).smul
      (squarePoint.continuous.comp continuous_subtype_val)) _
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨fun y z h => ?_,
    fun p => ?_⟩) hf, fun y => rfl⟩
  · have hyz : squarePoint y = (‖squarePoint y‖ * ‖squarePoint z‖⁻¹) • squarePoint z := by
      rw [mul_smul]
      exact (inv_smul_eq_iff₀ (norm_ne_zero_iff.2 (hne y))).1 (congrArg Subtype.val h)
    have key := congrArg squareParts hyz
    rw [squareParts_smul (by positivity), squareParts_squarePoint y.2,
      squareParts_squarePoint z.2] at key
    have h1 := (mem_stdRealization_square.1 y.2).1.2
    rw [key] at h1
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      (mem_stdRealization_square.1 z.2).1.2, mul_one] at h1
    exact Subtype.ext (by rw [key, h1, one_smul])
  · have h0 (i) : 0 ≤ squareParts p i := by
      fin_cases i <;> exact le_max_right _ _
    have hm (r a : ℝ) : (r * max a 0) * (r * max (-a) 0) = 0 := by
      rcases le_total 0 a with h | h <;> simp [h]
    have hs : 0 < ∑ i, squareParts p i := by
      refine (Finset.sum_nonneg fun i _ => h0 i).lt_of_ne' fun h => ?_
      have h' : squareParts p = 0 := funext fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h0 i).1 h i (Finset.mem_univ i)
      have := squarePoint_squareParts p
      rw [h', map_zero] at this
      simpa [← this] using norm_eq_of_mem_sphere p
    refine ⟨⟨(∑ i, squareParts p i)⁻¹ • squareParts p, mem_stdRealization_square.2 ⟨⟨fun i =>
      mul_nonneg (inv_nonneg.2 hs.le) (h0 i), ?_⟩, ?_, ?_⟩⟩, Subtype.ext ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hs.ne'
    · exact hm _ (p.1 0)
    · exact hm _ (p.1 1)
    · show ‖squarePoint _‖⁻¹ • squarePoint _ = p.1
      rw [map_smul, squarePoint_squareParts, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg (inv_nonneg.2 hs.le), smul_smul, inv_mul_cancel₀ (inv_ne_zero hs.ne'),
        one_smul]

/-- A `C¹` triangulation of the unit circle of the plane is one of the circle. -/
theorem exists_isOfClass_circle {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    {e : K.stdRealization ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (he : (TriangulationB.ofHomeomorph K e).IsOfClass (𝓡 1) 1) :
    ∃ z : K.stdRealization ≃ₜ Circle, (TriangulationB.ofHomeomorph K z).IsOfClass (𝓡 1) 1 := by
  have := connectedSpace_sphere 1
  obtain ⟨φ, -⟩ := exists_diffeomorph_circle_preserves (E := EuclideanSpace ℝ (Fin 1))
    finrank_euclideanSpace_fin (Manifold.sphereOrientation 1)
  exact ⟨e.trans φ.symm.toHomeomorph, he.map_diffeomorph φ.symm⟩

/-- **The boundary of a triangle triangulates the circle.** -/
theorem exists_isOfClass_simplexBoundary : ∃ z : (simplexBoundaryB 1).stdRealization ≃ₜ Circle,
    (TriangulationB.ofHomeomorph (simplexBoundaryB 1) z).IsOfClass (𝓡 1) 1 :=
  exists_isOfClass_circle (DefectTQFT.SphereModel.isOfClass_sphereTriangulation 1)

/-- **The boundary of a square triangulates the circle.** -/
theorem exists_isOfClass_square : ∃ z : square.stdRealization ≃ₜ Circle,
    (TriangulationB.ofHomeomorph square z).IsOfClass (𝓡 1) 1 := by
  obtain ⟨e, he⟩ := exists_homeomorph_square
  refine exists_isOfClass_circle (TriangulationB.isOfClass_ofHomeomorph_radial squarePoint
    (fun s hs v hv h => ?_) e he)
  have key {i j : Fin 4} (h : ¬({i, j} ⊆ s)) : v i * v j = 0 := by
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, not_and_or] at h
    exact h.elim (fun h => by rw [hv _ h, zero_mul]) fun h => by rw [hv _ h, mul_zero]
  exact eq_zero_of_squarePoint_eq_zero (key hs.2.1) (key hs.2.2) h

end AbstractSimplicialComplex
