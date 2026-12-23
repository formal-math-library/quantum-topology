/-
The octahedral triangulation of the 2-sphere and the homology classes carried by embedded spheres.
-/
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Lemmas.SingularHomology.SurfaceClass
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The octahedral triangulation of the 2-sphere

The unit sphere of `ℝ³` is cut into eight triangles by the coordinate planes: the radial
projections of the faces of the octahedron `|x₀| + |x₁| + |x₂| = 1`.  The face in the octant with
the signs `s = (s₀, s₁, s₂)` is parametrised by the standard triangle through
`t ↦ (s₀ t₀, s₁ t₁, s₂ t₂) / ‖t‖`.  Taken with the sign `s₀ s₁ s₂`, the eight faces add up to a
singular cycle, so the sphere carries a class of its second homology in the sense of
`AlgebraicTopology.IsSurfaceClass`, and so does every embedded 2-sphere in a space.

## Main definitions

* `AlgebraicTopology.octahedronFace s`: the face in the octant of the signs `s`, as a singular
  triangle of the sphere.

## Main results

* `AlgebraicTopology.octahedronFace_injective`, `AlgebraicTopology.iUnion_range_octahedronFace`,
  `AlgebraicTopology.disjoint_octahedronFace`: the faces are embedded triangles that cover the
  sphere, and the interior of each of them meets no other.
* `AlgebraicTopology.octahedronFace_comp_stdFace_eq_or_disjoint`: two edges of the faces are the
  same path or the interior of the first misses the second.
* `AlgebraicTopology.d_sum_octahedronFace`: the signed sum of the faces has no boundary.
* `AlgebraicTopology.exists_isSurfaceClass_sphere`: the sphere carries a homology class.
* `AlgebraicTopology.exists_isSurfaceClass_sphere_iff`: the classes carried by the sphere in
  itself are exactly the two generators of its second homology group.
* `AlgebraicTopology.exists_isSurfaceClass_range_of_isEmbedding`: so does the image of the sphere
  under an injective continuous map.
* `AlgebraicTopology.exists_isSurfaceClass_singleton_prod_sphere`: so does the sphere `{u} × S²`
  in a product `X × S²`.
-/

open Metric Set

noncomputable section

namespace AlgebraicTopology

/-- The point `(s₀ t₀, s₁ t₁, s₂ t₂)` of the face of the octahedron `|x₀| + |x₁| + |x₂| = 1` in
the octant of the signs `s`, for a point `t` of the standard triangle. -/
def octahedronPoint (s : Fin 3 → ℤˣ) (t : stdSimplex ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun a => ((s a : ℤ) : ℝ) * t a

/-- The square of a sign, read in the real numbers, is `1`. -/
private theorem unitsInt_cast_mul_self (e : ℤˣ) : ((e : ℤ) : ℝ) * ((e : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp

/-- The Euclidean norm of the point `(s₀ t₀, s₁ t₁, s₂ t₂)` does not depend on the signs. -/
theorem norm_octahedronPoint_sq (s : Fin 3 → ℤˣ) (t : stdSimplex ℝ (Fin 3)) :
    ‖octahedronPoint s t‖ ^ 2 = ∑ a, t a ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  show (((s a : ℤ) : ℝ) * t a) ^ 2 = t a ^ 2
  rw [mul_pow, sq, unitsInt_cast_mul_self, one_mul]

/-- No point of a face of the octahedron is the origin. -/
theorem octahedronPoint_ne_zero (s : Fin 3 → ℤˣ) (t : stdSimplex ℝ (Fin 3)) :
    octahedronPoint s t ≠ 0 := by
  intro h0
  have h := norm_octahedronPoint_sq s t
  rw [h0, norm_zero] at h
  have h1 : ∀ a, t a = 0 := fun a => by
    have h2 : ∑ a, t a ^ 2 = 0 := by rw [← h]; norm_num
    have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg (t a)).1 h2 a
      (Finset.mem_univ a)
    exact (pow_eq_zero_iff two_ne_zero).1 this
  have h2 : ∑ a, t a = 1 := t.2.2
  simp [h1] at h2

/-- The points of the faces of the octahedron have positive norm. -/
theorem norm_octahedronPoint_pos (s : Fin 3 → ℤˣ) (t : stdSimplex ℝ (Fin 3)) :
    0 < ‖octahedronPoint s t‖ :=
  norm_pos_iff.2 (octahedronPoint_ne_zero s t)

/-- The parametrisation of a face of the octahedron is continuous. -/
theorem continuous_octahedronPoint (s : Fin 3 → ℤˣ) : Continuous (octahedronPoint s) := by
  unfold octahedronPoint
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun a => ?_
  exact continuous_const.mul ((continuous_apply a).comp continuous_subtype_val)

/-- The face of the octahedral triangulation of the unit sphere of `ℝ³` in the octant of the
signs `s`: the radial projection `t ↦ (s₀ t₀, s₁ t₁, s₂ t₂) / ‖t‖` of a face of the octahedron. -/
def octahedronFace (s : Fin 3 → ℤˣ) :
    C(stdSimplex ℝ (Fin 3), sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun t := ⟨‖octahedronPoint s t‖⁻¹ • octahedronPoint s t, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_octahedronPoint_pos s t).ne']⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_octahedronPoint s).norm.inv₀ fun t =>
      (norm_octahedronPoint_pos s t).ne').smul (continuous_octahedronPoint s)

/-- The coordinates of a point of a face of the octahedral triangulation. -/
theorem octahedronFace_apply (s : Fin 3 → ℤˣ) (t : stdSimplex ℝ (Fin 3)) (a : Fin 3) :
    (octahedronFace s t : EuclideanSpace ℝ (Fin 3)) a =
      ‖octahedronPoint s t‖⁻¹ * (((s a : ℤ) : ℝ) * t a) := rfl

/-- The coordinates of a point of a face of the octahedral triangulation, with the signs of the
octant removed, are a positive multiple of the barycentric coordinates. -/
theorem unitsInt_mul_octahedronFace_apply (s : Fin 3 → ℤˣ) (t : stdSimplex ℝ (Fin 3))
    (a : Fin 3) :
    ((s a : ℤ) : ℝ) * (octahedronFace s t : EuclideanSpace ℝ (Fin 3)) a =
      ‖octahedronPoint s t‖⁻¹ * t a := by
  rw [octahedronFace_apply, mul_left_comm, ← mul_assoc ((s a : ℤ) : ℝ), unitsInt_cast_mul_self,
    one_mul]

/-- Each face of the octahedral triangulation of the sphere is injective. -/
theorem octahedronFace_injective (s : Fin 3 → ℤˣ) : Function.Injective (octahedronFace s) := by
  intro t t' h
  have h1 : ∀ a, ‖octahedronPoint s t‖⁻¹ * t a = ‖octahedronPoint s t'‖⁻¹ * t' a := fun a => by
    rw [← unitsInt_mul_octahedronFace_apply, ← unitsInt_mul_octahedronFace_apply, h]
  have h2 : ‖octahedronPoint s t‖⁻¹ = ‖octahedronPoint s t'‖⁻¹ := by
    have := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 3)) = Finset.univ)
      fun a _ => h1 a
    rw [← Finset.mul_sum, ← Finset.mul_sum] at this
    have e1 : ∑ a, t a = 1 := t.2.2
    have e2 : ∑ a, t' a = 1 := t'.2.2
    rw [e1, e2, mul_one, mul_one] at this
    exact this
  ext a
  have h3 := h1 a
  rw [h2] at h3
  exact mul_left_cancel₀ (inv_ne_zero (norm_octahedronPoint_pos s t').ne') h3

/-- The faces of the octahedral triangulation cover the sphere. -/
theorem iUnion_range_octahedronFace :
    (⋃ s, Set.range (octahedronFace s)) =
      (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  refine Set.eq_univ_of_forall fun v => ?_
  have hv : ‖(v : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
  set c : ℝ := ∑ b, |(v : EuclideanSpace ℝ (Fin 3)) b| with hc
  have hcpos : 0 < c := by
    by_contra hcon
    have h0 : c = 0 := le_antisymm (not_lt.1 hcon) (Finset.sum_nonneg fun b _ => abs_nonneg _)
    have h1 : ∀ b, (v : EuclideanSpace ℝ (Fin 3)) b = 0 := fun b => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => abs_nonneg
        ((v : EuclideanSpace ℝ (Fin 3)) b)).1 h0 b (Finset.mem_univ b)
      exact abs_eq_zero.1 this
    have h2 : (v : EuclideanSpace ℝ (Fin 3)) = 0 := by
      ext b; exact h1 b
    rw [h2, norm_zero] at hv
    exact zero_ne_one hv
  let s : Fin 3 → ℤˣ := fun a => if 0 ≤ (v : EuclideanSpace ℝ (Fin 3)) a then 1 else -1
  have hs : ∀ a, ((s a : ℤ) : ℝ) * |(v : EuclideanSpace ℝ (Fin 3)) a| =
      (v : EuclideanSpace ℝ (Fin 3)) a := by
    intro a
    by_cases h : 0 ≤ (v : EuclideanSpace ℝ (Fin 3)) a
    · simp [s, h, abs_of_nonneg h]
    · simp [s, h, abs_of_neg (not_le.1 h)]
  let t : stdSimplex ℝ (Fin 3) := ⟨fun a => |(v : EuclideanSpace ℝ (Fin 3)) a| / c,
    fun a => div_nonneg (abs_nonneg _) hcpos.le, by
      rw [← Finset.sum_div, div_self hcpos.ne']⟩
  have hp : octahedronPoint s t = c⁻¹ • (v : EuclideanSpace ℝ (Fin 3)) := by
    ext a
    show ((s a : ℤ) : ℝ) * (|(v : EuclideanSpace ℝ (Fin 3)) a| / c) = c⁻¹ * _
    rw [← mul_div_assoc, hs a, div_eq_inv_mul]
    rfl
  refine Set.mem_iUnion.2 ⟨s, t, ?_⟩
  apply Subtype.ext
  show ‖octahedronPoint s t‖⁻¹ • octahedronPoint s t = v
  rw [hp, norm_smul, hv, mul_one, norm_inv, Real.norm_of_nonneg hcpos.le, inv_inv, smul_smul,
    mul_inv_cancel₀ hcpos.ne', one_smul]

/-- If two faces of the octahedral triangulation take the same value at the points `t` and `t'`
of the triangle, then the same barycentric coordinates of `t` and `t'` vanish, and the octants
of the two faces have the same sign wherever the coordinate of `t` does not vanish. -/
theorem octahedronFace_eq_imp {s s' : Fin 3 → ℤˣ} {t t' : stdSimplex ℝ (Fin 3)}
    (h : octahedronFace s t = octahedronFace s' t') (a : Fin 3) :
    (t a = 0 ↔ t' a = 0) ∧ (t a ≠ 0 → s a = s' a) := by
  have h1 : ((s a : ℤ) : ℝ) * (‖octahedronPoint s' t'‖⁻¹ * (((s' a : ℤ) : ℝ) * t' a)) =
      ‖octahedronPoint s t‖⁻¹ * t a := by
    rw [← unitsInt_mul_octahedronFace_apply s t a, h, octahedronFace_apply]
  have hc : 0 < ‖octahedronPoint s t‖⁻¹ := inv_pos.2 (norm_octahedronPoint_pos s t)
  have hc' : 0 < ‖octahedronPoint s' t'‖⁻¹ := inv_pos.2 (norm_octahedronPoint_pos s' t')
  have ht : 0 ≤ t a := t.2.1 a
  have ht' : 0 ≤ t' a := t'.2.1 a
  have hpos : 0 ≤ ‖octahedronPoint s t‖⁻¹ * t a := mul_nonneg hc.le ht
  have hpos' : 0 ≤ ‖octahedronPoint s' t'‖⁻¹ * t' a := mul_nonneg hc'.le ht'
  rcases Int.units_eq_one_or (s a) with h2 | h2 <;> rcases Int.units_eq_one_or (s' a) with h3 | h3
  · rw [h2, h3] at h1 ⊢
    simp only [Units.val_one, Int.cast_one, one_mul] at h1
    refine ⟨⟨fun h0 => ?_, fun h0 => ?_⟩, fun _ => rfl⟩
    · rw [h0, mul_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_left hc'.ne'
    · rw [h0, mul_zero] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left hc.ne'
  · rw [h2, h3] at h1 ⊢
    simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul,
      mul_neg] at h1
    have h4 : ‖octahedronPoint s t‖⁻¹ * t a = 0 := le_antisymm
        (h1.symm.trans_le (neg_nonpos.2 hpos')) hpos
    have h5 : ‖octahedronPoint s' t'‖⁻¹ * t' a = 0 := by linarith
    have h6 : t a = 0 := (mul_eq_zero.1 h4).resolve_left hc.ne'
    have h7 : t' a = 0 := (mul_eq_zero.1 h5).resolve_left hc'.ne'
    exact ⟨⟨fun _ => h7, fun _ => h6⟩, fun h0 => absurd h6 h0⟩
  · rw [h2, h3] at h1 ⊢
    simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul] at h1
    have h4 : ‖octahedronPoint s t‖⁻¹ * t a = 0 := le_antisymm
        (h1.symm.trans_le (neg_nonpos.2 hpos')) hpos
    have h5 : ‖octahedronPoint s' t'‖⁻¹ * t' a = 0 := by linarith
    have h6 : t a = 0 := (mul_eq_zero.1 h4).resolve_left hc.ne'
    have h7 : t' a = 0 := (mul_eq_zero.1 h5).resolve_left hc'.ne'
    exact ⟨⟨fun _ => h7, fun _ => h6⟩, fun h0 => absurd h6 h0⟩
  · rw [h2, h3] at h1 ⊢
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      mul_neg, neg_neg] at h1
    refine ⟨⟨fun h0 => ?_, fun h0 => ?_⟩, fun _ => rfl⟩
    · rw [h0, mul_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_left hc'.ne'
    · rw [h0, mul_zero] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left hc.ne'

/-- The image of the open triangle under a face of the octahedral triangulation meets no other
face: the signs of the coordinates of an interior point are those of the octant. -/
theorem disjoint_octahedronFace (s s' : Fin 3 → ℤˣ) (hss' : s ≠ s') :
    Disjoint (octahedronFace s '' {x | ∀ a, x.1 a ≠ 0}) (Set.range (octahedronFace s')) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ ⟨t', h⟩
  exact hss' (funext fun a => ((octahedronFace_eq_imp h.symm a).2 (ht a)))

/-- Changing the sign `s j` does not change the edge opposite to the vertex `j` of the face in
the octant `s`: on that edge the `j`-th barycentric coordinate vanishes. -/
theorem octahedronFace_update_comp_stdFace (s : Fin 3 → ℤˣ) (j : Fin 3) (e : ℤˣ) :
    (octahedronFace (Function.update s j e)).comp (stdFace j) =
      (octahedronFace s).comp (stdFace j) := by
  have hp : ∀ x, octahedronPoint (Function.update s j e) (stdFace j x) =
      octahedronPoint s (stdFace j x) := by
    intro x
    ext a
    show ((Function.update s j e a : ℤ) : ℝ) * (stdFace j x) a = ((s a : ℤ) : ℝ) * (stdFace j x) a
    by_cases h : a = j
    · subst h
      rw [stdFace_apply_self, mul_zero, mul_zero]
    · rw [Function.update_of_ne h]
  ext x : 1
  apply Subtype.ext
  show ‖octahedronPoint _ _‖⁻¹ • octahedronPoint _ _ = ‖octahedronPoint _ _‖⁻¹ • octahedronPoint _ _
  rw [hp]

/-- Two edges of the faces of the octahedral triangulation either are the same path or the
interior of the first misses the second: an interior point of an edge determines the coordinate
plane of the edge and the two signs of its quadrant. -/
theorem octahedronFace_comp_stdFace_eq_or_disjoint (s s' : Fin 3 → ℤˣ) (a b : Fin 3) :
    (octahedronFace s).comp (stdFace a) = (octahedronFace s').comp (stdFace b) ∨
      Disjoint ((octahedronFace s).comp (stdFace a) '' {y | ∀ c, y.1 c ≠ 0})
        (Set.range ((octahedronFace s').comp (stdFace b))) := by
  rw [or_iff_not_imp_right, Set.not_disjoint_iff]
  rintro ⟨_, ⟨y, hy, rfl⟩, ⟨y', hyy'⟩⟩
  have h : octahedronFace s (stdFace a y) = octahedronFace s' (stdFace b y') := hyy'.symm
  have hne : ∀ c, c ≠ a → (stdFace a y) c ≠ 0 := by
    intro c hc
    rcases Fin.eq_self_or_eq_succAbove a c with rfl | ⟨j, rfl⟩
    · exact absurd rfl hc
    · rw [stdFace_apply_succAbove]
      exact hy j
  have hab : b = a := by
    by_contra hba
    exact hne b hba ((octahedronFace_eq_imp h b).1.2 (stdFace_apply_self b y'))
  subst hab
  have hs : s' = Function.update s b (s' b) := by
    funext c
    by_cases hc : c = b
    · subst hc
      rw [Function.update_self]
    · rw [Function.update_of_ne hc]
      exact ((octahedronFace_eq_imp h c).2 (hne c hc)).symm
  rw [hs, octahedronFace_update_comp_stdFace]

/-- The faces of the octahedral triangulation of the sphere, the face in the octant `s` taken
with the sign `s₀ s₁ s₂`, add up to a chain without boundary: every edge lies on the two faces
whose octants differ in one sign, and these carry opposite signs. -/
theorem d_sum_octahedronFace :
    ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).d 2 1).hom
      (∑ s : Fin 3 → ℤˣ, (((∏ a, s a : ℤˣ) : ℤˣ) : ℤ) • simplexChain (octahedronFace s)) = 0 := by
  rw [d_sum_smul_simplexChain]
  refine Finset.sum_involution (fun p _ => (Function.update p.1 p.2 (-p.1 p.2), p.2)) ?_ ?_
    (fun _ _ => Finset.mem_univ _) ?_
  · rintro ⟨s, j⟩ -
    simp only
    rw [octahedronFace_update_comp_stdFace, ← add_zsmul]
    have h : (∏ a, Function.update s j (-s j) a) = -∏ a, s a := by
      fin_cases j <;> simp [Fin.prod_univ_three, Function.update]
    rw [h, Units.val_neg, neg_mul, add_neg_cancel, zero_zsmul]
  · rintro ⟨s, j⟩ - - h
    have h1 : Function.update s j (-s j) j = s j := congrFun (congrArg Prod.fst h) j
    rw [Function.update_self] at h1
    rcases Int.units_eq_one_or (s j) with h2 | h2 <;> rw [h2] at h1 <;> exact absurd h1 (by decide)
  · rintro ⟨s, j⟩ -
    simp

/-- The unit sphere of `ℝ³` carries a class of its second homology: it is triangulated by the
eight faces of the octahedron, projected radially. -/
theorem exists_isSurfaceClass_sphere :
    ∃ α, IsSurfaceClass (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) α :=
  exists_isSurfaceClass_of_d_eq_zero inferInstance
    (exists_planeChart_of_homeomorph
      (Homeomorph.Set.univ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).symm
      fun y => ⟨chartAt (EuclideanSpace ℝ (Fin 2)) y, mem_chart_source _ y⟩)
    octahedronFace (fun s => ∏ a, s a)
    (fun s => ((octahedronFace s).continuous.isClosedEmbedding
      (octahedronFace_injective s)).isEmbedding)
    iUnion_range_octahedronFace disjoint_octahedronFace
    octahedronFace_comp_stdFace_eq_or_disjoint d_sum_octahedronFace

/-- **The classes carried by the sphere.**  The second homology group of the unit sphere of `ℝ³`
is infinite cyclic, and the classes carried by the sphere, as a closed surface in itself, are
exactly its two generators. -/
theorem exists_isSurfaceClass_sphere_iff :
    ∃ g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      (∀ x, ∃ m : ℤ, x = m • g) ∧
        ∀ α, IsSurfaceClass (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) α ↔
          α = g ∨ α = -g := by
  obtain ⟨e⟩ : Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
        ≃ₗ[ℤ] ULift.{0} ℤ) :=
    nonempty_singularHomology_sphere_linearEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) (d := 2)
      (by norm_num)
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  -- the homology group is generated by the element `g₀` that corresponds to `1`
  have hgen₀ : ∀ x, x = (e x).down • e.symm (ULift.up 1) := fun x => by
    apply e.injective
    rw [map_zsmul, e.apply_symm_apply]
    ext
    simp
  -- the class of the octahedral triangulation is `± g₀`, so it generates as well
  obtain ⟨g, hg⟩ := exists_isSurfaceClass_sphere
  have hc := hg.eq_one_or_eq_neg_one_of_univ (hgen₀ g)
  have hcc : (e g).down * (e g).down = 1 := by
    rcases hc with h | h <;> rw [h] <;> norm_num
  have hg₀ : e.symm (ULift.up 1) = (e g).down • g :=
    calc e.symm (ULift.up 1) = ((e g).down * (e g).down) • e.symm (ULift.up 1) := by
          rw [hcc, one_smul]
      _ = (e g).down • (e g).down • e.symm (ULift.up 1) := mul_smul _ _ _
      _ = (e g).down • g := by rw [← hgen₀ g]
  have hgen : ∀ x, ∃ m : ℤ, x = m • g := fun x =>
    ⟨(e x).down * (e g).down, by rw [mul_smul, ← hg₀]; exact hgen₀ x⟩
  refine ⟨g, hgen, fun α => ⟨fun hα => ?_, ?_⟩⟩
  · obtain ⟨m, hm⟩ := hgen α
    rcases hα.eq_one_or_eq_neg_one_of_univ hm with h | h
    · exact Or.inl (by rw [hm, h, one_smul])
    · exact Or.inr (by rw [hm, h, neg_one_zsmul])
  · rintro (rfl | rfl)
    · exact hg
    · exact hg.neg

/-- The image of the unit sphere of `ℝ³` under an embedding carries a class of the second
homology of the target. -/
theorem exists_isSurfaceClass_range_of_isEmbedding {Y : Type} [TopologicalSpace Y]
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Y)) (hf : Topology.IsEmbedding f) :
    ∃ α, IsSurfaceClass (Set.range f) α := by
  obtain ⟨α, hα⟩ := exists_isSurfaceClass_sphere
  exact ⟨_, Set.image_univ ▸ hα.map f hf⟩

/-- The sphere `{u} × S²` in a product `X × S²` carries a class of the second homology of the
product. -/
theorem exists_isSurfaceClass_singleton_prod_sphere {X : Type} [TopologicalSpace X] (u : X) :
    ∃ α, IsSurfaceClass
      (({u} : Set X) ×ˢ (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) α := by
  have h := exists_isSurfaceClass_range_of_isEmbedding
    (⟨fun x => (u, x), by fun_prop⟩ : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      X × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (Function.LeftInverse.isEmbedding (f := Prod.snd) (fun x => rfl) continuous_snd
      (by fun_prop))
  have hr : Set.range (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (u, x)) =
      ({u} : Set X) ×ˢ (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [← hr]
  exact h

end AlgebraicTopology
