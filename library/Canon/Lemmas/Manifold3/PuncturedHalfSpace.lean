/-
A hemisphere over a puncture of the half-space: a disc with inessential boundary that cannot be
pushed into the boundary.
-/
import Canon.Lemmas.Brouwer.Hemisphere
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary

/-!
# The hemisphere over a puncture of the half-space

In the closed half-space `x₀ ≥ 0` of `ℝ³` with the point `(1, 0, 0)` removed, the hemisphere of
radius `2` about the origin is a disc whose boundary circle lies in the boundary plane `x₀ = 0`
and bounds a disc there, the flat disc of radius `2`.  The hemisphere and the flat disc enclose
the puncture, so the hemisphere cannot be moved into the boundary plane.

## Main statements

* `Manifold3.PuncturedHalfSpace.isTopologicalManifold_space`,
  `Manifold3.PuncturedHalfSpace.mem_boundary_space_iff`: the punctured half-space is a
  3-manifold whose boundary is the plane `x₀ = 0`.
* `Manifold3.PuncturedHalfSpace.homeomorph`: the hemisphere is a disc.
* `Manifold3.PuncturedHalfSpace.mem_boundary_hemisphere_iff`: its boundary points are its points
  in the plane `x₀ = 0`.
* `Manifold3.PuncturedHalfSpace.isSurfaceIn_hemisphere`: it is a surface in the punctured
  half-space with boundary in the boundary.
* `Manifold3.PuncturedHalfSpace.isEmbedding_flat`, `flat_mem_boundary`, `flat_image_circle`: the
  flat disc is an embedded disc of the boundary plane with the same boundary circle.
* `Manifold3.PuncturedHalfSpace.contractibleSpace_boundary`: the boundary plane is contractible.
* `Manifold3.PuncturedHalfSpace.not_exists_push`: no homotopy of the inclusion of the hemisphere
  keeps its boundary circle in the boundary plane and ends in that plane.
-/

open Metric Set Topology unitInterval

namespace Manifold3

namespace PuncturedHalfSpace

/-- The closed half-space `x₀ ≥ 0` of `ℝ³` with the point `(1, 0, 0)` removed. -/
def space : Set (EuclideanHalfSpace 3) :=
  {x | x.1 ≠ EuclideanSpace.single (0 : Fin 3) (1 : ℝ)}

/-- The hemisphere of radius `2` about the origin in the punctured half-space. -/
def hemisphere : Set space :=
  {x | ‖x.1.1‖ = 2}

/-! ### The punctured half-space -/

/-- The punctured half-space is an open subset of the half-space. -/
theorem isOpen_space : IsOpen space :=
  (isClosed_singleton.preimage continuous_subtype_val).isOpen_compl

/-- The punctured half-space is a 3-manifold. -/
theorem isTopologicalManifold_space : TopManifold.IsTopologicalManifold 3 space :=
  TopManifold.isTopologicalManifold_halfSpace.of_isOpen isOpen_space

/-- The boundary of the punctured half-space is the plane `x₀ = 0`. -/
theorem mem_boundary_space_iff (x : space) :
    x ∈ TopManifold.boundary 3 space ↔ x.1.1 0 = 0 := by
  rw [TopManifold.boundary_subtype_of_isOpen isOpen_space, mem_preimage,
    TopManifold.boundary_halfSpace]
  rfl

/-! ### The hemisphere is a disc -/

/-- A vector of `ℝ³` has norm `2` exactly when the squares of its coordinates add up to `4`. -/
theorem norm_eq_two_iff (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ = 2 ↔ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 4 := by
  have key : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
  rw [← key]
  constructor
  · intro h
    rw [h]
    norm_num
  · intro h
    have h' : ‖v‖ ^ 2 = 2 ^ 2 := by rw [h]; norm_num
    exact (pow_left_inj₀ (norm_nonneg v) zero_le_two two_ne_zero).1 h'

/-- The coordinates of a point of the hemisphere. -/
theorem hemisphere_sq (x : hemisphere) :
    x.1.1.1 0 ^ 2 + x.1.1.1 1 ^ 2 + x.1.1.1 2 ^ 2 = 4 :=
  (norm_eq_two_iff _).1 x.2

/-- The hemisphere is closed in the punctured half-space. -/
theorem isClosed_hemisphere : IsClosed hemisphere := by
  have h1 : Continuous fun x : space => ‖x.1.1‖ := by fun_prop
  exact isClosed_eq h1 continuous_const

/-- A complex number lies in the closed unit disc exactly when the squares of its real and
imaginary parts add up to at most `1`. -/
theorem norm_le_one_iff_sq (z : ℂ) : ‖z‖ ≤ 1 ↔ z.re ^ 2 + z.im ^ 2 ≤ 1 := by
  rw [← abs_norm, ← sq_le_one_iff_abs_le_one, Complex.sq_norm, Complex.normSq_apply]
  constructor <;> intro h <;> nlinarith

/-- A complex number lies on the unit circle exactly when the squares of its real and imaginary
parts add up to `1`. -/
theorem norm_eq_one_iff_sq (z : ℂ) : ‖z‖ = 1 ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
  have key : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [← key]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).symm

/-- The point `(2 √(1 - |z|²), 2 re z, 2 im z)` of the hemisphere over a point `z` of the closed
unit disc. -/
noncomputable def lift (z : closedBall (0 : ℂ) 1) : hemisphere :=
  ⟨⟨⟨!₂[2 * Real.sqrt (1 - ((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2)), 2 * (z : ℂ).re,
      2 * (z : ℂ).im], by
      simp only [Fin.isValue, Matrix.cons_val_zero]
      positivity⟩, by
      intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
      simp at h0 h1 h2
      rw [h1, h2] at h0
      norm_num at h0⟩, by
      have h := (norm_le_one_iff_sq z).1 (mem_closedBall_zero_iff.1 z.2)
      change ‖(!₂[2 * Real.sqrt (1 - ((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2)), 2 * (z : ℂ).re,
        2 * (z : ℂ).im] : EuclideanSpace ℝ (Fin 3))‖ = 2
      rw [norm_eq_two_iff]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hs := Real.sq_sqrt (sub_nonneg.2 h)
      nlinarith⟩

/-- The coordinates of the point of the hemisphere over a point of the disc. -/
theorem lift_coe (z : closedBall (0 : ℂ) 1) :
    (lift z).1.1.1 = !₂[2 * Real.sqrt (1 - ((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2)), 2 * (z : ℂ).re,
      2 * (z : ℂ).im] :=
  rfl

/-- The projection `x ↦ (x₁ + i x₂) / 2` of the hemisphere to the closed unit disc. -/
noncomputable def proj (x : hemisphere) : closedBall (0 : ℂ) 1 :=
  ⟨(x.1.1.1 1 / 2 : ℝ) + (x.1.1.1 2 / 2 : ℝ) * Complex.I, by
    rw [mem_closedBall_zero_iff, norm_le_one_iff_sq]
    have h := hemisphere_sq x
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    nlinarith [sq_nonneg (x.1.1.1 0)]⟩

/-- The real part of the projection. -/
theorem proj_re (x : hemisphere) : ((proj x : closedBall (0 : ℂ) 1) : ℂ).re = x.1.1.1 1 / 2 := by
  simp [proj]

/-- The imaginary part of the projection. -/
theorem proj_im (x : hemisphere) : ((proj x : closedBall (0 : ℂ) 1) : ℂ).im = x.1.1.1 2 / 2 := by
  simp [proj]

/-- The hemisphere is a disc: the projection `x ↦ (x₁ + i x₂) / 2` is a homeomorphism onto the
closed unit disc. -/
noncomputable def homeomorph : hemisphere ≃ₜ closedBall (0 : ℂ) 1 where
  toFun := proj
  invFun := lift
  left_inv x := by
    refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
    rw [lift_coe, proj_re, proj_im]
    have h := hemisphere_sq x
    have h0 : 0 ≤ x.1.1.1 0 := x.1.1.2
    have hs : Real.sqrt (1 - ((x.1.1.1 1 / 2) ^ 2 + (x.1.1.1 2 / 2) ^ 2)) = x.1.1.1 0 / 2 := by
      rw [show 1 - ((x.1.1.1 1 / 2) ^ 2 + (x.1.1.1 2 / 2) ^ 2) = (x.1.1.1 0 / 2) ^ 2 by
        nlinarith]
      exact Real.sqrt_sq (by positivity)
    rw [hs]
    ext i
    fin_cases i
    · simp
      ring
    · simp
      ring
    · simp
      ring
  right_inv z := by
    refine Subtype.ext (Complex.ext ?_ ?_)
    · rw [proj_re, lift_coe]
      simp
    · rw [proj_im, lift_coe]
      simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _) _
    fun_prop

/-- The boundary points of the hemisphere are its points in the plane `x₀ = 0`. -/
theorem mem_boundary_hemisphere_iff (x : hemisphere) :
    x ∈ TopManifold.boundary 2 hemisphere ↔ x.1.1.1 0 = 0 := by
  rw [← TopManifold.preimage_boundary homeomorph, mem_preimage,
    TopManifold.boundary_complexClosedBall]
  change ‖((proj x : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 ↔ _
  rw [norm_eq_one_iff_sq, proj_re, proj_im]
  have h := hemisphere_sq x
  constructor
  · intro h'
    have h0 : x.1.1.1 0 ^ 2 = 0 := by nlinarith
    exact pow_eq_zero_iff two_ne_zero |>.1 h0
  · intro h'
    rw [h'] at h
    nlinarith

/-- The hemisphere is a surface in the punctured half-space whose boundary lies in the
boundary. -/
theorem isSurfaceIn_hemisphere : IsSurfaceIn hemisphere :=
  IsSurfaceIn.of_homeomorph isTopologicalManifold_space
    TopManifold.isTopologicalManifold_complexClosedBall homeomorph
    (fun x hx => (mem_boundary_space_iff x.1).2 ((mem_boundary_hemisphere_iff x).1 (by
      rw [← TopManifold.preimage_boundary homeomorph]
      exact hx))) isClosed_hemisphere

/-! ### The flat disc under the hemisphere -/

/-- The flat disc `z ↦ (0, 2 re z, 2 im z)` of the boundary plane, under the hemisphere. -/
noncomputable def flat (z : closedBall (0 : ℂ) 1) : space :=
  ⟨⟨!₂[0, 2 * (z : ℂ).re, 2 * (z : ℂ).im], by simp⟩, by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    simp at h0⟩

/-- The coordinates of a point of the flat disc. -/
theorem flat_coe (z : closedBall (0 : ℂ) 1) :
    (flat z).1.1 = !₂[0, 2 * (z : ℂ).re, 2 * (z : ℂ).im] :=
  rfl

/-- The flat disc is continuous. -/
theorem continuous_flat : Continuous flat := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  fun_prop

/-- The flat disc is injective. -/
theorem injective_flat : Function.Injective flat := by
  intro z w h
  have h' : (flat z).1.1 = (flat w).1.1 := by rw [h]
  rw [flat_coe, flat_coe] at h'
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h'
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h'
  simp at h1 h2
  exact Subtype.ext (Complex.ext h1 h2)

/-- The flat disc is an embedded disc. -/
theorem isEmbedding_flat : IsEmbedding flat := by
  have := isTopologicalManifold_space.t2Space
  exact (continuous_flat.isClosedEmbedding injective_flat).isEmbedding

/-- The flat disc lies in the boundary of the punctured half-space. -/
theorem flat_mem_boundary (z : closedBall (0 : ℂ) 1) : flat z ∈ TopManifold.boundary 3 space := by
  rw [mem_boundary_space_iff, flat_coe]
  simp

/-- The boundary circle of the flat disc is the boundary of the hemisphere. -/
theorem flat_image_circle :
    flat '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} =
      Subtype.val '' TopManifold.boundary 2 hemisphere := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' := (norm_eq_one_iff_sq z).1 hz
    have hs : Real.sqrt (1 - ((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2)) = 0 := by
      rw [hz', sub_self, Real.sqrt_zero]
    refine ⟨lift z, ?_, ?_⟩
    · rw [mem_boundary_hemisphere_iff, lift_coe]
      simp [hs]
    · refine Subtype.ext (Subtype.ext ?_)
      rw [lift_coe, flat_coe, hs]
      simp
  · rintro ⟨x, hx, rfl⟩
    rw [mem_boundary_hemisphere_iff] at hx
    refine ⟨proj x, ?_, ?_⟩
    · have h := hemisphere_sq x
      change ‖((proj x : closedBall (0 : ℂ) 1) : ℂ)‖ = 1
      rw [norm_eq_one_iff_sq, proj_re, proj_im]
      rw [hx] at h
      nlinarith
    · refine Subtype.ext (Subtype.ext ?_)
      rw [flat_coe, proj_re, proj_im]
      ext i
      fin_cases i
      · simp
        exact hx.symm
      · simp
        ring
      · simp
        ring

/-! ### The boundary plane is contractible -/

/-- The straight contraction of the boundary plane to the origin. -/
noncomputable def shrink (p : I × TopManifold.boundary 3 space) : TopManifold.boundary 3 space :=
  ⟨⟨⟨(1 - (p.1 : ℝ)) • p.2.1.1.1, by
      have h := (mem_boundary_space_iff p.2.1).1 p.2.2
      simp [h]⟩, by
      intro h'
      have h := (mem_boundary_space_iff p.2.1).1 p.2.2
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h'
      simp [h] at h0⟩, by
      have h := (mem_boundary_space_iff p.2.1).1 p.2.2
      rw [mem_boundary_space_iff]
      simp [h]⟩

/-- The underlying vector of a point under the contraction. -/
theorem shrink_coe (p : I × TopManifold.boundary 3 space) :
    (shrink p).1.1.1 = (1 - (p.1 : ℝ)) • p.2.1.1.1 :=
  rfl

/-- The contraction of the boundary plane is continuous. -/
theorem continuous_shrink : Continuous shrink := by
  refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _) _
  fun_prop

/-- The boundary of the punctured half-space, a plane, is contractible. -/
theorem contractibleSpace_boundary : ContractibleSpace (TopManifold.boundary 3 space) := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨shrink (1, ⟨flat ⟨0, by simp⟩,
    flat_mem_boundary _⟩), ⟨?_⟩⟩
  exact
    { toFun := shrink
      continuous_toFun := continuous_shrink
      map_zero_left := fun y => by
        refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
        rw [shrink_coe]
        simp
      map_one_left := fun y => by
        refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
        rw [ContinuousMap.const_apply, shrink_coe, shrink_coe]
        simp }

/-! ### The hemisphere cannot be pushed into the boundary -/

/-- No homotopy of the inclusion of the hemisphere in the punctured half-space keeps its
boundary circle in the boundary plane and ends with a map into that plane: the hemisphere and
the flat disc under it enclose the puncture
(`Brouwer.not_exists_homotopy_hemisphere_into_coordinate_hyperplane`). -/
theorem not_exists_push (h : hemisphere × I → space) (hc : Continuous h)
    (h0 : ∀ s : hemisphere, h (s, 0) = s)
    (h1 : ∀ s : hemisphere, h (s, 1) ∈ TopManifold.boundary 3 space)
    (hb : ∀ s : hemisphere, s ∈ TopManifold.boundary 2 hemisphere →
      ∀ t, h (s, t) ∈ TopManifold.boundary 3 space) : False := by
  -- the point of the hemisphere at a vector of norm `2` in the half-space
  let j : {u : EuclideanSpace ℝ (Fin 3) // ‖u‖ = 2 ∧ 0 ≤ u 0} → hemisphere := fun u =>
    ⟨⟨⟨u.1, u.2.2⟩, fun hu => by
      have h2 : ‖u.1‖ = 2 := u.2.1
      have hu' : u.1 = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := hu
      rw [hu'] at h2
      simp at h2⟩, u.2.1⟩
  have hj : Continuous j :=
    ((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _
  refine Brouwer.not_exists_homotopy_hemisphere_into_coordinate_hyperplane (n := 2)
    (fun p => (h (j p.1, p.2)).1.1)
    (continuous_subtype_val.comp (continuous_subtype_val.comp
      (hc.comp ((hj.comp continuous_fst).prodMk continuous_snd))))
    (fun p => (h (j p.1, p.2)).2) (fun u => ?_) (fun u => ?_) (fun u t hu => ?_)
  · change (h (j u, 0)).1.1 = u.1
    rw [h0]
  · exact (mem_boundary_space_iff _).1 (h1 _)
  · exact (mem_boundary_space_iff _).1
      (hb (j u) ((mem_boundary_hemisphere_iff (j u)).2 hu) t)

end PuncturedHalfSpace

end Manifold3
