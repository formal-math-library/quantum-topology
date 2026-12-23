/-
Dehn fillings of the exterior of the unknot of the 3-sphere: the fillings which give the 3-sphere.
-/
import Canon.Lemmas.Surgery.UnknotTube
import Canon.Lemmas.Surgery.UnknotTwist
import Canon.Lemmas.Surgery.UnknotSolidTorus
import Canon.Lemmas.Manifold3.DehnFillingUnique

/-!
# Fillings of the exterior of the unknot

The exterior of the radial tube of the great circle `x₂ = x₃ = 0` of `S³` is the solid torus
`x₂² + x₃² ≥ 1/2`. On its boundary torus there are the curves
`Surgery.Unknot.torusCurve a b : u ↦ (uᵃ, uᵇ)/√2`; the meridian of the tube is the curve with
exponents `0`, `1` and its longitude the curve with exponents `1`, `0`.

* `Surgery.Unknot.isDehnFilling_exterior_meridian`: gluing the tube back, the filling along the
  meridian is `S³`.
* `Surgery.Unknot.isDehnFilling_exterior_twist_iff`: the twists of the exterior identify the
  fillings along `u ↦ (uᵃ, uᵇ)/√2` with the fillings along `u ↦ (uᵃ⁺ᵏᵇ, uᵇ)/√2`.
* `Surgery.Unknot.isDehnFilling_exterior_one_int_iff`: the fillings along `u ↦ (uᵠ, u)/√2` are
  exactly the spaces homeomorphic to `S³`.
* `Surgery.Unknot.isDehnFilling_exterior_longitude_iff`: the fillings along the longitude are
  exactly the spaces homeomorphic to `S¹ × S²`.
* `Surgery.Unknot.isDehnFilling_exterior_torusCurve_iff`: the exterior is a solid torus
  (`Surgery.Unknot.exteriorSolidTorus`), and its fillings along `u ↦ (uᵃ, uᵇ)/√2` are the fillings
  of the solid torus `D² × S¹` along the curve `u ↦ (uᵃ, uᵇ)`.
-/

open Set Metric Topology

noncomputable section

namespace Surgery.Unknot

/-- The squared radius `x₂² + x₃²` of the point `(z, w)/√(1 + |w|²)` is at most `1/2` exactly
when `|w| ≤ 1`. -/
lemma tubeFun_radSq_le_iff (z : Circle) (w : ℂ) :
    (tubeFun z w).1 2 ^ 2 + (tubeFun z w).1 3 ^ 2 ≤ 1 / 2 ↔ ‖w‖ ≤ 1 := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, tubeFun_radSq_lt_iff, tubeFun_radSq_eq_iff]

/-- The radial tube is the closed solid torus `x₂² + x₃² ≤ 1/2` of the 3-sphere. -/
lemma range_radialTube : range radialTube = {y | y.1 2 ^ 2 + y.1 3 ^ 2 ≤ 1 / 2} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact (tubeFun_radSq_le_iff x.1 (x.2 : ℂ)).2 (mem_closedBall_zero_iff.1 x.2.2)
  · intro hy
    have hy' : y.1 2 ^ 2 + y.1 3 ^ 2 ≤ 1 / 2 := hy
    obtain ⟨z, w, rfl⟩ := exists_tubeFun_eq (lt_of_le_of_lt hy' (by norm_num))
    exact ⟨(z, ⟨w, mem_closedBall_zero_iff.2 ((tubeFun_radSq_le_iff z w).1 hy')⟩), rfl⟩

/-- The radial tube with its factors swapped, as a map of the solid torus `D² × S¹`:
`(w, z) ↦ (z, w)/√(1 + |w|²)`. Its meridian `∂D² × {1}` is the meridian of the radial tube. -/
def tubeGlue (x : closedBall (0 : ℂ) 1 × Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  radialTube (x.2, x.1)

/-- The swapped radial tube is a closed embedding of the solid torus into the 3-sphere. -/
lemma isClosedEmbedding_tubeGlue : IsClosedEmbedding tubeGlue := by
  have hc : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  exact (continuous_radialTube.comp continuous_swap).isClosedEmbedding
    (injective_radialTube.comp Prod.swap_injective)

/-- The swapped radial tube has the same image as the radial tube: the solid torus
`x₂² + x₃² ≤ 1/2`. -/
lemma range_tubeGlue : range tubeGlue = {y | y.1 2 ^ 2 + y.1 3 ^ 2 ≤ 1 / 2} := by
  rw [← range_radialTube]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(x.2, x.1), rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(x.2, x.1), rfl⟩

/-- The swapped radial tube maps the boundary torus `∂D² × S¹` onto the Clifford torus
`x₂² + x₃² = 1/2`. -/
lemma tubeGlue_image_boundary :
    tubeGlue '' {x | ‖(x.1 : ℂ)‖ = 1} = {y | y.1 2 ^ 2 + y.1 3 ^ 2 = 1 / 2} := by
  rw [← radialTube_image_boundary]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x.2, x.1), hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x.2, x.1), hx, rfl⟩

/-- The inclusion of the exterior of the radial tube maps its boundary torus onto the Clifford
torus `x₂² + x₃² = 1/2`. -/
lemma coe_image_boundaryTorus :
    (Subtype.val : Exterior → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) '' boundaryTorus =
      {y | y.1 2 ^ 2 + y.1 3 ^ 2 = 1 / 2} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    have hy' : y.1 2 ^ 2 + y.1 3 ^ 2 = 1 / 2 := hy
    exact ⟨⟨y, hy'.ge⟩, hy', rfl⟩

/-- The exterior of the radial tube is a closed subset of the 3-sphere. -/
lemma isClosedEmbedding_coe_exterior :
    IsClosedEmbedding (Subtype.val : Exterior → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hc : Continuous
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 2 ^ 2 + x.1 3 ^ 2) := by
    fun_prop
  have h : IsClosed {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 1 / 2 ≤ x.1 2 ^ 2 + x.1 3 ^ 2} :=
    isClosed_le continuous_const hc
  exact h.isClosedEmbedding_subtypeVal

/-- The inclusion of the exterior of the radial tube and the tube itself, with its factors
swapped, are gluing maps for the Dehn filling of the exterior along the meridian
`u ↦ (1, u)/√2` of the tube: they exhibit `S³` as this filling. -/
theorem isDehnFillingGluing_coe_tubeGlue :
    Manifold3.IsDehnFillingGluing
      (Subtype.val : Exterior → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (fun _ : Fin 1 => tubeGlue) (fun _ : Fin 1 => boundaryTorus)
      (fun _ : Fin 1 => torusCurve 0 1) := by
  have hr : range (Subtype.val : Exterior → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      {y | 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} := Subtype.range_coe_subtype
  refine ⟨isClosedEmbedding_coe_exterior, fun _ => isClosedEmbedding_tubeGlue,
    fun i k hik => absurd (Subsingleton.elim i k) hik, ?_, ?_, ?_, fun _ u => ?_⟩
  · rw [hr, iUnion_const, range_tubeGlue]
    ext y
    simp only [mem_union, Set.mem_ofPred_eq, mem_univ, iff_true]
    exact le_total _ _
  · intro _
    rw [hr, range_tubeGlue, coe_image_boundaryTorus]
    ext y
    simp only [mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  · intro _
    rw [tubeGlue_image_boundary, coe_image_boundaryTorus]
  · show tubeFun 1 (u : ℂ) = tubeFun (u ^ (0 : ℤ)) ((u ^ (1 : ℤ) : Circle) : ℂ)
    rw [zpow_zero, zpow_one]

/-- Filling the exterior of the unknot of `S³` along the meridian `u ↦ (1, u)/√2` of its radial
tube gives `S³` back. -/
theorem isDehnFilling_exterior_meridian :
    Manifold3.IsDehnFilling Exterior (fun _ : Fin 1 => boundaryTorus)
      (fun _ : Fin 1 => torusCurve 0 1) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  isDehnFillingGluing_coe_tubeGlue.isDehnFilling_of_subset_boundary
    isTopologicalManifold_exterior fun _ => boundaryTorus_subset_boundary

/-- The twists of the exterior of the radial tube map the boundary torus onto itself. -/
lemma twistHomeo_image_boundaryTorus (k : ℤ) : twistHomeo k '' boundaryTorus = boundaryTorus := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    exact ⟨(twistHomeo k).symm y, hy, (twistHomeo k).apply_symm_apply y⟩

/-- A Dehn filling of the exterior of the unknot along the curve `u ↦ (uᵃ, uᵇ)/√2` is also a
Dehn filling along the curve `u ↦ (uᵃ⁺ᵏᵇ, uᵇ)/√2`: twist the exterior `k` times. -/
theorem isDehnFilling_exterior_twist (k a b : ℤ) {W : Type*} [TopologicalSpace W]
    (h : Manifold3.IsDehnFilling Exterior (fun _ : Fin 1 => boundaryTorus)
      (fun _ : Fin 1 => torusCurve a b) W) :
    Manifold3.IsDehnFilling Exterior (fun _ : Fin 1 => boundaryTorus)
      (fun _ : Fin 1 => torusCurve (a + k * b) b) W := by
  have h' := Manifold3.IsDehnFilling.of_homeomorph (twistHomeo k) h
  have hT : (fun _ : Fin 1 => twistHomeo k '' boundaryTorus) = fun _ : Fin 1 => boundaryTorus := by
    funext _
    exact twistHomeo_image_boundaryTorus k
  have hc : (fun (_ : Fin 1) (u : Circle) => twistHomeo k (torusCurve a b u)) =
      fun _ : Fin 1 => torusCurve (a + k * b) b := by
    funext _ u
    exact twist_torusCurve k a b u
  rw [hT, hc] at h'
  exact h'

/-- **Twisting the exterior of the unknot.** The Dehn fillings of the exterior of the unknot
along the curve `u ↦ (uᵃ, uᵇ)/√2` are the Dehn fillings along the curve
`u ↦ (uᵃ⁺ᵏᵇ, uᵇ)/√2`, for every integer `k`. -/
theorem isDehnFilling_exterior_twist_iff (k a b : ℤ) (W : Type*) [TopologicalSpace W] :
    Manifold3.IsDehnFilling Exterior (fun _ : Fin 1 => boundaryTorus)
        (fun _ : Fin 1 => torusCurve (a + k * b) b) W ↔
      Manifold3.IsDehnFilling Exterior (fun _ : Fin 1 => boundaryTorus)
        (fun _ : Fin 1 => torusCurve a b) W := by
  refine ⟨fun h => ?_, isDehnFilling_exterior_twist k a b⟩
  have h' := isDehnFilling_exterior_twist (-k) (a + k * b) b h
  have e : a + k * b + -k * b = a := by ring
  rwa [e] at h'

/-- For every integer `q`, filling the exterior of the unknot of `S³` along the curve
`u ↦ (uᵠ, u)/√2`, which runs once along the meridian and `q` times along the longitude of the
radial tube, gives `S³`. -/
theorem isDehnFilling_exterior_one_int (q : ℤ) :
    Manifold3.IsDehnFilling Exterior (fun _ : Fin 1 => boundaryTorus)
      (fun _ : Fin 1 => torusCurve q 1) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have h := isDehnFilling_exterior_twist q 0 1 isDehnFilling_exterior_meridian
  have e : 0 + q * 1 = q := by ring
  rwa [e] at h

/-- The Dehn fillings of the exterior of the unknot along the curve `u ↦ (uᵠ, u)/√2` are exactly
the spaces homeomorphic to the 3-sphere. -/
theorem isDehnFilling_exterior_one_int_iff (q : ℤ) (W : Type*) [TopologicalSpace W] :
    Manifold3.IsDehnFilling Exterior (fun _ : Fin 1 => boundaryTorus)
        (fun _ : Fin 1 => torusCurve q 1) W ↔
      Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ W) :=
  ⟨fun h => (isDehnFilling_exterior_one_int q).nonempty_homeomorph h,
    fun ⟨e⟩ => (isDehnFilling_exterior_one_int q).of_homeomorph_right e⟩

/-- The Dehn fillings of the exterior of the unknot along the longitude `u ↦ (u, 1)/√2` of the
radial tube are exactly the spaces homeomorphic to `S¹ × S²`. -/
theorem isDehnFilling_exterior_longitude_iff (W : Type*) [TopologicalSpace W] :
    Manifold3.IsDehnFilling Exterior (fun _ : Fin 1 => boundaryTorus)
        (fun _ : Fin 1 => torusCurve 1 0) W ↔
      Nonempty (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ W) := by
  have h0 := isDehnFilling_exterior_longitude
  rw [longitude_eq_torusCurve] at h0
  exact ⟨fun h => h0.nonempty_homeomorph h, fun ⟨e⟩ => h0.of_homeomorph_right e⟩

/-- The exterior of the radial tube of the great circle is a solid torus: the parametrisation
`(z, v) ↦ (z / √2, √(1 - |z|² / 2) v)`, as a homeomorphism of `D² × S¹` onto the exterior. -/
def exteriorSolidTorus : closedBall (0 : ℂ) 1 × Circle ≃ₜ Exterior :=
  Complex.isClosedEmbedding_cliffordInner.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr range_cliffordInner)

/-- The homeomorphism of the solid torus onto the exterior carries the boundary torus
`∂D² × S¹` onto the boundary torus `x₂² + x₃² = 1/2`. -/
lemma exteriorSolidTorus_image_boundary :
    exteriorSolidTorus '' {x | ‖(x.1 : ℂ)‖ = 1} = boundaryTorus := by
  ext y
  have hy : y ∈ boundaryTorus ↔
      y.1 ∈ {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | y.1 2 ^ 2 + y.1 3 ^ 2 = 1 / 2} :=
    Iff.rfl
  rw [hy, ← cliffordInner_image_boundary]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, hx, Subtype.ext hxy⟩

/-- The homeomorphism of the solid torus onto the exterior carries the curve `u ↦ (uᵃ, uᵇ)` of
the boundary torus `∂D² × S¹` to the curve `u ↦ (uᵃ, uᵇ)/√2`. -/
lemma exteriorSolidTorus_curve (a b : ℤ) (u : Circle) :
    exteriorSolidTorus (⟨((u ^ a : Circle) : ℂ), mem_closedBall_zero_iff.2 (u ^ a).norm_coe.le⟩,
      u ^ b) = torusCurve a b u :=
  Subtype.ext (cliffordInner_circle (u ^ a) (u ^ b))

/-- **Fillings of the exterior of the unknot are fillings of the solid torus.** The exterior of
the unknot is a solid torus `D² × S¹`, whose meridian `∂D² × {1}` is the longitude
`u ↦ (u, 1)/√2` of the radial tube and whose longitude `{1} × S¹` is the meridian
`u ↦ (1, u)/√2` of the tube. So the Dehn fillings of the exterior along the curve
`u ↦ (uᵃ, uᵇ)/√2` of its boundary torus are the Dehn fillings of the solid torus along the curve
`u ↦ (uᵃ, uᵇ)` of its boundary torus. -/
theorem isDehnFilling_exterior_torusCurve_iff (a b : ℤ) (W : Type*) [TopologicalSpace W] :
    Manifold3.IsDehnFilling Exterior (fun _ : Fin 1 => boundaryTorus)
        (fun _ => torusCurve a b) W ↔
      Manifold3.IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
        (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
        (fun _ u => (⟨((u ^ a : Circle) : ℂ),
          mem_closedBall_zero_iff.2 (u ^ a).norm_coe.le⟩, u ^ b)) W := by
  have hT : (fun _ : Fin 1 => boundaryTorus) =
      fun _ : Fin 1 => exteriorSolidTorus '' {x | ‖(x.1 : ℂ)‖ = 1} := by
    funext _
    exact exteriorSolidTorus_image_boundary.symm
  have hc : (fun (_ : Fin 1) => torusCurve a b) =
      fun _ u => exteriorSolidTorus (⟨((u ^ a : Circle) : ℂ),
        mem_closedBall_zero_iff.2 (u ^ a).norm_coe.le⟩, u ^ b) := by
    funext _ u
    exact (exteriorSolidTorus_curve a b u).symm
  rw [hT, hc]
  constructor
  · intro h
    have h' := Manifold3.IsDehnFilling.of_homeomorph exteriorSolidTorus.symm h
    have h1 : (fun _ : Fin 1 =>
        exteriorSolidTorus.symm '' (exteriorSolidTorus '' {x | ‖(x.1 : ℂ)‖ = 1})) =
        fun _ : Fin 1 => {x : closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ = 1} := by
      funext _
      rw [← image_comp]
      simp
    rw [h1] at h'
    simpa using h'
  · intro h
    exact Manifold3.IsDehnFilling.of_homeomorph exteriorSolidTorus h

end Surgery.Unknot
