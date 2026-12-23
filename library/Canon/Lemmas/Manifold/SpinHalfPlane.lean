/-
Spin structures on model spaces of dimension two, and the edge of the closed half-plane.
-/
import Canon.Manifold.SpinStructure
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Canon.Lemmas.Manifold.SpinHalfPlane.Core

/-!
# Spin structures in dimension two and the edge of the half-plane

Over a model space every tangent space is the model vector space, so the vectors of a frame are
vectors of one fixed space and depend continuously on the frame.  For a model space of dimension
two (the plane, the closed half-plane, the quadrant) the direction of the first vector of a frame
is a map from the oriented frame bundle to the circle.  Along a rotation loop the first vector
turns once around, so the parity of the winding number of this direction is a homomorphism from
the fundamental group of the frame bundle to `{1, -1}` with value `-1` on every rotation loop: a
spin structure.

The second part gives the data that exhibit the line as the boundary of the closed half-plane
`{y | 0 ≤ y 0}`: the edge maps `x ↦ (0, s x)`, their differentials, and the map of frame bundles
that puts the outward vector `(-1, 0)` in front of the image of a frame of the line under the
edge map `x ↦ (0, -x)`.

## Main definitions

* `Manifold.OrientedFrameBundle.modelVec p i`: the `i`-th vector of a frame over a model space,
  as an element of the model vector space.
* `Manifold.OrientedFrameBundle.firstDirection o`: the direction of the first vector of a frame.
* `Manifold.OrientedFrameBundle.planeSpin o p₀`: the spin structure of a model space of dimension
  two given by the parity of the winding number of the first vector.
* `Manifold.HalfPlane.edge s`, `Manifold.HalfPlane.orientation`, `Manifold.HalfPlane.edgeFrame`,
  `Manifold.HalfPlane.lineSpin`.

## Main statements

* `Manifold.OrientedFrameBundle.isSpinClass_planeSpinHom`
* `Manifold.orientation_eq_euclidean_iff`: a basis of Euclidean space has the standard
  orientation exactly when its matrix of coordinates has positive determinant.
* `Manifold.HalfPlane.range_edge_eq_boundary`, `Manifold.HalfPlane.contMDiff_edge`,
  `Manifold.HalfPlane.mfderiv_edge`, `Manifold.HalfPlane.edgeFrame_one`.
* `EuclideanHalfSpace.exists_forall_sub_smul_mem_interior_iff`: a vector at a boundary point of
  the half-space leaves the half-space backwards exactly when its first coordinate is negative.
-/

open scoped Manifold ContDiff
open Module Set

noncomputable section

/-- At a point `x` of the boundary hyperplane of the closed half-space `{x | 0 ≤ x 0}`, the
points `x - t v` lie in the open half-space for all small `t > 0` exactly when the first
coordinate of `v` is negative. -/
theorem EuclideanHalfSpace.exists_forall_sub_smul_mem_interior_iff {n : ℕ} [NeZero n]
    (x : EuclideanHalfSpace n) (v : EuclideanSpace ℝ (Fin n)) (hx : x.1 0 = 0) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
      extChartAt (𝓡∂ n) x x - t • v ∈ interior (range (𝓡∂ n))) ↔ v 0 < 0 := by
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  have h : extChartAt (𝓡∂ n) x x = x.1 := by simp [chartAt_self_eq]
  rw [h]
  change (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε → 0 < (x.1 - t • v) 0) ↔ _
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hx, zero_sub]
  constructor
  · rintro ⟨ε, hε, h⟩
    have := h (ε / 2) (by positivity) (by linarith)
    nlinarith
  · intro hv
    exact ⟨1, one_pos, fun t ht _ => by nlinarith⟩

/-- A point of the closed half-space is a boundary point exactly when its first coordinate
vanishes. -/
theorem EuclideanHalfSpace.isBoundaryPoint_iff {n : ℕ} [NeZero n] (x : EuclideanHalfSpace n) :
    (𝓡∂ n).IsBoundaryPoint x ↔ x.1 0 = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  simp only [mfld_simps]
  exact eq_comm

namespace Manifold

namespace OrientedFrameBundle

section ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {o : Orientation I H}

/-- The `i`-th vector of a frame over a model space, as an element of the model vector space:
over a model space every tangent space is the model vector space. -/
def modelVec (p : OrientedFrameBundle o) (i : Fin (finrank ℝ E)) : E := vec p i

/-- The vectors of a frame over a model space are the vectors of a basis, so they do not
vanish. -/
theorem modelVec_ne_zero (p : OrientedFrameBundle o) (i : Fin (finrank ℝ E)) :
    modelVec p i ≠ 0 := by
  obtain ⟨b, -, hv⟩ := p.2
  have h : modelVec p i = b i := by
    change (p.1.2 i).2 = b i
    rw [hv i]
  rw [h]
  exact b.ne_zero i

/-- The vectors of a frame over a model space are the vectors of a basis of the model vector
space with the orientation of the frame's base point. -/
theorem exists_basis_modelVec (p : OrientedFrameBundle o) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, b.orientation = o.toFun p.1.1 ∧
      ∀ i, modelVec p i = b i := by
  obtain ⟨b, hb, hv⟩ := p.2
  refine ⟨b, hb, fun i => ?_⟩
  change (p.1.2 i).2 = b i
  rw [hv i]

/-- The vectors of the frames of a rotation loop over a model space. -/
theorem modelVec_rotationLoop (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ E)) (h : i ≠ j)
    (z : Circle) (k : Fin (finrank ℝ E)) :
    modelVec (rotationLoop p i j h z) k =
      if k = i then (z : ℂ).re • modelVec p i + (z : ℂ).im • modelVec p j
      else if k = j then -(z : ℂ).im • modelVec p i + (z : ℂ).re • modelVec p j
      else modelVec p k := rfl

/-- Over a model space the `i`-th vector of a frame depends continuously on the frame. -/
theorem continuous_modelVec (i : Fin (finrank ℝ E)) :
    Continuous fun p : OrientedFrameBundle o => modelVec p i := by
  have h1 : Continuous fun p : OrientedFrameBundle o => p.1.2 i :=
    (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
  have h2 : Continuous fun p : OrientedFrameBundle o =>
      (tangentBundleModelSpaceHomeomorph I (p.1.2 i)).2 :=
    continuous_snd.comp ((tangentBundleModelSpaceHomeomorph I).continuous.comp h1)
  exact h2

end ModelSpace

section Plane

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  (o : Orientation I H)

/-- The plane has dimension two. -/
theorem finrank_plane : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin

/-- The direction of the first vector of a frame of a model space of dimension two, as a point
of the unit circle: the plane is identified with the complex numbers by `(a, b) ↦ a + b i`. -/
def firstDirection : C(OrientedFrameBundle o, Circle) :=
  Circle.unitDirection
    ⟨fun p => Complex.orthonormalBasisOneI.repr.symm
      (modelVec p (Fin.cast finrank_plane.symm 0)),
      Complex.orthonormalBasisOneI.repr.symm.continuous.comp (continuous_modelVec _)⟩
    (fun p => by
      change Complex.orthonormalBasisOneI.repr.symm
        (modelVec p (Fin.cast finrank_plane.symm 0)) ≠ 0
      rw [Ne, LinearIsometryEquiv.map_eq_zero_iff]
      exact modelVec_ne_zero p _)

/-- Two frames with the same first direction have first vectors that are positive multiples of
each other. -/
theorem exists_pos_smul_of_firstDirection_eq {p q : OrientedFrameBundle o}
    (h : firstDirection o p = firstDirection o q) :
    ∃ c : ℝ, 0 < c ∧ modelVec p (Fin.cast finrank_plane.symm 0) =
      c • modelVec q (Fin.cast finrank_plane.symm 0) := by
  set v : EuclideanSpace ℝ (Fin 2) := modelVec p (Fin.cast finrank_plane.symm 0) with hv
  set w : EuclideanSpace ℝ (Fin 2) := modelVec q (Fin.cast finrank_plane.symm 0) with hw
  have hv0 : v ≠ 0 := modelVec_ne_zero p _
  have hw0 : w ≠ 0 := modelVec_ne_zero q _
  have h1 : (Complex.orthonormalBasisOneI.repr.symm v : ℂ) /
      ‖Complex.orthonormalBasisOneI.repr.symm v‖ =
      (Complex.orthonormalBasisOneI.repr.symm w : ℂ) /
        ‖Complex.orthonormalBasisOneI.repr.symm w‖ :=
    congrArg Subtype.val h
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h1
  have hnv : (0 : ℝ) < ‖v‖ := norm_pos_iff.2 hv0
  have hnw : (0 : ℝ) < ‖w‖ := norm_pos_iff.2 hw0
  refine ⟨‖v‖ / ‖w‖, div_pos hnv hnw, ?_⟩
  apply Complex.orthonormalBasisOneI.repr.symm.injective
  rw [map_smul]
  have hnv' : ((‖v‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hnv.ne'
  have hnw' : ((‖w‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hnw.ne'
  rw [div_eq_div_iff hnv' hnw'] at h1
  rw [Complex.real_smul, Complex.ofReal_div]
  field_simp
  linear_combination h1

/-- In the plane, one of two distinct indices of a frame is the first index. -/
theorem eq_or_eq_of_ne_plane {i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))} (h : i ≠ j) :
    Fin.cast finrank_plane.symm 0 = i ∨ Fin.cast finrank_plane.symm 0 = j := by
  have hi : i.val < 2 := lt_of_lt_of_eq i.isLt finrank_plane
  have hj : j.val < 2 := lt_of_lt_of_eq j.isLt finrank_plane
  have hne : i.val ≠ j.val := fun h' => h (Fin.ext h')
  rcases Nat.eq_zero_or_pos i.val with h0 | h0
  · exact Or.inl (Fin.ext (by simp [h0]))
  · exact Or.inr (Fin.ext (by simp; omega))

/-- Along a rotation loop of a frame of a model space of dimension two, the direction of the
first vector takes every value once. -/
theorem injective_firstDirection_comp_rotationLoop (p : OrientedFrameBundle o)
    (i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) (h : i ≠ j) :
    Function.Injective ((firstDirection o).comp (rotationLoop p i j h)) := by
  intro z z' hzz
  obtain ⟨c, hc, hcz⟩ := exists_pos_smul_of_firstDirection_eq o hzz
  obtain ⟨b, -, hb⟩ := exists_basis_modelVec p
  rw [modelVec_rotationLoop, modelVec_rotationLoop, hb i, hb j] at hcz
  have hij : b.repr (b i) j = 0 := by rw [b.repr_self, Finsupp.single_apply, if_neg h]
  have hji : b.repr (b j) i = 0 := by
    rw [b.repr_self, Finsupp.single_apply, if_neg (Ne.symm h)]
  have hii : b.repr (b i) i = 1 := by rw [b.repr_self, Finsupp.single_apply, if_pos rfl]
  have hjj : b.repr (b j) j = 1 := by rw [b.repr_self, Finsupp.single_apply, if_pos rfl]
  have hz : Complex.normSq (z : ℂ) = 1 := Circle.normSq_coe z
  have hz' : Complex.normSq (z' : ℂ) = 1 := Circle.normSq_coe z'
  rw [Complex.normSq_apply] at hz hz'
  have key : (z : ℂ).re = c * (z' : ℂ).re ∧ (z : ℂ).im = c * (z' : ℂ).im := by
    rcases eq_or_eq_of_ne_plane h with h0 | h0
    · rw [h0, if_pos rfl, if_pos rfl] at hcz
      have e1 := congrArg (fun v => b.repr v i) hcz
      have e2 := congrArg (fun v => b.repr v j) hcz
      simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hii, hij,
        hji, hjj, mul_one, mul_zero, add_zero, zero_add] at e1 e2
      exact ⟨e1, e2⟩
    · have hne : j ≠ i := Ne.symm h
      rw [h0, if_neg hne, if_pos rfl, if_neg hne, if_pos rfl] at hcz
      have e1 := congrArg (fun v => b.repr v i) hcz
      have e2 := congrArg (fun v => b.repr v j) hcz
      simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hii, hij,
        hji, hjj, mul_one, mul_zero, add_zero, zero_add] at e1 e2
      exact ⟨e2, by linarith⟩
  have hc1 : c = 1 := by
    have : c ^ 2 = 1 := by
      rw [key.1, key.2] at hz
      nlinarith
    nlinarith
  rw [hc1, one_mul, one_mul] at key
  exact Circle.ext (Complex.ext key.1 key.2)

/-- The homomorphism from the fundamental group of the frame bundle of a model space of
dimension two to `{1, -1}` that sends a loop of frames to `-1` to the power of the winding number
of the direction of the first vector. -/
def planeSpinHom (p₀ : OrientedFrameBundle o) :
    FundamentalGroup (OrientedFrameBundle o) p₀ →* ℤˣ :=
  (zpowersHom ℤˣ (-1)).comp
    ((Circle.fundamentalGroupEquiv (firstDirection o p₀)).toMonoidHom.comp
      (FundamentalGroup.map (firstDirection o) p₀))

/-- The parity of the winding number of the first vector is a spin class: along a rotation loop
the first vector turns once around. -/
theorem isSpinClass_planeSpinHom (p₀ : OrientedFrameBundle o) :
    IsSpinClass (planeSpinHom o p₀) := by
  intro p i j h g hg
  have h1 := (Circle.representsLoop_iff _ _).1 (hg.map (firstDirection o))
  have h2 : planeSpinHom o p₀ g = (-1 : ℤˣ) ^
      Circle.degree ((firstDirection o).comp (rotationLoop p i j h)) := by
    change zpowersHom ℤˣ (-1) (Circle.fundamentalGroupEquiv (firstDirection o p₀)
      (FundamentalGroup.map (firstDirection o) p₀ g)) = _
    rw [h1]
    rfl
  rw [h2]
  rcases Circle.degree_eq_one_or_neg_one_of_injective _
    (injective_firstDirection_comp_rotationLoop o p i j h) with h3 | h3
  · rw [h3, zpow_one]
  · rw [h3, zpow_neg_one]
    rfl

/-- The spin structure of a model space of dimension two given by the parity of the winding
number of the first vector of a frame. -/
def planeSpin [ConnectedSpace H] (p₀ : OrientedFrameBundle o) : SpinStructureB o p₀ :=
  ⟨planeSpinHom o p₀, isSpinClass_planeSpinHom o p₀⟩

end Plane

end OrientedFrameBundle

/-- Euclidean space has a positively oriented frame: the standard basis at the origin. -/
theorem nonempty_orientedFrameBundle_euclidean (n : ℕ) :
    Nonempty (OrientedFrameBundle (Orientation.euclidean n)) :=
  ⟨⟨(0, fun k => ⟨0, (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm) k⟩),
    ⟨(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm),
      orientation_basisFun_reindex n 0, fun _ => rfl⟩⟩⟩

namespace HalfPlane

/-- The linear map `x ↦ (0, s x)` from the line to the plane. -/
def edgeLinear (s : ℝ) : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 1)).smulRight (EuclideanSpace.single (1 : Fin 2) s)

/-- The first coordinate of `(0, s x)`. -/
theorem edgeLinear_apply_zero (s : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : edgeLinear s x 0 = 0 := by
  simp [edgeLinear]

/-- The second coordinate of `(0, s x)`. -/
theorem edgeLinear_apply_one (s : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    edgeLinear s x 1 = s * x 0 := by
  simp [edgeLinear, mul_comm]

/-- The edge of the closed half-plane `{y | 0 ≤ y 0}`, run at speed `s`: the map `x ↦ (0, s x)`
from the line to the half-plane. -/
def edge (s : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanHalfSpace 2 :=
  ⟨edgeLinear s x, by rw [edgeLinear_apply_zero]⟩

/-- The point `edge s x` of the half-plane is the point `(0, s x)` of the plane. -/
theorem coe_edge (s : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : (edge s x).1 = edgeLinear s x := rfl

/-- The edge map is continuous. -/
theorem continuous_edge (s : ℝ) : Continuous (edge s) :=
  Continuous.subtype_mk (edgeLinear s).continuous _

/-- For `s ≠ 0` the edge map is a topological embedding. -/
theorem isEmbedding_edge {s : ℝ} (hs : s ≠ 0) : Topology.IsEmbedding (edge s) := by
  refine Function.LeftInverse.isEmbedding
    (f := fun y : EuclideanHalfSpace 2 => EuclideanSpace.single (0 : Fin 1) (y.1 1 / s)) ?_ ?_
    (continuous_edge s)
  · intro x
    ext i
    fin_cases i
    simp [coe_edge, edgeLinear_apply_one, hs]
  · have h : Continuous fun y : EuclideanHalfSpace 2 => y.1 1 / s :=
      (((EuclideanSpace.proj (1 : Fin 2)).continuous).comp continuous_subtype_val).div_const s
    have h2 : Continuous fun y : EuclideanHalfSpace 2 =>
        (y.1 1 / s) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := h.smul continuous_const
    refine h2.congr fun y => ?_
    ext i
    fin_cases i
    simp

/-- For `s ≠ 0` the image of the edge map is the set of points of the half-plane with first
coordinate zero. -/
theorem range_edge {s : ℝ} (hs : s ≠ 0) :
    range (edge s) = {y : EuclideanHalfSpace 2 | y.1 0 = 0} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact edgeLinear_apply_zero s x
  · intro hy
    refine ⟨EuclideanSpace.single (0 : Fin 1) (y.1 1 / s), ?_⟩
    apply Subtype.ext
    ext i
    fin_cases i
    · simpa [coe_edge, edgeLinear_apply_zero] using hy.symm
    · simp [coe_edge, edgeLinear_apply_one]
      field_simp

/-- For `s ≠ 0` the image of the edge map is the boundary of the half-plane. -/
theorem range_edge_eq_boundary {s : ℝ} (hs : s ≠ 0) :
    range (edge s) = (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [range_edge hs]
  ext y
  change _ ↔ (𝓡∂ 2).IsBoundaryPoint y
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  simp only [mfld_simps]
  exact eq_comm

/-- The edge map is smooth. -/
theorem contMDiff_edge (s : ℝ) : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (edge s) := by
  have h1 : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (edgeLinear s) :=
    (edgeLinear s).contDiff.contMDiff
  have h2 : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ ((𝓡∂ 2).symm ∘ edgeLinear s) :=
    (ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ 2) (n := ∞)).comp_contMDiff h1
      fun x => ⟨edge s x, rfl⟩
  refine h2.congr fun x => ?_
  change edge s x = (𝓡∂ 2).symm ((𝓡∂ 2) (edge s x))
  rw [ModelWithCorners.left_inv]

/-- The differential of the edge map is `v ↦ (0, s v)`. -/
theorem mfderiv_edge (s : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (v : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡 1) (𝓡∂ 2) (edge s) x v = edgeLinear s v := by
  have hd : MDifferentiableAt (𝓡 1) (𝓡∂ 2) (edge s) x :=
    ((contMDiff_edge s).mdifferentiable (by norm_num)) x
  rw [hd.mfderiv]
  have h : writtenInExtChartAt (𝓡 1) (𝓡∂ 2) x (edge s) = edgeLinear s := by
    funext y
    simp [writtenInExtChartAt, chartAt_self_eq, coe_edge]
  rw [h]
  simp
  rfl

/-- The line has dimension one. -/
theorem finrank_line : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin

/-- The orientation of the closed half-plane given by the standard basis of the plane. -/
def orientation : Orientation (𝓡∂ 2) (EuclideanHalfSpace 2) :=
  Orientation.ofModel (𝓡∂ 2) ((Orientation.euclidean 2).toFun 0)

open OrientedFrameBundle

/-- The vector of a positively oriented frame of the line has positive coordinate. -/
theorem modelVec_line_pos (p : OrientedFrameBundle (Orientation.euclidean 1)) :
    0 < modelVec p (Fin.cast finrank_line.symm 0) 0 := by
  obtain ⟨b, hb, hv⟩ := exists_basis_modelVec p
  rw [hv]
  have h := (orientation_eq_euclidean_iff b p.1.1).1 hb
  rw [Matrix.det_fin_one] at h
  exact h

/-- The vectors of the frame of the half-plane made of the outward vector `(-1, 0)` and the
vector `(0, -c)` along the edge. -/
def frameVec (c : ℝ) (k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :
    EuclideanSpace ℝ (Fin 2) :=
  if k = Fin.cast finrank_plane.symm 0 then -EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  else -EuclideanSpace.single (1 : Fin 2) c

/-- The linear automorphism `(a, b) ↦ (-a, -c b)` of the plane, for `c ≠ 0`. -/
def stretch (c : ℝ) (hc : c ≠ 0) : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun y := -EuclideanSpace.single (0 : Fin 2) (y 0) - EuclideanSpace.single (1 : Fin 2) (c * y 1)
  invFun y :=
    -EuclideanSpace.single (0 : Fin 2) (y 0) - EuclideanSpace.single (1 : Fin 2) (y 1 / c)
  map_add' y z := by
    ext i
    fin_cases i
    · simp
      ring
    · simp
      ring
  map_smul' a y := by
    ext i
    fin_cases i
    · simp
    · simp
      ring
  left_inv y := by
    ext i
    fin_cases i
    · simp
    · simp
      field_simp
  right_inv y := by
    ext i
    fin_cases i
    · simp
    · simp
      field_simp

/-- The image of the standard basis of the plane under `(a, b) ↦ (-a, -c b)` is the frame
`((-1, 0), (0, -c))`. -/
theorem stretch_basis (c : ℝ) (hc : c ≠ 0) (k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :
    stretch c hc ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
      (finCongr finrank_plane.symm) k) = frameVec c k := by
  have hk : k.val < 2 := lt_of_lt_of_eq k.isLt finrank_plane
  unfold frameVec
  split_ifs with h
  · subst h
    ext i
    fin_cases i <;> simp [stretch]
  · have h1 : k = Fin.cast finrank_plane.symm 1 := by
      apply Fin.ext
      have h' : k.val ≠ 0 := fun h0 => h (Fin.ext (by simp [h0]))
      simp
      omega
    subst h1
    ext i
    fin_cases i <;> simp [stretch]

/-- For `c > 0` the vectors `(-1, 0)` and `(0, -c)` form a basis of the plane with the standard
orientation. -/
theorem exists_basis_frameVec {c : ℝ} (hc : 0 < c) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)),
      b.orientation = (Orientation.euclidean 2).toFun 0 ∧ ∀ k, b k = frameVec c k := by
  have hb : ∀ k, (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
      (finCongr finrank_plane.symm)).map (stretch c hc.ne')) k = frameVec c k := fun k => by
    rw [Basis.map_apply, stretch_basis]
  refine ⟨_, ?_, hb⟩
  refine (orientation_eq_euclidean_iff _ 0).2 ?_
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, hb]
  simp [frameVec, hc]

/-- For `c > 0` the vectors `(-1, 0)` and `(0, -c)` form a positively oriented frame of the
half-plane at every point. -/
theorem isOrientedFrame_frameVec (y : EuclideanHalfSpace 2) {c : ℝ} (hc : 0 < c) :
    IsOrientedFrame orientation
      (y, fun k => (⟨y, frameVec c k⟩ : TangentBundle (𝓡∂ 2) (EuclideanHalfSpace 2))) := by
  obtain ⟨b, hb, hk⟩ := exists_basis_frameVec hc
  exact ⟨b, hb, fun k => congrArg (Bundle.TotalSpace.mk y) (hk k).symm⟩

/-- The frame vectors `(-1, 0)` and `(0, -c)` depend continuously on `c`. -/
theorem continuous_frameVec (k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :
    Continuous fun c : ℝ => frameVec c k := by
  unfold frameVec
  split_ifs
  · exact continuous_const
  · have h : Continuous fun c : ℝ => c • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
      continuous_id.smul continuous_const
    refine (h.neg).congr fun c => ?_
    ext i
    fin_cases i <;> simp

/-- The map from the frame bundle of the line to the frame bundle of the closed half-plane that
puts the outward vector `(-1, 0)` in front of the image of a frame under the differential of the
edge map: the frame `(v)` at `x` goes to the frame `((-1, 0), (0, -v))` at `(0, -x)`. -/
def edgeFrame :
    C(OrientedFrameBundle (Orientation.euclidean 1), OrientedFrameBundle orientation) where
  toFun p := ⟨(edge (-1) p.1.1, fun k =>
      ⟨edge (-1) p.1.1, frameVec (modelVec p (Fin.cast finrank_line.symm 0) 0) k⟩),
    isOrientedFrame_frameVec _ (modelVec_line_pos p)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine ((continuous_edge (-1)).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_pi fun k => ?_)
    have hc : Continuous fun p : OrientedFrameBundle (Orientation.euclidean 1) =>
        modelVec p (Fin.cast finrank_line.symm 0) 0 :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp (continuous_modelVec _)
    have h : Continuous fun p : OrientedFrameBundle (Orientation.euclidean 1) =>
        (tangentBundleModelSpaceHomeomorph (𝓡∂ 2)).symm
          (edge (-1) p.1.1, frameVec (modelVec p (Fin.cast finrank_line.symm 0) 0) k) :=
      (tangentBundleModelSpaceHomeomorph (𝓡∂ 2)).symm.continuous.comp
        (((continuous_edge (-1)).comp (continuous_fst.comp continuous_subtype_val)).prodMk
          ((continuous_frameVec k).comp hc))
    exact h

/-- The frame `edgeFrame p` is based at the image of the base point of `p`. -/
theorem edgeFrame_base (p : OrientedFrameBundle (Orientation.euclidean 1)) :
    (edgeFrame p).1.1 = edge (-1) p.1.1 := rfl

/-- The first vector of the frame `edgeFrame p` is `(-1, 0)`. -/
theorem modelVec_edgeFrame_zero (p : OrientedFrameBundle (Orientation.euclidean 1))
    {k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))} (hk : k.val = 0) :
    modelVec (edgeFrame p) k = -EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  have h : k = Fin.cast finrank_plane.symm 0 := Fin.ext (by simp [hk])
  subst h
  have h1 : modelVec (edgeFrame p) (Fin.cast finrank_plane.symm 0) =
      frameVec (modelVec p (Fin.cast finrank_line.symm 0) 0) (Fin.cast finrank_plane.symm 0) :=
    rfl
  rw [h1, frameVec, if_pos rfl]

/-- The second vector of the frame `edgeFrame p` is `(0, -c)`, with `c` the coordinate of the
vector of `p`. -/
theorem modelVec_edgeFrame_one (p : OrientedFrameBundle (Orientation.euclidean 1))
    {k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))} (hk : k.val = 1) :
    modelVec (edgeFrame p) k =
      -EuclideanSpace.single (1 : Fin 2) (modelVec p (Fin.cast finrank_line.symm 0) 0) := by
  have hk' : k ≠ Fin.cast finrank_plane.symm 0 := fun h => by
    rw [h] at hk
    simp at hk
  have h1 : modelVec (edgeFrame p) k =
      frameVec (modelVec p (Fin.cast finrank_line.symm 0) 0) k := rfl
  rw [h1, frameVec, if_neg hk']

/-- The second vector of the frame `edgeFrame p` is the image of the vector of `p` under the
differential of the edge map. -/
theorem edgeFrame_one (p : OrientedFrameBundle (Orientation.euclidean 1))
    {k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))} (hk : k.val = 1)
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) :
    (edgeFrame p).1.2 k = ⟨edge (-1) p.1.1, mfderiv (𝓡 1) (𝓡∂ 2) (edge (-1)) p.1.1 (vec p i)⟩ := by
  have hi : i = Fin.cast finrank_line.symm 0 := by
    apply Fin.ext
    have := lt_of_lt_of_eq i.isLt finrank_line
    simp
    omega
  subst hi
  have hk' : k ≠ Fin.cast finrank_plane.symm 0 := fun h => by
    rw [h] at hk
    simp at hk
  change (⟨edge (-1) p.1.1, frameVec _ k⟩ : TangentBundle (𝓡∂ 2) (EuclideanHalfSpace 2)) = _
  refine congrArg (Bundle.TotalSpace.mk (edge (-1) p.1.1)) ?_
  rw [frameVec, if_neg hk']
  have h2 : mfderiv (𝓡 1) (𝓡∂ 2) (edge (-1)) p.1.1 (vec p (Fin.cast finrank_line.symm 0)) =
      edgeLinear (-1) (modelVec p (Fin.cast finrank_line.symm 0)) := mfderiv_edge _ _ _
  have h3 : (-EuclideanSpace.single (1 : Fin 2) (modelVec p (Fin.cast finrank_line.symm 0) 0) :
      EuclideanSpace ℝ (Fin 2)) =
        edgeLinear (-1) (modelVec p (Fin.cast finrank_line.symm 0)) := by
    ext a
    fin_cases a
    · simp [edgeLinear_apply_zero]
    · simp [edgeLinear_apply_one]
  exact h3.trans h2.symm

/-- The spin structure of the line pulled back from a spin structure of the closed half-plane
along the map of frame bundles `edgeFrame`.  In dimension one every homomorphism from the
fundamental group of the frame bundle to `{1, -1}` is a spin structure. -/
def lineSpin (p₀ : OrientedFrameBundle (Orientation.euclidean 1))
    (τ : SpinStructureB orientation (edgeFrame p₀)) :
    SpinStructureB (Orientation.euclidean 1) p₀ :=
  ⟨τ.1.comp (FundamentalGroup.map edgeFrame p₀), fun p i j h => by
    exfalso
    apply h
    apply Fin.ext
    have hi := lt_of_lt_of_eq i.isLt finrank_line
    have hj := lt_of_lt_of_eq j.isLt finrank_line
    omega⟩

end HalfPlane

end Manifold
