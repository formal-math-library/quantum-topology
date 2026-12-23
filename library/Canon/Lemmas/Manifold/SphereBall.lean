/-
Two ball charts of the unit sphere that are matched by the inversion in the unit sphere.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Ball charts of the sphere

Let `v` be a point of the unit sphere of an inner product space `E` of dimension `n + 1`.  The
inverse stereographic projections from `v` and from `-v`, suitably normalised, are two smooth
open embeddings of `ℝⁿ` in the sphere,

* `Manifold.sphereBall v`, centred at `-v`, with image the complement of `v`, and
* `Manifold.sphereBall' v`, centred at `v`, with image the complement of `-v`,

and `Manifold.sphereBall_eq_sphereBall'_inversion` says that their transition map is the
inversion `x ↦ x / ‖x‖²` in the unit sphere of `ℝⁿ`.  So the sphere is the union of two copies
of `ℝⁿ` glued along the punctured spaces by the inversion.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Metric Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- The linear isometry to Euclidean space used by Mathlib's chart of the sphere with pole
`v`. -/
def stereoIso (v : sphere (0 : E) 1) : (ℝ ∙ (v : E))ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere v)).repr

theorem norm_stereoIso_symm (v : sphere (0 : E) 1) (x : EuclideanSpace ℝ (Fin n)) :
    ‖((stereoIso v).symm x : E)‖ = ‖x‖ := by
  rw [← (stereoIso v).symm.norm_map x]
  rfl

/-- The inverse of Mathlib's chart of the sphere with pole `v`, as a vector of the ambient
space. -/
theorem stereographic'_symm_coe (v : sphere (0 : E) 1) (x : EuclideanSpace ℝ (Fin n)) :
    ((stereographic' n v).symm x : E) =
      (‖x‖ ^ 2 + 4)⁻¹ • ((4 : ℝ) • ((stereoIso v).symm x : E) + (‖x‖ ^ 2 - 4) • (v : E)) := by
  rw [stereographic'_symm_apply]
  have h := norm_stereoIso_symm v x
  simp only [stereoIso] at h
  simp only [h, smul_add]
  rfl

theorem orthogonal_span_neg (v : sphere (0 : E) 1) :
    (ℝ ∙ (v : E))ᗮ = (ℝ ∙ ((-v : sphere (0 : E) 1) : E))ᗮ := by
  rw [coe_neg_sphere, ← Set.neg_singleton, Submodule.span_neg]

/-- The linear isometry of Euclidean space relating Mathlib's charts of the sphere with opposite
poles `v` and `-v`. -/
def stereoTwist (v : sphere (0 : E) 1) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (stereoIso v).symm.trans
    ((LinearIsometryEquiv.ofEq _ _ (orthogonal_span_neg v)).trans (stereoIso (-v)))

theorem stereoIso_neg_symm_stereoTwist (v : sphere (0 : E) 1) (x : EuclideanSpace ℝ (Fin n)) :
    ((stereoIso (-v)).symm (stereoTwist v x) : E) = ((stereoIso v).symm x : E) := by
  unfold stereoTwist
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- Two combinations of two vectors with proportional coefficients are equal. -/
theorem smul_comb_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {a b c a' b' c' : ℝ} (u w : V)
    (hb : a * b = a' * b') (hc : a * c = a' * c') :
    a • (b • u + c • w) = a' • (b' • u + c' • w) := by
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, hb, hc]

/-- The ball chart of the sphere around `-v`: the inverse of the stereographic projection from
`v`, rescaled so that the unit sphere of Euclidean space goes to the equator. -/
def sphereBall (v : sphere (0 : E) 1) (x : EuclideanSpace ℝ (Fin n)) : sphere (0 : E) 1 :=
  (stereographic' n v).symm ((2 : ℝ) • x)

/-- The ball chart of the sphere around `v` that is glued to `sphereBall v` by the inversion. -/
def sphereBall' (v : sphere (0 : E) 1) (x : EuclideanSpace ℝ (Fin n)) : sphere (0 : E) 1 :=
  (stereographic' n (-v)).symm ((2 : ℝ) • stereoTwist v x)

/-- The ball chart around `-v` in coordinates: `x ↦ (2 x + (‖x‖² - 1) v) / (‖x‖² + 1)`, the
vector `x` being placed in the hyperplane orthogonal to `v`. -/
theorem sphereBall_coe (v : sphere (0 : E) 1) (x : EuclideanSpace ℝ (Fin n)) :
    (sphereBall v x : E) =
      (‖x‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • ((stereoIso v).symm x : E) + (‖x‖ ^ 2 - 1) • (v : E)) := by
  rw [sphereBall, stereographic'_symm_coe, norm_smul, map_smul, Submodule.coe_smul, smul_smul]
  have h : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  apply smul_comb_eq
  · simp only [Real.norm_ofNat]; field_simp; ring
  · simp only [Real.norm_ofNat]; field_simp; ring

/-- The ball chart around `v` in coordinates: `x ↦ (2 x + (1 - ‖x‖²) v) / (‖x‖² + 1)`. -/
theorem sphereBall'_coe (v : sphere (0 : E) 1) (x : EuclideanSpace ℝ (Fin n)) :
    (sphereBall' v x : E) =
      (‖x‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • ((stereoIso v).symm x : E) + (1 - ‖x‖ ^ 2) • (v : E)) := by
  rw [sphereBall', stereographic'_symm_coe, norm_smul, map_smul, Submodule.coe_smul,
    stereoIso_neg_symm_stereoTwist, LinearIsometryEquiv.norm_map, coe_neg_sphere, smul_smul,
    smul_neg, ← neg_smul]
  have h : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  apply smul_comb_eq
  · simp only [Real.norm_ofNat]; field_simp; ring
  · simp only [Real.norm_ofNat]; field_simp; ring

/-- The inversion in the unit sphere centred at the origin is `x ↦ x / ‖x‖²`. -/
theorem inversion_zero_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x : V) :
    EuclideanGeometry.inversion (0 : V) 1 x = (‖x‖ ^ 2)⁻¹ • x := by
  simp [EuclideanGeometry.inversion]

/-- The two ball charts of the sphere are glued by the inversion in the unit sphere. -/
theorem sphereBall_eq_sphereBall'_inversion (v : sphere (0 : E) 1) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) :
    sphereBall v x = sphereBall' v (EuclideanGeometry.inversion 0 1 x) := by
  apply Subtype.ext
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [sphereBall_coe, sphereBall'_coe, inversion_zero_one, norm_smul, map_smul,
    Submodule.coe_smul, smul_smul, norm_inv, norm_pow, norm_norm]
  have h : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  apply smul_comb_eq
  · field_simp
    ring
  · field_simp
    ring

theorem sphereBall_zero (v : sphere (0 : E) 1) :
    sphereBall v (0 : EuclideanSpace ℝ (Fin n)) = -v := by
  apply Subtype.ext
  rw [sphereBall_coe, coe_neg_sphere]
  simp

theorem sphereBall'_zero (v : sphere (0 : E) 1) :
    sphereBall' v (0 : EuclideanSpace ℝ (Fin n)) = v := by
  apply Subtype.ext
  rw [sphereBall'_coe]
  simp

section LocalDiffeo

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : WithTop ℕ∞}

/-- The inverse of a chart of the maximal atlas, as a partial diffeomorphism from the model space
to the manifold. -/
def partialDiffeomorphOfChartSymm (e : OpenPartialHomeomorph M H)
    (he : e ∈ IsManifold.maximalAtlas I k M) : PartialDiffeomorph I I H M k where
  toPartialEquiv := e.symm.toPartialEquiv
  open_source := e.open_target
  open_target := e.open_source
  contMDiffOn_toFun := contMDiffOn_symm_of_mem_maximalAtlas he
  contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas he

/-- The inverse of a chart of the maximal atlas is a local diffeomorphism at every point of the
target of the chart. -/
theorem isLocalDiffeomorphAt_chart_symm {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I k M) {y : H} (hy : y ∈ e.target) :
    IsLocalDiffeomorphAt I I k e.symm y :=
  (partialDiffeomorphOfChartSymm e he).isLocalDiffeomorphAt I I k hy

end LocalDiffeo

theorem stereographic'_mem_maximalAtlas (v : sphere (0 : E) 1) :
    stereographic' n v ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (sphere (0 : E) 1) :=
  IsManifold.subset_maximalAtlas ⟨v, rfl⟩

/-- The homothety of ratio two of Euclidean space, as a diffeomorphism. -/
def doubling (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin n))
    (Units.mk0 (2 : ℝ) two_ne_zero)).toDiffeomorph

theorem doubling_apply (x : EuclideanSpace ℝ (Fin n)) : doubling n x = (2 : ℝ) • x := rfl

/-- The ball chart around `-v` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_sphereBall (v : sphere (0 : E) 1) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (sphereBall (n := n) v) := by
  intro x
  have h1 : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (doubling n) x :=
    (doubling n).isLocalDiffeomorph x
  have h2 : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (stereographic' n v).symm (doubling n x) :=
    isLocalDiffeomorphAt_chart_symm (stereographic'_mem_maximalAtlas v) (by simp)
  exact IsLocalDiffeomorphAt.comp (𝓡 n) (sphere (0 : E) 1) h1 h2

/-- The ball chart around `v` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_sphereBall' (v : sphere (0 : E) 1) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (sphereBall' (n := n) v) := by
  have h0 : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞
      ((stereoTwist (n := n) v).toContinuousLinearEquiv.toDiffeomorph :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    (stereoTwist (n := n) v).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
  intro x
  exact IsLocalDiffeomorphAt.comp (𝓡 n) (sphere (0 : E) 1) (h0 x)
    (isLocalDiffeomorph_sphereBall (n := n) (-v)
      ((stereoTwist (n := n) v).toContinuousLinearEquiv.toDiffeomorph x))

theorem injective_sphereBall (v : sphere (0 : E) 1) :
    Function.Injective (sphereBall (n := n) v) := by
  intro x y h
  have h2 : (2 : ℝ) • x = (2 : ℝ) • y :=
    (stereographic' n v).symm.injOn (by simp) (by simp) h
  exact smul_right_injective _ (two_ne_zero' ℝ) h2

theorem injective_sphereBall' (v : sphere (0 : E) 1) :
    Function.Injective (sphereBall' (n := n) v) := by
  intro x y h
  have h2 : stereoTwist v x = stereoTwist v y := injective_sphereBall (-v) h
  exact (stereoTwist v).injective h2

/-- The ball chart around `-v` covers the sphere except the point `v`. -/
theorem range_sphereBall (v : sphere (0 : E) 1) :
    Set.range (sphereBall (n := n) v) = {v}ᶜ := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    have := (stereographic' n v).map_target (x := (2 : ℝ) • x) (by simp)
    rwa [stereographic'_source] at this
  · intro hy
    have hy' : y ∈ (stereographic' n v).source := by rwa [stereographic'_source]
    refine ⟨(2 : ℝ)⁻¹ • stereographic' n v y, ?_⟩
    simp only [sphereBall]
    rw [smul_inv_smul₀ two_ne_zero, (stereographic' n v).left_inv hy']

/-- The ball chart around `v` covers the sphere except the point `-v`. -/
theorem range_sphereBall' (v : sphere (0 : E) 1) :
    Set.range (sphereBall' (n := n) v) = {-v}ᶜ := by
  rw [← range_sphereBall (n := n) (-v)]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨stereoTwist v x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(stereoTwist v).symm x, by simp [sphereBall', sphereBall]⟩

/-- The complements of the two centres cover the sphere. -/
theorem compl_sphereBall_zero_union (v : sphere (0 : E) 1) :
    ({sphereBall (n := n) v 0}ᶜ ∪ {sphereBall' (n := n) v 0}ᶜ : Set (sphere (0 : E) 1)) =
      Set.univ := by
  rw [sphereBall_zero, sphereBall'_zero]
  ext y
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  by_contra h
  rw [not_or, not_not, not_not] at h
  exact ne_neg_of_mem_unit_sphere ℝ v (h.2.symm.trans h.1)

/-- The complements of the two centres meet in the image of the punctured ball. -/
theorem compl_sphereBall_zero_inter (v : sphere (0 : E) 1) :
    ({sphereBall (n := n) v 0}ᶜ ∩ {sphereBall' (n := n) v 0}ᶜ : Set (sphere (0 : E) 1)) =
      sphereBall (n := n) v '' {0}ᶜ := by
  rw [sphereBall_zero, sphereBall'_zero]
  ext y
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    have hy : y ∈ Set.range (sphereBall (n := n) v) := by
      rw [range_sphereBall]
      exact h2
    obtain ⟨x, rfl⟩ := hy
    refine ⟨x, ?_, rfl⟩
    rintro rfl
    exact h1 (sphereBall_zero v)
  · rintro ⟨x, hx, rfl⟩
    constructor
    · intro h
      rw [← sphereBall_zero (n := n) v] at h
      exact hx (injective_sphereBall v h)
    · have : sphereBall (n := n) v x ∈ Set.range (sphereBall (n := n) v) := ⟨x, rfl⟩
      rw [range_sphereBall] at this
      exact this

/-- The complement of a point of the sphere is connected: it is the image of a ball chart. -/
theorem isConnected_compl_singleton_sphere (m : ℕ) [Fact (finrank ℝ E = m + 1)]
    (v : sphere (0 : E) 1) : IsConnected ({v}ᶜ : Set (sphere (0 : E) 1)) := by
  rw [← range_sphereBall (n := m) v]
  exact isConnected_range (isLocalDiffeomorph_sphereBall (n := m) v).contMDiff.continuous

end Manifold
