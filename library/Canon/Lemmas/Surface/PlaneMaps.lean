/-
Maps of the plane and of the closed half-plane that preserve or reverse a constant orientation.
-/
import Canon.Manifold.Orientation
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.HalfLine
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.RingTheory.Complex
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Separation.Basic

/-!
# Maps of the plane and of the closed half-plane, and constant orientations

Material for testing notions on the simplest surfaces: the plane `ℂ` with its trivial model
`𝓘(ℝ, ℂ)` and the closed half-plane `EuclideanHalfSpace 2` with its model `𝓡∂ 2`, each with a
constant orientation `Manifold.Orientation.ofModel I w`.

## Points of an invariant discrete set do not move

* `Set.MapsTo.apply_eq_of_isDiscrete`: along a continuous family of self-maps of a space, with a
  preconnected space of parameters, each mapping a discrete set `P` into itself, the image of a
  point of `P` does not depend on the parameter.  This is why an isotopy through homeomorphisms
  preserving a finite set of marked points keeps each marked point fixed.

## Self-maps of a model space

A model space `H` of a model with corners `I` (a normed space, a half-space, a quadrant) is a
manifold over itself, and a self-map `f` of `H` is read through `I` as the map `I ∘ f ∘ I.symm`
between subsets of the model vector space `E`.

* `Manifold.mfderiv_modelSpace_eq_fderivWithin`: the differential of a differentiable `f` is the
  derivative of this reading within the range of `I`.
* `Manifold.mfderiv_modelSpace_of_eqOn`: if this reading agrees on the range of `I` with a map
  `g : E → E` differentiable at `I x`, then `f` is differentiable at `x` with differential the
  derivative of `g` at `I x`.
* `Manifold.Orientation.preserves_ofModel_iff_det_fderivWithin`: a differentiable `f` preserves
  a constant orientation of `H` exactly when the derivative of its reading within the range of
  `I` has positive determinant at every point.
* `Manifold.Orientation.preserves_ofModel_iff`: an `f` whose reading agrees with a
  differentiable `g` on the range of `I` preserves a constant orientation of `H` exactly when
  the derivative of `g` has positive determinant at every point of the range of `I`.

## The plane

* `Surface.Plane.contMDiff_prod_of_contDiff`: a smooth map on a product of normed spaces is
  smooth for the product model; this is how smooth families of maps are shown to be smooth
  isotopies.
* `Surface.Plane.preserves_iff`: a differentiable map of the plane preserves orientation exactly
  when its Jacobian determinant is positive everywhere.
* Translations `Homeomorph.addRight c` and half-turns `Homeomorph.subLeft c` are smooth with
  smooth inverse and preserve orientation; complex conjugation is smooth with smooth inverse
  and does not preserve orientation.
* `Surface.Plane.affine a b ha`: the map `z ↦ a * z + b`, smooth with smooth inverse, of
  Jacobian determinant `|a|²`.
* `Surface.Plane.rotation c t`: the rotations about `c / 2` joining the half-turn `z ↦ c - z` to
  the identity, a smooth family.
* `Surface.Plane.shear ℓ v hv f hf`: the shear `z ↦ z + f (ℓ z) • v` along a vector `v` in the
  kernel of a linear form `ℓ`, smooth with smooth inverse, of Jacobian determinant `1`.
* `Surface.Plane.exists_mem_apply_eq_of_shear_mem`: a group of homeomorphisms of the plane
  containing the shears carries any finite tuple of distinct points to any other.

## The closed half-space

The closed half-space `EuclideanHalfSpace n` (points of `EuclideanSpace ℝ (Fin n)` with first
coordinate `≥ 0`) is a manifold with boundary over itself, with model `𝓡∂ n`; the closed
half-plane is the case `n = 2`.  A homeomorphism `e` of Euclidean space which maps the half-space
onto itself restricts to the homeomorphism `Surface.HalfSpace.restrict e h` of the half-space.

* `Surface.HalfSpace.contMDiff_restrict`: the restriction of a smooth `e` is smooth.
* `Surface.HalfSpace.preserves_restrict_iff`: it preserves a constant orientation exactly when
  the Jacobian determinant of `e` is positive at every point of the half-space.
* `Surface.HalfSpace.mem_boundary_iff`: the boundary is the hyperplane where the first
  coordinate vanishes.
* `Surface.HalfSpace.shift v hv`: the translation by a vector `v` parallel to the boundary; it is
  smooth with smooth inverse and preserves orientation, and it moves every boundary point when
  `v ≠ 0`.
-/

open scoped Manifold Topology ContDiff
open Module Set

/-- Along a continuous family of self-maps each mapping the discrete set `P` into itself, with
a preconnected space of parameters, the image of a point of `P` is the same at all times. -/
theorem Set.MapsTo.apply_eq_of_isDiscrete {T X : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] [TopologicalSpace X] {P : Set X} (hP : IsDiscrete P) {F : T → X → X}
    (hc : Continuous fun p : T × X => F p.1 p.2) (hF : ∀ t, Set.MapsTo (F t) P P) {x : X}
    (hx : x ∈ P) (s t : T) : F s x = F t x := by
  have hγ : Continuous fun u : T => F u x := hc.comp (continuous_id.prodMk continuous_const)
  exact isPreconnected_univ.constant_of_mapsTo hP hγ.continuousOn (fun u _ => hF u hx)
    (Set.mem_univ s) (Set.mem_univ t)

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- Read through the model with corners, a self-map `f` of a model space `H` is `I ∘ f ∘ I.symm`
in the chart at any point. -/
theorem writtenInExtChartAt_modelSpace (f : H → H) (x : H) :
    writtenInExtChartAt I I x f = I ∘ f ∘ I.symm := by
  funext y
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
    OpenPartialHomeomorph.refl_partialEquiv,
    PartialEquiv.refl_trans,
    Function.comp_apply, ModelWithCorners.toPartialEquiv_coe,
    ModelWithCorners.toPartialEquiv_coe_symm]

/-- The differential of a differentiable self-map `f` of a model space `H` is the derivative,
within the range of the model with corners, of `f` read through the model. -/
theorem mfderiv_modelSpace_eq_fderivWithin {f : H → H} {x : H}
    (hf : MDifferentiableAt I I f x) :
    mfderiv I I f x = fderivWithin ℝ (I ∘ f ∘ I.symm) (range I) (I x) := by
  rw [hf.mfderiv, writtenInExtChartAt_modelSpace, extChartAt_self_apply ℝ]

/-- A self-map `f` of a model space `H` which, read through the model with corners, agrees on
the range of the model with a map `g` of the model vector space differentiable at `I x`, is
differentiable at `x`, and its differential there is the derivative of `g` at `I x`. -/
theorem mfderiv_modelSpace_of_eqOn {f : H → H} {g : E → E} {x : H} (hf : ContinuousAt f x)
    (hg : DifferentiableAt ℝ g (I x)) (h : ∀ y ∈ range I, I (f (I.symm y)) = g y) :
    MDifferentiableAt I I f x ∧ mfderiv I I f x = fderiv ℝ g (I x) := by
  have hmem : I x ∈ range I := mem_range_self x
  have hd : DifferentiableWithinAt ℝ (writtenInExtChartAt I I x f) (range I)
      (extChartAt I x x) := by
    rw [writtenInExtChartAt_modelSpace, extChartAt_self_apply ℝ]
    exact (hg.differentiableWithinAt).congr h (h _ hmem)
  have hmd : MDifferentiableAt I I f x := (mdifferentiableAt_iff f x).2 ⟨hf, hd⟩
  refine ⟨hmd, ?_⟩
  have h1 : fderivWithin ℝ (I ∘ f ∘ I.symm) (range I) (I x) = fderiv ℝ g (I x) :=
    (fderivWithin_congr h (h _ hmem)).trans (hg.fderivWithin (I.uniqueDiffOn _ hmem))
  exact (mfderiv_modelSpace_eq_fderivWithin hmd).trans h1

/-- A self-map `f` of a model space whose differential at each point `x` is `D x` preserves a
constant orientation of the model space exactly when every `D x` has positive determinant. -/
theorem Orientation.preserves_ofModel_iff_of_mfderiv_eq [FiniteDimensional ℝ E]
    (w : _root_.Orientation ℝ E (Fin (finrank ℝ E))) {f : H → H} {D : H → E →L[ℝ] E}
    (hD : ∀ x, mfderiv I I f x = D x) :
    (Orientation.ofModel I w).Preserves (Orientation.ofModel I w) f ↔
      ∀ x : H, 0 < LinearMap.det (D x : E →ₗ[ℝ] E) := by
  rw [Orientation.preserves_iff]
  refine forall_congr' fun x => ?_
  have hcard : Fintype.card (Fin (finrank ℝ E)) = finrank ℝ E := Fintype.card_fin _
  constructor
  · rintro ⟨A, hA, hAo⟩
    let A' : E ≃ₗ[ℝ] E := A
    have hA' : (A' : E →ₗ[ℝ] E) = (D x : E →ₗ[ℝ] E) := by
      ext v
      exact (hA v).trans (congrArg (fun L : E →L[ℝ] E => L v) (hD x))
    rw [← hA']
    exact (_root_.Orientation.map_eq_iff_det_pos w A' hcard).1 hAo
  · intro hpos
    have hu : IsUnit (LinearMap.det (D x : E →ₗ[ℝ] E)) := hpos.ne'.isUnit
    let A' : E ≃ₗ[ℝ] E := LinearMap.equivOfIsUnitDet hu
    refine ⟨A', fun v => ?_, ?_⟩
    · exact (LinearMap.equivOfIsUnitDet_apply hu v).trans
        (congrArg (fun L : E →L[ℝ] E => L v) (hD x)).symm
    · refine (_root_.Orientation.map_eq_iff_det_pos w A' hcard).2 ?_
      rw [LinearMap.coe_equivOfIsUnitDet]
      exact hpos

/-- For a self-map `f` of a model space which, read through the model with corners, agrees on
the range of the model with a differentiable map `g` of the model vector space: `f` preserves a
constant orientation of the model space exactly when the derivative of `g` has positive
determinant at every point of the range of the model. -/
theorem Orientation.preserves_ofModel_iff [FiniteDimensional ℝ E]
    (w : _root_.Orientation ℝ E (Fin (finrank ℝ E))) {f : H → H} {g : E → E}
    (hf : Continuous f) (hg : Differentiable ℝ g) (h : ∀ y ∈ range I, I (f (I.symm y)) = g y) :
    (Orientation.ofModel I w).Preserves (Orientation.ofModel I w) f ↔
      ∀ x : H, 0 < LinearMap.det (fderiv ℝ g (I x) : E →ₗ[ℝ] E) :=
  Orientation.preserves_ofModel_iff_of_mfderiv_eq w fun x =>
    (mfderiv_modelSpace_of_eqOn hf.continuousAt (hg (I x)) h).2

/-- A differentiable self-map `f` of a model space preserves a constant orientation of the model
space exactly when the derivative, within the range of the model with corners, of `f` read
through the model has positive determinant at every point. -/
theorem Orientation.preserves_ofModel_iff_det_fderivWithin [FiniteDimensional ℝ E]
    (w : _root_.Orientation ℝ E (Fin (finrank ℝ E))) {f : H → H} (hf : MDifferentiable I I f) :
    (Orientation.ofModel I w).Preserves (Orientation.ofModel I w) f ↔
      ∀ x : H, 0 < LinearMap.det
        (fderivWithin ℝ (I ∘ f ∘ I.symm) (range I) (I x) : E →ₗ[ℝ] E) :=
  Orientation.preserves_ofModel_iff_of_mfderiv_eq w fun x =>
    mfderiv_modelSpace_eq_fderivWithin (hf x)

end Manifold

namespace Surface.Plane

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A smooth map on a product of two normed spaces is smooth for the product of their models:
this is the form in which a smooth family of maps of a normed space is a smooth isotopy. -/
theorem contMDiff_prod_of_contDiff {f : E × F → G} (hf : ContDiff ℝ ∞ f) :
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, G) ∞ f := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact hf.contMDiff

end Smooth

variable (w : Orientation ℝ ℂ (Fin (finrank ℝ ℂ)))

/-- A differentiable map of the plane preserves a constant orientation of the plane exactly when
its derivative has positive determinant everywhere. -/
theorem preserves_iff {f : ℂ → ℂ} (hf : Differentiable ℝ f) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w).Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) f ↔
      ∀ z : ℂ, 0 < LinearMap.det (fderiv ℝ f z : ℂ →ₗ[ℝ] ℂ) :=
  Manifold.Orientation.preserves_ofModel_iff w hf.continuous hf fun _ _ => rfl

/-- Translations of the plane preserve orientation. -/
theorem preserves_add_const (c : ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w).Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w)
      (fun z : ℂ => z + c) := by
  rw [preserves_iff w (by fun_prop)]
  intro z
  have h : fderiv ℝ (fun z : ℂ => z + c) z = ContinuousLinearMap.id ℝ ℂ := by
    rw [fderiv_add_const]
    exact fderiv_fun_id
  rw [h]
  simp

/-- Half-turns of the plane, `z ↦ c - z`, preserve orientation. -/
theorem preserves_const_sub (c : ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w).Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w)
      (fun z : ℂ => c - z) := by
  rw [preserves_iff w (by fun_prop)]
  intro z
  have h : fderiv ℝ (fun z : ℂ => c - z) z = -ContinuousLinearMap.id ℝ ℂ := by
    rw [fderiv_const_sub]
    exact congrArg Neg.neg fderiv_fun_id
  rw [h]
  have h2 : ((-ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      (-1 : ℝ) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ) := by
    ext v
    all_goals simp
  rw [h2, LinearMap.det_smul, Complex.finrank_real_complex]
  simp

/-- Complex conjugation does not preserve any constant orientation of the plane. -/
theorem not_preserves_conj :
    ¬ (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) (fun z : ℂ => (starRingEnd ℂ) z) := by
  have hd : Differentiable ℝ (fun z : ℂ => (starRingEnd ℂ) z) := Complex.conjCLE.differentiable
  rw [preserves_iff w hd]
  intro h
  have h1 := h 0
  have h2 : fderiv ℝ (fun z : ℂ => (starRingEnd ℂ) z) 0 = (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
    Complex.conjCLE.fderiv
  rw [h2] at h1
  have h3 : ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      Complex.conjAe.toLinearEquiv.toLinearMap := by
    ext v
    all_goals simp
  rw [h3, Complex.det_conjAe] at h1
  norm_num at h1

/-- The plane has no boundary points. -/
theorem boundary_eq_empty : (𝓘(ℝ, ℂ)).boundary ℂ = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

section Translation

variable (c : ℂ)

/-- A translation of the plane is smooth. -/
theorem contMDiff_addRight : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Homeomorph.addRight c) := by
  rw [contMDiff_iff_contDiff, Homeomorph.coe_addRight]
  fun_prop

/-- The inverse of a translation of the plane is smooth. -/
theorem contMDiff_addRight_symm :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Homeomorph.addRight c).symm := by
  rw [Homeomorph.addRight_symm]
  exact contMDiff_addRight (-c)

/-- A translation of the plane preserves orientation. -/
theorem preserves_addRight :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w).Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w)
      (Homeomorph.addRight c) :=
  preserves_add_const w c

/-- The translations by `(1 - t) • c` form a smooth family, from the translation by `c` at time
`0` to the identity at time `1`. -/
theorem contMDiff_addRight_family :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × ℂ => Homeomorph.addRight ((1 - p.1) • c) p.2) := by
  refine contMDiff_prod_of_contDiff ?_
  simp only [Homeomorph.coe_addRight]
  fun_prop

end Translation

section HalfTurn

variable (c : ℂ)

/-- The half-turn `z ↦ c - z` is its own inverse. -/
theorem subLeft_symm : (Homeomorph.subLeft c).symm = Homeomorph.subLeft c := by
  ext z
  rw [Homeomorph.symm_apply_eq]
  simp

/-- A half-turn of the plane is smooth. -/
theorem contMDiff_subLeft : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Homeomorph.subLeft c) := by
  rw [contMDiff_iff_contDiff, Homeomorph.coe_subLeft]
  fun_prop

/-- The inverse of a half-turn of the plane is smooth. -/
theorem contMDiff_subLeft_symm :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Homeomorph.subLeft c).symm := by
  rw [subLeft_symm]
  exact contMDiff_subLeft c

/-- A half-turn of the plane preserves orientation. -/
theorem preserves_subLeft :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w).Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w)
      (Homeomorph.subLeft c) :=
  preserves_const_sub w c

/-- The half-turn about the midpoint of `p` and `q` exchanges `p` and `q`. -/
theorem subLeft_image_pair (p q : ℂ) : Homeomorph.subLeft (p + q) '' {p, q} = {p, q} := by
  rw [Set.image_pair, Homeomorph.coe_subLeft]
  simp [Set.pair_comm]

end HalfTurn

section Conj

/-- Complex conjugation is smooth. -/
theorem contMDiff_conj : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Complex.conjCLE.toHomeomorph :=
  contMDiff_iff_contDiff.2 Complex.conjCLE.contDiff

/-- The inverse of complex conjugation is smooth. -/
theorem contMDiff_conj_symm :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Complex.conjCLE.toHomeomorph.symm :=
  contMDiff_iff_contDiff.2 Complex.conjCLE.symm.contDiff

/-- Complex conjugation, as a homeomorphism, does not preserve any constant orientation. -/
theorem not_preserves_conjCLE :
    ¬ (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) Complex.conjCLE.toHomeomorph :=
  not_preserves_conj w

end Conj

section Affine

variable (a b : ℂ) (ha : a ≠ 0)

/-- The complex-affine homeomorphism `z ↦ a * z + b` of the plane, for `a ≠ 0`. -/
noncomputable def affine : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)

theorem affine_apply (z : ℂ) : affine a b ha z = a * z + b := rfl

/-- A complex-affine map of the plane is smooth. -/
theorem contDiff_affine : ContDiff ℝ ∞ (affine a b ha) := by
  have h : (affine a b ha : ℂ → ℂ) = fun z => a * z + b := rfl
  rw [h]
  fun_prop

/-- The inverse of a complex-affine map of the plane is smooth. -/
theorem contDiff_affine_symm : ContDiff ℝ ∞ (affine a b ha).symm := by
  have h : ((affine a b ha).symm : ℂ → ℂ) = fun z => a⁻¹ * (z + -b) := rfl
  rw [h]
  fun_prop

/-- The Jacobian determinant of `z ↦ a * z + b` is `|a|²`. -/
theorem det_fderiv_affine (z : ℂ) :
    LinearMap.det (fderiv ℝ (affine a b ha) z : ℂ →ₗ[ℝ] ℂ) = Complex.normSq a := by
  have h : (affine a b ha : ℂ → ℂ) = fun z => (ContinuousLinearMap.mul ℝ ℂ a) z + b := rfl
  rw [h, fderiv_add_const, ContinuousLinearMap.fderiv, ← Algebra.norm_complex_apply,
    Algebra.norm_apply]
  rfl

/-- A complex-affine map of the plane has positive Jacobian determinant. -/
theorem det_fderiv_affine_pos (z : ℂ) :
    0 < LinearMap.det (fderiv ℝ (affine a b ha) z : ℂ →ₗ[ℝ] ℂ) := by
  rw [det_fderiv_affine]
  exact Complex.normSq_pos.2 ha

end Affine

section Rotation

/-- The rotation of the plane about the point `c / 2` by the angle `π (1 - t)`, as a
homeomorphism: the half-turn `z ↦ c - z` at time `0`, the identity at time `1`. -/
noncomputable def rotation (c : ℂ) (t : ℝ) : ℂ ≃ₜ ℂ :=
  affine (Complex.exp ((Real.pi * (1 - t) : ℝ) * Complex.I))
    ((1 - Complex.exp ((Real.pi * (1 - t) : ℝ) * Complex.I)) * (c / 2)) (Complex.exp_ne_zero _)

theorem rotation_apply (c : ℂ) (t : ℝ) (z : ℂ) :
    rotation c t z = Complex.exp ((Real.pi * (1 - t) : ℝ) * Complex.I) * z +
      (1 - Complex.exp ((Real.pi * (1 - t) : ℝ) * Complex.I)) * (c / 2) := rfl

/-- At time `0` the rotation is the half-turn. -/
theorem rotation_zero (c : ℂ) : rotation c 0 = Homeomorph.subLeft c := by
  ext z
  rw [rotation_apply, Homeomorph.coe_subLeft]
  simp only [sub_zero, mul_one, Complex.exp_pi_mul_I]
  ring

/-- At time `1` the rotation is the identity. -/
theorem rotation_one (c : ℂ) : rotation c 1 = 1 := by
  ext z
  rw [rotation_apply]
  simp

/-- Each rotation is smooth. -/
theorem contDiff_rotation (c : ℂ) (t : ℝ) : ContDiff ℝ ∞ (rotation c t) :=
  contDiff_affine _ _ _

/-- The inverse of each rotation is smooth. -/
theorem contDiff_rotation_symm (c : ℂ) (t : ℝ) : ContDiff ℝ ∞ (rotation c t).symm :=
  contDiff_affine_symm _ _ _

/-- Each rotation has positive Jacobian determinant. -/
theorem det_fderiv_rotation_pos (c : ℂ) (t : ℝ) (z : ℂ) :
    0 < LinearMap.det (fderiv ℝ (rotation c t) z : ℂ →ₗ[ℝ] ℂ) :=
  det_fderiv_affine_pos _ _ _ z

/-- The rotations form a smooth family. -/
theorem contMDiff_rotation (c : ℂ) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × ℂ => rotation c p.1 p.2) := by
  refine contMDiff_prod_of_contDiff ?_
  simp only [rotation_apply]
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℂ => ((Real.pi * (1 - p.1) : ℝ) : ℂ) * Complex.I) := by
    have : ContDiff ℝ ∞ (fun p : ℝ × ℂ => Real.pi * (1 - p.1)) := by fun_prop
    exact (Complex.ofRealCLM.contDiff.comp this).mul contDiff_const
  have h2 : ContDiff ℝ ∞
      (fun p : ℝ × ℂ => Complex.exp (((Real.pi * (1 - p.1) : ℝ) : ℂ) * Complex.I)) :=
    h1.cexp
  exact (h2.mul contDiff_snd).add ((contDiff_const.sub h2).mul contDiff_const)

end Rotation

section Shear

variable (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) (hv : ℓ v = 0) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)

/-- The shear `z ↦ z + f (ℓ z) • v` of the plane along a vector `v` in the kernel of the linear
form `ℓ`, for a smooth function `f`, as a homeomorphism. -/
noncomputable def shear : ℂ ≃ₜ ℂ where
  toFun z := z + f (ℓ z) • v
  invFun z := z - f (ℓ z) • v
  left_inv z := by
    change z + f (ℓ z) • v - f (ℓ (z + f (ℓ z) • v)) • v = z
    rw [map_add, map_smul, hv, smul_zero, add_zero, add_sub_cancel_right]
  right_inv z := by
    change z - f (ℓ z) • v + f (ℓ (z - f (ℓ z) • v)) • v = z
    rw [map_sub, map_smul, hv, smul_zero, sub_zero, sub_add_cancel]
  continuous_toFun := continuous_id.add ((hf.continuous.comp ℓ.continuous).smul continuous_const)
  continuous_invFun := continuous_id.sub ((hf.continuous.comp ℓ.continuous).smul continuous_const)

theorem shear_apply (z : ℂ) : shear ℓ v hv f hf z = z + f (ℓ z) • v := rfl

/-- A shear of the plane is smooth. -/
theorem contDiff_shear : ContDiff ℝ ∞ (shear ℓ v hv f hf) :=
  contDiff_id.add ((hf.comp ℓ.contDiff).smul contDiff_const)

/-- The inverse of a shear of the plane is smooth. -/
theorem contDiff_shear_symm : ContDiff ℝ ∞ (shear ℓ v hv f hf).symm :=
  contDiff_id.sub ((hf.comp ℓ.contDiff).smul contDiff_const)

/-- The Jacobian determinant of a shear is `1`. -/
theorem det_fderiv_shear (z : ℂ) :
    LinearMap.det (fderiv ℝ (shear ℓ v hv f hf) z : ℂ →ₗ[ℝ] ℂ) = 1 := by
  have h1 : HasFDerivAt (fun z : ℂ => f (ℓ z) • v) ((deriv f (ℓ z) • ℓ).smulRight v) z :=
    (((hf.differentiable (by simp)).differentiableAt.hasDerivAt.comp_hasFDerivAt z
      ℓ.hasFDerivAt)).smul_const v
  have h2 : HasFDerivAt (shear ℓ v hv f hf)
      (ContinuousLinearMap.id ℝ ℂ + (deriv f (ℓ z) • ℓ).smulRight v) z :=
    (hasFDerivAt_id z).add h1
  have h3 : ((ContinuousLinearMap.id ℝ ℂ + (deriv f (ℓ z) • ℓ).smulRight v :
      ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      LinearMap.transvection ((deriv f (ℓ z) • ℓ : ℂ →L[ℝ] ℝ) : ℂ →ₗ[ℝ] ℝ) v :=
    LinearMap.ext fun x => by simp [LinearMap.transvection.apply]
  rw [h2.fderiv, h3, LinearMap.transvection.det]
  simp [hv]

/-- A subgroup of homeomorphisms of the plane which contains all shears acts transitively on
the tuples of distinct points, of any finite length.  Three shears carry a given tuple to a
standard one: the first makes the real parts distinct, the second moves the imaginary parts to
prescribed distinct values, the third moves the real parts to zero; the second and third are
given by interpolation polynomials. -/
theorem exists_mem_apply_eq_of_shear_mem {ι : Type*} [Finite ι] (G : Subgroup (ℂ ≃ₜ ℂ))
    (hG : ∀ (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) (hv : ℓ v = 0) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f),
      shear ℓ v hv f hf ∈ G)
    {p q : ι → ℂ} (hp : Function.Injective p) (hq : Function.Injective q) :
    ∃ h ∈ G, ∀ i, h (p i) = q i := by
  classical
  cases nonempty_fintype ι
  obtain ⟨k, hk⟩ : ∃ k : ι → ℝ, Function.Injective k :=
    ⟨fun i => ((Fintype.equivFin ι i : ℕ) : ℝ), fun i j hij =>
      (Fintype.equivFin ι).injective (Fin.ext (Nat.cast_injective hij))⟩
  have key : ∀ p : ι → ℂ, Function.Injective p →
      ∃ h ∈ G, ∀ i, h (p i) = ⟨0, k i⟩ := by
    intro p hp
    -- a shear along the real axis making the real parts distinct
    obtain ⟨c, hc⟩ : ∃ c : ℝ, Function.Injective fun i => (p i).re + c * (p i).im := by
      have hfin : (⋃ i, ⋃ j, {c : ℝ | i ≠ j ∧
          (p i).re + c * (p i).im = (p j).re + c * (p j).im}).Finite := by
        refine Set.finite_iUnion fun i => Set.finite_iUnion fun j => Set.Subsingleton.finite ?_
        rintro c ⟨hij, hc⟩ c' ⟨-, hc'⟩
        by_contra hcc
        have him : (p i).im = (p j).im := by
          have h : (c - c') * ((p i).im - (p j).im) = 0 := by linear_combination hc - hc'
          rcases mul_eq_zero.1 h with h | h
          · exact absurd (sub_eq_zero.1 h) hcc
          · exact sub_eq_zero.1 h
        have hre : (p i).re = (p j).re := by
          rw [him] at hc
          linarith
        exact hij (hp (Complex.ext hre him))
      obtain ⟨c, hc⟩ := hfin.infinite_compl.nonempty
      refine ⟨c, fun i j hij => ?_⟩
      by_contra hne
      exact hc (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, hne, hij⟩⟩)
    set x : ι → ℝ := fun i => (p i).re + c * (p i).im with hx
    -- interpolation polynomials
    set F : Polynomial ℝ :=
      Lagrange.interpolate Finset.univ x (fun i => k i - (p i).im) with hF
    set K : Polynomial ℝ := Lagrange.interpolate Finset.univ k (fun i => - x i) with hK
    have hFx : ∀ i, F.eval (x i) = k i - (p i).im := fun i =>
      Lagrange.eval_interpolate_at_node _ hc.injOn (Finset.mem_univ i)
    have hKk : ∀ i, K.eval (k i) = - x i := fun i =>
      Lagrange.eval_interpolate_at_node _ hk.injOn (Finset.mem_univ i)
    have hv1 : Complex.imCLM (1 : ℂ) = 0 := by simp
    have hv2 : Complex.reCLM Complex.I = 0 := by simp
    refine ⟨shear Complex.imCLM 1 hv1 _ (Polynomial.contDiff_aeval K ∞) *
      shear Complex.reCLM Complex.I hv2 _ (Polynomial.contDiff_aeval F ∞) *
      shear Complex.imCLM 1 hv1 (fun y => c * y) (by fun_prop),
      G.mul_mem (G.mul_mem (hG _ _ _ _ _) (hG _ _ _ _ _)) (hG _ _ _ _ _), fun i => ?_⟩
    have h1 : shear Complex.imCLM 1 hv1 (fun y => c * y) (by fun_prop) (p i) =
        ⟨x i, (p i).im⟩ := by
      apply Complex.ext <;> simp [shear_apply, hx]
    have h2 : shear Complex.reCLM Complex.I hv2 _ (Polynomial.contDiff_aeval F ∞)
        ⟨x i, (p i).im⟩ = ⟨x i, k i⟩ := by
      apply Complex.ext <;> simp [shear_apply, hFx]
    have h3 : shear Complex.imCLM 1 hv1 _ (Polynomial.contDiff_aeval K ∞) ⟨x i, k i⟩ =
        ⟨0, k i⟩ := by
      apply Complex.ext <;> simp [shear_apply, hKk]
    change shear Complex.imCLM 1 hv1 _ (Polynomial.contDiff_aeval K ∞)
      (shear Complex.reCLM Complex.I hv2 _ (Polynomial.contDiff_aeval F ∞)
        (shear Complex.imCLM 1 hv1 (fun y => c * y) (by fun_prop) (p i))) = _
    rw [h1, h2, h3]
  obtain ⟨h₁, h₁G, h₁p⟩ := key p hp
  obtain ⟨h₂, h₂G, h₂q⟩ := key q hq
  refine ⟨h₂⁻¹ * h₁, G.mul_mem (G.inv_mem h₂G) h₁G, fun i => ?_⟩
  change h₂.symm (h₁ (p i)) = q i
  rw [h₁p, ← h₂q, Homeomorph.symm_apply_apply]

end Shear

end Surface.Plane

namespace Surface.HalfSpace

variable {n : ℕ} [NeZero n]

/-- The boundary of the closed half-space is the hyperplane where the first coordinate
vanishes. -/
theorem mem_boundary_iff (x : EuclideanHalfSpace n) :
    x ∈ (𝓡∂ n).boundary (EuclideanHalfSpace n) ↔ x.1 0 = 0 := by
  rw [ModelWithCorners.boundary, mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
    frontier_range_modelWithCornersEuclideanHalfSpace, extChartAt_self_apply ℝ]
  exact eq_comm

variable (e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
  (h : ∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ y 0 ↔ 0 ≤ (e y) 0)

/-- The homeomorphism of the closed half-space induced by a homeomorphism `e` of Euclidean space
that maps the half-space onto itself. -/
def restrict : EuclideanHalfSpace n ≃ₜ EuclideanHalfSpace n :=
  e.subtype (p := fun y : EuclideanSpace ℝ (Fin n) => 0 ≤ y 0)
    (q := fun y : EuclideanSpace ℝ (Fin n) => 0 ≤ y 0) h

@[simp]
theorem restrict_apply_val (x : EuclideanHalfSpace n) : (restrict e h x).1 = e x.1 := rfl

@[simp]
theorem restrict_symm_apply_val (x : EuclideanHalfSpace n) :
    ((restrict e h).symm x).1 = e.symm x.1 := rfl

/-- Read through the model `𝓡∂ n`, the restriction of `e` to the half-space is `e`. -/
theorem model_restrict_symm {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ range (𝓡∂ n)) :
    (𝓡∂ n) (restrict e h ((𝓡∂ n).symm y)) = e y := by
  obtain ⟨x, rfl⟩ := hy
  rw [(𝓡∂ n).left_inv]
  rfl

/-- The restriction to the half-space of a smooth map of Euclidean space is smooth. -/
theorem contMDiff_restrict (he : ContDiff ℝ ∞ e) :
    ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (restrict e h) := by
  rw [Manifold.contMDiff_modelSpace_iff]
  exact he.contDiffOn.congr fun y hy => model_restrict_symm e h hy

/-- The restriction to the half-space of a differentiable homeomorphism `e` of Euclidean space
preserves a constant orientation exactly when the Jacobian determinant of `e` is positive at
every point of the half-space. -/
theorem preserves_restrict_iff (w : Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) (he : Differentiable ℝ e) :
    (Manifold.Orientation.ofModel (𝓡∂ n) w).Preserves (Manifold.Orientation.ofModel (𝓡∂ n) w)
        (restrict e h) ↔
      ∀ x : EuclideanHalfSpace n,
        0 < LinearMap.det (fderiv ℝ e x.1 :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :=
  Manifold.Orientation.preserves_ofModel_iff w (restrict e h).continuous he
    fun _ hy => model_restrict_symm e h hy

section Shift

variable (v : EuclideanSpace ℝ (Fin n)) (hv : v 0 = 0)

/-- The translation of the closed half-space by a vector `v` parallel to its boundary. -/
def shift : EuclideanHalfSpace n ≃ₜ EuclideanHalfSpace n :=
  restrict (Homeomorph.addRight v) fun y => by simp [hv]

@[simp]
theorem shift_apply_val (x : EuclideanHalfSpace n) : (shift v hv x).1 = x.1 + v := rfl

/-- A translation of the half-space along its boundary is smooth. -/
theorem contMDiff_shift : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (shift v hv) :=
  contMDiff_restrict _ _ (by rw [Homeomorph.coe_addRight]; fun_prop)

/-- The inverse of a translation of the half-space along its boundary is smooth. -/
theorem contMDiff_shift_symm : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (shift v hv).symm := by
  have h : ((shift v hv).symm : EuclideanHalfSpace n → EuclideanHalfSpace n) =
      shift (-v) (by simp [hv]) := by
    funext x
    apply Subtype.ext
    change (Homeomorph.addRight v).symm x.1 = x.1 + -v
    rw [Homeomorph.addRight_symm]
    rfl
  rw [h]
  exact contMDiff_shift _ _

/-- A translation of the half-space along its boundary preserves every constant orientation. -/
theorem preserves_shift (w : Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) :
    (Manifold.Orientation.ofModel (𝓡∂ n) w).Preserves (Manifold.Orientation.ofModel (𝓡∂ n) w)
      (shift v hv) := by
  have hd : Differentiable ℝ (Homeomorph.addRight v) := by
    rw [Homeomorph.coe_addRight]
    fun_prop
  refine (preserves_restrict_iff _ _ w hd).2 fun x => ?_
  have h : fderiv ℝ (Homeomorph.addRight v) x.1 =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [Homeomorph.coe_addRight, fderiv_add_const]
    exact fderiv_fun_id
  rw [h]
  simp

end Shift

end Surface.HalfSpace
