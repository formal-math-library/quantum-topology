/-
The standard surface of genus `g` as a smooth oriented surface.
-/
import Canon.Surface.Basic
import Canon.Lemmas.Surface.StandardModel
import Canon.Lemmas.Surface.StandardHole
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Manifold.RegularLevelSet
import Canon.Lemmas.Manifold.Orientation.Transverse
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The standard surface of genus `g` is a smooth oriented surface

The standard closed surface `Surface.standard g` of genus `g` is the zero set in `ℝ³` of the
polynomial `G (x, y, z) = z² - (1 - x² - y²) · ∏ᵢ ((x - cᵢ)² + y² - r²)`, whose derivative does
not vanish on it.  So it is a smooth surface, with the atlas of slice charts of a regular level
set, and the gradient of `G`, which points out of the handlebody `G ≤ 0` bounded by the surface,
orients it.

## Main definitions and statements

* `Surface.isRegularLevelSet_standard`: the standard surface is a regular level set.
* `Surface.instChartedSpaceStandard`, `Surface.instIsManifoldStandard`: its smooth structure,
  modelled on the plane `EuclideanSpace ℝ (Fin 2)`.
* `Surface.contMDiff_standard_val`: the inclusion into `ℝ³` is smooth.
* `Surface.contMDiff_standard_of_comp_val`: a map into the standard surface is smooth as soon as
  it is smooth as a map into `ℝ³`.
* `Surface.standardNormal g x`: the gradient of `G` at the point `x`.
* `Surface.standardOrientation g`: the orientation of the standard surface for which a pair of
  tangent vectors `(v, w)` at `x` is positive when `(∇G, v, w)` is a positive frame of `ℝ³`.
* `Surface.standardSymm g R hR`: the homeomorphism of the standard surface induced by a linear
  isometry `R` of `ℝ³` which preserves `G`; it is a diffeomorphism, and it preserves the
  orientation when `det R > 0` (`Surface.preserves_standardSymm_of_det_pos`) and reverses it
  when `det R < 0` (`Surface.reverses_standardSymm_of_det_neg`).
* `Surface.standardHalfTurn g`: the half turn `(x, y, z) ↦ (x, -y, -z)`, an
  orientation-preserving diffeomorphism (`Surface.preserves_standardHalfTurn`).
* `Surface.standardMirror g`: the reflection `(x, y, z) ↦ (x, y, -z)`, an orientation-reversing
  diffeomorphism (`Surface.reverses_standardMirror`, `Surface.not_preserves_standardMirror`).
* `Surface.boundary_standard`: the standard surface has no boundary.
* `Surface.not_homotopic_standardHalfTurn`: for `g ≥ 1` the half turn is not homotopic to the
  identity.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Surface

/-- The function `q ↦ q₂² - profile g q₀ q₁` whose zero set is the standard surface is smooth. -/
theorem contDiff_defect (g : ℕ) : ContDiff ℝ ∞ (StandardModel.defect g) := by
  unfold StandardModel.defect StandardModel.profile
  have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  fun_prop

/-- The standard surface of genus `g` is a regular level set: the zero set of a smooth function
whose derivative does not vanish on it. -/
theorem isRegularLevelSet_standard (g : ℕ) :
    Manifold.IsRegularLevelSet (standard g) (StandardModel.defect g) where
  mem_iff _ := sub_eq_zero.symm
  contDiff := contDiff_defect g
  fderiv_ne_zero _ hq := StandardModel.fderiv_defect_ne_zero hq

/-- Three-space has dimension `2 + 1`. -/
theorem finrank_euclidean_three : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1 := by
  rw [finrank_euclideanSpace_fin]

/-- The standard surface of genus `g` with its atlas of slice charts, modelled on the plane. -/
instance instChartedSpaceStandard (g : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin 2)) (standard g) :=
  (isRegularLevelSet_standard g).chartedSpace finrank_euclidean_three

/-- The standard surface of genus `g` is a smooth surface. -/
instance instIsManifoldStandard (g : ℕ) : IsManifold (𝓡 2) ∞ (standard g) :=
  (isRegularLevelSet_standard g).isManifold finrank_euclidean_three

/-- The inclusion of the standard surface into `ℝ³` is smooth. -/
theorem contMDiff_standard_val (g : ℕ) :
    ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (Subtype.val : standard g → EuclideanSpace ℝ (Fin 3)) :=
  (isRegularLevelSet_standard g).contMDiff_val finrank_euclidean_three

/-- A map into the standard surface is smooth as soon as it is smooth as a map into `ℝ³`. -/
theorem contMDiff_standard_of_comp_val (g : ℕ) {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {k : WithTop ℕ∞}
    {f : M' → standard g}
    (hf : ContMDiff I' 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) k fun x => (f x : EuclideanSpace ℝ (Fin 3))) :
    ContMDiff I' (𝓡 2) k f :=
  (isRegularLevelSet_standard g).contMDiff_of_comp_val finrank_euclidean_three hf

/-- The differential of the inclusion of the standard surface into `ℝ³` is injective. -/
theorem injective_mfderiv_standard_val (g : ℕ) (x : standard g) :
    Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Subtype.val : standard g → EuclideanSpace ℝ (Fin 3)) x) :=
  (isRegularLevelSet_standard g).injective_mfderiv_val finrank_euclidean_three x

/-- Tangent vectors of the standard surface are annihilated by the derivative of the defining
function. -/
theorem fderiv_defect_mfderiv_standard_val (g : ℕ) (x : standard g)
    (v : TangentSpace (𝓡 2) x) :
    fderiv ℝ (StandardModel.defect g) x (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Subtype.val : standard g → EuclideanSpace ℝ (Fin 3)) x v) = 0 :=
  (isRegularLevelSet_standard g).fderiv_mfderiv_val finrank_euclidean_three x v

/-- The gradient at a point of the standard surface of the function `q ↦ q₂² - profile g q₀ q₁`
cutting it out: a normal vector pointing out of the handlebody bounded by the surface. -/
def standardNormal (g : ℕ) (x : standard g) : EuclideanSpace ℝ (Fin 3) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
    (fderiv ℝ (StandardModel.defect g) x)

/-- The derivative of the defining function is the inner product with the normal vector. -/
theorem fderiv_defect_apply (g : ℕ) (x : standard g) (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (StandardModel.defect g) x v = inner ℝ (standardNormal g x) v := by
  rw [standardNormal, InnerProductSpace.toDual_symm_apply]

/-- The normal vector field of the standard surface is continuous. -/
theorem continuous_standardNormal (g : ℕ) : Continuous (standardNormal g) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
    (((contDiff_defect g).continuous_fderiv (by simp)).comp continuous_subtype_val)

/-- The normal vector of the standard surface is not zero. -/
theorem standardNormal_ne_zero (g : ℕ) (x : standard g) : standardNormal g x ≠ 0 := by
  intro h
  apply StandardModel.fderiv_defect_ne_zero x.2
  ext v
  rw [fderiv_defect_apply, h, inner_zero_left]
  rfl

/-- The normal vector of the standard surface is not tangent to the surface. -/
theorem standardNormal_notMem_range (g : ℕ) (x : standard g) :
    standardNormal g x ∉ Set.range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Subtype.val : standard g → EuclideanSpace ℝ (Fin 3)) x) := by
  rintro ⟨v, hv⟩
  have h1 := fderiv_defect_mfderiv_standard_val g x v
  rw [hv, fderiv_defect_apply, inner_self_eq_zero] at h1
  exact standardNormal_ne_zero g x h1

/-- The standard basis of `ℝ³`, indexed for use with surfaces modelled on the plane. -/
def euclideanBasisThree :
    Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1)) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (by rw [finrank_euclideanSpace_fin]))

/-- The orientation of the standard surface of genus `g` given by its outward normal: a pair
`(v, w)` of tangent vectors at `x` is positive when `(∇G, v, w)` is a positive frame of `ℝ³`,
where `∇G` is the gradient of the function cutting out the surface, which points out of the
handlebody `G ≤ 0`. -/
def standardOrientation (g : ℕ) : Manifold.Orientation (𝓡 2) (standard g) :=
  Manifold.Orientation.ofTransverse euclideanBasisThree
    ((contMDiff_standard_val g).of_le (by simp)) (continuous_standardNormal g)
    (injective_mfderiv_standard_val g) (standardNormal_notMem_range g)

section Symmetry

variable (g : ℕ) (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
  (hR : ∀ q, StandardModel.defect g (R q) = StandardModel.defect g q)

/-- A linear isometry of `ℝ³` which preserves the function cutting out the standard surface
restricts to a homeomorphism of the surface. -/
def standardSymm : standard g ≃ₜ standard g where
  toFun x := ⟨R x, ((isRegularLevelSet_standard g).mem_iff _).2
    ((hR x).trans (((isRegularLevelSet_standard g).mem_iff _).1 x.2))⟩
  invFun x := ⟨R.symm x, ((isRegularLevelSet_standard g).mem_iff _).2 (by
    rw [← hR, R.apply_symm_apply]
    exact ((isRegularLevelSet_standard g).mem_iff _).1 x.2)⟩
  left_inv x := Subtype.ext (R.symm_apply_apply x)
  right_inv x := Subtype.ext (R.apply_symm_apply x)
  continuous_toFun := (R.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (R.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- The restriction of a linear symmetry to the standard surface is the linear map on points. -/
theorem standardSymm_val (x : standard g) :
    (standardSymm g R hR x : EuclideanSpace ℝ (Fin 3)) = R x := rfl

/-- The inverse of the restriction of a linear symmetry is the restriction of the inverse. -/
theorem standardSymm_symm_val (x : standard g) :
    ((standardSymm g R hR).symm x : EuclideanSpace ℝ (Fin 3)) = R.symm x := rfl

/-- The restriction of a linear symmetry to the standard surface is smooth. -/
theorem contMDiff_standardSymm : ContMDiff (𝓡 2) (𝓡 2) ∞ (standardSymm g R hR) :=
  contMDiff_standard_of_comp_val g
    ((R : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).contMDiff.comp
      (contMDiff_standard_val g))

/-- The inverse of the restriction of a linear symmetry to the standard surface is smooth. -/
theorem contMDiff_standardSymm_symm : ContMDiff (𝓡 2) (𝓡 2) ∞ (standardSymm g R hR).symm :=
  contMDiff_standard_of_comp_val g
    ((R.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).contMDiff.comp
      (contMDiff_standard_val g))

include hR in
/-- A linear symmetry of the standard surface carries the normal vector at a point to the normal
vector at the image point. -/
theorem standardNormal_standardSymm (x : standard g) :
    standardNormal g (standardSymm g R hR x) = R (standardNormal g x) := by
  refine ext_inner_right ℝ fun v => ?_
  rw [← fderiv_defect_apply]
  have hcomp : StandardModel.defect g ∘ R = StandardModel.defect g := funext hR
  have hd : DifferentiableAt ℝ (StandardModel.defect g) (R (x : EuclideanSpace ℝ (Fin 3))) :=
    (contDiff_defect g).differentiable (by simp) _
  have hRd : HasFDerivAt R
      (R : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (x : EuclideanSpace ℝ (Fin 3)) :=
    (R : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt
  have h1 := (hd.hasFDerivAt.comp (x : EuclideanSpace ℝ (Fin 3)) hRd).fderiv
  rw [hcomp] at h1
  have h2 : fderiv ℝ (StandardModel.defect g) (R (x : EuclideanSpace ℝ (Fin 3))) v =
      fderiv ℝ (StandardModel.defect g) (x : EuclideanSpace ℝ (Fin 3)) (R.symm v) := by
    rw [h1]
    show _ = fderiv ℝ (StandardModel.defect g) (R (x : EuclideanSpace ℝ (Fin 3)))
      (R (R.symm v))
    rw [R.apply_symm_apply]
  rw [standardSymm_val, h2, fderiv_defect_apply, ← R.inner_map_map, R.apply_symm_apply]

/-- **Rotational symmetries preserve the orientation.**  The restriction to the standard surface
of a linear isometry of `ℝ³` of positive determinant which preserves the function cutting out
the surface preserves the orientation given by the outward normal. -/
theorem preserves_standardSymm_of_det_pos
    (hdet : 0 < LinearMap.det
      (R.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) :
    (standardOrientation g).Preserves (standardOrientation g) (standardSymm g R hR) :=
  fun x => Manifold.Orientation.preservesAt_ofTransverse_of_det_pos euclideanBasisThree
    ((contMDiff_standard_val g).of_le (by simp)) (continuous_standardNormal g)
    (injective_mfderiv_standard_val g) (standardNormal_notMem_range g)
    ((contMDiff_standard_val g).of_le (by simp)) (continuous_standardNormal g)
    (injective_mfderiv_standard_val g) (standardNormal_notMem_range g)
    ((contMDiff_standardSymm g R hR x).mdifferentiableAt (by simp))
    (R : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (fun _ => rfl)
    (standardNormal_standardSymm g R hR x) hdet

/-- **Reflections reverse the orientation.**  The restriction to the standard surface of a
linear isometry of `ℝ³` of negative determinant which preserves the function cutting out the
surface reverses the orientation given by the outward normal. -/
theorem reverses_standardSymm_of_det_neg
    (hdet : LinearMap.det
      (R.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) < 0) :
    (standardOrientation g).Reverses (standardOrientation g) (standardSymm g R hR) :=
  fun x => Manifold.Orientation.preservesAt_neg_ofTransverse_of_det_neg euclideanBasisThree
    ((contMDiff_standard_val g).of_le (by simp)) (continuous_standardNormal g)
    (injective_mfderiv_standard_val g) (standardNormal_notMem_range g)
    ((contMDiff_standard_val g).of_le (by simp)) (continuous_standardNormal g)
    (injective_mfderiv_standard_val g) (standardNormal_notMem_range g)
    ((contMDiff_standardSymm g R hR x).mdifferentiableAt (by simp))
    (R : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (fun _ => rfl)
    (standardNormal_standardSymm g R hR x) hdet

end Symmetry

section Flip

/-- The linear isometry of `ℝ³` which changes the sign of the coordinates `i` with `s i` true
and keeps the others. -/
def coordFlip (s : Fin 3 → Bool) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 3 =>
    if s i then LinearIsometryEquiv.neg ℝ (E := ℝ) else LinearIsometryEquiv.refl ℝ ℝ

/-- The coordinates of the image of a point under a change of signs. -/
theorem coordFlip_apply (s : Fin 3 → Bool) (q : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    coordFlip s q i = if s i then -q i else q i := by
  simp only [coordFlip, LinearIsometryEquiv.piLpCongrRight_apply]
  split_ifs <;> simp

/-- The determinant of a change of signs of coordinates is the product of the signs. -/
theorem det_coordFlip (s : Fin 3 → Bool) :
    LinearMap.det ((coordFlip s).toLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      ∏ i, (if s i then (-1 : ℝ) else 1) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    ← Matrix.det_diagonal]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  show coordFlip s (EuclideanSpace.single j 1) i = _
  rw [coordFlip_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- A change of signs of the second and third coordinates does not change the function cutting
out the standard surface. -/
theorem defect_coordFlip (g : ℕ) {s : Fin 3 → Bool} (hs : s 0 = false)
    (q : EuclideanSpace ℝ (Fin 3)) :
    StandardModel.defect g (coordFlip s q) = StandardModel.defect g q := by
  have h0 : coordFlip s q 0 = q 0 := by rw [coordFlip_apply, hs]; rfl
  have h1 : (coordFlip s q 1) ^ 2 = q 1 ^ 2 := by
    rw [coordFlip_apply]
    split_ifs <;> simp
  have h2 : (coordFlip s q 2) ^ 2 = q 2 ^ 2 := by
    rw [coordFlip_apply]
    split_ifs <;> simp
  have hp : ∀ x y y' : ℝ, y ^ 2 = y' ^ 2 →
      StandardModel.profile g x y = StandardModel.profile g x y' := by
    intro x y y' h
    unfold StandardModel.profile
    rw [h]
  unfold StandardModel.defect
  rw [h0, h2, hp _ _ _ h1]

/-- The half turn `(x, y, z) ↦ (x, -y, -z)` of the standard surface of genus `g` about the axis
through its holes, as a homeomorphism. -/
def standardHalfTurn (g : ℕ) : standard g ≃ₜ standard g :=
  standardSymm g (coordFlip ![false, true, true]) (defect_coordFlip g rfl)

/-- The reflection `(x, y, z) ↦ (x, y, -z)` of the standard surface of genus `g`, which
exchanges its two sheets, as a homeomorphism. -/
def standardMirror (g : ℕ) : standard g ≃ₜ standard g :=
  standardSymm g (coordFlip ![false, false, true]) (defect_coordFlip g rfl)

/-- The coordinates of the image of a point under the half turn. -/
theorem standardHalfTurn_val (g : ℕ) (x : standard g) :
    (standardHalfTurn g x : EuclideanSpace ℝ (Fin 3)) =
      !₂[(x : EuclideanSpace ℝ (Fin 3)) 0, -(x : EuclideanSpace ℝ (Fin 3)) 1,
        -(x : EuclideanSpace ℝ (Fin 3)) 2] := by
  ext i
  rw [standardHalfTurn, standardSymm_val, coordFlip_apply]
  fin_cases i <;> simp

/-- The coordinates of the image of a point under the reflection. -/
theorem standardMirror_val (g : ℕ) (x : standard g) :
    (standardMirror g x : EuclideanSpace ℝ (Fin 3)) =
      !₂[(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1,
        -(x : EuclideanSpace ℝ (Fin 3)) 2] := by
  ext i
  rw [standardMirror, standardSymm_val, coordFlip_apply]
  fin_cases i <;> simp

/-- The half turn of the standard surface is smooth. -/
theorem contMDiff_standardHalfTurn (g : ℕ) : ContMDiff (𝓡 2) (𝓡 2) ∞ (standardHalfTurn g) :=
  contMDiff_standardSymm g _ _

/-- The inverse of the half turn of the standard surface is smooth. -/
theorem contMDiff_standardHalfTurn_symm (g : ℕ) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (standardHalfTurn g).symm :=
  contMDiff_standardSymm_symm g _ _

/-- **The half turn preserves the orientation** of the standard surface. -/
theorem preserves_standardHalfTurn (g : ℕ) :
    (standardOrientation g).Preserves (standardOrientation g) (standardHalfTurn g) :=
  preserves_standardSymm_of_det_pos g _ _ (by
    rw [det_coordFlip, Fin.prod_univ_three]
    simp)

/-- The reflection of the standard surface is smooth. -/
theorem contMDiff_standardMirror (g : ℕ) : ContMDiff (𝓡 2) (𝓡 2) ∞ (standardMirror g) :=
  contMDiff_standardSymm g _ _

/-- The inverse of the reflection of the standard surface is smooth. -/
theorem contMDiff_standardMirror_symm (g : ℕ) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (standardMirror g).symm :=
  contMDiff_standardSymm_symm g _ _

/-- **The reflection exchanging the two sheets reverses the orientation** of the standard
surface. -/
theorem reverses_standardMirror (g : ℕ) :
    (standardOrientation g).Reverses (standardOrientation g) (standardMirror g) :=
  reverses_standardSymm_of_det_neg g _ _ (by
    rw [det_coordFlip, Fin.prod_univ_three]
    simp)

end Flip

section Topology

/-- The standard surface of genus `g` has a point, the point `(1, 0, 0)`. -/
theorem nonempty_standard (g : ℕ) : Nonempty (standard g) :=
  ⟨⟨!₂[1, 0, 0], by simp [standard]⟩⟩

/-- The standard surface of genus `g`, with its smooth structure, has no boundary. -/
theorem boundary_standard (g : ℕ) : (𝓡 2).boundary (standard g) = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

/-- The half turn carries the boundary circle of a hole to itself, reversing its direction. -/
theorem standardHalfTurn_holeLoop (g : ℕ) (i : Fin g) (z : Circle) :
    standardHalfTurn g (holeLoop g i z) = holeLoop g i z⁻¹ := by
  apply Subtype.ext
  rw [standardHalfTurn_val]
  show _ = holeParam g i z⁻¹
  ext k
  fin_cases k <;> simp [holeParam, holeLoop]

/-- **For positive genus the half turn is not homotopic to the identity**: it reverses the
direction of the boundary circle of a hole, on which the angle around the centre of the hole has
degree one. -/
theorem not_homotopic_standardHalfTurn {g : ℕ} (hg : 1 ≤ g) :
    ¬ (standardHalfTurn g : C(standard g, standard g)).Homotopic
      (ContinuousMap.id (standard g)) := by
  intro h
  let i : Fin g := ⟨0, hg⟩
  have h1 : ((holeAngle g i).comp ((standardHalfTurn g : C(standard g, standard g)).comp
      (holeLoop g i))).Homotopic ((holeAngle g i).comp ((ContinuousMap.id (standard g)).comp
        (holeLoop g i))) :=
    (ContinuousMap.Homotopic.refl _).comp (h.comp (ContinuousMap.Homotopic.refl _))
  have h2 : (holeAngle g i).comp ((standardHalfTurn g : C(standard g, standard g)).comp
      (holeLoop g i)) = ⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow (-1)⟩ := by
    ext z : 1
    show holeAngle g i (standardHalfTurn g (holeLoop g i z)) = z ^ (-1 : ℤ)
    rw [standardHalfTurn_holeLoop, holeAngle_holeLoop, zpow_neg_one]
  have h3 : (holeAngle g i).comp ((ContinuousMap.id (standard g)).comp (holeLoop g i)) =
      ContinuousMap.id Circle := by
    ext z : 1
    exact holeAngle_holeLoop g i z
  rw [h2, h3] at h1
  have h4 := Circle.degree_eq_of_homotopic h1
  rw [Circle.degree_zpow, Circle.degree_id] at h4
  norm_num at h4

/-- The half turn of the standard surface is an involution. -/
theorem standardHalfTurn_standardHalfTurn (g : ℕ) (x : standard g) :
    standardHalfTurn g (standardHalfTurn g x) = x := by
  apply Subtype.ext
  rw [standardHalfTurn_val, standardHalfTurn_val]
  ext k
  fin_cases k <;> simp

/-- The reflection exchanging the two sheets of the standard surface does not preserve its
orientation. -/
theorem not_preserves_standardMirror (g : ℕ) :
    ¬ (standardOrientation g).Preserves (standardOrientation g) (standardMirror g) := by
  intro h
  obtain ⟨x⟩ := nonempty_standard g
  exact (h x).not_neg (reverses_standardMirror g x)

end Topology

end Surface
