/-
The frames of a Euclidean vector space given by an orthonormal basis, and the trivial principal
bundle.
-/
import Canon.Manifold.FrameBundle
import Canon.Manifold.Orientation.Euclidean
import Canon.Topology.FiberBundle.RightPrincipal
import Canon.Topology.VectorBundle.StringStructure
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Standard frames of a Euclidean vector space

Let `F` be a real inner product space of finite dimension, a manifold over itself, with an
orthonormal basis `b`.  At every point `x` of `F` the basis is a frame of the tangent space,
positively oriented for the orientation of `b` and orthonormal for the metric of `F`; it depends
continuously on `x`.  This file also has the trivial principal bundle `B × G → B`, the element
`-1` of the spin group, which is not the identity, and the fact that `ℝ⁰` has no coordinates.
Together they give the spin structures that need no property of the rotation of an element of
the spin group: the frames that do not turn, and the spin structure of a point.

## Main definitions

* `Manifold.standardFrame b hb x`: the frame of `F` at `x` formed by the basis `b`.
* `Manifold.euclideanFrame m x`: the frame of `ℝᵐ` at `x` formed by the standard basis.
* `Manifold.prodRightAction B G`: the right action of `G` on `B × G` by multiplication on the
  second factor.
* `Manifold.trivialAction G P`: the action of `G` on `P` that fixes every point.
* `InnerProductSpace.spinNegOne V`: the element `-1` of the spin group.
-/

open scoped Manifold
open Module MulOpposite Bundle CliffordAlgebra

noncomputable section

namespace InnerProductSpace

variable (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The scalar part of an element of the Clifford algebra, a linear form. -/
def scalarPart : CliffordAlgebra (negNormSq V) →ₗ[ℝ] ℝ :=
  letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  (ExteriorAlgebra.algebraMapInv : ExteriorAlgebra ℝ V →ₐ[ℝ] ℝ).toLinearMap ∘ₗ
    (equivExterior (negNormSq V)).toLinearMap

/-- The scalar part of a scalar is the scalar. -/
theorem scalarPart_algebraMap (r : ℝ) : scalarPart V (algebraMap ℝ _ r) = r := by
  simp [scalarPart, equivExterior]

/-- The element `-1` of the spin group. -/
def spinNegOne : spin V :=
  ⟨-1, Subgroup.subset_closure (Or.inl (by rw [Units.val_neg, Units.val_one]))⟩

/-- The element `-1` of the spin group is not the identity: the scalar parts are `-1` and `1`. -/
theorem spinNegOne_ne_one : spinNegOne V ≠ 1 := by
  intro h
  have h1 : ((-1 : (CliffordAlgebra (negNormSq V))ˣ) : CliffordAlgebra (negNormSq V)) =
      ((1 : (CliffordAlgebra (negNormSq V))ˣ) : CliffordAlgebra (negNormSq V)) :=
    congrArg (fun x : spin V => ((x : (CliffordAlgebra (negNormSq V))ˣ) :
      CliffordAlgebra (negNormSq V))) h
  rw [Units.val_neg, Units.val_one] at h1
  have h2 := congrArg (scalarPart V) h1
  rw [← map_one (algebraMap ℝ (CliffordAlgebra (negNormSq V))), ← map_neg,
    scalarPart_algebraMap, scalarPart_algebraMap] at h2
  norm_num at h2

end InnerProductSpace

namespace Manifold

section TangentInner

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A family of tangent vectors of the vector space `F` at a point is orthonormal for the
Riemannian metric of `F` when it is orthonormal in `F`. -/
theorem orthonormal_tangentSpace {ι : Type*} (x : F) (v : ι → TangentSpace 𝓘(ℝ, F) x)
    (w : ι → F) (hw : Orthonormal ℝ w) (hv : ∀ i, v i = w i) : Orthonormal ℝ v := by
  classical
  rw [orthonormal_iff_ite] at hw ⊢
  intro i j
  rw [hv i, hv j]
  exact hw i j

/-- A family of tangent vectors of the vector space `F` at a point that is orthonormal for the
Riemannian metric of `F` is orthonormal in `F`. -/
theorem orthonormal_of_tangentSpace {ι : Type*} (x : F) (v : ι → TangentSpace 𝓘(ℝ, F) x)
    (w : ι → F) (hv : Orthonormal ℝ v) (hw : ∀ i, v i = w i) : Orthonormal ℝ w := by
  classical
  rw [orthonormal_iff_ite] at hv ⊢
  intro i j
  rw [← hw i, ← hw j]
  exact hv i j

end TangentInner

section StandardFrame

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (b : OrthonormalBasis (Fin (finrank ℝ F)) ℝ F) {s : _root_.Orientation ℝ F (Fin (finrank ℝ F))}
  (hb : b.toBasis.orientation = s)

/-- The frame of the vector space `F` at the point `x` formed by the orthonormal basis `b`; it
is positively oriented for the constant orientation `s` of `F`, the orientation of `b`. -/
def standardFrame (x : F) : OrientedFrameBundle (Orientation.ofModel 𝓘(ℝ, F) s) :=
  ⟨(x, fun j => ⟨x, (b j : F)⟩),
    ⟨b.toBasis, hb, fun j => congrArg (TotalSpace.mk x) (congrFun b.coe_toBasis j).symm⟩⟩

/-- The standard frame at `x` lies over `x`. -/
theorem proj_standardFrame (x : F) : (standardFrame b hb x).1.1 = x :=
  rfl

/-- The vectors of the standard frame are the vectors of the basis. -/
theorem vec_standardFrame (x : F) (j : Fin (finrank ℝ F)) : (standardFrame b hb x).vec j = b j :=
  rfl

/-- The standard frame is orthonormal for the Riemannian metric of the vector space. -/
theorem orthonormal_vec_standardFrame (x : F) : Orthonormal ℝ (standardFrame b hb x).vec :=
  orthonormal_tangentSpace x _ _ b.orthonormal fun _ => rfl

/-- The standard frame depends continuously on the point. -/
theorem continuous_standardFrame : Continuous (standardFrame b hb) := by
  refine Continuous.subtype_mk (continuous_id.prodMk (continuous_pi fun j => ?_)) _
  exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).symm.continuous.comp
    (continuous_id.prodMk continuous_const)

end StandardFrame

section Euclidean

/-- The standard orthonormal basis of `ℝᵐ`, indexed by `Fin (finrank ℝ ℝᵐ)`. -/
def euclideanBasis (m : ℕ) :
    OrthonormalBasis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (EuclideanSpace ℝ (Fin m)) :=
  (EuclideanSpace.basisFun (Fin m) ℝ).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)).symm)

/-- The orientation of the standard basis of `ℝᵐ` is the one that the standard orientation of
`ℝᵐ` gives at every point. -/
theorem euclideanBasis_orientation (m : ℕ) :
    (euclideanBasis m).toBasis.orientation =
      _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin m))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)).symm)
        (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.orientation := by
  unfold euclideanBasis
  rw [OrthonormalBasis.reindex_toBasis, Basis.orientation_reindex]

/-- The frame of Euclidean space `ℝᵐ` with its standard orientation at the point `x`, formed by
the standard basis. -/
def euclideanFrame (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    OrientedFrameBundle (Orientation.euclidean m) :=
  standardFrame (euclideanBasis m) (euclideanBasis_orientation m) x

/-- The frame of `ℝᵐ` at `x` formed by the standard basis lies over `x`. -/
theorem proj_euclideanFrame (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    (euclideanFrame m x).1.1 = x :=
  rfl

/-- The frame of `ℝᵐ` formed by the standard basis is orthonormal. -/
theorem orthonormal_vec_euclideanFrame (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    Orthonormal ℝ (euclideanFrame m x).vec :=
  orthonormal_vec_standardFrame (euclideanBasis m) (euclideanBasis_orientation m) x

/-- The frame of `ℝᵐ` formed by the standard basis depends continuously on the point. -/
theorem continuous_euclideanFrame (m : ℕ) : Continuous (euclideanFrame m) :=
  continuous_standardFrame (euclideanBasis m) (euclideanBasis_orientation m)

/-- The space `ℝ⁰` has no coordinates: a frame of it has no vectors. -/
theorem isEmpty_fin_finrank_euclidean_zero :
    IsEmpty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) := by
  rw [finrank_euclideanSpace_fin]
  exact Fin.isEmpty'

end Euclidean

section Action

/-- The right action of a group `G` on the product `B × G`, by multiplication on the second
factor: `(x, h) · g = (x, h * g)`. -/
@[instance_reducible]
def prodRightAction (B G : Type*) [Group G] : MulAction Gᵐᵒᵖ (B × G) where
  smul g p := (p.1, p.2 * g.unop)
  one_smul p := Prod.ext rfl (mul_one p.2)
  mul_smul a c p := Prod.ext rfl (by
    change p.2 * (a * c).unop = p.2 * c.unop * a.unop
    rw [unop_mul, mul_assoc])

/-- The product `B × G` with the right action of `G` on the second factor is a principal
`G`-bundle over `B`: the identity of `B × G` is a trivialisation over all of `B`. -/
theorem isRightPrincipalBundle_fst (B G : Type*) [TopologicalSpace B] [Group G]
    [TopologicalSpace G] :
    @IsRightPrincipalBundle G _ _ (B × G) B _ _ (prodRightAction B G) Prod.fst := fun b =>
  ⟨{ toOpenPartialHomeomorph := OpenPartialHomeomorph.refl (B × G)
     baseSet := Set.univ
     open_baseSet := isOpen_univ
     source_eq := by simp
     target_eq := by simp
     proj_toFun := fun _ _ => rfl }, Set.mem_univ b, fun _ _ _ => ⟨Set.mem_univ _, rfl⟩⟩

/-- The trivial action of a monoid `G` on a type `P`: every element of `G` fixes every point. -/
@[instance_reducible]
def trivialAction (G P : Type*) [Monoid G] : MulAction G P where
  smul _ p := p
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

end Action

end Manifold
