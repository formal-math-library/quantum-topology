/-
The frames of a Euclidean vector space turned by the spin group.
-/
import Canon.Lemmas.Manifold.StandardFrame
import Canon.Topology.VectorBundle.StringStructure.Sanity
import Canon.AlgebraicTopology.OrthogonalSpace.Clifford

/-!
# Frames of a Euclidean vector space turned by the spin group

Let `F` be a real inner product space of finite dimension `n`, a manifold over itself, with an
orthonormal basis `b`.  An element `h` of the spin group `Spin(n)` of `ℝⁿ` turns `b` into the
orthonormal basis whose `j`-th vector is `∑ i, (ρ h) i j • b i`, where `ρ h` is the rotation
`v ↦ h v h⁻¹` of `ℝⁿ`.  These bases are positively oriented for the orientation of `b`, they
depend continuously on `h`, and `h * g` gives the basis of `h` turned by `ρ g`.  With the base
point they are frames of `F`: this file has what is needed to see `F × Spin(n)` as a spin
structure on `F`.

## Main definitions

* `InnerProductSpace.spinVec b h j`: the `j`-th vector of the basis `b` turned by `h`.
* `Manifold.flatSpinFrame b p`: the frame of `F` at `p.1` formed by the basis `b` turned by `p.2`.
-/

open scoped Manifold ContDiff
open Module MulOpposite Bundle CliffordAlgebra

noncomputable section

namespace InnerProductSpace

section Spin

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The rotation `v ↦ x v x⁻¹` of an element `x` of the spin group keeps inner products. -/
theorem inner_spinAd (x : spin V) (v w : V) : inner ℝ (spinAd x v) (spinAd x w) = inner ℝ v w :=
  (LinearIsometry.mk (spinAd x) (norm_spinAd x)).inner_map_map v w

/-- The rotation of the inverse of `x` undoes the rotation of `x`. -/
theorem spinAd_inv_apply (x : spin V) (v : V) : spinAd x⁻¹ (spinAd x v) = v :=
  LinearMap.congr_fun (spinAd_inv_comp x) v

/-- The rotation `v ↦ x v x⁻¹` depends continuously on the element `x` of the spin group. -/
theorem continuous_spinAd_apply [FiniteDimensional ℝ V] (v : V) :
    Continuous fun x : spin V => spinAd x v := by
  have h1 : Continuous fun x : spin V =>
      ((x : (CliffordAlgebra (negNormSq V))ˣ) : CliffordAlgebra (negNormSq V)) :=
    Units.continuous_val.comp continuous_subtype_val
  have h2 : Continuous fun x : spin V =>
      (((x : (CliffordAlgebra (negNormSq V))ˣ)⁻¹ : (CliffordAlgebra (negNormSq V))ˣ) :
        CliffordAlgebra (negNormSq V)) :=
    Units.continuous_coe_inv.comp continuous_subtype_val
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have h3 : Continuous (ExteriorAlgebra.ιInv ∘ₗ (equivExterior (negNormSq V)).toLinearMap :
      CliffordAlgebra (negNormSq V) →ₗ[ℝ] V) :=
    IsModuleTopology.continuous_of_linearMap _
  exact h3.comp (h1.mul (continuous_const.mul h2))

/-- The rotation of the element `-1` of the spin group is the identity. -/
theorem spinAd_spinNegOne : spinAd (spinNegOne V) = LinearMap.id :=
  spinAd_of_val_eq_neg_one _ (by rw [spinNegOne, Units.val_neg, Units.val_one])

/-- For orthogonal unit vectors `u` and `w`, the rotation of the element `u w` of the spin group
turns the plane of `u` and `w` by a half turn: it sends `u` to `-u`. -/
theorem exists_spinAd_eq_neg (u w : V) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : inner ℝ u w = 0) :
    ∃ x : spin V, spinAd x u = -u := by
  obtain ⟨t, ht, hval⟩ := CheckSpinPinEven.exists_spin_eq_mul u w hu hw
  refine ⟨⟨t, ht⟩, ?_⟩
  rw [spinAd_of_val_eq_ι_mul_ι ⟨t, ht⟩ u w hu hw hval u,
    Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_left.2 huw),
    Submodule.reflection_orthogonalComplement_singleton_eq_neg]

/-- The double covering is onto the special orthogonal group: every special orthogonal matrix
`A` is the matrix of the rotation of an element `g` of the spin group, the `i`-th coordinate of
`g eⱼ g⁻¹` being `A i j`. -/
theorem exists_spinAd_eq_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ∃ g : spin (EuclideanSpace ℝ (Fin n)),
      ∀ i j, spinAd g (EuclideanSpace.single j 1) i = A i j := by
  obtain ⟨hO, hdet⟩ := Matrix.mem_specialOrthogonalGroup_iff.1 hA
  have hstar : A.conjTranspose * A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hO
  have hinner : ∀ v w : EuclideanSpace ℝ (Fin n),
      inner ℝ (Matrix.toEuclideanLin A v) (Matrix.toEuclideanLin A w) = inner ℝ v w := by
    intro v w
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hstar]
    simp
  let T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((Matrix.toEuclideanLin A).isometryOfInner hinner).toLinearIsometryEquiv rfl
  have hT : (T.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      Matrix.toEuclideanLin A := rfl
  obtain ⟨g, hg⟩ := exists_spinAd_eq T (by
    rw [hT]
    change LinearMap.det (Matrix.toLpLin 2 2 A) = 1
    rw [Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, hdet])
  refine ⟨g, fun i j => ?_⟩
  rw [hg, hT]
  change (Matrix.toLpLin 2 2 A (EuclideanSpace.single j 1)) i = A i j
  simp [Matrix.toLpLin_apply]

end Spin

section Frame

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- The `j`-th vector of the orthonormal basis `b` turned by the element `h` of the spin group:
the vector `∑ i, (ρ h) i j • b i`, where `(ρ h) i j` is the `i`-th coordinate of `h eⱼ h⁻¹`. -/
def spinVec (b : OrthonormalBasis (Fin n) ℝ F) (h : spin (EuclideanSpace ℝ (Fin n))) (j : Fin n) :
    F :=
  ∑ i, spinAd h (EuclideanSpace.single j 1) i • b i

variable (b : OrthonormalBasis (Fin n) ℝ F)

/-- The turned vector is the image of `h eⱼ h⁻¹` under the isometry of `ℝⁿ` onto `F` given by
the basis. -/
theorem spinVec_eq (h : spin (EuclideanSpace ℝ (Fin n))) (j : Fin n) :
    spinVec b h j = b.repr.symm (spinAd h (EuclideanSpace.single j 1)) := by
  exact b.sum_repr_symm _

/-- The identity of the spin group does not turn the basis. -/
theorem spinVec_one (j : Fin n) : spinVec b 1 j = b j := by
  rw [spinVec_eq, spinAd_one, LinearMap.id_apply, ← b.repr_self j,
    LinearIsometryEquiv.symm_apply_apply]

/-- The basis turned by `h * g` is the basis turned by `h`, turned by the rotation of `g`. -/
theorem spinVec_mul (h g : spin (EuclideanSpace ℝ (Fin n))) (j : Fin n) :
    spinVec b (h * g) j = ∑ i, spinAd g (EuclideanSpace.single j 1) i • spinVec b h i := by
  have h1 : spinAd g (EuclideanSpace.single j 1) =
      ∑ i, spinAd g (EuclideanSpace.single j 1) i • EuclideanSpace.single i (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr
      (spinAd g (EuclideanSpace.single j 1))]
    simp
  rw [spinVec_eq, spinAd_mul, LinearMap.comp_apply]
  conv_lhs => rw [h1]
  simp only [map_sum, map_smul, spinVec_eq]

/-- The turned basis is orthonormal. -/
theorem orthonormal_spinVec (h : spin (EuclideanSpace ℝ (Fin n))) :
    Orthonormal ℝ (spinVec b h) := by
  have h1 : spinVec b h = b.repr.symm.toLinearIsometry ∘
      (LinearIsometry.mk (spinAd h) (norm_spinAd h)) ∘
        fun j => EuclideanSpace.single j (1 : ℝ) :=
    funext fun j => spinVec_eq b h j
  rw [h1]
  exact (EuclideanSpace.orthonormal_single).comp_linearIsometry _ |>.comp_linearIsometry _

/-- The turned vectors form a basis with the orientation of `b`: the rotation of an element of
the spin group has determinant `1`. -/
theorem exists_basis_spinVec (h : spin (EuclideanSpace ℝ (Fin n))) :
    ∃ c : Basis (Fin n) ℝ F, c.orientation = b.toBasis.orientation ∧ ∀ j, c j = spinVec b h j := by
  let T : F ≃ₗ[ℝ] F :=
    { toFun := fun v => b.repr.symm (spinAd h (b.repr v))
      map_add' := fun v w => by simp only [map_add]
      map_smul' := fun c v => by simp only [map_smul, RingHom.id_apply]
      invFun := fun v => b.repr.symm (spinAd h⁻¹ (b.repr v))
      left_inv := fun v => by
        simp only [LinearIsometryEquiv.apply_symm_apply, spinAd_inv_apply,
          LinearIsometryEquiv.symm_apply_apply]
      right_inv := fun v => by
        have h2 := spinAd_inv_apply h⁻¹ (b.repr v)
        rw [inv_inv] at h2
        simp only [LinearIsometryEquiv.apply_symm_apply, h2,
          LinearIsometryEquiv.symm_apply_apply] }
  have hT : (T : F →ₗ[ℝ] F) = (b.repr.symm.toLinearEquiv : _ →ₗ[ℝ] F) ∘ₗ spinAd h ∘ₗ
      (b.repr.toLinearEquiv : F →ₗ[ℝ] _) := rfl
  have hdet : LinearMap.det (T : F →ₗ[ℝ] F) = 1 := by
    have h3 : (T : F →ₗ[ℝ] F) = (b.repr.symm.toLinearEquiv : _ →ₗ[ℝ] F) ∘ₗ spinAd h ∘ₗ
        ((b.repr.symm.toLinearEquiv).symm : F →ₗ[ℝ] _) := hT
    rw [h3, LinearMap.det_conj, det_spinAd]
  refine ⟨b.toBasis.map T, ?_, fun j => ?_⟩
  · exact (Basis.orientation_comp_linearEquiv_eq_iff_det_pos b.toBasis T).2
      (by rw [hdet]; exact one_pos)
  · rw [Basis.map_apply, spinVec_eq]
    change b.repr.symm (spinAd h (b.repr (b.toBasis j))) = _
    rw [b.coe_toBasis, b.repr_self]

/-- The turned vectors depend continuously on the element of the spin group. -/
theorem continuous_spinVec (j : Fin n) : Continuous fun h => spinVec b h j := by
  have h1 : (fun h => spinVec b h j) =
      b.repr.symm ∘ fun h => spinAd h (EuclideanSpace.single j 1) :=
    funext fun h => spinVec_eq b h j
  rw [h1]
  exact b.repr.symm.continuous.comp (continuous_spinAd_apply _)

end Frame

end InnerProductSpace

namespace Manifold

open InnerProductSpace

section FlatFrame

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (b : OrthonormalBasis (Fin (finrank ℝ F)) ℝ F) {s : _root_.Orientation ℝ F (Fin (finrank ℝ F))}
  (hb : b.toBasis.orientation = s)

/-- The frame of the vector space `F` at the point `p.1` formed by the orthonormal basis `b`
turned by the element `p.2` of the spin group; it is positively oriented for the constant
orientation `s` of `F`, the orientation of `b`. -/
def flatSpinFrame (p : F × spin (EuclideanSpace ℝ (Fin (finrank ℝ F)))) :
    OrientedFrameBundle (Orientation.ofModel 𝓘(ℝ, F) s) :=
  ⟨(p.1, fun j => ⟨p.1, (spinVec b p.2 j : F)⟩), by
    obtain ⟨c, hc, hcv⟩ := exists_basis_spinVec b p.2
    exact ⟨c, hc.trans hb, fun j => congrArg (TotalSpace.mk p.1) (hcv j).symm⟩⟩

/-- The turned frame at `p.1` lies over `p.1`. -/
theorem proj_flatSpinFrame (p : F × spin (EuclideanSpace ℝ (Fin (finrank ℝ F)))) :
    (flatSpinFrame b hb p).1.1 = p.1 :=
  rfl

/-- The vectors of the turned frame are the turned vectors of the basis. -/
theorem vec_flatSpinFrame (p : F × spin (EuclideanSpace ℝ (Fin (finrank ℝ F))))
    (j : Fin (finrank ℝ F)) : (flatSpinFrame b hb p).vec j = spinVec b p.2 j :=
  rfl

/-- The turned frame is orthonormal for the Riemannian metric of the vector space. -/
theorem orthonormal_vec_flatSpinFrame (p : F × spin (EuclideanSpace ℝ (Fin (finrank ℝ F)))) :
    Orthonormal ℝ (flatSpinFrame b hb p).vec :=
  orthonormal_tangentSpace p.1 _ _ (orthonormal_spinVec b p.2) fun _ => rfl

/-- The turned frame depends continuously on the point and on the element of the spin group. -/
theorem continuous_flatSpinFrame : Continuous (flatSpinFrame b hb) := by
  refine Continuous.subtype_mk (continuous_fst.prodMk (continuous_pi fun j => ?_)) _
  exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).symm.continuous.comp
    (continuous_fst.prodMk ((continuous_spinVec b j).comp continuous_snd))

/-- The frame turned by `h * g` is the frame turned by `h`, turned by the rotation of `g`. -/
theorem flatSpinFrame_mul (x : F) (h g : spin (EuclideanSpace ℝ (Fin (finrank ℝ F))))
    (j : Fin (finrank ℝ F)) :
    (flatSpinFrame b hb (x, h * g)).1.2 j =
      ⟨x, ∑ i, spinAd g (EuclideanSpace.single j 1) i • (flatSpinFrame b hb (x, h)).vec i⟩ :=
  congrArg (TotalSpace.mk x) (spinVec_mul b h g j)

end FlatFrame

section Euclidean

/-- The frame of Euclidean space `ℝᵐ` with its standard orientation at the point `p.1`, formed
by the standard basis turned by the element `p.2` of the spin group. -/
def euclideanSpinFrame (m : ℕ) (p : EuclideanSpace ℝ (Fin m) ×
    spin (EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))))) :
    OrientedFrameBundle (Orientation.euclidean m) :=
  flatSpinFrame (euclideanBasis m) (euclideanBasis_orientation m) p

end Euclidean

end Manifold
