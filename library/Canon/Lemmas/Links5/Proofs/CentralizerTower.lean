/-
Centralizer algebras of tensor powers in the proofs.
-/
import Canon.Lemmas.DrinfeldCategory.Standard
import Canon.Lemmas.KazhdanWenzl.BCD.Classical.Tower
import Canon.Published5.CentralizerTower
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Centralizer algebras of tensor powers in the proofs

The proofs take the endomorphisms of the tensor powers of the vector representation, in the category
of polynomial representations of a group of matrices that preserves a form, such as the orthogonal
or the symplectic group. When the group consists of all matrices that preserve the form, they are
the centralizer algebras `Published5.centralizerAlgebra`, with the same inclusions and hooks. The
crossings differ by the sign `ε` of the form, `B(w, v) = ε B(v, w)`: they are the same for the
orthogonal group, and opposite for the symplectic group.

## Main definitions

* `Links5.centralizerEquiv`: the isomorphism between the two algebras.

## Main results

* `Links5.centralizerEquiv_tower`: **the tower of the proofs is the tower of centralizer algebras**.
* `Links5.mem_range_orthogonalGroup`, `Links5.mem_range_symplecticGroup`: the two groups consist of
  all matrices that preserve their forms.
-/

open CategoryTheory KazhdanWenzl InvariantTheory TubaWenzl Published5
open scoped Matrix TensorProduct

namespace Links5

variable {d : Type} {n : ℕ}

/-- The last factor of a pure tensor, pulled out. -/
theorem splitFactor_last_tprod (v : Fin (n + 1) → d → ℂ) :
    TensorPower.splitFactor ℂ (d → ℂ) (Fin.last n) (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (Fin.init v) ⊗ₜ[ℂ] v (Fin.last n) := by
  simp [TensorPower.splitFactor, PiTensorProduct.tmulEquiv_symm_apply, Fin.init_def]

variable [Fintype d]

variable (d n) in
/-- The basis of the index functions of a tensor power of the space of columns. -/
noncomputable def tensorBasis : Module.Basis (Fin n → d) ℂ (⨂[ℂ]^n (d → ℂ)) :=
  Basis.piTensorProduct fun _ => Pi.basisFun ℂ d

/-- The coordinates of a pure tensor. -/
theorem tensorBasis_repr_tprod (v : Fin n → d → ℂ) (i : Fin n → d) :
    (tensorBasis d n).repr (PiTensorProduct.tprod ℂ v) i = ∏ x, v x (i x) := by
  simp [tensorBasis]

/-- The coordinates of a tensor with the last factor pulled out. -/
theorem tensorBasis_repr_splitFactor_symm (u : ⨂[ℂ]^n (d → ℂ)) (y : d → ℂ)
    (i : Fin (n + 1) → d) :
    (tensorBasis d (n + 1)).repr
        ((TensorPower.splitFactor ℂ (d → ℂ) (Fin.last n)).symm (u ⊗ₜ[ℂ] y)) i =
      (tensorBasis d n).repr u (Fin.init i) * y (i (Fin.last n)) := by
  induction u using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    have h : (TensorPower.splitFactor ℂ (d → ℂ) (Fin.last n)).symm
        (PiTensorProduct.tprod ℂ v ⊗ₜ[ℂ] y) =
          PiTensorProduct.tprod ℂ (Fin.snoc (α := fun _ => d → ℂ) v y) := by
      rw [LinearEquiv.symm_apply_eq, splitFactor_last_tprod, Fin.init_snoc, Fin.snoc_last]
    rw [← TensorProduct.smul_tmul', map_smul, h, map_smul, map_smul, Finsupp.smul_apply,
      Finsupp.smul_apply, tensorBasis_repr_tprod, tensorBasis_repr_tprod, Fin.prod_univ_castSucc]
    simp [Fin.init, mul_assoc]
  | add a b ha hb =>
    simp only [TensorProduct.add_tmul, map_add, Finsupp.add_apply, ha, hb, add_mul]

variable [DecidableEq d]

/-- A basis vector is a pure tensor. -/
theorem tensorBasis_apply (i : Fin n → d) :
    tensorBasis d n i = PiTensorProduct.tprod ℂ fun x => Pi.single (i x) (1 : ℂ) := by
  simp [tensorBasis]

/-- The last factor of a basis vector, pulled out. -/
theorem splitFactor_last_tensorBasis (i : Fin (n + 1) → d) :
    TensorPower.splitFactor ℂ (d → ℂ) (Fin.last n) (tensorBasis d (n + 1) i) =
      tensorBasis d n (Fin.init i) ⊗ₜ[ℂ] Pi.single (i (Fin.last n)) (1 : ℂ) := by
  rw [tensorBasis_apply, splitFactor_last_tprod, tensorBasis_apply]
  rfl

variable (d n) in
/-- The matrix of an endomorphism of a tensor power. -/
noncomputable def tensorMat :
    Module.End ℂ (⨂[ℂ]^n (d → ℂ)) ≃ₐ[ℂ] Matrix (Fin n → d) (Fin n → d) ℂ :=
  LinearMap.toMatrixAlgEquiv (tensorBasis d n)

/-- The entries of the matrix. -/
theorem tensorMat_apply (a : Module.End ℂ (⨂[ℂ]^n (d → ℂ))) (i j : Fin n → d) :
    tensorMat d n a i j = (tensorBasis d n).repr (a (tensorBasis d n j)) i :=
  LinearMap.toMatrixAlgEquiv_apply _ _ _ _

/-- The matrix of the tensor power of a linear map. -/
theorem tensorMat_map (g : (d → ℂ) →ₗ[ℂ] d → ℂ) :
    tensorMat d n (PiTensorProduct.map fun _ => g) =
      piPower (Fin n) (LinearMap.toMatrix' g) := by
  ext i j
  rw [tensorMat_apply, tensorBasis_apply, PiTensorProduct.map_tprod, tensorBasis_repr_tprod]
  simp [piPower, piProd, LinearMap.toMatrix'_apply]

variable {G : Type} [Group G] {ι : G →* Matrix d d ℂ} {ω : Matrix d d ℂ} {ε : ℂ}

/-- A linear map preserves the form of a matrix when its matrix does. -/
theorem toBilin'_map_iff {g : (d → ℂ) →ₗ[ℂ] d → ℂ} :
    (∀ x y, Matrix.toBilin' ω (g x) (g y) = Matrix.toBilin' ω x y) ↔
      (LinearMap.toMatrix' g)ᵀ * ω * LinearMap.toMatrix' g = ω := by
  rw [← Matrix.toBilin'.injective.eq_iff, ← Matrix.toBilin'_comp]
  simp [LinearMap.ext_iff, LinearMap.BilinForm.comp_apply]

/-- The centralizer algebra in matrices, when every matrix that preserves the form comes from the
group. -/
theorem mem_centralizerAlgebra_iff (hF : PreservesForm ι ω ε)
    (hι : ∀ M : Matrix d d ℂ, Mᵀ * ω * M = ω → M ∈ Set.range ι)
    {a : Module.End ℂ (⨂[ℂ]^n (d → ℂ))} :
    a ∈ centralizerAlgebra (Matrix.toBilin' ω) n ↔ ∀ g,
      tensorMat d n a * piPower (Fin n) (ι g) = piPower (Fin n) (ι g) * tensorMat d n a := by
  have key : ∀ g : (d → ℂ) →ₗ[ℂ] d → ℂ, PiTensorProduct.map (fun _ : Fin n => g) * a =
      a * PiTensorProduct.map (fun _ => g) ↔
        tensorMat d n a * piPower (Fin n) (LinearMap.toMatrix' g) =
          piPower (Fin n) (LinearMap.toMatrix' g) * tensorMat d n a := fun g => by
    rw [← tensorMat_map, ← map_mul, ← map_mul, (tensorMat d n).injective.eq_iff, eq_comm]
  rw [centralizerAlgebra, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
  refine ⟨fun h g => ?_, fun h g => (key _).2 ?_⟩
  · let e : (d → ℂ) ≃ₗ[ℂ] d → ℂ := LinearEquiv.ofLinearMap (Matrix.toLin' (ι g))
      (Matrix.toLin' (ι g⁻¹))
      (by rw [← Matrix.toLin'_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, ← map_mul, inv_mul_cancel, map_one, Matrix.toLin'_one])
    have he : (e : (d → ℂ) →ₗ[ℂ] d → ℂ) = Matrix.toLin' (ι g) := rfl
    have hB : ∀ x y, Matrix.toBilin' ω (e x) (e y) = Matrix.toBilin' ω x y :=
      (toBilin'_map_iff (g := Matrix.toLin' (ι g))).2
        (by rw [LinearMap.toMatrix'_toLin', hF.transpose_mul_mul])
    have := (key _).1 (h ⟨e, hB⟩)
    rwa [he, LinearMap.toMatrix'_toLin'] at this
  · obtain ⟨g', hg'⟩ := hι _ (toBilin'_map_iff.1 g.map_app')
    rw [← hg']
    exact h g'

/-- The matrix of an element of the level below next to a free factor. -/
theorem tensorMat_incl (a : centralizerAlgebra (Matrix.toBilin' ω) n) (i j : Fin (n + 1) → d) :
    tensorMat d (n + 1) (centralizerAlgebra.incl _ n a).1 i j =
      tensorMat d n a.1 (Fin.init i) (Fin.init j) *
        (1 : Matrix d d ℂ) (i (Fin.last n)) (j (Fin.last n)) := by
  rw [tensorMat_apply, tensorMat_apply]
  change (tensorBasis d (n + 1)).repr ((TensorPower.splitFactor ℂ (d → ℂ) (Fin.last n)).symm
    (LinearMap.rTensor (d → ℂ) a.1 (TensorPower.splitFactor ℂ (d → ℂ) (Fin.last n)
      (tensorBasis d (n + 1) j)))) i = _
  rw [splitFactor_last_tensorBasis, LinearMap.rTensor_tmul, tensorBasis_repr_splitFactor_symm]
  simp [Matrix.one_apply, Pi.single_apply]

/-- The form of the matrix is symmetric up to the sign `ε`. -/
theorem toBilin'_swap (hF : PreservesForm ι ω ε) (v w : d → ℂ) :
    Matrix.toBilin' ω w v = ε * Matrix.toBilin' ω v w := by
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', ← smul_eq_mul, ← dotProduct_smul,
    ← Matrix.smul_mulVec, ← hF.transpose, Matrix.mulVec_transpose, dotProduct_comm v,
    Matrix.dotProduct_mulVec]

open scoped Classical in
/-- The sign in the crossing is the sign `ε` of the form. -/
theorem crossing_sign (hF : PreservesForm ι ω ε) [Nonempty d] :
    (if (Matrix.toBilin' ω).IsAlt then -1 else 1 : ℂ) = ε := by
  split_ifs with h
  · obtain ⟨v, w, hw⟩ : ∃ v w, Matrix.toBilin' ω v w ≠ 0 := by
      by_contra! h1
      have h2 : ω = 0 := Matrix.toBilin'.injective ((LinearMap.ext₂ h1).trans (map_zero _).symm)
      have h3 := hF.sq
      rw [h2, mul_zero] at h3
      obtain ⟨x⟩ := ‹Nonempty d›
      have h4 : ε = 0 := by simpa using (congrFun (congrFun h3 x) x).symm
      simpa [h4] using hF.eps_sq
    refine mul_right_cancel₀ hw ?_
    rw [← toBilin'_swap hF, neg_one_mul, h.neg_eq]
  · obtain ⟨v, hv⟩ : ∃ v, Matrix.toBilin' ω v v ≠ 0 := by
      by_contra! h1
      exact h h1
    refine mul_right_cancel₀ hv ?_
    rw [← toBilin'_swap hF, one_mul]

/-- The matrix of the crossing of the last two factors. -/
theorem tensorMat_crossing (hF : PreservesForm ι ω ε) [Nonempty d] :
    tensorMat d (n + 2) (centralizerAlgebra.crossing (Matrix.toBilin' ω) (Fin.last n)).1 =
      ε • strandMat (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))) := by
  rw [centralizerAlgebra.crossing, crossing_sign hF, Subalgebra.coe_smul, map_smul]
  congr 1
  ext i j
  rw [tensorMat_apply, tensorBasis_apply]
  change (tensorBasis d (n + 2)).repr (PiTensorProduct.reindex ℂ (fun _ => d → ℂ)
    (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))) _) i = _
  rw [PiTensorProduct.reindex_tprod, tensorBasis_repr_tprod, strandMat, Matrix.of_apply]
  simp only [Pi.single_apply, Finset.prod_ite_zero, Finset.prod_const_one, Equiv.symm_swap]
  refine if_congr ⟨fun h => funext fun x => ?_, fun h x _ => ?_⟩ rfl rfl
  · simpa using (h (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) x) (Finset.mem_univ _)).symm
  · rw [h, Function.comp_apply, Equiv.swap_apply_self]

/-- The Casimir tensor of the form of a matrix. -/
theorem casimirTensor_toBilin' (hF : PreservesForm ι ω ε) :
    LieAlgebra.casimirTensor (Matrix.toBilin' ω) = cupLin ω 1 := by
  have hsq : ωᵀ * ω = 1 := by
    rw [hF.transpose, Matrix.smul_mul, hF.sq, smul_smul, hF.eps_sq, one_smul]
  have hdet : ω.det ≠ 0 := (Matrix.isUnit_det_of_left_inverse hsq).ne_zero
  have hB : Function.Bijective (Matrix.toBilin' ω) :=
    ((Matrix.toBilin' ω).toDual
      (LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' ω hdet)).bijective
  rw [LieAlgebra.casimirTensor_eq_sum_tmul _ hB (Pi.basisFun ℂ d)
    (fun j => ∑ a, ω a j • Pi.single a (1 : ℂ)) fun i j => ?_]
  · simp only [cupLin, LinearMap.toSpanSingleton_apply, one_smul, TensorProduct.sum_tmul,
      Pi.basisFun_apply, TensorProduct.smul_tmul']
    exact Finset.sum_comm
  · simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Pi.basisFun_apply,
      Matrix.toBilin'_single, smul_eq_mul]
    exact congrFun (congrFun hsq i) j

omit [DecidableEq d] in
/-- The coordinates of a tensor with the last two factors pulled out. -/
theorem tensorBasis_repr_splitPair_symm (u : ⨂[ℂ]^n (d → ℂ)) (x y : d → ℂ)
    (i : Fin (n + 2) → d) :
    (tensorBasis d (n + 2)).repr ((centralizerAlgebra.splitPair ℂ (d → ℂ) (Fin.last n)).symm
        (u ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] y))) i =
      (tensorBasis d n).repr u (Fin.init (Fin.init i)) *
        (x (i (Fin.last n).castSucc) * y (i (Fin.last (n + 1)))) := by
  change (tensorBasis d (n + 2)).repr ((TensorPower.splitFactor ℂ (d → ℂ) (Fin.last (n + 1))).symm
    ((TensorPower.splitFactor ℂ (d → ℂ) (Fin.last n)).symm (u ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] y)) i = _
  rw [tensorBasis_repr_splitFactor_symm, tensorBasis_repr_splitFactor_symm, mul_assoc]
  rfl

/-- The matrix of the hook at the last two factors. -/
theorem tensorMat_hook (hF : PreservesForm ι ω ε) (i j : Fin (n + 2) → d) :
    tensorMat d (n + 2) (centralizerAlgebra.hook (Matrix.toBilin' ω) (Fin.last n)).1 i j =
      (1 : Matrix (Fin n → d) (Fin n → d) ℂ) (Fin.init (Fin.init i)) (Fin.init (Fin.init j)) *
        (ω (i (Fin.last n).castSucc) (i (Fin.last (n + 1))) *
          ω (j (Fin.last (n + 1))) (j (Fin.last n).castSucc)) := by
  rw [tensorMat_apply]
  change (tensorBasis d (n + 2)).repr ((centralizerAlgebra.splitPair ℂ (d → ℂ) (Fin.last n)).symm
    (LinearMap.lTensor _ ((TensorProduct.lift (Matrix.toBilin' ω).flip).smulRight
      (LieAlgebra.casimirTensor (Matrix.toBilin' ω)))
        (centralizerAlgebra.splitPair ℂ (d → ℂ) (Fin.last n) (tensorBasis d (n + 2) j)))) i = _
  have h : centralizerAlgebra.splitPair ℂ (d → ℂ) (Fin.last n) (tensorBasis d (n + 2) j) =
      tensorBasis d n (Fin.init (Fin.init j)) ⊗ₜ[ℂ]
        (Pi.single (j (Fin.last n).castSucc) (1 : ℂ) ⊗ₜ[ℂ]
          Pi.single (j (Fin.last (n + 1))) (1 : ℂ)) := by
    change TensorProduct.assoc ℂ _ _ _ (TensorProduct.congr
      (TensorPower.splitFactor ℂ (d → ℂ) (Fin.last n)) (.refl ℂ (d → ℂ))
        (TensorPower.splitFactor ℂ (d → ℂ) (Fin.last (n + 1)) (tensorBasis d (n + 2) j))) = _
    rw [splitFactor_last_tensorBasis, TensorProduct.congr_tmul, splitFactor_last_tensorBasis]
    rfl
  rw [h, LinearMap.lTensor_tmul, casimirTensor_toBilin' hF]
  simp only [LinearMap.smulRight_apply, TensorProduct.lift.tmul, cupLin,
    LinearMap.toSpanSingleton_apply, one_smul, TensorProduct.tmul_smul,
    TensorProduct.tmul_sum, map_smul, map_sum, Finsupp.smul_apply, Finsupp.finsetSum_apply,
    tensorBasis_repr_splitPair_symm, Module.Basis.repr_self]
  rw [LinearMap.BilinForm.flip_apply, Matrix.toBilin'_single]
  simp only [Finsupp.single_apply, Matrix.one_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, one_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, eq_comm (a := Fin.init (Fin.init j))]
  split_ifs
  · ring
  · rw [mul_zero]

/-- The endomorphism of the tensor power with the matrix of an endomorphism in the proofs. -/
noncomputable def tensorHom (n : ℕ) :
    End (lpow (polyVector ι) n) →ₐ[ℂ] Module.End ℂ (⨂[ℂ]^n (d → ℂ)) :=
  (tensorMat d n).symm.toAlgHom.comp (endMat n)

/-- Both have the same matrices. -/
theorem tensorMat_tensorHom (f : End (lpow (polyVector ι) n)) :
    tensorMat d n (tensorHom n f) = endMat n f :=
  (tensorMat d n).apply_symm_apply (endMat n f)

/-- An endomorphism is determined by its image. -/
theorem tensorHom_injective : Function.Injective (tensorHom (ι := ι) n) := fun f f' h =>
  endMat_injective n <| by rw [← tensorMat_tensorHom, h, tensorMat_tensorHom]

/-- The images are the centralizer algebra, when every matrix that preserves the form comes from
the group. -/
theorem range_tensorHom (hF : PreservesForm ι ω ε)
    (hι : ∀ M : Matrix d d ℂ, Mᵀ * ω * M = ω → M ∈ Set.range ι) :
    (tensorHom (ι := ι) n).range = centralizerAlgebra (Matrix.toBilin' ω) n := by
  ext a
  rw [mem_centralizerAlgebra_iff hF hι, AlgHom.mem_range]
  constructor
  · rintro ⟨f, rfl⟩ g
    rw [tensorMat_tensorHom]
    exact homMat_mul_piPower f g
  · intro h
    obtain ⟨f, hf⟩ := exists_endMat_eq h
    exact ⟨f, (tensorMat d n).injective ((tensorMat_tensorHom f).trans hf)⟩

/-- The endomorphisms in the proofs are the centralizer algebra, when every matrix that preserves
the form comes from the group. -/
noncomputable def centralizerEquiv (hF : PreservesForm ι ω ε)
    (hι : ∀ M : Matrix d d ℂ, Mᵀ * ω * M = ω → M ∈ Set.range ι) (n : ℕ) :
    End (lpow (polyVector ι) n) ≃ₐ[ℂ] centralizerAlgebra (Matrix.toBilin' ω) n :=
  (AlgEquiv.ofInjective _ tensorHom_injective).trans
    (Subalgebra.equivOfEq _ _ (range_tensorHom hF hι))

/-- The matrix of the image is the matrix of the endomorphism. -/
theorem tensorMat_centralizerEquiv (hF : PreservesForm ι ω ε)
    (hι : ∀ M : Matrix d d ℂ, Mᵀ * ω * M = ω → M ∈ Set.range ι) (f : End (lpow (polyVector ι) n)) :
    tensorMat d n (centralizerEquiv hF hι n f).1 = endMat n f :=
  tensorMat_tensorHom f

/-- **The tower of the proofs is the tower of centralizer algebras**, with the crossings multiplied
by the sign `ε` of the form. -/
theorem centralizerEquiv_tower (hF : PreservesForm ι ω ε)
    (hι : ∀ M : Matrix d d ℂ, Mᵀ * ω * M = ω → M ∈ Set.range ι)
    (hdim : (Fintype.card d : ℂ) ≠ 0) :
    (∀ n f, centralizerEquiv hF hι (n + 1) ((hF.tower hdim).incl n f) =
      centralizerAlgebra.incl _ n (centralizerEquiv hF hι n f)) ∧
    (∀ n, centralizerEquiv hF hι (n + 2) ((hF.tower hdim).g n) =
      ε • centralizerAlgebra.crossing _ (Fin.last n)) ∧
    ∀ n, centralizerEquiv hF hι (n + 2) ((hF.tower hdim).e n) =
      centralizerAlgebra.hook _ (Fin.last n) := by
  have : Nonempty d := by
    by_contra! h
    simp at hdim
  refine ⟨fun n f => ?_, fun n => ?_, fun n => ?_⟩ <;>
    refine Subtype.ext ((tensorMat d _).injective ?_) <;> rw [tensorMat_centralizerEquiv]
  · ext i j
    rw [tensorMat_incl, tensorMat_centralizerEquiv, hF.endMat_incl hdim]
  · rw [Subalgebra.coe_smul, map_smul, tensorMat_crossing hF, smul_smul, hF.eps_sq, one_smul,
      hF.endMat_g hdim]
  · ext i j
    rw [hF.endMat_e hdim, tensorMat_hook hF]
    congr 2
    exact (congrFun (congrFun hF.transpose _) _).symm

/-- The orthogonal group consists of all matrices that preserve the identity matrix. -/
theorem mem_range_orthogonalGroup {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (h : Mᵀ * 1 * M = 1) :
    M ∈ Set.range (Matrix.orthogonalGroup (Fin N) ℂ).subtype :=
  ⟨⟨M, (Matrix.mem_orthogonalGroup_iff' (Fin N) ℂ).2 (by rwa [mul_one] at h)⟩, rfl⟩

/-- The symplectic group consists of all matrices that preserve the matrix `J`. -/
theorem mem_range_symplecticGroup {N : ℕ} (M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (h : Mᵀ * Matrix.J (Fin N) ℂ * M = Matrix.J (Fin N) ℂ) :
    M ∈ Set.range (Matrix.symplecticGroup (Fin N) ℂ).subtype :=
  ⟨⟨M, SymplecticGroup.mem_iff'.2 h⟩, rfl⟩

end Links5
