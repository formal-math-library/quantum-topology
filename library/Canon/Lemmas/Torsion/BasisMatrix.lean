/-
The matrices of the differentials of a complex of based free modules, and its torsion after
extension of scalars to a field.
-/
import Canon.Lemmas.Torsion.Contraction
import Canon.Lemmas.Algebra.ExtendScalars

/-!
# A complex of based free modules as a complex of matrices

Let `D` be a chain complex of free modules over a commutative ring `R` with bases `c i` of finite
rank, and `ι : R → K` a ring homomorphism to a field.  The differentials of `D` have matrices
in the bases, and the complex `K ⊗ D`, with the bases `1 ⊗ c i`, is isomorphic to the complex of
the coordinate spaces over `K` given by the images of these matrices.  So both are acyclic
together and have the same torsion.

* `Torsion.basisMatrix D c i`: the matrix of the differential `D_{i+1} → D_i`.
* `Torsion.acyclicTorsion_extendScalars_eq_matrixComplex`: the comparison.

The modules of `D` lie in the universe of `K`, so that the two complexes over `K` lie in one
category; the ring `R` is arbitrary.
-/

open CategoryTheory

namespace Torsion

universe u w

variable {R : Type w} [CommRing R] {K : Type u} [Field K] (ι : R →+* K)
  (D : ChainComplex (ModuleCat.{u} R) ℕ) {N : ℕ → ℕ}
  (c : ∀ i, Module.Basis (Fin (N i)) R (D.X i))

/-- The matrices of the differentials of a complex of based free modules. -/
noncomputable def basisMatrix (i : ℕ) : Matrix (Fin (N i)) (Fin (N (i + 1))) R :=
  LinearMap.toMatrix (c (i + 1)) (c i) (D.d (i + 1) i).hom

/-- The matrix of a differential acts on coordinates as the differential. -/
theorem basisMatrix_mulVec_equivFun (i : ℕ) (x : D.X (i + 1)) :
    (basisMatrix D c i).mulVec ((c (i + 1)).equivFun x) =
      (c i).equivFun ((D.d (i + 1) i).hom x) := by
  rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply]
  exact LinearMap.toMatrix_mulVec_repr (c (i + 1)) (c i) (D.d (i + 1) i).hom x

/-- Consecutive matrices of the differentials have product zero. -/
theorem basisMatrix_mul (i : ℕ) : basisMatrix D c i * basisMatrix D c (i + 1) = 0 := by
  unfold basisMatrix
  rw [← LinearMap.toMatrix_comp (c (i + 1 + 1)) (c (i + 1)) (c i)]
  have h : (D.d (i + 1) i).hom ∘ₗ (D.d (i + 1 + 1) (i + 1)).hom = 0 := by
    rw [← ModuleCat.hom_comp, D.d_comp_d]
    rfl
  rw [h, map_zero]

/-- The coordinates of `1 ⊗ y` in the basis `1 ⊗ b`. -/
theorem extendScalars_basis_equivFun_mk {M : Type*} [AddCommGroup M] [Module R M] {κ : Type*}
    [Finite κ] (b : Module.Basis κ R M) (y : M) (k : κ) :
    (ExtendScalars.basis ι b).equivFun (ExtendScalars.mk ι y) k = ι (b.equivFun y k) := by
  rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply]
  exact ExtendScalars.coord_mk ι b y k

/-- **A complex of based free modules as a complex of matrices.**  After extension of scalars to
a field, a complex of based free modules is acyclic exactly when the complex of the matrices of
its differentials is, and the two have the same torsion. -/
theorem acyclicTorsion_extendScalars_eq_matrixComplex (m : ℕ) (hm : ∀ i, m < i → N i = 0) :
    ((ExtendScalars.complex ι D).Acyclic ↔
        (matrixComplex (fun i => (basisMatrix D c i).map ι)
          (map_mul_map_eq_zero ι (basisMatrix_mul D c))).Acyclic) ∧
      acyclicTorsion (ExtendScalars.complex ι D) (fun i => ExtendScalars.basis ι (c i)) =
        acyclicTorsion (matrixComplex (fun i => (basisMatrix D c i).map ι)
          (map_mul_map_eq_zero ι (basisMatrix_mul D c)))
          (matrixBasis _ _ fun _ => Equiv.refl _) := by
  have hf : ∀ i (x : (ExtendScalars.complex ι D).X (i + 1)),
      (ExtendScalars.basis ι (c i)).equivFun (((ExtendScalars.complex ι D).d (i + 1) i).hom x) =
        ((matrixComplex (fun i => (basisMatrix D c i).map ι)
          (map_mul_map_eq_zero ι (basisMatrix_mul D c))).d (i + 1) i).hom
          ((ExtendScalars.basis ι (c (i + 1))).equivFun x) := by
    intro i x
    have key : (ExtendScalars.basis ι (c i)).equivFun.toLinearMap ∘ₗ
          ExtendScalars.map ι (D.d (i + 1) i).hom =
        Matrix.mulVecLin ((basisMatrix D c i).map ι) ∘ₗ
          (ExtendScalars.basis ι (c (i + 1))).equivFun.toLinearMap := by
      refine ExtendScalars.hom_ext ι fun y => ?_
      funext k
      have hv : (ExtendScalars.basis ι (c (i + 1))).equivFun (ExtendScalars.mk ι y) =
          ⇑ι ∘ (c (i + 1)).equivFun y :=
        funext fun j => extendScalars_basis_equivFun_mk ι (c (i + 1)) y j
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ExtendScalars.map_mk,
        Matrix.mulVecLin_apply]
      rw [hv, extendScalars_basis_equivFun_mk, ← basisMatrix_mulVec_equivFun, RingHom.map_mulVec]
    have e1 : (ExtendScalars.basis ι (c i)).equivFun
          (ExtendScalars.map ι (D.d (i + 1) i).hom x) =
        ((basisMatrix D c i).map ι).mulVec ((ExtendScalars.basis ι (c (i + 1))).equivFun x) :=
      LinearMap.congr_fun key x
    exact e1.trans (matrixComplex_d_apply (fun i => (basisMatrix D c i).map ι)
      (map_mul_map_eq_zero ι (basisMatrix_mul D c)) i _).symm
  have h := acyclicTorsion_eq_of_linearEquiv
    (C := matrixComplex (fun i => (basisMatrix D c i).map ι)
      (map_mul_map_eq_zero ι (basisMatrix_mul D c)))
    (C' := ExtendScalars.complex ι D) (fun i => ExtendScalars.basis ι (c i))
    (fun i => (ExtendScalars.basis ι (c i)).equivFun) hf m hm
  have hb : ((fun i => (ExtendScalars.basis ι (c i)).map (ExtendScalars.basis ι (c i)).equivFun) :
        ∀ i, Module.Basis (Fin (N i)) K ((matrixComplex (fun i => (basisMatrix D c i).map ι)
          (map_mul_map_eq_zero ι (basisMatrix_mul D c))).X i)) =
      matrixBasis (fun i => (basisMatrix D c i).map ι)
        (map_mul_map_eq_zero ι (basisMatrix_mul D c)) (fun _ => Equiv.refl _) := by
    funext i
    refine Module.Basis.eq_of_apply_eq fun j => ?_
    refine Eq.trans ?_ (matrixBasis_apply (fun i => (basisMatrix D c i).map ι)
      (map_mul_map_eq_zero ι (basisMatrix_mul D c)) (fun _ => Equiv.refl _) i j).symm
    refine (Module.Basis.map_apply _ _ _).trans ?_
    funext k
    refine (Module.Basis.equivFun_self _ _ _).trans ?_
    simp [Pi.single_apply, eq_comm]
  have h' := h.trans (congrArg (acyclicTorsion _) hb)
  refine ⟨?_, h'⟩
  have h1 := acyclicTorsion_eq_zero_iff (C := ExtendScalars.complex ι D)
    (fun i => ExtendScalars.basis ι (c i)) m hm
  have h2 := acyclicTorsion_eq_zero_iff (matrixBasis (fun i => (basisMatrix D c i).map ι)
    (map_mul_map_eq_zero ι (basisMatrix_mul D c)) (fun _ => Equiv.refl _)) m hm
  rw [h'] at h1
  exact not_iff_not.1 (h1.symm.trans h2)

end Torsion
