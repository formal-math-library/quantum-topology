import Canon.MatrixFactorization.OfMatrix
import Canon.MatrixFactorization.Tensor
import Canon.Lemmas.MatrixFactorization.KoszulRegular

/-!
# Factorizations of rank `2 + 2` as two Koszul steps

The factorization given by the matrices `!![a₁, b₂; a₂, -b₁]` and `!![b₁, b₂; a₂, -a₁]` is the
tensor product of the Koszul factorizations of the pairs `(a₁, b₁)` and `(a₂, b₂)`.  This file
writes its tensor product with any factorization `F` in the form used by
`MatrixFactorization.Kos`: the module `(M × M) × (M × M)`, where `M` is a module isomorphic to
that of `F`, with the endomorphism obtained in two Koszul steps.

## Main definitions and results

* `MatrixFactorization.Kos.step`: one Koszul step, `D (p, q) = (δ p + b q, a p - δ q)`.
* `GradedFactorization.koszulPlaceEquiv`: the placement of a tensor product with a module of rank
  `2 + 2` in `(M × M) × (M × M)`.
* `GradedFactorization.koszulPlaceEquiv_d`: it carries the differential of the tensor product to
  two Koszul steps.
-/

open TensorProduct

namespace MatrixFactorization

namespace Kos

variable {S : Type*} [CommRing S] {M : Type*} [AddCommGroup M] [Module S M]

/-- One Koszul step: the endomorphism `D (p, q) = (δ p + b q, a p - δ q)` of `M × M` built from
an endomorphism `δ` of `M` and a pair `(a, b)`. -/
def step (δ : M →ₗ[S] M) (a b : S) : (M × M) →ₗ[S] (M × M) :=
  ((δ.comp (LinearMap.fst S M M) + b • LinearMap.snd S M M).prod
    (a • LinearMap.fst S M M - δ.comp (LinearMap.snd S M M)))

/-- One Koszul step in components. -/
theorem step_apply (δ : M →ₗ[S] M) (a b : S) (z : M × M) :
    step δ a b z = (δ z.1 + b • z.2, a • z.1 - δ z.2) :=
  rfl

end Kos

namespace GradedFactorization

variable {ι : Type} {n : ℕ} {w₁ w₂ : MvPolynomial ι ℚ}

/-- The differential of a factorization given by two matrices, in coordinates. -/
theorem ofMatrix_d_apply {G₀ G₁ : Type} [Fintype G₀] [DecidableEq G₀] [Fintype G₁]
    [DecidableEq G₁] (deg₀ : G₀ → ℤ) (deg₁ : G₁ → ℤ) (D₀ : Matrix G₁ G₀ (MvPolynomial ι ℚ))
    (D₁ : Matrix G₀ G₁ (MvPolynomial ι ℚ)) (h₀ h₁ h₁₀ h₀₁)
    (v : G₀ ⊕ G₁ → MvPolynomial ι ℚ) :
    (ofMatrix (n := n) (w := w₁) deg₀ deg₁ D₀ D₁ h₀ h₁ h₁₀ h₀₁).d v
      = Sum.elim (fun g => ∑ g', D₁ g g' * v (Sum.inr g'))
        (fun g => ∑ g', D₀ g g' * v (Sum.inl g')) := by
  funext g
  show (Matrix.toLin' (Matrix.fromBlocks 0 D₁ D₀ 0)) v g = _
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  cases g <;> simp

/-- The parity operator of a factorization given by two matrices, in coordinates. -/
theorem ofMatrix_sign_apply {G₀ G₁ : Type} [Fintype G₀] [DecidableEq G₀] [Fintype G₁]
    [DecidableEq G₁] (deg₀ : G₀ → ℤ) (deg₁ : G₁ → ℤ) (D₀ : Matrix G₁ G₀ (MvPolynomial ι ℚ))
    (D₁ : Matrix G₀ G₁ (MvPolynomial ι ℚ)) (h₀ h₁ h₁₀ h₀₁)
    (v : G₀ ⊕ G₁ → MvPolynomial ι ℚ) :
    (ofMatrix (n := n) (w := w₁) deg₀ deg₁ D₀ D₁ h₀ h₁ h₁₀ h₀₁).sign v
      = Sum.elim (fun g => v (Sum.inl g)) (fun g => -v (Sum.inr g)) := by
  funext g
  have h : (ofMatrix (n := n) (w := w₁) deg₀ deg₁ D₀ D₁ h₀ h₁ h₁₀ h₀₁).sign v g
      = (paritySign (Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) g) : MvPolynomial ι ℚ) * v g :=
    repr_sign (ofMatrix (n := n) (w := w₁) deg₀ deg₁ D₀ D₁ h₀ h₁ h₁₀ h₀₁) v g
  rw [h]
  cases g <;> simp [paritySign]

section bridge

variable {P : Type} [AddCommGroup P] [Module (MvPolynomial ι ℚ) P] {M : Type} [AddCommGroup M]
  [Module (MvPolynomial ι ℚ) M]

/-- The bilinear map that places `v ⊗ f` in the four components of two Koszul steps. -/
noncomputable def koszulPlace (φ : P →ₗ[MvPolynomial ι ℚ] M) :
    (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] P →ₗ[MvPolynomial ι ℚ]
      ((M × M) × (M × M)) :=
  LinearMap.mk₂ (MvPolynomial ι ℚ)
    (fun v f => ((v (Sum.inl 0) • φ f, v (Sum.inr 1) • φ f),
      (v (Sum.inr 0) • φ f, -(v (Sum.inl 1) • φ f))))
    (fun v v' f => by
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp [add_smul]
      abel)
    (fun c v f => by simp [mul_smul])
    (fun v f f' => by
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp
      abel)
    (fun c v f => by simp [smul_comm c])

/-- The inverse placement: the four components of two Koszul steps as a tensor. -/
noncomputable def koszulUnplace (φ : P ≃ₗ[MvPolynomial ι ℚ] M) :
    ((M × M) × (M × M)) →ₗ[MvPolynomial ι ℚ]
      (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) ⊗[MvPolynomial ι ℚ] P :=
  (TensorProduct.mk _ _ _ (Pi.single (Sum.inl 0) 1)).comp
      (φ.symm.toLinearMap.comp ((LinearMap.fst _ M M).comp (LinearMap.fst _ _ _)))
    + (TensorProduct.mk _ _ _ (Pi.single (Sum.inr 1) 1)).comp
      (φ.symm.toLinearMap.comp ((LinearMap.snd _ M M).comp (LinearMap.fst _ _ _)))
    + (TensorProduct.mk _ _ _ (Pi.single (Sum.inr 0) 1)).comp
      (φ.symm.toLinearMap.comp ((LinearMap.fst _ M M).comp (LinearMap.snd _ _ _)))
    - (TensorProduct.mk _ _ _ (Pi.single (Sum.inl 1) 1)).comp
      (φ.symm.toLinearMap.comp ((LinearMap.snd _ M M).comp (LinearMap.snd _ _ _)))

/-- The inverse placement in components. -/
theorem koszulUnplace_apply (φ : P ≃ₗ[MvPolynomial ι ℚ] M) (p q r s : M) :
    koszulUnplace φ ((p, q), (r, s))
      = (Pi.single (Sum.inl 0) 1 : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) ⊗ₜ[MvPolynomial ι ℚ] φ.symm p
        + (Pi.single (Sum.inr 1) 1 : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) ⊗ₜ[MvPolynomial ι ℚ] φ.symm q
        + (Pi.single (Sum.inr 0) 1 : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) ⊗ₜ[MvPolynomial ι ℚ] φ.symm r
        - (Pi.single (Sum.inl 1) 1 : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) ⊗ₜ[MvPolynomial ι ℚ]
          φ.symm s :=
  rfl

/-- The placement of tensors in the four components of two Koszul steps, as an equivalence. -/
noncomputable def koszulPlaceEquiv (φ : P ≃ₗ[MvPolynomial ι ℚ] M) :
    ((Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) ⊗[MvPolynomial ι ℚ] P) ≃ₗ[MvPolynomial ι ℚ]
      ((M × M) × (M × M)) :=
  LinearEquiv.ofLinearMap (TensorProduct.lift (koszulPlace φ.toLinearMap)) (koszulUnplace φ)
    (by
      refine LinearMap.ext fun z => ?_
      obtain ⟨⟨p, q⟩, r, s⟩ := z
      rw [LinearMap.comp_apply, koszulUnplace_apply, map_sub, map_add, map_add]
      simp only [TensorProduct.lift.tmul, koszulPlace, LinearMap.mk₂_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, LinearMap.id_apply]
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp)
    (by
      refine TensorProduct.ext' fun v f => ?_
      rw [LinearMap.comp_apply, TensorProduct.lift.tmul]
      simp only [koszulPlace, LinearMap.mk₂_apply, LinearEquiv.coe_coe, koszulUnplace_apply,
        map_smul, map_neg, LinearEquiv.symm_apply_apply, LinearMap.id_apply]
      have hv : v = v (Sum.inl 0) • Pi.single (Sum.inl 0) 1
          + v (Sum.inr 1) • Pi.single (Sum.inr 1) 1 + v (Sum.inr 0) • Pi.single (Sum.inr 0) 1
          + v (Sum.inl 1) • Pi.single (Sum.inl 1) 1 := by
        funext g
        rcases g with g | g <;> fin_cases g <;> simp
      conv_rhs => rw [hv]
      simp only [TensorProduct.add_tmul, TensorProduct.smul_tmul', TensorProduct.tmul_neg,
        TensorProduct.tmul_smul]
      abel)

/-- The placement of a pure tensor. -/
theorem koszulPlaceEquiv_tmul (φ : P ≃ₗ[MvPolynomial ι ℚ] M)
    (v : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) (f : P) :
    koszulPlaceEquiv φ (v ⊗ₜ[MvPolynomial ι ℚ] f) = ((v (Sum.inl 0) • φ f, v (Sum.inr 1) • φ f),
      (v (Sum.inr 0) • φ f, -(v (Sum.inl 1) • φ f))) :=
  rfl

/-- The placement carries the differential of a tensor product, whose first factor has the
matrices `!![a₁, b₂; a₂, -b₁]` and `!![b₁, b₂; a₂, -a₁]`, to two Koszul steps. -/
theorem koszulPlaceEquiv_d (a₁ b₁ a₂ b₂ : MvPolynomial ι ℚ) (φ : P ≃ₗ[MvPolynomial ι ℚ] M)
    (dP : P →ₗ[MvPolynomial ι ℚ] P) (δ : M →ₗ[MvPolynomial ι ℚ] M)
    (hφ : ∀ x, φ (dP x) = δ (φ x))
    (dK sK : (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ]
      (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ))
    (hdK : ∀ v, dK v = Sum.elim
      (fun g => ∑ g', (!![b₁, b₂; a₂, -a₁] : Matrix (Fin 2) (Fin 2) _) g g' * v (Sum.inr g'))
      (fun g => ∑ g', (!![a₁, b₂; a₂, -b₁] : Matrix (Fin 2) (Fin 2) _) g g' * v (Sum.inl g')))
    (hsK : ∀ v, sK v = Sum.elim (fun g => v (Sum.inl g)) (fun g => -v (Sum.inr g)))
    (z : (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) ⊗[MvPolynomial ι ℚ] P) :
    koszulPlaceEquiv φ ((TensorProduct.map dK (LinearMap.id : P →ₗ[MvPolynomial ι ℚ] P)
        + TensorProduct.map sK dP) z)
      = Kos.step (Kos.step δ a₂ b₂) a₁ b₁ (koszulPlaceEquiv φ z) := by
  have key : (koszulPlaceEquiv φ).toLinearMap.comp
      (TensorProduct.map dK (LinearMap.id : P →ₗ[MvPolynomial ι ℚ] P)
        + TensorProduct.map sK dP)
        = (Kos.step (Kos.step δ a₂ b₂) a₁ b₁).comp (koszulPlaceEquiv φ).toLinearMap := by
    refine TensorProduct.ext' fun v f => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
      TensorProduct.map_tmul, map_add, LinearEquiv.coe_coe, koszulPlaceEquiv_tmul,
      koszulPlaceEquiv_tmul, koszulPlaceEquiv_tmul, hdK, hsK, LinearMap.id_apply]
    simp only [Kos.step_apply, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two, hφ]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      simp [add_smul, mul_smul] <;> abel
  exact LinearMap.congr_fun key z

end bridge

end GradedFactorization

end MatrixFactorization
