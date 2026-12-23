/-
The universal R-matrices of the Hopf algebra `U_q(𝔤)` and the completion over `O_int`.
-/
import Canon.Hopf.Quasitriangular
import Canon.QuantumGroup.UniversalRMatrix
import Canon.Lemmas.QuantumGroup.KMatrix.Finite
import Canon.Lemmas.QuantumGroup.KMatrix.RMatrixExists

/-!
# Universal R-matrices in `U ⊗ U`

The elements of `U ⊗ U` and of `U ⊗ U ⊗ U` are determined by their actions on the tensor products
of the objects of `O_int`.  So the identities between the legs of a universal R-matrix of the Hopf
algebra `U` can be tested there.

* `QuantumGroup.pairAction_separates`: if representations separate two algebras, then their tensor
  products separate the tensor product of the algebras.
* `QuantumGroup.OIntRep.hopf_isUniversalRMatrix_iff`: an invertible element of `U ⊗ U` is a
  universal R-matrix of the Hopf algebra `U` if and only if its action has the defining properties
  of the universal R-matrix in `𝒰⁽²⁾`.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup

section Pair

variable {k U U' A B : Type*} [Field k] [Ring U] [Ring U'] [Algebra k U] [Algebra k U']
  [AddCommGroup A] [AddCommGroup B] [Module k A] [Module k B]

/-- The action of `U ⊗ U'` on the tensor product of a representation of `U` and one of `U'`. -/
noncomputable def pairAction (ρ : U →ₐ[k] Module.End k A) (σ : U' →ₐ[k] Module.End k B) :
    U ⊗[k] U' →ₐ[k] Module.End k (A ⊗[k] B) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp (Algebra.TensorProduct.map ρ σ)

/-- If families of finite-dimensional representations separate `U` and `U'`, then their tensor
products separate `U ⊗ U'`. -/
theorem pairAction_separates {ι ι' : Type*} {V : ι → Type*} {W : ι' → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] [∀ i, FiniteDimensional k (W i)]
    {ρ : ∀ i, U →ₐ[k] Module.End k (V i)} {σ : ∀ i, U' →ₐ[k] Module.End k (W i)}
    (hρ : ∀ u, (∀ i, ρ i u = 0) → u = 0) (hσ : ∀ u, (∀ i, σ i u = 0) → u = 0)
    {x : U ⊗[k] U'} (hx : ∀ i j, pairAction (ρ i) (σ j) x = 0) : x = 0 := by
  have key : ∀ i j, TensorProduct.map (ρ i).toLinearMap (σ j).toLinearMap x = 0 := fun i j =>
    (homTensorHomEquiv k (V i) (W j) (V i) (W j)).injective (by
      rw [map_zero]
      refine Eq.trans ?_ (hx i j)
      clear hx
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a b =>
        rw [← LinearEquiv.coe_coe, homTensorHomEquiv_toLinearMap]
        rfl)
  have key2 : ∀ i, (ρ i).toLinearMap.rTensor U' x = 0 := fun i => by
    let b := Module.finBasis k (Module.End k (V i))
    refine (TensorProduct.equivFinsuppOfBasisLeft b).injective
      (Finsupp.ext fun n => hσ _ fun j => ?_)
    have := DFunLike.congr_fun (congrArg (TensorProduct.equivFinsuppOfBasisLeft b) (key i j)) n
    rw [map_zero] at this
    refine Eq.trans ?_ this
    clear key this hx
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
    | tmul a c => simp
  let b := Module.Free.chooseBasis k U'
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective
    (Finsupp.ext fun n => (hρ _ fun i => ?_).trans (by simp))
  have := DFunLike.congr_fun (congrArg (TensorProduct.equivFinsuppOfBasisRight b) (key2 i)) n
  rw [map_zero] at this
  refine Eq.trans ?_ this
  clear key key2 this hx
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul a c => simp

end Pair

section Triple

variable {k U A B D : Type*} [Field k] [Ring U] [HopfAlgebra k U] [AddCommGroup A]
  [AddCommGroup B] [AddCommGroup D] [Module k A] [Module k B] [Module k D]
  (ρ : U →ₐ[k] Module.End k A) (σ : U →ₐ[k] Module.End k B) (τ : U →ₐ[k] Module.End k D)

/-- `R₁₂` on the tensor product of three representations. -/
theorem pairAction_leg12 (r : U ⊗[k] U) :
    pairAction (pairAction ρ σ) τ (Hopf.leg12 k r) = (pairAction ρ σ r).rTensor D := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.rTensor_add, hx, hy]
  | tmul a b =>
    exact TensorProduct.ext_threefold fun x y z => by
      simp [pairAction, Hopf.leg12, Module.endTensorEndAlgHom_apply]

/-- `R₁₃` on the tensor product of three representations. -/
theorem pairAction_leg13 (r : U ⊗[k] U) :
    pairAction (pairAction ρ σ) τ (Hopf.leg13 k r) =
      (TensorProduct.rightComm k A D B).toLinearMap ∘ₗ (pairAction ρ τ r).rTensor B ∘ₗ
        (TensorProduct.rightComm k A B D).toLinearMap := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, LinearMap.rTensor_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | tmul a b =>
    exact TensorProduct.ext_threefold fun x y z => by
      simp [pairAction, Hopf.leg13, Module.endTensorEndAlgHom_apply]

/-- `R₂₃` on the tensor product of three representations. -/
theorem pairAction_leg23 (r : U ⊗[k] U) :
    pairAction (pairAction ρ σ) τ (Hopf.leg23 k r) =
      (TensorProduct.assoc k A B D).symm.toLinearMap ∘ₗ (pairAction σ τ r).lTensor A ∘ₗ
        (TensorProduct.assoc k A B D).toLinearMap := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, LinearMap.lTensor_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | tmul a b =>
    exact TensorProduct.ext_threefold fun x y z => by
      simp [pairAction, Hopf.leg23, Module.endTensorEndAlgHom_apply]

end Triple

namespace OIntRep

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {s : kˣ} [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]

/-- An element of `U` that acts by zero on all objects of `O_int` is zero. -/
theorem rho_separates [CharZero k] (u : Uq k (s ^ C.index) (RootDatum.rootLattice C))
    (h : ∀ M : OIntRep C (s ^ C.index), M.ρ u = 0) : u = 0 :=
  ofUq_injective two_ne_zero Fact.out ((Subtype.ext (funext h)).trans (map_zero _).symm)

/-- The exchange of the first two factors of `U ⊗ U ⊗ U`. -/
noncomputable def exchange₁₂ {U : Type*} [Ring U] [Algebra k U] :
    (U ⊗[k] U) ⊗[k] U ≃ₐ[k] (U ⊗[k] U) ⊗[k] U :=
  Algebra.TensorProduct.congr (Algebra.TensorProduct.comm k U U) AlgEquiv.refl

/-- The exchange of the last two factors of `U ⊗ U ⊗ U`. -/
noncomputable def exchange₂₃ {U : Type*} [Ring U] [Algebra k U] :
    (U ⊗[k] U) ⊗[k] U ≃ₐ[k] (U ⊗[k] U) ⊗[k] U :=
  (Algebra.TensorProduct.assoc k k k U U U).trans
    ((Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.comm k U U)).trans
      (Algebra.TensorProduct.assoc k k k U U U).symm)

/-- The exchange sends `R₁₃` to `R₂₃`. -/
theorem exchange₁₂_leg13 {U : Type*} [Ring U] [HopfAlgebra k U] (r : U ⊗[k] U) :
    exchange₁₂ (Hopf.leg13 k r) = Hopf.leg23 k r := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [exchange₁₂, Hopf.leg13, Hopf.leg23]

/-- The exchange sends `R₂₃` to `R₁₃`. -/
theorem exchange₁₂_leg23 {U : Type*} [Ring U] [HopfAlgebra k U] (r : U ⊗[k] U) :
    exchange₁₂ (Hopf.leg23 k r) = Hopf.leg13 k r := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [exchange₁₂, Hopf.leg13, Hopf.leg23]

/-- The exchange sends `R₁₃` to `R₁₂`. -/
theorem exchange₂₃_leg13 {U : Type*} [Ring U] [HopfAlgebra k U] (r : U ⊗[k] U) :
    exchange₂₃ (Hopf.leg13 k r) = Hopf.leg12 k r := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [exchange₂₃, Hopf.leg13, Hopf.leg12]

/-- The exchange sends `R₁₂` to `R₁₃`. -/
theorem exchange₂₃_leg12 {U : Type*} [Ring U] [HopfAlgebra k U] (r : U ⊗[k] U) :
    exchange₂₃ (Hopf.leg12 k r) = Hopf.leg13 k r := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [exchange₂₃, Hopf.leg13, Hopf.leg12]

/-- The action of `U` on a tensor product of `O_int` is that of `Δᵒᵖ`, for the comultiplication `Δ`
of the Hopf algebra `U`. -/
theorem tensorRho_eq (M N : OIntRep C (s ^ C.index))
    (u : Uq k (s ^ C.index) (RootDatum.rootLattice C)) :
    tensorRho M.ρ N.ρ u =
      pairAction M.ρ N.ρ (TensorProduct.comm k _ _ (Coalgebra.comul (R := k) u)) := by
  rw [tensorRho_apply, Uq.comulOp_eq]
  rfl

/-- The action of `U` on `N ⊗ M`, carried over to `M ⊗ N` by the exchange of the factors, is that of
`Δ`. -/
theorem comm_tensorRho (M N : OIntRep C (s ^ C.index))
    (u : Uq k (s ^ C.index) (RootDatum.rootLattice C)) :
    (TensorProduct.comm k N.V M.V).toLinearMap ∘ₗ tensorRho N.ρ M.ρ u ∘ₗ
        (TensorProduct.comm k M.V N.V).toLinearMap =
      pairAction M.ρ N.ρ (Coalgebra.comul (R := k) u) := by
  rw [tensorRho_eq]
  induction Coalgebra.comul (R := k) u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | tmul a b => exact TensorProduct.ext' fun x y => rfl

/-- The action of a two-tensor on `(M ⊗ N) ⊗ P`. -/
theorem pairAction_tensor_left (M N P : OIntRep C (s ^ C.index))
    (r : Uq k (s ^ C.index) (RootDatum.rootLattice C) ⊗[k]
      Uq k (s ^ C.index) (RootDatum.rootLattice C)) :
    pairAction (tensorRho M.ρ N.ρ) P.ρ r = pairAction (pairAction M.ρ N.ρ) P.ρ
      (exchange₁₂ ((Coalgebra.comul (R := k)).rTensor _ r)) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    rw [LinearMap.rTensor_tmul]
    exact congrArg (fun z => Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (z ⊗ₜ[k] P.ρ b)) (tensorRho_eq M N a)

/-- The action of a two-tensor on `M ⊗ (N ⊗ P)`. -/
theorem pairAction_tensor_right (M N P : OIntRep C (s ^ C.index))
    (r : Uq k (s ^ C.index) (RootDatum.rootLattice C) ⊗[k]
      Uq k (s ^ C.index) (RootDatum.rootLattice C)) :
    (TensorProduct.assoc k M.V N.V P.V).symm.toLinearMap ∘ₗ
        pairAction M.ρ (tensorRho N.ρ P.ρ) r ∘ₗ (TensorProduct.assoc k M.V N.V P.V).toLinearMap =
      pairAction (pairAction M.ρ N.ρ) P.ρ (exchange₂₃ ((TensorProduct.assoc k _ _ _).symm
        ((Coalgebra.comul (R := k)).lTensor _ r))) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | tmul a b =>
    rw [LinearMap.lTensor_tmul]
    have h : pairAction M.ρ (tensorRho N.ρ P.ρ) (a ⊗ₜ[k] b) =
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M.ρ a ⊗ₜ[k] pairAction N.ρ P.ρ
          (TensorProduct.comm k _ _ (Coalgebra.comul (R := k) b))) :=
      congrArg (fun z => Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (M.ρ a ⊗ₜ[k] z)) (tensorRho_eq N P b)
    rw [h]
    induction Coalgebra.comul (R := k) b using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, TensorProduct.tmul_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
    | tmul c d =>
      exact TensorProduct.ext_threefold fun x y z => by
        simp [pairAction, exchange₂₃, Module.endTensorEndAlgHom_apply]

/-- An invertible element of `U ⊗ U` is a universal R-matrix of the Hopf algebra `U` if and only if
its action on the objects of `O_int` has the defining properties of the universal R-matrix in
`𝒰⁽²⁾`. -/
theorem hopf_isUniversalRMatrix_iff [CharZero k]
    {r : Uq k (s ^ C.index) (RootDatum.rootLattice C) ⊗[k]
      Uq k (s ^ C.index) (RootDatum.rootLattice C)} (hr : IsUnit r)
    {R : completionTwo C (s ^ C.index)} (hR : ∀ M N, R.1 M N = pairAction M.ρ N.ρ r) :
    Hopf.IsUniversalRMatrix k r ↔ Intertwines R ∧ LegRelations R := by
  have hsep : ∀ {x y}, (∀ M N : OIntRep C (s ^ C.index),
      pairAction M.ρ N.ρ x = pairAction M.ρ N.ρ y) → x = y := fun h =>
    sub_eq_zero.1 (pairAction_separates rho_separates rho_separates fun M N => by
      rw [map_sub, h, sub_self])
  have hsep3 : ∀ {x y}, (∀ M N P : OIntRep C (s ^ C.index),
      pairAction (pairAction M.ρ N.ρ) P.ρ x = pairAction (pairAction M.ρ N.ρ) P.ρ y) →
      x = y := fun h =>
    sub_eq_zero.1 (pairAction_separates (ρ := fun p : OIntRep C (s ^ C.index) ×
      OIntRep C (s ^ C.index) => pairAction p.1.ρ p.2.ρ)
      (fun u hu => pairAction_separates rho_separates rho_separates fun M N => hu (M, N))
      rho_separates fun p P => by rw [map_sub, h, sub_self])
  have h1 : Intertwines R ↔ ∀ x, r * Coalgebra.comul (R := k) x =
      TensorProduct.comm k _ _ (Coalgebra.comul (R := k) x) * r := by
    refine ⟨fun h x => hsep fun M N => ?_, fun h M N u => ?_⟩
    · have := h M N x
      rw [hR, tensorRho_eq, comm_tensorRho] at this
      rw [map_mul, map_mul]
      exact this.symm
    · rw [hR, tensorRho_eq, comm_tensorRho]
      have := congrArg (pairAction M.ρ N.ρ) (h u)
      rw [map_mul, map_mul] at this
      exact this.symm
  have h2 : LegRelations R ↔
      (Coalgebra.comul (R := k)).rTensor _ r = Hopf.leg13 k r * Hopf.leg23 k r ∧
        (TensorProduct.assoc k _ _ _).symm ((Coalgebra.comul (R := k)).lTensor _ r) =
          Hopf.leg13 k r * Hopf.leg12 k r := by
    have e1 : ∀ M N P : OIntRep C (s ^ C.index), R.1 (M.tensor N) P =
        pairAction (pairAction M.ρ N.ρ) P.ρ (exchange₁₂ ((Coalgebra.comul (R := k)).rTensor _ r)) :=
      fun M N P => (hR _ _).trans (pairAction_tensor_left M N P r)
    have e2 : ∀ M N P : OIntRep C (s ^ C.index),
        (TensorProduct.assoc k M.V N.V P.V).symm.toLinearMap ∘ₗ R.1 M (N.tensor P) ∘ₗ
          (TensorProduct.assoc k M.V N.V P.V).toLinearMap =
        pairAction (pairAction M.ρ N.ρ) P.ρ (exchange₂₃ ((TensorProduct.assoc k _ _ _).symm
          ((Coalgebra.comul (R := k)).lTensor _ r))) := fun M N P => by
      rw [hR]; exact pairAction_tensor_right M N P r
    have e3 : ∀ M N P : OIntRep C (s ^ C.index), _ = _ := fun M N P =>
      (map_mul (pairAction (pairAction M.ρ N.ρ) P.ρ) (Hopf.leg23 k r) (Hopf.leg13 k r)).trans
        (congrArg₂ (· * ·) (pairAction_leg23 M.ρ N.ρ P.ρ r) (pairAction_leg13 M.ρ N.ρ P.ρ r))
    have e4 : ∀ M N P : OIntRep C (s ^ C.index), _ = _ := fun M N P =>
      (map_mul (pairAction (pairAction M.ρ N.ρ) P.ρ) (Hopf.leg12 k r) (Hopf.leg13 k r)).trans
        (congrArg₂ (· * ·) (pairAction_leg12 M.ρ N.ρ P.ρ r) (pairAction_leg13 M.ρ N.ρ P.ρ r))
    have e5 : exchange₁₂ (Hopf.leg13 k r * Hopf.leg23 k r) = Hopf.leg23 k r * Hopf.leg13 k r := by
      rw [map_mul, exchange₁₂_leg13, exchange₁₂_leg23]
    have e6 : exchange₂₃ (Hopf.leg13 k r * Hopf.leg12 k r) = Hopf.leg12 k r * Hopf.leg13 k r := by
      rw [map_mul, exchange₂₃_leg13, exchange₂₃_leg12]
    refine ⟨fun h => ⟨exchange₁₂.injective (hsep3 fun M N P => ?_),
      exchange₂₃.injective (hsep3 fun M N P => ?_)⟩, fun h M N P => ⟨?_, ?_⟩⟩
    · rw [e5, ← e1, e3, ← hR, ← hR]
      exact (h M N P).1
    · rw [e6, ← e2, e4, ← hR, ← hR]
      exact (h M N P).2
    · rw [e1, h.1, e5, e3, ← hR, ← hR]
      rfl
    · rw [e2, h.2, e6, e4, ← hR, ← hR]
      rfl
  rw [h1, h2]
  exact ⟨fun h => ⟨h.mul_comul, h.comul_fst, h.comul_snd⟩, fun h => ⟨hr, h.1, h.2.1, h.2.2⟩⟩

end OIntRep

end QuantumGroup
