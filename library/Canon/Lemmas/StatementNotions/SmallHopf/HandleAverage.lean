/-
The small quantum group and the torus on the product of the dual of an object and the object.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.InverseTrace
import Canon.Lemmas.StatementNotions.SmallHopf.LoopFunctionals
import Canon.Lemmas.StatementNotions.TwistedTrace.TorusRMatrix

/-!
# The small quantum group and the torus as maps of the endomorphisms of an object

On `V* ⊗ V` the antipode of an element `h` of the small quantum group acts as the map
`y ↦ ∑ S(h₁) y h₂` of the endomorphisms of `V`, and an operator of the torus as conjugation.

* `StatementNotions.SmallHopf.drag_rep_antipode`: the small quantum group.
* `StatementNotions.SmallHopf.drag_degreeScale`: the torus.
-/

open CategoryTheory MonoidalCategory TensorProduct Coalgebra QuantumGroup ChainFactorization
open FurtherTheory.CharacterVariety StatementNotions.TwistedTrace
open ShortProofs.CharacterVariety.Model (dualObj coevaluation_one)

noncomputable section

namespace StatementNotions.SmallHopf

section Hopf

variable {k H V W : Type*} [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- The exchange of the factors of a tensor product of representations. -/
theorem conj_comm_tensorRep (σ : H →ₐ[k] Module.End k W) (ρ : H →ₐ[k] Module.End k V) (x : H) :
    (TensorProduct.comm k W V).conjAlgEquiv k (Hopf.tensorRep σ ρ x) =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map ρ σ (TensorProduct.comm k H H (Coalgebra.comul x))) := by
  change (TensorProduct.comm k W V).conjAlgEquiv k (Module.endTensorEndAlgHom (R := k) (S := k)
    (A := k) (Algebra.TensorProduct.map σ ρ (Coalgebra.comul x))) = _
  generalize Coalgebra.comul (R := k) x = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact TensorProduct.ext' fun v w => rfl
  | add s t hs ht => simp only [map_add, hs, ht]

/-- The antipode on `V* ⊗ V`, with the factors exchanged, moves the contraction of `y₁ R` by the
action on endomorphisms, when `R` intertwines the coproduct and the opposite one. -/
theorem coevContract_conj_antipode [FiniteDimensional k V] (ρ : H →ₐ[k] Module.End k V)
    (R : Module.End k (V ⊗[k] Module.Dual k V))
    (hR : ∀ x, R * Hopf.tensorRep ρ (Hopf.dualRep ρ) x =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (Algebra.TensorProduct.map ρ
        (Hopf.dualRep ρ) (TensorProduct.comm k H H (Coalgebra.comul x))) * R)
    (h : H) (y : Module.End k V) :
    QuantumDModule.coevContract k V ((TensorProduct.comm k (Module.Dual k V) V).conjAlgEquiv k
        (Hopf.tensorRep (Hopf.dualRep ρ) ρ (HopfAlgebra.antipode k h)) *
          y.rTensor (Module.Dual k V) * R) =
      conjMap ρ h y * QuantumDModule.coevContract k V R := by
  rw [conj_comm_tensorRep, Hopf.comul_antipode_eq_sum _ _ _ (ℛ k h).eq.symm,
    conjMap_apply _ _ _ _ (ℛ k h).eq]
  simp only [map_sum, Finset.sum_mul, TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul,
    Module.endTensorEndAlgHom_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := QuantumDModule.coevContract_map_mul y LinearMap.id R
  rw [show QuantumDModule.untranspose k V LinearMap.id = 1 from
    QuantumDModule.untranspose_transpose LinearMap.id, mul_one] at h1
  have h2 : QuantumDModule.untranspose k V (Hopf.dualRep ρ (HopfAlgebra.antipode k
      ((ℛ k h).right i))) = ρ (HopfAlgebra.antipode k (HopfAlgebra.antipode k ((ℛ k h).right i))) :=
    QuantumDModule.untranspose_transpose _
  refine (congrArg _ (mul_assoc _ _ _)).trans
    ((QuantumDModule.coevContract_map_mul _ _ _).trans ?_)
  rw [h2, mul_assoc _ (ρ _) (QuantumDModule.coevContract k V R),
    QuantumDModule.mul_coevContract_eq ρ R hR, mul_assoc, mul_assoc]
  exact congrArg (_ * ·) ((congrArg (· * _) h1).trans (mul_assoc _ _ _))

end Hopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q)
  (V : FreeLusztigRep G ℂ q)

/-- The R-matrix intertwines the coproduct of the small quantum group and the opposite one. -/
theorem rMatrix_mul_tensorRep (W : FreeLusztigRep G ℂ q) (x : SmallHopf G q) :
    rMatrix D V W * Hopf.tensorRep (rep V) (rep W) x =
      Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ) (Algebra.TensorProduct.map (rep V)
        (rep W) (TensorProduct.comm ℂ _ _ (Coalgebra.comul x))) * rMatrix D V W := by
  obtain ⟨c, hc⟩ := (isRMatrixFamily_rFamily D).exists_iso V W
  have h := comp_rep c.hom x
  rw [hc] at h
  rw [← conj_comm_tensorRep]
  refine LinearMap.ext fun z => (TensorProduct.comm ℂ V.obj.V W.obj.V).injective ?_
  have h1 := LinearMap.congr_fun h z
  have e := DFunLike.congr_fun (rep_tensorObj V W) x
  have e' := DFunLike.congr_fun (rep_tensorObj W V) x
  refine (congrArg (fun T : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) =>
    TensorProduct.comm ℂ V.obj.V W.obj.V (rMatrix D V W (T z))) e).symm.trans (h1.trans ?_)
  refine (LinearMap.congr_fun e' (TensorProduct.comm ℂ V.obj.V W.obj.V (rMatrix D V W z))).trans ?_
  exact ((TensorProduct.comm ℂ V.obj.V W.obj.V).apply_symm_apply _).symm

/-- **The small quantum group on `V* ⊗ V`**, as a map of the endomorphisms of `V`. -/
theorem drag_rep_antipode (h : SmallHopf G q) (y : Module.End ℂ V.obj.V) :
    drag D V (rep (ModuliGenerators.tensorObj (dualObj V) V) (HopfAlgebra.antipode ℂ h)) y =
      conjMap (rep V) h y := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have e : rep (ModuliGenerators.tensorObj (dualObj V) V) =
      Hopf.tensorRep (Hopf.dualRep (rep V)) (rep V) :=
    (rep_tensorObj (dualObj V) V).trans (congrArg (Hopf.tensorRep · (rep V)) (rep_dualObj V))
  let R : Module.End ℂ (V.obj.V ⊗[ℂ] Module.Dual ℂ V.obj.V) := rMatrix D V (dualObj V)
  have hR := coevContract_conj_antipode (rep V) R (fun x => by
    have h1 := rMatrix_mul_tensorRep D V (dualObj V) x
    rw [rep_dualObj] at h1
    exact h1) h y
  refine (isUnit_coevContract_rMatrix D V).mul_left_injective ?_
  refine (drag_mul_coevContract D V _ y).trans (Eq.trans ?_ hR)
  exact congrArg (fun T : Module.End ℂ (Module.Dual ℂ V.obj.V ⊗[ℂ] V.obj.V) =>
    QuantumDModule.coevContract ℂ V.obj.V ((TensorProduct.comm ℂ _ _).conjAlgEquiv ℂ T *
      y.rTensor (Module.Dual ℂ V.obj.V) * R)) (DFunLike.congr_fun e (HopfAlgebra.antipode ℂ h))

/-- The coevaluation has degree zero. -/
theorem map_torusScale_coevaluation (c : Multiplicative Λ →* ℂˣ) :
    haveI : Module.Finite ℂ V.obj.V := V.property.1
    TensorProduct.map (torusScale c V) (torusScale c (dualObj V)) (coevaluation ℂ V.obj.V 1) =
      coevaluation ℂ V.obj.V 1 := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have h := LinearMap.congr_fun (comp_torusScale c
    (η_ V (dualObj V) : 𝟙_ (FreeLusztigRep G ℂ q) ⟶ V ⊗ dualObj V)) (1 : ℂ)
  have h0 : torusScale c (𝟙_ (FreeLusztigRep G ℂ q)) (1 : ℂ) = (1 : ℂ) := by
    refine (torusScale_of_mem c (𝟙_ (FreeLusztigRep G ℂ q)) (x := 0) (v := (1 : ℂ))
      ((singleDegree_self ℂ ℂ (0 : Λ)).ge trivial)).trans ?_
    rw [ofAdd_zero, map_one, Units.val_one]
    exact one_smul ℂ (1 : ℂ)
  have h1 : torusScale c (V ⊗ dualObj V) =
      TensorProduct.map (torusScale c V) (torusScale c (dualObj V)) :=
    torusScale_tensorObj c V (dualObj V)
  rw [h1] at h
  rw [← coevaluation_one V]
  exact h.symm.trans (congrArg (η_ V (dualObj V) : 𝟙_ _ ⟶ V ⊗ dualObj V).hom.1 h0)

/-- **The torus on `V* ⊗ V`**, as conjugation of the endomorphisms of `V`. -/
theorem drag_degreeScale (c : Multiplicative Λ →* ℂˣ) (y : Module.End ℂ V.obj.V) :
    drag D V ((ModuliGenerators.tensorObj (dualObj V) V).obj.degreeScale
        fun x => (c (.ofAdd x) : ℂ)) y =
      (V.obj.degreeScale fun x => (c (.ofAdd x) : ℂ)) * y *
        V.obj.degreeScale fun x => ((c (.ofAdd x))⁻¹ : ℂˣ) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  change drag D V (torusScale c (ModuliGenerators.tensorObj (dualObj V) V)) y =
    torusScale c V * y * torusScale c⁻¹ V
  refine drag_eq_of_rTensor_eq D V ?_
  let R : Module.End ℂ (V.obj.V ⊗[ℂ] (dualObj V).obj.V) := rMatrix D V (dualObj V)
  have h1 : TensorProduct.map (torusScale c V) (torusScale c (dualObj V))
      (R (coevaluation ℂ V.obj.V 1)) = R (coevaluation ℂ V.obj.V 1) :=
    (LinearMap.congr_fun (commute_map_torusScale_rMatrix D c V (dualObj V)) _).trans
      (congrArg R (map_torusScale_coevaluation V c))
  have h2 : (torusScale c V * y * torusScale c⁻¹ V).rTensor (dualObj V).obj.V ∘ₗ
      TensorProduct.map (torusScale c V) (torusScale c (dualObj V)) =
        (TensorProduct.comm ℂ (dualObj V).obj.V V.obj.V).conjAlgEquiv ℂ
          (torusScale c (ModuliGenerators.tensorObj (dualObj V) V)) ∘ₗ
            y.rTensor (dualObj V).obj.V := by
    have h3 (v : V.obj.V) : torusScale c⁻¹ V (torusScale c V v) = v := by
      rw [← Module.End.mul_apply, ← torusScale_mul, show c⁻¹ * c = 1 from inv_mul_cancel c,
        torusScale_one, Module.End.one_apply]
    rw [torusScale_tensorObj]
    refine TensorProduct.ext' fun v f => ?_
    change (torusScale c V (y (torusScale c⁻¹ V (torusScale c V v)))) ⊗ₜ[ℂ] _ = _
    rw [h3]
    rfl
  exact (congrArg _ h1.symm).trans (LinearMap.congr_fun h2 _)

end StatementNotions.SmallHopf

end
