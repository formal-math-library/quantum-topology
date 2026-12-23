/-
The quantum trace of the inverse of a loop family.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.InverseTrace
import Canon.Lemmas.StatementNotions.SmallHopf.Ribbon
import Canon.Lemmas.StatementNotions.TwistedTrace.LoopReflection

/-!
# The quantum trace of the inverse of a loop family

Let `X` be a loop family over an algebra, with values in the matrices on the objects of `Rep_q(G)`
at a root of unity. The quantum trace of the inverse of its matrix on an object is that of its
matrix on the dual object.

## Main results

* `StatementNotions.SmallHopf.coevContract_eq`: the contraction of an R-matrix with the coevaluation
  is the antipode of the Drinfeld element.
* `StatementNotions.SmallHopf.entriesOf_inv_quantumTrace`: the quantum trace of the inverse.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ShortProofs.CharacterVariety.Model FurtherTheory.CharacterVariety StatementNotions.TwistedTrace

noncomputable section

namespace StatementNotions.SmallHopf

/-- The contraction of an R-matrix with the coevaluation of a representation is the action of the
antipode of the Drinfeld element. -/
theorem coevContract_eq {k H V : Type*} [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (ρ : H →ₐ[k] Module.End k V) {R : H ⊗[k] H}
    (hR : Hopf.IsUniversalRMatrix k R) :
    QuantumDModule.coevContract k V (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map ρ (Hopf.dualRep ρ) R)) =
        ρ (HopfAlgebra.antipode k (Hopf.drinfeldElement k R)) := by
  let S := HopfAlgebra.antipode k (A := H)
  have h1 (x : H ⊗[k] H) : S (Hopf.drinfeldMap k x) =
      LinearMap.mul' k H (S.lTensor H (TensorProduct.map S S x)) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [S, HopfAlgebra.antipode_mul_antidistrib]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h2 (x : H ⊗[k] H) : QuantumDModule.coevContract k V
      (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map ρ (Hopf.dualRep ρ) x)) =
          ρ (LinearMap.mul' k H (S.lTensor H x)) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have h := QuantumDModule.coevContract_map_mul (ρ a) (Hopf.dualRep ρ b) 1
      rw [mul_one, QuantumDModule.coevContract_one, mul_one] at h
      rw [LinearMap.lTensor_tmul, LinearMap.mul'_apply, map_mul]
      exact h.trans (congrArg (ρ a * ·) (QuantumDModule.untranspose_transpose _))
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [Hopf.drinfeldElement_eq, h1, hR.map_antipode, h2]

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- The inverse `Y` of the matrix of a loop family on an object, from its matrix on the dual, up to
the contraction of the R-matrix with the coevaluation. -/
theorem rTensor_coevContract_eq {B : Type*} [Ring B] [Algebra ℂ B]
    {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}
    (hX : IsLoopFamily (rFamily D) X) {V : FreeLusztigRep G ℂ q} {Y : Module.End ℂ V.obj.V ⊗[ℂ] B}
    (hY : Y * X V = 1) : haveI : Module.Finite ℂ V.obj.V := V.property.1
      (QuantumDModule.coevContract ℂ V.obj.V).rTensor B
          (rMatrix D V (dualObj V) ⊗ₜ[ℂ] 1 * rightFactor V.obj.V (X (dualObj V))) =
        Y * QuantumDModule.coevContract ℂ V.obj.V (rMatrix D V (dualObj V)) ⊗ₜ[ℂ] 1 := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  let W := dualObj V
  let T := rMatrix D V W
  let K := (QuantumDModule.coevContract ℂ V.obj.V).rTensor B
  have h1 : K (Slot.sc B T * tensorValue X V W) =
      QuantumDModule.coevContract ℂ V.obj.V T ⊗ₜ[ℂ] 1 := by
    have hη := hX.natural (η_ V W : 𝟙_ _ ⟶ V ⊗ W)
    rw [hX.unit] at hη
    have hv : QuantumDModule.applyVec (coevaluation ℂ V.obj.V 1) (tensorValue X V W) =
        coevaluation ℂ V.obj.V 1 ⊗ₜ[ℂ] (1 : B) := by
      rw [← coevaluation_one V]
      refine (rTensor_applyₗ_beforeMap B _ _).symm.trans ((congrArg _ hη.symm).trans ?_)
      rw [Algebra.TensorProduct.one_def, afterMap_tmul]
      rfl
    exact (LinearMap.congr_fun (LinearMap.rTensor_comp B _ _) _).trans
      (congrArg ((LinearMap.tensorDualToEnd ℂ V.obj.V).rTensor B)
        ((applyVec_sc_mul B _ T _).trans (congrArg (T.rTensor B) hv)))
  have h2 : X V * K (Slot.sc B T * rightFactor V.obj.V (X W)) =
      QuantumDModule.coevContract ℂ V.obj.V T ⊗ₜ[ℂ] 1 := by
    refine (QuantumDModule.coevContract_rTensor_firstLeg_mul (X V) _).symm.trans (Eq.trans ?_ h1)
    exact congrArg K ((mul_assoc _ _ _).symm.trans (hX.fusion V W).symm)
  rw [← h2, ← mul_assoc, hY, one_mul]
  rfl

variable [hq : Fact (G.IsFrobeniusOrder q)]

/-- **The quantum trace of the inverse of a loop family** on an object is the quantum trace of the
family on the dual object. -/
theorem entriesOf_inv_quantumTrace (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {B : Type*} [Ring B] [Algebra ℂ B] {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}
    (hX : IsLoopFamily (rFamily D) X) {V : FreeLusztigRep G ℂ q} {Y : Module.End ℂ V.obj.V ⊗[ℂ] B}
    (hY : Y * X V = 1) : entriesOf Y (quantumTrace G.twoRhoCoweight V) =
      entriesOf (X (dualObj V)) (quantumTrace G.twoRhoCoweight (dualObj V)) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  obtain ⟨R, hR⟩ := exists_forall_map_eq_rMatrix (G := G) (q := q) hD
  let u := Hopf.drinfeldElement ℂ R
  let κ := K G q G.twoRhoCoweight
  let θ (W : FreeLusztigRep G ℂ q) : Module.End ℂ W.obj.V := ((braidTwist D).hom.app W).hom.1
  let T : Module.End ℂ (V.obj.V ⊗[ℂ] Module.Dual ℂ V.obj.V) := rMatrix D V (dualObj V)
  have hT : Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map (rep V) (Hopf.dualRep (rep V)) R) = T := by
    rw [← rep_dualObj]
    exact hR V (dualObj V)
  have hw : QuantumDModule.coevContract ℂ V.obj.V T = rep V (HopfAlgebra.antipode ℂ u) :=
    (congrArg _ hT.symm).trans (coevContract_eq (rep V) (isUniversalRMatrix hR))
  have h1 (W : FreeLusztigRep G ℂ q) : rep W u * θ W = rep W κ := by
    refine W.obj.linearMap_ext fun x w hw => ?_
    rw [Module.End.mul_apply, rep_drinfeldElement hR, drinfeldOperator_braidTwist D W hw,
      rep_K_apply W _ hw, ReductiveDatum.zpow_twoRhoCoweight D.qRoot_zpow D.form_root]
    rfl
  have hθ (φ : Module.Dual ℂ V.obj.V) : θ (dualObj V) φ = φ ∘ₗ θ V :=
    (congrArg (fun f => f.hom.1 φ) ((isRibbon_braidTwist hD).2 V)).symm.trans
      (LinearMap.ext fun v => FreeLusztigRep.rightAdjointMate_apply _ φ v)
  have h2 : rep V (HopfAlgebra.antipode ℂ u) * (rep V κ * θ V) = 1 := by
    have h : θ V * rep V (HopfAlgebra.antipode ℂ u) = rep V (HopfAlgebra.antipode ℂ κ) := by
      refine LinearMap.ext fun v =>
        (Module.evalEquiv ℂ V.obj.V).injective (LinearMap.ext fun φ => ?_)
      have h : (φ ∘ₗ θ V) ∘ₗ rep V (HopfAlgebra.antipode ℂ u) =
          φ ∘ₗ rep V (HopfAlgebra.antipode ℂ κ) := by
        rw [← hθ]
        exact (rep_dualObj_apply V u _).symm.trans
          ((LinearMap.congr_fun (h1 (dualObj V)) φ).trans (rep_dualObj_apply V κ φ))
      exact LinearMap.congr_fun h v
    refine mul_eq_one_comm.1 ?_
    rw [mul_assoc, h, antipode_K, ← map_mul, K_mul_K_neg, map_one]
  have hc (h : SmallHopf G q) : Commute (θ V) (rep V h) := comp_rep _ h
  have h3 (β : Module.End ℂ (Module.Dual ℂ V.obj.V)) :
      LinearMap.trace ℂ _ (QuantumDModule.coevContract ℂ V.obj.V (T * β.lTensor V.obj.V) * θ V) =
        LinearMap.trace ℂ _ (β * Module.Dual.transpose (R := ℂ) (rep V κ)) := by
    rw [← hT, trace_coevContract_mul (rep V) R β hc, h1]
  have h4 (Z : Module.End ℂ V.obj.V) : quantumTrace G.twoRhoCoweight V (Z * (rep V κ * θ V)) =
      LinearMap.trace ℂ _ (Z * θ V) := by
    change LinearMap.trace ℂ _ (rep V (K G q _) * _) = _
    rw [LinearMap.trace_mul_comm, mul_assoc, mul_assoc, (hc _).eq, ← mul_assoc (rep V κ),
      ← map_mul, K_mul_K_neg, map_one, one_mul]
  exact entriesOf_eq_of_coevContract (rTensor_coevContract_eq hX hY)
    ((congrArg (· * _) hw).trans h2) fun β =>
      (h4 _).trans ((h3 β).trans (quantumTrace_dualObj _ V β).symm)

end StatementNotions.SmallHopf

end
