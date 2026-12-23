/-
Partial quantum traces of the matrices of the loops.
-/
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.MomentCentre
import Canon.Lemmas.StatementNotions.GenusOne.HalfLoopFamily
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixAction
import Canon.Lemmas.StatementNotions.GenusOne.WeightAction
import Canon.Lemmas.StatementNotions.SmallHopf.PointFunctional

/-!
# Partial quantum traces

The quantum traces of the matrices of a loop act on tensor products with an object `V` through the
coproduct. This action is the partial quantum trace of the matrix on `W ⊗ V`, so it is given by an
invariant matrix.

## Main definitions

* `StatementNotions.GenusOne.contractFirst`: the contraction of the first factor of an operator.

## Main results

* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.exists_partialTrace`: the action of the quantum
  traces of `R₂₁ R` on tensor products.
-/

open CategoryTheory MonoidalCategory TensorProduct Coalgebra WithConv
open QuantumGroup ChainFactorization
open ClassicalPoint (tensorRho)
open ShortProofs.CharacterVariety.Model
open StatementNotions.SmallHopf (quantumTrace)

noncomputable section

namespace StatementNotions.GenusOne

section Legs

variable {k V W H : Type*} [CommRing k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [Ring H] [HopfAlgebra k H]

variable (W) in
/-- A matrix on `W` with two legs in `H`, the first of which acts on `V`. -/
def actLeg (ρ : H →ₐ[k] Module.End k V) :
    Module.End k W ⊗[k] (H ⊗[k] H) →ₐ[k] Module.End k (W ⊗[k] V) ⊗[k] H :=
  (Algebra.TensorProduct.map (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)) (.id k H)).comp
    ((Algebra.TensorProduct.assoc k k k (Module.End k W) (Module.End k V) H).symm.toAlgHom.comp
      (secondLeg _ (Algebra.TensorProduct.map ρ (.id k H))))

variable {ρ : H →ₐ[k] Module.End k V}

theorem actLeg_tmul (e : Module.End k W) (u v : H) :
    actLeg W ρ (e ⊗ₜ (u ⊗ₜ v)) = TensorProduct.map e (ρ u) ⊗ₜ v :=
  rfl

theorem actLeg_includeLeft (x : Module.End k W ⊗[k] H) :
    actLeg W ρ (secondLeg _ Algebra.TensorProduct.includeLeft x) =
      Slot.sc H (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (secondLeg _ ρ x)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul e u => simp [actLeg_tmul]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem actLeg_includeRight (x : Module.End k W ⊗[k] H) :
    actLeg W ρ (secondLeg _ Algebra.TensorProduct.includeRight x) = leftFactor V x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul e u => simp [actLeg_tmul, leftFactor]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end Legs

section Contraction

variable {k V W : Type*} [CommRing k] [AddCommGroup V] [Module k V] [Module.Finite k V]
  [Module.Free k V] [AddCommGroup W] [Module k W] [Module.Finite k W] [Module.Free k W]

/-- The contraction of the first factor of an operator on `W ⊗ V`. -/
def contractFirst (ξ : Module.Dual k (Module.End k W)) :
    Module.End k (W ⊗[k] V) →ₗ[k] Module.End k V :=
  (TensorProduct.lid k (Module.End k V)).toLinearMap ∘ₗ ξ.rTensor (Module.End k V) ∘ₗ
    (homTensorHomEquiv k W V W V).symm.toLinearMap

variable (ξ : Module.Dual k (Module.End k W))

theorem contractFirst_map (e : Module.End k W) (f : Module.End k V) :
    contractFirst ξ (TensorProduct.map e f) = ξ e • f := by
  have h : TensorProduct.map e f = homTensorHomEquiv k W V W V (e ⊗ₜ f) := by simp
  rw [h]
  simp only [contractFirst, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]

theorem contractFirst_mul (f : Module.End k V) (S : Module.End k (W ⊗[k] V)) :
    contractFirst ξ (f.lTensor W * S) = f * contractFirst ξ S ∧
      contractFirst ξ (S * f.lTensor W) = contractFirst ξ S * f := by
  obtain ⟨x, rfl⟩ := (homTensorHomEquiv k W V W V).surjective S
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul e f' =>
    have h1 : f.lTensor W * TensorProduct.map e f' = TensorProduct.map e (f * f') :=
      LinearMap.lTensor_comp_map ..
    have h2 : TensorProduct.map e f' * f.lTensor W = TensorProduct.map e (f' * f) :=
      LinearMap.map_comp_lTensor ..
    rw [homTensorHomEquiv_apply, homTensorHomMap_apply, h1, h2, contractFirst_map,
      contractFirst_map, contractFirst_map, mul_smul_comm, smul_mul_assoc]
    exact ⟨rfl, rfl⟩
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx.1, hx.2, hy.1, hy.2, and_self]

theorem rTensor_contractFirst_mul {B : Type*} [Ring B] [Algebra k B]
    (X : Module.End k (W ⊗[k] V) ⊗[k] B) (N : Module.End k V ⊗[k] B) :
    (contractFirst ξ).rTensor B (X * rightFactor W N) = (contractFirst ξ).rTensor B X * N := by
  induction N using TensorProduct.induction_on with
  | zero => simp
  | add N N' hN hN' => simp only [map_add, mul_add, hN, hN']
  | tmul f b =>
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X X' hX hX' => simp only [map_add, add_mul, hX, hX']
    | tmul S c =>
      rw [rightFactor, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      exact congrArg (· ⊗ₜ[k] (c * b)) (contractFirst_mul ξ f S).2

variable {H : Type*} [Ring H] [HopfAlgebra k H]

/-- The contraction of a product of functions. -/
theorem contractFirst_convMul (β : H →ₗ[k] Module.End k V)
    (x : WithConv (H →ₗ[k] Module.End k (W ⊗[k] V))) :
    let r := Module.End.lTensorAlgHom k V W
    toConv (contractFirst ξ ∘ₗ (toConv (r.toLinearMap ∘ₗ β) * x).ofConv) =
        toConv β * toConv (contractFirst ξ ∘ₗ x.ofConv) ∧
      toConv (contractFirst ξ ∘ₗ (x * toConv (r.toLinearMap ∘ₗ β)).ofConv) =
        toConv (contractFirst ξ ∘ₗ x.ofConv) * toConv β := by
  constructor <;> refine WithConv.ext (LinearMap.ext fun h => ?_) <;>
    rw [(ℛ k h).convMul_apply] <;>
    change contractFirst ξ ((_ * _ : WithConv (H →ₗ[k] Module.End k (W ⊗[k] V))) h) = _ <;>
    rw [(ℛ k h).convMul_apply, map_sum]
  · exact Finset.sum_congr rfl fun i _ => (contractFirst_mul ξ _ _).1
  · exact Finset.sum_congr rfl fun i _ => (contractFirst_mul ξ _ _).2

/-- **The contraction by an invariant functional is equivariant.** -/
theorem contractFirst_conjMap {ρW : H →ₐ[k] Module.End k W} {ρV : H →ₐ[k] Module.End k V}
    {ρ : H →ₐ[k] Module.End k (W ⊗[k] V)} (hρ : ∀ h, ρ h = ∑ i ∈ (ℛ k h).index,
      TensorProduct.map (ρW ((ℛ k h).left i)) (ρV ((ℛ k h).right i)))
    (hξ : ∀ h e, ξ (conjMap ρW h e) = counit (R := k) h * ξ e) (h : H)
    (S : Module.End k (W ⊗[k] V)) :
    contractFirst ξ (conjMap ρ h S) = conjMap ρV h (contractFirst ξ S) := by
  let l := Module.End.rTensorAlgHom k W V
  let r := Module.End.lTensorAlgHom k V W
  let a := toConv (l.comp ρW).toLinearMap
  let a' := toConv ((l.comp ρW).toLinearMap ∘ₗ HopfAlgebra.antipode k)
  let b := toConv (r.toLinearMap ∘ₗ ρV.toLinearMap)
  let P := toConv ρ.toLinearMap
  let P' := toConv (ρ.toLinearMap ∘ₗ HopfAlgebra.antipode k)
  let C := toConv ((counit (R := k) (A := H)).smulRight S)
  have hab : P = a * b := WithConv.ext (LinearMap.ext fun h => by
    rw [(ℛ k h).convMul_apply]
    exact (hρ h).trans (Finset.sum_congr rfl fun i _ => (LinearMap.rTensor_comp_lTensor ..).symm))
  have hb : b * P' = a' := by
    rw [← one_mul (b * P'), ← (convMul_antipode (l.comp ρW)).1, mul_assoc, ← mul_assoc a, ← hab,
      (convMul_antipode ρ).2, mul_one]
  -- conjugation on the first factor
  have h0 (h : H) : contractFirst ξ (conjMap (l.comp ρW) h S) =
      counit (R := k) h • contractFirst ξ S := by
    obtain ⟨x, rfl⟩ := (homTensorHomEquiv k W V W V).surjective S
    clear C
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul e f =>
      have h1 : conjMap (l.comp ρW) h (TensorProduct.map e f) =
          TensorProduct.map (conjMap ρW h e) f := by
        rw [conjMap_apply _ _ _ _ (ℛ k h).eq, conjMap_apply _ _ _ _ (ℛ k h).eq]
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
          (LinearMap.map_sum₂ (TensorProduct.mapBilinear (.id k) W V W V) _ _ f).symm
        exact (congrArg (· * _) (LinearMap.rTensor_comp_map ..)).trans
          (LinearMap.map_comp_rTensor ..)
      rw [homTensorHomEquiv_apply, homTensorHomMap_apply, h1, contractFirst_map, contractFirst_map,
        hξ, mul_smul]
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  have h1 : toConv (contractFirst ξ ∘ₗ (a' * C * a).ofConv) =
      toConv ((counit (R := k) (A := H)).smulRight (contractFirst ξ S)) := by
    rw [← conjMap_eq_convMul (l.comp ρW) S]
    exact congrArg toConv (LinearMap.ext h0)
  have h2 : toConv ρV.toLinearMap * toConv (contractFirst ξ ∘ₗ (P' * C * P).ofConv) =
      toConv ((counit (R := k) (A := H)).smulRight (contractFirst ξ S)) *
        toConv ρV.toLinearMap := by
    rw [← (contractFirst_convMul ξ _ _).1, ← mul_assoc, ← mul_assoc, hb, hab, ← mul_assoc,
      (contractFirst_convMul ξ _ _).2, h1]
  have h3 : toConv (contractFirst ξ ∘ₗ (P' * C * P).ofConv) =
      toConv (LinearMap.applyₗ (R := k) (contractFirst ξ S) ∘ₗ conjMap ρV) := by
    rw [conjMap_eq_convMul ρV, mul_assoc (toConv (ρV.toLinearMap ∘ₗ _)), ← h2, ← mul_assoc,
      (convMul_antipode ρV).1, one_mul]
  rw [← conjMap_eq_convMul ρ S] at h3
  exact LinearMap.congr_fun (congrArg WithConv.ofConv h3) h

variable {ρ : H →ₐ[k] Module.End k V}

theorem rTensor_contractFirst_actLeg (x : Module.End k W ⊗[k] H) :
    (contractFirst ξ).rTensor H (actLeg W ρ (secondLeg _ (Bialgebra.comulAlgHom k H) x)) =
      firstLeg ρ (entriesOf x ξ) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul e u =>
    have h (t : H ⊗[k] H) : (contractFirst ξ).rTensor H (actLeg W ρ (e ⊗ₜ t)) =
        ξ e • Algebra.TensorProduct.map ρ (.id k H) t := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        rw [actLeg_tmul, LinearMap.rTensor_tmul, contractFirst_map, ← TensorProduct.smul_tmul']
        rfl
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, smul_add, hx, hy]
    rw [entriesOf_tmul, map_smul]
    exact h _
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- **The partial trace of a matrix between R-matrices** is the value of the trace under the
coproduct. -/
theorem rTensor_contractFirst_rMatrix {ρW : H →ₐ[k] Module.End k W} {L L' : Module.End k W ⊗[k] H}
    (h : IsRMatrixOn ρW L L') :
    let r (x : Module.End k W ⊗[k] H) : Module.End k (W ⊗[k] V) :=
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (secondLeg _ ρ x)
    (contractFirst ξ).rTensor H (Slot.sc H (r L') * leftFactor V (L' * L) * Slot.sc H (r L)) =
      firstLeg ρ (entriesOf (L' * L) ξ) := by
  rw [← rTensor_contractFirst_actLeg, map_mul (secondLeg _ (Bialgebra.comulAlgHom k H)),
    h.comul_lower, h.comul_upper]
  simp only [map_mul, actLeg_includeLeft, actLeg_includeRight, mul_assoc]

end Contraction

/-- The image of an invariant matrix by an equivariant map is invariant. -/
theorem isInvariantMatrix_rTensor {k H V W A : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [Ring A] [Algebra k A]
    {act : Bialgebra.ModuleAlgebra k H A} {ρ : H →ₐ[k] Module.End k V} {ρ' : H →ₐ[k] Module.End k W}
    {φ : Module.End k W →ₗ[k] Module.End k V} (hφ : ∀ h m, φ (conjMap ρ' h m) = conjMap ρ h (φ m))
    {X : Module.End k W ⊗[k] A} (hX : IsInvariantMatrix ρ' act X) :
    IsInvariantMatrix ρ act (φ.rTensor A X) := fun h => by
  have h1 : (conjMap ρ h).comp φ = φ.comp (conjMap ρ' h) := LinearMap.ext fun m => (hφ h m).symm
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.comp_apply, hX h, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, h1]

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} [Fact (G.IsFrobeniusOrder q)] {D : RibbonDatum G ℂ q}
  {P : HalfRMatrix G q}

omit [Fact (G.IsFrobeniusOrder q)] in
variable (D) in
/-- **The double braiding commutes with the quantum group.** -/
theorem tensorRho_mul_doubleBraiding (V W : FreeLusztigRep G ℂ q)
    (u : RestrictedUq G.latticeDatum ℂ q) :
    tensorRho V W u * (rMatrixOp D V W * rMatrix D V W) =
      rMatrixOp D V W * rMatrix D V W * tensorRho V W u := by
  obtain ⟨c, hc⟩ := exists_braiding D V W
  obtain ⟨c', hc'⟩ := exists_braiding D W V
  have h := (c ≫ c').hom.2.1 u
  exact (show (c ≫ c').hom.1 = rMatrixOp D V W * rMatrix D V W by
    change c'.hom.1 ∘ₗ c.hom.1 = _
    rw [hc, hc']
    rfl) ▸ h.symm

/-- **The action of the quantum traces on a tensor product** with `V` is the partial quantum trace
of the matrix of the loop on `W ⊗ V`, up to the matrix on `V`. -/
theorem HalfRMatrix.IsRMatrix.exists_partialTrace (hP : P.IsRMatrix)
    (hR : IsRMatrixLeg D (fun V => weightAction D V.obj) P.lowerMatrix P.upperMatrix)
    (V W : FreeLusztigRep G ℂ q) :
    ∃ τ : Module.End ℂ (W.obj.V ⊗[ℂ] V.obj.V) →ₗ[ℂ] Module.End ℂ V.obj.V,
      (∀ (g : ℕ) (l : SurfaceLoop g), IsInvariantMatrix V.obj.ρ (moduliAlgebra.action D g)
        (τ.rTensor _ (tensorValue (loopMatrix D g l) W V))) ∧
      τ.rTensor _ (tensorValue P.matrix W V) = firstLeg (weightAction D V.obj)
        (entriesOf (P.matrix W) (quantumTrace G.twoRhoCoweight W)) * P.matrix V := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Finite ℂ W.obj.V := W.property.1
  set ξ := quantumTrace G.twoRhoCoweight W
  have hξ (u M) : ξ (conjMap W.obj.ρ u M) = counit (R := ℂ) u * ξ M := by
    have h := LinearMap.congr_fun (FurtherNotions.ModuliAlgebra.trace_mulLeft_comp_conjMap
      (ρ := W.obj.ρ) (RestrictedUq.isPivotalElem_K (R := G.latticeDatum) ℂ q G.twoRhoCoweight
        G.twoRhoCoweight_root) u) M
    rwa [RestrictedUq.antipode_K] at h
  let C := rMatrixOp D W V * rMatrix D W V
  have hC := tensorRho_mul_doubleBraiding D W V
  let τ : Module.End ℂ (W.obj.V ⊗[ℂ] V.obj.V) →ₗ[ℂ] Module.End ℂ V.obj.V :=
    contractFirst ξ ∘ₗ LinearMap.mulLeft ℂ C
  have hτ' (m) : τ m = contractFirst ξ (C * m) := rfl
  have hρ (h) : tensorRho W V h = ∑ i ∈ (ℛ ℂ h).index,
      TensorProduct.map (W.obj.ρ ((ℛ ℂ h).left i)) (V.obj.ρ ((ℛ ℂ h).right i)) :=
    tensorObj_rho_apply W.obj V.obj h
  have hτ (h m) : τ (conjMap (tensorRho W V) h m) = conjMap V.obj.ρ h (τ m) := by
    have h1 : C * conjMap (tensorRho W V) h m = conjMap (tensorRho W V) h (C * m) := by
      rw [conjMap_apply _ _ _ _ (ℛ ℂ h).eq, conjMap_apply _ _ _ _ (ℛ ℂ h).eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hC]
    have h2 := contractFirst_conjMap ξ hρ hξ h (C * m)
    rw [hτ', hτ', h1, h2]
  refine ⟨τ, fun g l => ?_, ?_⟩
  · have hX : IsInvariantMatrix (tensorRho W V) (moduliAlgebra.action D g)
        (tensorValue (loopMatrix D g l) W V) := isInvariantMatrix_loopMatrix l (W ⊗ V)
    exact isInvariantMatrix_rTensor hτ hX
  · have h1 (X : Module.End ℂ (W.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ]
          Uq.latticeSpecialization ℂ G.weightDatum q) :
        τ.rTensor _ X = (contractFirst ξ).rTensor _ (Slot.sc _ C * X) := by
      induction X using TensorProduct.induction_on with
      | zero => simp
      | tmul S b => simp [hτ', Slot.sc]
      | add X Y hX hY => simp only [map_add, mul_add, hX, hY]
    have h2 := rTensor_contractFirst_rMatrix (ρ := weightAction D V.obj) ξ (hR.isRMatrixOn W)
    simp only [hR.act_lower W V, hR.act_upper W V] at h2
    have h3 := (hP.isLoopFamily D).fusion W V
    have h4 : Slot.sc _ C * tensorValue P.matrix W V =
        Slot.sc _ (rMatrixOp D W V) * leftFactor _ (P.matrix W) * Slot.sc _ (rMatrix D W V) *
          rightFactor _ (P.matrix V) := by
      rw [map_mul (Slot.sc _), mul_assoc]
      refine (congrArg (_ * ·) h3).trans ?_
      simp only [mul_assoc]
      rfl
    rw [h1, h4, rTensor_contractFirst_mul]
    exact congrArg (· * P.matrix V) h2

end StatementNotions.GenusOne

end
