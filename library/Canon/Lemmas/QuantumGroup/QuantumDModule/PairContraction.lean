/-
The auxiliary strand `V*` contracted with the strand `V`, for a ribbon completion.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.EntryFix
import Canon.Lemmas.QuantumGroup.QuantumDModule.MomentFusion
import Canon.Lemmas.QuantumGroup.QuantumDModule.SelfTurn

/-!
# Contracting the auxiliary module `V*` with `V`

Seen after the evaluation `V* ⊗ V → k`:

* `R` on `V* ⊗ Z` is the inverse of `R` on `V ⊗ Z` (`contractPair_pairR`), and the inverse of
  `R₂₁` on `V* ⊗ Z` is `R₂₁` on `V ⊗ Z` (`contractPair_pairS`);
* the inverse of `R₂₁ R` on `V* ⊗ V` is `id ⊗ ν⁻²` (`contractPair_monodromy`);
* the fused moment map `R₁₂⁻¹ μ₁ R₁₂ μ₂` of `V*` and `V` is `1` (`contractPair_moment`).
-/

universe u v w

open TensorProduct

set_option maxSynthPendingDepth 4

noncomputable section

namespace QuantumDModule

variable {k : Type u} [Field k] {P V : Type*} [AddCommGroup P] [Module k P] [AddCommGroup V]
  [Module k V] (ε : P ⊗[k] V →ₗ[k] k) {T T' : Type*} [Ring T] [Algebra k T] [Ring T']
  [Algebra k T']

variable (k P V) in
/-- A matrix on the auxiliary strand, through a homomorphism of the algebras of entries. -/
def auxLeg (φ : T →ₐ[k] T') :
    Module.End k P ⊗[k] T →ₐ[k] (Module.End k P ⊗[k] Module.End k V) ⊗[k] T' :=
  Algebra.TensorProduct.map Algebra.TensorProduct.includeLeft φ

variable (k P V) in
/-- A matrix on the strand `V`, through a homomorphism of the algebras of entries. -/
def idleLeg (φ : T →ₐ[k] T') :
    Module.End k V ⊗[k] T →ₐ[k] (Module.End k P ⊗[k] Module.End k V) ⊗[k] T' :=
  Algebra.TensorProduct.map Algebra.TensorProduct.includeRight φ

variable (k P V T) in
/-- A matrix of the pair of strands with entries in `k`. -/
def pairLeg :
    Module.End k P ⊗[k] Module.End k V →ₐ[k] (Module.End k P ⊗[k] Module.End k V) ⊗[k] T :=
  Algebra.TensorProduct.includeLeft

variable (k P V) in
/-- The product of the endomorphism algebras acting on the tensor product, with entries. -/
def pairEnd :
    (Module.End k P ⊗[k] Module.End k V) ⊗[k] T →ₐ[k] Module.End k (P ⊗[k] V) ⊗[k] T :=
  Algebra.TensorProduct.map (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)) (AlgHom.id k T)

/-- The contraction is composition with the pairing. -/
theorem contractPair_eq_llcomp (Y : (Module.End k P ⊗[k] Module.End k V) ⊗[k] T) :
    contractPair ε T Y =
      (LinearMap.llcomp k (P ⊗[k] V) (P ⊗[k] V) k ε).rTensor T (pairEnd k P V Y) := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul e t => rfl
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The contraction commutes with changing the algebra of entries. -/
theorem contractPair_map (φ : T →ₐ[k] T')
    (Y : (Module.End k P ⊗[k] Module.End k V) ⊗[k] T) :
    contractPair ε T' (Algebra.TensorProduct.map (AlgHom.id k _) φ Y) =
      φ.toLinearMap.lTensor _ (contractPair ε T Y) := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul e t => rfl
  | add p q hp hq => simp only [map_add, hp, hq]

/-- An auxiliary leg is one over the entries, carried along the homomorphism. -/
theorem auxLeg_eq_map (φ : T →ₐ[k] T') (Y : Module.End k P ⊗[k] T) :
    auxLeg k P V φ Y =
      Algebra.TensorProduct.map (AlgHom.id k _) φ (auxLeg k P V (AlgHom.id k T) Y) := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul e t => rfl
  | add p q hp hq => simp only [map_add, hp, hq]

/-- An idle leg is one over the entries, carried along the homomorphism. -/
theorem idleLeg_eq_map (φ : T →ₐ[k] T') (Y : Module.End k V ⊗[k] T) :
    idleLeg k P V φ Y =
      Algebra.TensorProduct.map (AlgHom.id k _) φ (idleLeg k P V (AlgHom.id k T) Y) := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul e t => rfl
  | add p q hp hq => simp only [map_add, hp, hq]

/-- `pairEnd` takes an auxiliary leg to the first leg. -/
theorem pairEnd_auxLeg (Y : Module.End k P ⊗[k] T) :
    pairEnd k P V (auxLeg k P V (AlgHom.id k T) Y) = Hopf.firstLeg k P V T Y := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul e t => rfl
  | add p q hp hq => simp only [map_add, hp, hq]

/-- `pairEnd` takes an idle leg to the second leg. -/
theorem pairEnd_idleLeg (Y : Module.End k V ⊗[k] T) :
    pairEnd k P V (idleLeg k P V (AlgHom.id k T) Y) = Hopf.secondLeg k P V T Y := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul e t => rfl
  | add p q hp hq => simp only [map_add, hp, hq]

/-- An idle leg commutes with an auxiliary one if their entries commute. -/
theorem commute_idleLeg_auxLeg {S : Type*} [Ring S] [Algebra k S] (φ : T →ₐ[k] T')
    (ψ : S →ₐ[k] T') (h : ∀ t s, Commute (φ t) (ψ s)) (Y : Module.End k V ⊗[k] T)
    (Z : Module.End k P ⊗[k] S) : Commute (idleLeg k P V φ Y) (auxLeg k P V ψ Z) := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | tmul g t =>
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => rw [map_add]; exact hp.add_right hq
    | tmul f s =>
      simp only [idleLeg, auxLeg, Algebra.TensorProduct.map_tmul, commute_iff_eq,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, (h t s).eq]

end QuantumDModule

namespace Hopf.RibbonCompletion

open QuantumDModule

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  {T : Type*} [Ring T] [Algebra k T] (V Z : FDRep k U) (hV : 𝓡.category V) (hZ : 𝓡.category Z)

/-- The evaluation of the dual module is a homomorphism of modules. -/
theorem isRepHom_dual_evaluation :
    IsRepHom (V.dual.tensor V).ρ (FDRep.trivial k U).ρ (contractLeft k V.V) :=
  isRepHom_contractLeft V.ρ

/-- The tensor product of the endomorphism algebras of two modules is the endomorphism algebra of
the tensor product. -/
def endPairEquiv :
    Module.End k V.V ⊗[k] Module.End k Z.V ≃ₐ[k] Module.End k (V.V ⊗[k] Z.V) :=
  AlgEquiv.ofBijective (Module.endTensorEndAlgHom (R := k) (S := k) (A := k))
    ⟨endTensorEnd_injective, fun f => ⟨(homTensorHomEquiv k V.V Z.V V.V Z.V).symm f,
      (homTensorHomEquiv_apply _).symm.trans
        ((homTensorHomEquiv k V.V Z.V V.V Z.V).apply_symm_apply f)⟩⟩

/-- The operator of `R` on `V ⊗ Z` in the tensor product of the endomorphism algebras. -/
def pairR : (Module.End k V.V ⊗[k] Module.End k Z.V)ˣ :=
  Units.map (endPairEquiv V Z).symm.toAlgHom.toMonoidHom (𝓡.rMatrix V Z hV hZ)

/-- The operator of `R₂₁` on `V ⊗ Z` in the tensor product of the endomorphism algebras. -/
def pairS : (Module.End k V.V ⊗[k] Module.End k Z.V)ˣ :=
  Units.map (endPairEquiv V Z).symm.toAlgHom.toMonoidHom (𝓡.rMatrixSwap V Z hV hZ)

/-- `pairR` acts as `R`. -/
theorem map_pairR : Units.map (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
    (M := V.V) (N := Z.V)).toMonoidHom (𝓡.pairR V Z hV hZ) = 𝓡.rMatrix V Z hV hZ :=
  Units.ext ((endPairEquiv V Z).apply_symm_apply _)

/-- `pairS` acts as `R₂₁`. -/
theorem map_pairS : Units.map (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
    (M := V.V) (N := Z.V)).toMonoidHom (𝓡.pairS V Z hV hZ) = 𝓡.rMatrixSwap V Z hV hZ :=
  Units.ext ((endPairEquiv V Z).apply_symm_apply _)

/-- A matrix on the first factor of `V ⊗ W`, acting on a third module. -/
private theorem endTensorEnd_firstLeg {V W Z : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]
    (t : Module.End k V ⊗[k] Module.End k Z) :
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (firstLeg k V W _ t) =
      (TensorProduct.rightComm k V Z W).conj
        ((Module.endTensorEndAlgHom (R := k) (S := k) (A := k) t).rTensor W) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.rTensor_add, hp, hq]
  | tmul f g => exact TensorProduct.ext_threefold fun v w z => rfl

/-- A matrix on the second factor of `V ⊗ W`, acting on a third module. -/
private theorem endTensorEnd_secondLeg {V W Z : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]
    (t : Module.End k W ⊗[k] Module.End k Z) :
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (secondLeg k V W _ t) =
      (TensorProduct.assoc k V W Z).symm.conj
        ((Module.endTensorEndAlgHom (R := k) (S := k) (A := k) t).lTensor V) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.lTensor_add, hp, hq]
  | tmul f g => exact TensorProduct.ext_threefold fun v w z => rfl

/-- A matrix contracts to `1` if its operator does. -/
private theorem contractPair_eq_one
    {Y : (Module.End k (Module.Dual k V.V) ⊗[k] Module.End k V.V) ⊗[k] Module.End k Z.V}
    (h : (contractLeft k V.V).rTensor Z.V ∘ₗ Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (pairEnd k (Module.Dual k V.V) V.V Y) = (contractLeft k V.V).rTensor Z.V) :
    contractPair (contractLeft k V.V) _ Y = contractPair (contractLeft k V.V) _ 1 := by
  have e : ∀ Y, homTensorHomEquiv k (Module.Dual k V.V ⊗[k] V.V) Z.V k Z.V
      (contractPair (contractLeft k V.V) _ Y) = (contractLeft k V.V).rTensor Z.V ∘ₗ
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (pairEnd k (Module.Dual k V.V) V.V Y) := fun Y => by
    rw [contractPair_eq_llcomp]
    generalize pairEnd k (Module.Dual k V.V) V.V Y = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.comp_add, hp, hq]
    | tmul f g =>
      rw [homTensorHomEquiv_apply]
      exact TensorProduct.ext' fun p z => rfl
  refine (homTensorHomEquiv k (Module.Dual k V.V ⊗[k] V.V) Z.V k Z.V).injective ?_
  rw [e, e, h, map_one, map_one]
  rfl

set_option maxHeartbeats 1600000 in
/-- `R` on `V* ⊗ Z` contracts to the inverse of `R` on `V ⊗ Z`. -/
theorem contractPair_pairR (φ : Module.End k Z.V →ₐ[k] T) :
    contractPair (contractLeft k V.V) T
        (auxLeg k (Module.Dual k V.V) V.V φ (𝓡.pairR V.dual Z (𝓡.dual_mem V hV) hZ).val) =
      contractPair (contractLeft k V.V) T
        (idleLeg k (Module.Dual k V.V) V.V φ ((𝓡.pairR V Z hV hZ)⁻¹).val) := by
  have hd := 𝓡.dual_mem V hV
  have h : contractPair (contractLeft k V.V) (Module.End k Z.V)
      (auxLeg k (Module.Dual k V.V) V.V (AlgHom.id k _) (𝓡.pairR V.dual Z hd hZ).val *
        idleLeg k (Module.Dual k V.V) V.V (AlgHom.id k _) (𝓡.pairR V Z hV hZ).val) =
      contractPair (contractLeft k V.V) (Module.End k Z.V) 1 := by
    refine contractPair_eq_one V Z ?_
    rw [map_mul, pairEnd_auxLeg, pairEnd_idleLeg, map_mul, endTensorEnd_firstLeg,
      endTensorEnd_secondLeg]
    refine (congrArg (_ ∘ₗ ·) ((congrArg₂ (fun f g => (TensorProduct.rightComm k _ _ _).conj
      (LinearMap.rTensor V.V f) * (TensorProduct.assoc k _ _ _).symm.conj (LinearMap.lTensor _ g))
        (congrArg Units.val (𝓡.map_pairR V.dual Z hd hZ))
        (congrArg Units.val (𝓡.map_pairR V Z hV hZ))).trans
          (𝓡.rMatrix_tensor_left V.dual V Z hd hV hZ).symm)).trans ?_
    refine (𝓡.rMatrix_natural_left _ Z _ hZ 𝓡.trivial_mem (isRepHom_dual_evaluation V)).trans ?_
    rw [rMatrix_trivial_left 𝓡 Z 𝓡.trivial_mem hZ]
    rfl
  have h' := congrArg (φ.toLinearMap.lTensor _) h
  rw [← contractPair_map, ← contractPair_map, map_mul, ← auxLeg_eq_map, ← idleLeg_eq_map,
    map_one] at h'
  have h'' := contractPair_mul_right h'
    (idleLeg k (Module.Dual k V.V) V.V φ ((𝓡.pairR V Z hV hZ)⁻¹).val)
  rwa [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one, one_mul] at h''

set_option maxHeartbeats 1600000 in
/-- The inverse of `R₂₁` on `V* ⊗ Z` contracts to `R₂₁` on `V ⊗ Z`. -/
theorem contractPair_pairS (φ : Module.End k Z.V →ₐ[k] T) :
    contractPair (contractLeft k V.V) T
        (auxLeg k (Module.Dual k V.V) V.V φ ((𝓡.pairS V.dual Z (𝓡.dual_mem V hV) hZ)⁻¹).val) =
      contractPair (contractLeft k V.V) T
        (idleLeg k (Module.Dual k V.V) V.V φ (𝓡.pairS V Z hV hZ).val) := by
  have hd := 𝓡.dual_mem V hV
  have h : contractPair (contractLeft k V.V) (Module.End k Z.V)
      (idleLeg k (Module.Dual k V.V) V.V (AlgHom.id k _) (𝓡.pairS V Z hV hZ).val *
        auxLeg k (Module.Dual k V.V) V.V (AlgHom.id k _) (𝓡.pairS V.dual Z hd hZ).val) =
      contractPair (contractLeft k V.V) (Module.End k Z.V) 1 := by
    refine contractPair_eq_one V Z ?_
    rw [map_mul, pairEnd_auxLeg, pairEnd_idleLeg, map_mul, endTensorEnd_firstLeg,
      endTensorEnd_secondLeg]
    refine (congrArg (_ ∘ₗ ·) ((congrArg₂ (fun f g => (TensorProduct.assoc k _ _ _).symm.conj
      (LinearMap.lTensor _ g) * (TensorProduct.rightComm k _ _ _).conj (LinearMap.rTensor V.V f))
        (congrArg Units.val (𝓡.map_pairS V.dual Z hd hZ))
        (congrArg Units.val (𝓡.map_pairS V Z hV hZ))).trans
          (𝓡.rMatrixSwap_tensor_left V.dual V hd hV Z hZ).symm)).trans ?_
    refine (𝓡.rMatrixSwap_natural_left _ Z _ hZ 𝓡.trivial_mem
      (isRepHom_dual_evaluation V)).trans ?_
    rw [rMatrixSwap_trivial_left 𝓡 Z 𝓡.trivial_mem hZ]
    rfl
  have h' := congrArg (φ.toLinearMap.lTensor _) h
  rw [← contractPair_map, ← contractPair_map, map_mul, ← auxLeg_eq_map, ← idleLeg_eq_map,
    map_one] at h'
  have h'' := contractPair_mul_right h'
    (auxLeg k (Module.Dual k V.V) V.V φ ((𝓡.pairS V.dual Z hd hZ)⁻¹).val)
  rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one, one_mul] at h''
  exact h''.symm

/-- The operator `R` on `V* ⊗ V` in the tensor product of the endomorphism algebras. -/
abbrev dualPairR : (Module.End k (Module.Dual k V.V) ⊗[k] Module.End k V.V)ˣ :=
  𝓡.pairR V.dual V (𝓡.dual_mem V hV) hV

/-- The operator `R₂₁` on `V* ⊗ V` in the tensor product of the endomorphism algebras. -/
abbrev dualPairS : (Module.End k (Module.Dual k V.V) ⊗[k] Module.End k V.V)ˣ :=
  𝓡.pairS V.dual V (𝓡.dual_mem V hV) hV

/-- The inverse of `R₂₁ R` on `V* ⊗ V` contracts to `id ⊗ ν⁻²`. -/
theorem contractPair_monodromy :
    contractPair (contractLeft k V.V) T
        (pairLeg k (Module.Dual k V.V) V.V T ((dualPairS 𝓡 V hV * dualPairR 𝓡 V hV)⁻¹).val) =
      contractPair (contractLeft k V.V) T
        (pairLeg k (Module.Dual k V.V) V.V T
          ((1 : Module.End k (Module.Dual k V.V)) ⊗ₜ[k]
            ((𝓡.ribbon V hV * 𝓡.ribbon V hV)⁻¹).val)) := by
  have hd := 𝓡.dual_mem V hV
  have hT := 𝓡.tensor_mem V.dual V hd hV
  set Q := 𝓡.rMatrixSwap V.dual V hd hV * 𝓡.rMatrix V.dual V hd hV
  set N := Units.map (Module.End.lTensorAlgHom k V.V (Module.Dual k V.V)).toMonoidHom
    (𝓡.ribbon V hV * 𝓡.ribbon V hV)
  have h1 : contractLeft k V.V ∘ₗ Q.val = contractLeft k V.V ∘ₗ N.val := by
    have e1 := 𝓡.ribbon_natural _ _ hT 𝓡.trivial_mem _ (isRepHom_dual_evaluation V)
    rw [ribbon_trivial] at e1
    have e2 : (𝓡.ribbon _ hT).val * Q.val =
        TensorProduct.map (𝓡.ribbon V.dual hd).val (𝓡.ribbon V hV).val :=
      𝓡.ribbon_tensor V.dual V hd hV
    have e3 : contractLeft k V.V ∘ₗ
        TensorProduct.map (𝓡.ribbon V.dual hd).val (𝓡.ribbon V hV).val =
        contractLeft k V.V ∘ₗ N.val := by
      refine TensorProduct.ext' fun (φ : Module.Dual k V.V) v => ?_
      have e4 := LinearMap.congr_fun (𝓡.ribbon_dual V hV) φ
      refine Eq.trans ?_ (show φ ((𝓡.ribbon V hV).val ((𝓡.ribbon V hV).val v)) = _ from rfl)
      exact LinearMap.congr_fun e4 ((𝓡.ribbon V hV).val v)
    rw [← e3, ← e2, Module.End.mul_eq_comp, ← LinearMap.comp_assoc]
    exact congrArg (· ∘ₗ Q.val) e1.symm
  have hν : IsRepHom V.ρ V.ρ (𝓡.ribbon V hV * 𝓡.ribbon V hV).val :=
    (𝓡.ribbon_isRepHom V hV).comp (𝓡.ribbon_isRepHom V hV)
  have hc : Commute N Q := by
    refine Commute.mul_right (Units.ext ?_) (Units.ext ?_)
    · exact 𝓡.rMatrixSwap_natural_right V.dual V hd hV hV hν
    · exact 𝓡.rMatrix_natural_right V.dual V hd hV hV hν
  have h2 : contractLeft k V.V ∘ₗ (Q⁻¹).val = contractLeft k V.V ∘ₗ (N⁻¹).val := by
    have h3 := congrArg (· ∘ₗ ((N⁻¹).val * (Q⁻¹).val)) h1
    simp only [LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← Units.val_mul] at h3
    rw [show Q * (N⁻¹ * Q⁻¹) = N⁻¹ by rw [← mul_assoc, (hc.inv_left).symm.eq]; group,
      show N * (N⁻¹ * Q⁻¹) = Q⁻¹ by group] at h3
    exact h3.symm
  have hE : ∀ g : (Module.End k (Module.Dual k V.V) ⊗[k] Module.End k V.V)ˣ,
      contractPair (contractLeft k V.V) T (pairLeg k (Module.Dual k V.V) V.V T g.val) =
        (contractLeft k V.V ∘ₗ
          (Units.map (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
            (M := Module.Dual k V.V) (N := V.V)).toMonoidHom g).val) ⊗ₜ[k] 1 := fun g => rfl
  have hQ : Units.map (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (M := Module.Dual k V.V) (N := V.V)).toMonoidHom
        (dualPairS 𝓡 V hV * dualPairR 𝓡 V hV) = Q := by
    rw [map_mul]
    exact congrArg₂ (· * ·) (𝓡.map_pairS V.dual V hd hV) (𝓡.map_pairR V.dual V hd hV)
  refine (hE _).trans ?_
  rw [map_inv, hQ, h2]
  exact congrArg (· ⊗ₜ[k] (1 : T)) (congrArg (contractLeft k V.V ∘ₗ ·)
    (TensorProduct.ext' fun φ v => rfl))

variable {X : Type w} [Ring X] [Algebra k X]
  {a b : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X}

/-- The fused moment map of `V*` and `V` contracts to `1`. -/
theorem contractPair_moment (ha : 𝓡.IsFusionFamily a) (hb : 𝓡.IsFusionFamily b)
    (hab : 𝓡.IsCrossed a b) (φ : X →ₐ[k] T) :
    contractPair (contractLeft k V.V) T
        (pairLeg k (Module.Dual k V.V) V.V T ((dualPairR 𝓡 V hV)⁻¹).val *
          auxLeg k (Module.Dual k V.V) V.V φ
            (𝓡.momentMatrix V.dual (𝓡.dual_mem V hV) (a V.dual (𝓡.dual_mem V hV))
              (b V.dual (𝓡.dual_mem V hV))) *
          pairLeg k (Module.Dual k V.V) V.V T (dualPairR 𝓡 V hV).val *
          idleLeg k (Module.Dual k V.V) V.V φ (𝓡.momentMatrix V hV (a V hV) (b V hV))) =
      contractPair (contractLeft k V.V) T 1 := by
  have hd := 𝓡.dual_mem V hV
  have h : contractPair (contractLeft k V.V) X
      (pairLeg k (Module.Dual k V.V) V.V X ((dualPairR 𝓡 V hV)⁻¹).val *
          auxLeg k (Module.Dual k V.V) V.V (AlgHom.id k X)
            (𝓡.momentMatrix V.dual hd (a V.dual hd) (b V.dual hd)) *
          pairLeg k (Module.Dual k V.V) V.V X (dualPairR 𝓡 V hV).val *
          idleLeg k (Module.Dual k V.V) V.V (AlgHom.id k X)
            (𝓡.momentMatrix V hV (a V hV) (b V hV))) =
      contractPair (contractLeft k V.V) X 1 := by
    have e : ∀ g : (Module.End k (Module.Dual k V.V) ⊗[k] Module.End k V.V)ˣ,
        pairEnd k (Module.Dual k V.V) V.V (pairLeg k (Module.Dual k V.V) V.V X g.val) =
          (Units.map (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
            (M := Module.Dual k V.V) (N := V.V)).toMonoidHom g).val ⊗ₜ[k] (1 : X) := fun g => rfl
    have hR : Units.map (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (M := Module.Dual k V.V) (N := V.V)).toMonoidHom (dualPairR 𝓡 V hV) =
        𝓡.rMatrix V.dual V hd hV := 𝓡.map_pairR V.dual V hd hV
    rw [contractPair_eq_llcomp, contractPair_eq_llcomp]
    simp only [map_mul (pairEnd k (Module.Dual k V.V) V.V),
      map_one (pairEnd k (Module.Dual k V.V) V.V), pairEnd_auxLeg, pairEnd_idleLeg, e, map_inv, hR]
    refine (congrArg _ (momentMatrix_fusion hab ha hb V.dual V hd hV).symm).trans
      ((momentMatrix_natural ha hb _ _ _ 𝓡.trivial_mem _ (isRepHom_dual_evaluation V)).trans ?_)
    rw [momentMatrix_trivial ha hb, Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def,
      LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
    rfl
  have h' := congrArg (φ.toLinearMap.lTensor _) h
  rw [← contractPair_map, ← contractPair_map] at h'
  simp only [map_mul, map_one, ← auxLeg_eq_map, ← idleLeg_eq_map] at h'
  have hp : ∀ g, Algebra.TensorProduct.map (AlgHom.id k _) φ
      (pairLeg k (Module.Dual k V.V) V.V X g) = pairLeg k (Module.Dual k V.V) V.V T g :=
    fun g => congrArg (g ⊗ₜ[k] ·) (map_one φ)
  rwa [hp, hp] at h'

end Hopf.RibbonCompletion

end
