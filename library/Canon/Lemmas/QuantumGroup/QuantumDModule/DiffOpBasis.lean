/-
Jordan's algebra of differential operators is the tensor product of its two parts.
-/
import Canon.Lemmas.FurtherTheory.QuantumDModule.PairValue
import Canon.Lemmas.QuantumGroup.QuantumDModule.DiffOpLift
import Canon.Lemmas.QuantumGroup.QuantumDModule.FunctionRep
import Canon.Lemmas.QuantumGroup.QuantumDModule.ProductForm
import Canon.Lemmas.QuantumGroup.QuantumDModule.TranslationMatrix

/-!
# Jordan's algebra `D_U` is `A ⊗ U`

Jordan's algebra of differential operators `D_U` is given by generators and relations. As a vector
space it is the tensor product of the space `O` of the matrix coefficients, on which it has the
product of the reflection equation algebra `A`, and of `U`: multiplication is a bijection of `O ⊗ U`
onto `D_U` (`DiffOp.bijective_mul_ofA_ofU`). The relations put every element in this form, and the
action of `D_U` on `U ⊗ U` shows that there is no other relation.

## Main definitions

* `Hopf.RibbonCompletion.DiffOp.ofA`: the copy of `O` in `D_U`.
-/

open TensorProduct QuantumDModule FurtherTheory FurtherNotions.QuantumDModule
open Hopf.RibbonCompletion.FunctionRep (entry_lTensor entry_sandwich)

noncomputable section

namespace Hopf.RibbonCompletion.DiffOp

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U]

/-- An entry of a matrix times an element of the algebra. -/
theorem entry_mul_one_tmul {E X : Type*} [AddCommGroup E] [Module k E] [Ring X] [Algebra k X]
    (ω : Module.Dual k (Module.End k E)) (b : X) (t : Module.End k E ⊗[k] X) :
    entry X ω (t * 1 ⊗ₜ[k] b) = entry X ω t * b := by
  have e := (entry_sandwich ω 1 b t).1
  rwa [← Algebra.TensorProduct.one_def, one_mul] at e

variable (𝓡 : RibbonCompletion k U) [𝓡.LOperators]

section Pair

variable {X : Type*} [Ring X] [Algebra k X] {i j : Module.End k U →ₐ[k] X}
  (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)

variable (i j) in
/-- The matrix `P_W` of a first copy of `U` times the translation of a second. -/
def translatedDiag : Module.End k W.V ⊗[k] X :=
  onEntries i W.V (regularDiag 𝓡 W hW) * onEntries j W.V (translationMatrix W)

/-- The matrices `P_W` times the translations are a diagonal family. -/
theorem isDiagonalFamily_translatedDiag (hij : ∀ e f, Commute (i e) (j f)) :
    IsDiagonalFamily 𝓡 (i.comp (Algebra.lmul k U)) (translatedDiag 𝓡 i j) where
  trivial := by
    rw [translatedDiag, (regularDiag_trivial 𝓡).1, translationMatrix_trivial, map_one, map_one,
      mul_one]
  natural V W hV hW f hf := by
    unfold translatedDiag onEntries
    rw [map_id_eq_lTensor, map_id_eq_lTensor, map_id_eq_lTensor, map_id_eq_lTensor]
    exact (intertwines_lTensor _ (intertwines_regularDiag 𝓡 hV hW hf)).mul
      (intertwines_lTensor _ (translationMatrix_natural V W hf))
  tensor V W hV hW := by
    simp only [translatedDiag, map_mul]
    refine (Commute.mul_mul_mul_comm (commute_legs (fun y z => (hij z y).symm) _ _) _ _).trans ?_
    have h := congrArg (onEntries j (V.V ⊗[k] W.V)) (translationMatrix_tensor V W)
    rw [map_mul, map_id_firstLeg, map_id_secondLeg] at h
    rw [(onEntries_regularDiag 𝓡 V W hV hW _).1, h]
    exact mul_assoc _ _ _
  move V W hV hW := by
    have h₁ := (onEntries_regularDiag 𝓡 V W hV hW i).2.1
    have h₂ := commute_legs (φ := i.comp (Algebra.lmul k U)) (ψ := j) (V := V.V) (W := W.V)
      (fun y z => hij (Algebra.lmul k U y) z) (𝓡.lPlus V hV).val (translationMatrix W)
    rw [translatedDiag, map_mul, ← mul_assoc]
    refine (congrArg (· * _) h₁).trans ?_
    rw [mul_assoc, mul_assoc]
    exact congrArg (_ * ·) h₂.eq

/-- The matrices `P_W` times the translations carry the action on the first copy to the diagonal
one. -/
theorem diagHom_mul_translatedDiag (hij : ∀ e f, Commute (i e) (j f)) (u : U) :
    diagHom k W.ρ (i.comp (Algebra.lmul k U)) u * translatedDiag 𝓡 i j W hW =
      translatedDiag 𝓡 i j W hW *
        ((1 : Module.End k W.V) ⊗ₜ[k] i.comp (Algebra.lmul k U) u) := by
  have e₁ : diagHom k W.ρ (i.comp (Algebra.lmul k U)) u =
      onEntries i W.V (diagHom k W.ρ (Algebra.lmul k U) u) := by
    change Algebra.TensorProduct.map _ _ (Coalgebra.comul u) =
      Algebra.TensorProduct.map _ _ (Algebra.TensorProduct.map _ _ (Coalgebra.comul u))
    generalize (Coalgebra.comul u : U ⊗[k] U) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add p q hp hq => simp only [map_add, hp, hq]
  have e₂ : ∀ (e : Module.End k U) (t : Module.End k W.V ⊗[k] Module.End k U),
      Commute ((1 : Module.End k W.V) ⊗ₜ[k] i e) (onEntries j W.V t) := fun e t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f x => simp [commute_iff_eq, (hij e x).eq]
    | add p q hp hq => rw [map_add]; exact hp.add_right hq
  have h := congrArg (onEntries i W.V) (diagHom_mul_regularDiag 𝓡 W hW u)
  rw [map_mul, map_mul, ← e₁, Algebra.TensorProduct.map_tmul, map_one] at h
  rw [translatedDiag, ← mul_assoc, h, mul_assoc, mul_assoc]
  exact congrArg (_ * ·) (e₂ _ _).eq

/-- The products of entries of `A_W` and elements of `U` in the action on two copies of `U`. -/
theorem exists_algHom_pair (hij : ∀ e f, Commute (i e) (j f)) :
    ∃ ψ : 𝓡.DiffOp →ₐ[k] X, ∀ (W : FDRep k U) (hW : 𝓡.category W)
      (ω : Module.Dual k (Module.End k W.V)) (x : U),
      ψ (entry _ ω (matA 𝓡 W hW) * ofU 𝓡 x) = entry _ ω (translatedDiag 𝓡 i j W hW *
        onEntries (i.comp (Algebra.lmul k U)) W.V ((𝓡.lPlus W hW).val * 1 ⊗ₜ[k] x)) := by
  obtain ⟨ψ, hψ, hA⟩ := exists_algHom (isDiagonalFamily_translatedDiag 𝓡 hij)
    fun W hW u => diagHom_mul_translatedDiag 𝓡 W hW hij u
  refine ⟨ψ, fun W hW ω x => ?_⟩
  have e₁ : ψ (entry _ ω (matA 𝓡 W hW)) = entry _ ω (translatedDiag 𝓡 i j W hW *
      onEntries (i.comp (Algebra.lmul k U)) W.V (𝓡.lPlus W hW).val) := by
    refine Eq.trans ?_ (congrArg (entry _ ω) (hA W hW))
    rw [map_id_eq_lTensor]
    exact (entry_lTensor ψ.toLinearMap _ _).symm
  rw [map_mul ψ, e₁, hψ, ← entry_mul_one_tmul, mul_assoc, map_mul (onEntries _ _),
    Algebra.TensorProduct.map_tmul, map_one]

end Pair

section Value

variable (W : FDRep k U) (hW : 𝓡.category W)

/-- The value of an operator on `U ⊗ U` at `1 ⊗ y`, with the counit on the second factor. -/
def valueOne (y : U) : Module.End k (U ⊗[k] U) →ₗ[k] U :=
  (TensorProduct.rid k U).toLinearMap ∘ₗ (Coalgebra.counit (R := k)).lTensor U ∘ₗ
    LinearMap.applyₗ ((1 : U) ⊗ₜ[k] y)

/-- The map `(f ⊗ u, z) ↦ (ρ_W ⊗ id) Δ(u) z (f ⊗ 1)`. -/
def spreadBy : Module.End k W.V ⊗[k] U →ₗ[k]
    Module.End k W.V ⊗[k] U →ₗ[k] Module.End k W.V ⊗[k] U :=
  TensorProduct.lift ((LinearMap.llcomp k _ _ _).compl₁₂
    ((LinearMap.mul k (Module.End k W.V ⊗[k] U)).flip ∘ₗ (TensorProduct.mk k _ U).flip 1)
    (LinearMap.mul k (Module.End k W.V ⊗[k] U) ∘ₗ (diagOn W).toLinearMap))

theorem spreadBy_tmul (f : Module.End k W.V) (u : U) (z : Module.End k W.V ⊗[k] U) :
    spreadBy W (f ⊗ₜ[k] u) z = diagOn W u * z * f ⊗ₜ[k] 1 := rfl

theorem counitValue_translationMatrix (y : U) :
    counitValue W.V y (translationMatrix W) = W.ρ y := by
  have e : ∀ t : U ⊗[k] U, counitLeg W.V (Algebra.TensorProduct.map W.ρ (AlgHom.id k U)
      (TensorProduct.comm k U U t)) =
        W.ρ (TensorProduct.lid k U ((Coalgebra.counit (R := k)).rTensor U t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add p q hp hq => simp only [map_add, hp, hq]
  refine (congrArg (counitLeg W.V) (valueAt_translationMatrix W y)).trans
    ((e (Coalgebra.comul y)).trans ?_)
  rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

/-- The value at `1 ⊗ y` of the diagonal family times a matrix of the action. -/
theorem valueOne_translatedDiag (y : U) (z : Module.End k W.V ⊗[k] U) :
    (valueOne y).lTensor _ (translatedDiag 𝓡 (Module.End.rTensorAlgHom k U U)
        (Module.End.lTensorAlgHom k U U) W hW *
          onEntries ((Module.End.rTensorAlgHom k U U).comp (Algebra.lmul k U)) W.V z) =
      spreadBy W z ((𝓡.lMinus W hW).val * W.ρ y ⊗ₜ[k] 1) := by
  have e : ∀ (s t : Module.End k W.V ⊗[k] Module.End k U) (f : Module.End k W.V) (u : U),
      (valueOne y).lTensor _ (onEntries (Module.End.rTensorAlgHom k U U) W.V s *
        onEntries (Module.End.lTensorAlgHom k U U) W.V t *
          f ⊗ₜ[k] Module.End.rTensorAlgHom k U U (Algebra.lmul k U u)) =
      evalMatrix _ u s * (counitValue W.V y t * f) ⊗ₜ[k] 1 := fun s t f u => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, add_mul, hp, hq]
    | tmul g a =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, add_mul, mul_add, add_tmul, hp, hq]
      | tmul h b =>
        have hv : valueOne y (Module.End.rTensorAlgHom k U U a * Module.End.lTensorAlgHom k U U b *
            Module.End.rTensorAlgHom k U U (Algebra.lmul k U u)) =
              Coalgebra.counit (R := k) (b y) • a u := by
          have h₁ : (Module.End.rTensorAlgHom k U U a * Module.End.lTensorAlgHom k U U b *
              Module.End.rTensorAlgHom k U U (Algebra.lmul k U u)) ((1 : U) ⊗ₜ[k] y) =
                a (u * 1) ⊗ₜ[k] b y := rfl
          exact (congrArg (fun t => TensorProduct.rid k U
            ((Coalgebra.counit (R := k)).lTensor U t)) h₁).trans (by simp)
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, hv]
        simp [counitValue, mul_assoc, TensorProduct.smul_tmul']
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, mul_add, LinearMap.add_apply, hp, hq]
  | tmul f u =>
    refine (e _ _ f u).trans ?_
    rw [evalMatrix_regularDiag, counitValue_translationMatrix, spreadBy_tmul, mul_assoc, mul_assoc,
      mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

end Value

section Dual

/-- The map `f ⊗ u ↦ ∑ f (θ(u₍₁₎) ·) ⊗ u₍₂₎`. -/
def turnDual (θ : U →ₗ[k] U) : Module.Dual k U ⊗[k] U →ₗ[k] Module.Dual k U ⊗[k] U :=
  TensorProduct.lift (LinearMap.lcomp k _ Coalgebra.comul ∘ₗ LinearMap.rTensorHom U ∘ₗ
    LinearMap.lcomp k _ (LinearMap.mul k U ∘ₗ θ) ∘ₗ LinearMap.llcomp k U U k)

theorem turnDual_tmul (θ : U →ₗ[k] U) (f : Module.Dual k U) (u : U) :
    turnDual θ (f ⊗ₜ[k] u) =
      (LinearMap.llcomp k U U k f ∘ₗ LinearMap.mul k U ∘ₗ θ).rTensor U (Coalgebra.comul u) := rfl

/-- Turning back by the antipode. -/
theorem turnDual_antipode (t : Module.Dual k U ⊗[k] U) :
    turnDual (HopfAlgebra.antipode k) (turnDual LinearMap.id t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul f u =>
    let Φ : U ⊗[k] (U ⊗[k] U) →ₗ[k] Module.Dual k U ⊗[k] U :=
      (LinearMap.llcomp k U U k f ∘ₗ LinearMap.mul k U ∘ₗ LinearMap.mul' k U ∘ₗ
        (HopfAlgebra.antipode k).lTensor U).rTensor U ∘ₗ
          (TensorProduct.assoc k U U U).symm.toLinearMap
    have e₁ : ∀ s : U ⊗[k] U, turnDual (HopfAlgebra.antipode k)
        ((LinearMap.llcomp k U U k f ∘ₗ LinearMap.mul k U ∘ₗ LinearMap.id).rTensor U s) =
          Φ ((Coalgebra.comul (R := k)).lTensor U s) := fun s => by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul a b =>
        rw [LinearMap.rTensor_tmul, turnDual_tmul, LinearMap.lTensor_tmul]
        generalize (Coalgebra.comul b : U ⊗[k] U) = r
        induction r using TensorProduct.induction_on with
        | zero => simp
        | add p q hp hq => simp only [map_add, tmul_add, hp, hq]
        | tmul c d => exact congrArg (· ⊗ₜ[k] d) (LinearMap.ext fun y => by simp [mul_assoc])
    have e₂ : ∀ s : U ⊗[k] U, Φ (TensorProduct.assoc k U U U
        ((Coalgebra.comul (R := k)).rTensor U s)) =
          f ⊗ₜ[k] TensorProduct.lid k U ((Coalgebra.counit (R := k)).rTensor U s) := fun s => by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, tmul_add, hp, hq]
      | tmul a b =>
        simp only [Φ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
          LinearMap.rTensor_tmul, HopfAlgebra.mul_antipode_lTensor_comul_apply,
          TensorProduct.lid_tmul, ← TensorProduct.smul_tmul]
        exact congrArg (· ⊗ₜ[k] b) (LinearMap.ext fun y => by
          simp [Algebra.algebraMap_eq_smul_one])
    rw [turnDual_tmul, e₁]
    refine (congrArg Φ (LinearMap.congr_fun Coalgebra.coassoc u).symm).trans ?_
    refine (e₂ (Coalgebra.comul u)).trans ?_
    rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

/-- An element of `U* ⊗ U` is determined by its values. -/
theorem eq_zero_of_applyₗ {t : Module.Dual k U ⊗[k] U}
    (h : ∀ y : U, TensorProduct.lid k U ((LinearMap.applyₗ y).rTensor U t) = 0) : t = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k U
  have e : ∀ (s : Module.Dual k U ⊗[k] U) i y, TensorProduct.equivFinsuppOfBasisRight b s i y =
      b.repr (TensorProduct.lid k U ((LinearMap.applyₗ y).rTensor U s)) i := fun s i y => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, Finsupp.add_apply, LinearMap.add_apply, hp, hq]
    | tmul f u => simp [mul_comm]
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective (Finsupp.ext fun i =>
    LinearMap.ext fun y => ?_)
  rw [e, h, map_zero, map_zero]
  rfl

end Dual

section Injective

variable (W : FDRep k U) (hW : 𝓡.category W)

omit [𝓡.LOperators] in
/-- The inverses of a natural family of units lie in the image of the representation. -/
theorem exists_map_eq_inv {m : ∀ W, 𝓡.category W → (Module.End k W.V ⊗[k] U)ˣ}
    (hm : ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W) (f : V.V →ₗ[k] W.V),
      IsRepHom V.ρ W.ρ f → Intertwines f (m V hV).val (m W hW).val) :
    ∃ t : U ⊗[k] U, Algebra.TensorProduct.map W.ρ (AlgHom.id k U) t = ((m W hW)⁻¹).val := by
  obtain ⟨t, ht⟩ := mem_range_of_natural (𝓡 := 𝓡) (fun W hW => ((m W hW)⁻¹).val)
    (fun V W hV hW f hf => (hm V W hV hW f hf).inv) W hW
  refine ⟨t, Eq.trans ?_ ht⟩
  clear ht
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The values of a relation in the action on `U ⊗ U`. -/
theorem sum_entry_spreadBy {ι : Type*} {s : Finset ι} {ω : ι → Module.Dual k (Module.End k W.V)}
    {x : ι → U} (h : ∑ i ∈ s, entry _ (ω i) (matA 𝓡 W hW) * ofU 𝓡 (x i) = 0) (y : U) :
    ∑ i ∈ s, entry _ (ω i) (spreadBy W ((𝓡.lPlus W hW).val * 1 ⊗ₜ[k] x i)
      ((𝓡.lMinus W hW).val * W.ρ y ⊗ₜ[k] 1)) = 0 := by
  obtain ⟨ψ, hψ⟩ := exists_algHom_pair 𝓡 (commute_rTensor_lTensor (k := k) (U := U))
  have e := congrArg (fun d => valueOne y (ψ d)) h
  simp only [map_sum, map_zero, hψ] at e
  refine (Finset.sum_congr rfl fun i _ => ?_).trans e
  rw [← valueOne_translatedDiag]
  exact entry_lTensor (valueOne y) _ _

omit [𝓡.LOperators] in
/-- A unit before the scalar factor can be dropped. -/
theorem sum_entry_spreadBy_of_unit {ι : Type*} {s : Finset ι}
    {ω : ι → Module.Dual k (Module.End k W.V)} {z : ι → Module.End k W.V ⊗[k] U}
    {m : (Module.End k W.V ⊗[k] U)ˣ} {τ : U ⊗[k] U}
    (hτ : Algebra.TensorProduct.map W.ρ (AlgHom.id k U) τ = (m⁻¹).val)
    (h : ∀ y, ∑ i ∈ s, entry _ (ω i) (spreadBy W (z i) (m.val * W.ρ y ⊗ₜ[k] 1)) = 0) (y : U) :
    ∑ i ∈ s, entry _ (ω i) (spreadBy W (z i) (W.ρ y ⊗ₜ[k] 1)) = 0 := by
  have h₂ : ∀ t : U ⊗[k] U, ∑ i ∈ s, entry _ (ω i) (spreadBy W (z i)
      (m.val * Algebra.TensorProduct.map W.ρ (AlgHom.id k U) t)) = 0 := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, mul_add, Finset.sum_add_distrib, hp, hq, add_zero]
    | tmul a b =>
      have e : ∀ z m : Module.End k W.V ⊗[k] U,
          spreadBy W z (m * 1 ⊗ₜ[k] b) = spreadBy W z m * 1 ⊗ₜ[k] b := fun z m => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add p q hp hq => simp only [map_add, LinearMap.add_apply, add_mul, hp, hq]
        | tmul f u =>
          simp only [spreadBy_tmul, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
            mul_one]
      have e' : W.ρ a ⊗ₜ[k] b = W.ρ a ⊗ₜ[k] (1 : U) * 1 ⊗ₜ[k] b := by simp
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, e']
      simp only [← mul_assoc, e, entry_mul_one_tmul, ← Finset.sum_mul, h, zero_mul]
  have e := h₂ (τ * y ⊗ₜ[k] 1)
  rw [map_mul, hτ, Units.mul_inv_cancel_left, Algebra.TensorProduct.map_tmul, map_one] at e
  exact e

/-- The forms `y ↦ ω (ρ(y) f)` on `U`. -/
def formAt (ω : Module.Dual k (Module.End k W.V)) : Module.End k W.V →ₗ[k] Module.Dual k U :=
  LinearMap.lcomp k k W.ρ.toLinearMap ∘ₗ LinearMap.llcomp k _ _ _ ω ∘ₗ
    (LinearMap.mul k (Module.End k W.V)).flip

theorem formAt_apply (ω : Module.Dual k (Module.End k W.V)) (f : Module.End k W.V) (y : U) :
    formAt W ω f y = ω (W.ρ y * f) := rfl

omit [𝓡.LOperators] in
/-- The coproducts in a relation can be dropped. -/
theorem sum_entry_mul_eq_zero {ι : Type*} {s : Finset ι}
    {ω : ι → Module.Dual k (Module.End k W.V)} {z : ι → Module.End k W.V ⊗[k] U}
    (h : ∀ y, ∑ i ∈ s, entry _ (ω i) (spreadBy W (z i) (W.ρ y ⊗ₜ[k] 1)) = 0) (y : U) :
    ∑ i ∈ s, entry _ (ω i) (W.ρ y ⊗ₜ[k] 1 * z i) = 0 := by
  have e₁ : ∀ (ω : Module.Dual k (Module.End k W.V)) (z : Module.End k W.V ⊗[k] U) (y : U),
      TensorProduct.lid k U ((LinearMap.applyₗ y).rTensor U
        (turnDual LinearMap.id ((formAt W ω).rTensor U z))) =
          entry _ ω (spreadBy W z (W.ρ y ⊗ₜ[k] 1)) := fun ω z y => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | tmul f u =>
      rw [LinearMap.rTensor_tmul, turnDual_tmul, spreadBy_tmul]
      change _ = entry _ ω (Algebra.TensorProduct.map W.ρ (AlgHom.id k U) (Coalgebra.comul u) *
        _ * _)
      generalize (Coalgebra.comul u : U ⊗[k] U) = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, add_mul, hp, hq]
      | tmul a b => simp [entry, formAt_apply, mul_assoc]
  have e₂ : ∀ (ω : Module.Dual k (Module.End k W.V)) (z : Module.End k W.V ⊗[k] U) (y : U),
      TensorProduct.lid k U ((LinearMap.applyₗ y).rTensor U ((formAt W ω).rTensor U z)) =
        entry _ ω (W.ρ y ⊗ₜ[k] 1 * z) := fun ω z y => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, mul_add, hp, hq]
    | tmul f u => simp [entry, formAt_apply]
  have h₀ : turnDual LinearMap.id (∑ i ∈ s, (formAt W (ω i)).rTensor U (z i)) = 0 :=
    eq_zero_of_applyₗ fun y => by simp only [map_sum, e₁, h]
  have h₁ := turnDual_antipode (∑ i ∈ s, (formAt W (ω i)).rTensor U (z i))
  rw [h₀, map_zero] at h₁
  have h₂ := congrArg (fun t => TensorProduct.lid k U ((LinearMap.applyₗ y).rTensor U t)) h₁
  simpa only [map_sum, map_zero, e₂] using h₂.symm

/-- **The products of coefficients and elements of `U` are independent.** -/
theorem sum_smul_eq_zero {ι : Type*} {s : Finset ι} {ω : ι → Module.Dual k (Module.End k W.V)}
    {x : ι → U} (h : ∑ i ∈ s, entry _ (ω i) (matA 𝓡 W hW) * ofU 𝓡 (x i) = 0) (y : U) :
    ∑ i ∈ s, ω i (W.ρ y) • x i = 0 := by
  obtain ⟨τ, hτ⟩ := exists_map_eq_inv 𝓡 W hW (m := 𝓡.lMinus) 𝓡.lMinus_natural
  have h₁ := sum_entry_mul_eq_zero W
    (sum_entry_spreadBy_of_unit W hτ (sum_entry_spreadBy 𝓡 W hW h))
  -- without the L-operator
  obtain ⟨τ', hτ'⟩ := exists_map_eq_inv 𝓡 W hW (m := 𝓡.lPlus) 𝓡.lPlus_natural
  have h₂ : ∀ t : U ⊗[k] U, ∑ i ∈ s, entry _ (ω i) (Algebra.TensorProduct.map W.ρ
      (AlgHom.id k U) t * ((𝓡.lPlus W hW).val * 1 ⊗ₜ[k] x i)) = 0 := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, add_mul, Finset.sum_add_distrib, hp, hq, add_zero]
    | tmul a b =>
      have e : W.ρ a ⊗ₜ[k] b = 1 ⊗ₜ[k] b * W.ρ a ⊗ₜ[k] (1 : U) := by simp
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, e]
      simp only [mul_assoc, (entry_sandwich _ 1 _ _).2, ← Finset.mul_sum, h₁, mul_zero]
  have h₃ := h₂ (y ⊗ₜ[k] 1 * τ')
  rw [map_mul, hτ', Algebra.TensorProduct.map_tmul, map_one] at h₃
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h₃
  rw [mul_assoc, Units.inv_mul_cancel_left, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rfl

end Injective

omit [𝓡.LOperators] in
variable {𝓡} in
/-- Every element of `O ⊗ U` comes from one module. -/
theorem exists_coefficient_rTensor (z : 𝓡.coefficientSpace ⊗[k] U) :
    ∃ (W : FDRep k U) (hW : 𝓡.category W) (t : Module.Dual k (Module.End k W.V) ⊗[k] U),
      (𝓡.coefficient W hW).rTensor U t = z := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨_, 𝓡.trivial_mem, 0, map_zero _⟩
  | tmul c x =>
    obtain ⟨W, hW, ω, rfl⟩ := exists_coefficient c
    exact ⟨W, hW, ω ⊗ₜ[k] x, rfl⟩
  | add p q hp hq =>
    obtain ⟨V, hV, s, rfl⟩ := hp
    obtain ⟨W, hW, t, rfl⟩ := hq
    -- the coefficients of a module are coefficients of a direct sum
    let e₁ : Module.Dual k (Module.End k V.V) →ₗ[k] Module.Dual k (Module.End k (V.V × W.V)) :=
      (LinearMap.llcomp k V.V (V.V × W.V) V.V (LinearMap.fst k V.V W.V) ∘ₗ
        LinearMap.lcomp k (V.V × W.V) (LinearMap.inl k V.V W.V)).dualMap
    let e₂ : Module.Dual k (Module.End k W.V) →ₗ[k] Module.Dual k (Module.End k (V.V × W.V)) :=
      (LinearMap.llcomp k W.V (V.V × W.V) W.V (LinearMap.snd k V.V W.V) ∘ₗ
        LinearMap.lcomp k (V.V × W.V) (LinearMap.inr k V.V W.V)).dualMap
    have h₁ : 𝓡.coefficient ⟨V.V × W.V, prodRep V.ρ W.ρ⟩ (𝓡.prod_mem V W hV hW) ∘ₗ e₁ =
        𝓡.coefficient V hV :=
      LinearMap.ext fun ω => Subtype.ext (LinearMap.ext fun u => congrArg ω rfl)
    have h₂ : 𝓡.coefficient ⟨V.V × W.V, prodRep V.ρ W.ρ⟩ (𝓡.prod_mem V W hV hW) ∘ₗ e₂ =
        𝓡.coefficient W hW :=
      LinearMap.ext fun ω => Subtype.ext (LinearMap.ext fun u => congrArg ω rfl)
    refine ⟨_, 𝓡.prod_mem V W hV hW, e₁.rTensor U s + e₂.rTensor U t, ?_⟩
    rw [map_add, ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply, h₁, h₂]

/-- The copy of `O` in `D_U`: the reflection equation algebra `A`. -/
def ofA : 𝓡.coefficientSpace →ₗ[k] 𝓡.DiffOp :=
  (proj 𝓡).toLinearMap ∘ₗ TensorAlgebra.ι k ∘ₗ LinearMap.inl k _ _

/-- The entries of `A_W` are the matrix coefficients in `A`. -/
theorem entry_matA (W : FDRep k U) (hW : 𝓡.category W) (ω : Module.Dual k (Module.End k W.V)) :
    entry _ ω (matA 𝓡 W hW) = ofA 𝓡 (𝓡.coefficient W hW ω) := by
  rw [matA, generatorMatrix, ← LinearMap.lTensor_comp_apply]
  exact lid_rTensor_canonicalElement 𝓡 (ofA 𝓡) W hW ω

set_option maxSynthPendingDepth 3 in
/-- The multiplication `O ⊗ U → D_U` is injective. -/
theorem injective_mul_ofA_ofU : Function.Injective
    (LinearMap.mul' k 𝓡.DiffOp ∘ₗ TensorProduct.map (ofA 𝓡) (ofU 𝓡).toLinearMap) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨W, hW, t, rfl⟩ := exists_coefficient_rTensor z
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset t
  have h := sum_smul_eq_zero 𝓡 W hW (s := s) (ω := Prod.fst) (x := Prod.snd) (by
    simpa [entry_matA] using hz)
  have hinj : Function.Injective ((𝓡.coefficientSpace.subtype).rTensor U) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
  refine hinj ((eq_zero_of_applyₗ fun y => ?_).trans (map_zero _).symm)
  simp only [map_sum]
  exact h y

/-- The copies of `O` and `U` in `D_U` are closed under products, and `O` is put on the left. -/
theorem range_mul_range :
    LinearMap.range (ofA 𝓡) * LinearMap.range (ofA 𝓡) ≤ LinearMap.range (ofA 𝓡) ∧
      LinearMap.range (ofU 𝓡).toLinearMap * LinearMap.range (ofU 𝓡).toLinearMap ≤
        LinearMap.range (ofU 𝓡).toLinearMap ∧
      LinearMap.range (ofU 𝓡).toLinearMap * LinearMap.range (ofA 𝓡) ≤
        LinearMap.range (ofA 𝓡) * LinearMap.range (ofU 𝓡).toLinearMap := by
  refine ⟨Submodule.mul_le.2 ?_, Submodule.mul_le.2 ?_, Submodule.mul_le.2 ?_⟩
  · rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩
    obtain ⟨V, hV, ω, rfl⟩ := exists_coefficient c
    obtain ⟨W, hW, ψ, rfl⟩ := exists_coefficient d
    refine ⟨𝓡.coefficient _ (𝓡.tensor_mem V W hV hW) (productForm 𝓡 V W hV hW ω ψ), ?_⟩
    rw [← entry_matA, ← entry_matA, ← entry_matA]
    exact lid_rTensor_productForm 𝓡 V W hV hW (isFusionFamily_matA 𝓡) ω ψ
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨x * y, map_mul (ofU 𝓡) x y⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨c, rfl⟩
    obtain ⟨W, hW, ω, rfl⟩ := exists_coefficient c
    have hgen : ∀ ω : Module.Dual k (Module.End k W.V),
        proj 𝓡 (entry _ ω (generatorMatrix 𝓡 W hW)) = ofA 𝓡 (𝓡.coefficient W hW ω) := fun ω =>
      (entry_lTensor (proj 𝓡).toLinearMap ω _).symm.trans (entry_matA 𝓡 W hW ω)
    -- the right side of the commutation rule
    have key : ∀ t : U ⊗[k] U, proj 𝓡 (entry _ ω (moveRight 𝓡 W hW t)) ∈
        LinearMap.range (ofA 𝓡) * LinearMap.range (ofU 𝓡).toLinearMap := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simpa only [map_add] using add_mem hp hq
      | tmul a b =>
        have e : ∀ (f : Module.End k W.V) (z : Module.End k W.V ⊗[k] U),
            proj 𝓡 (entry _ ω (f ⊗ₜ[k] 1 * generatorMatrix 𝓡 W hW *
              (generatorU 𝓡).lTensor _ z)) ∈
                LinearMap.range (ofA 𝓡) * LinearMap.range (ofU 𝓡).toLinearMap := fun f z => by
          induction z using TensorProduct.induction_on with
          | zero => simp
          | add p q hp hq => simpa only [map_add, mul_add] using add_mem hp hq
          | tmul g u =>
            have e' : ∀ m : Module.End k W.V ⊗[k] TensorAlgebra k (𝓡.coefficientSpace × U),
                entry _ ω (f ⊗ₜ[k] 1 * m * g ⊗ₜ[k] generatorU 𝓡 u) =
                  entry _ (ω ∘ₗ LinearMap.mulLeft k f ∘ₗ LinearMap.mulRight k g) m *
                    generatorU 𝓡 u := fun m => by
              induction m using TensorProduct.induction_on with
              | zero => simp
              | add p q hp hq => simp only [mul_add, add_mul, map_add, hp, hq]
              | tmul h y => simp [entry, mul_assoc]
            rw [LinearMap.lTensor_tmul, e', map_mul, hgen]
            exact Submodule.mul_mem_mul ⟨_, rfl⟩ ⟨u, rfl⟩
        exact e _ _
    have h := RingQuot.mkAlgHom_rel (s := Rel 𝓡) k
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨W, hW, x, ω, rfl, rfl⟩))))
    rw [(entry_sandwich ω 1 _ _).2, map_mul] at h
    refine Eq.subst (motive := (· ∈ _)) ?_ (key (Coalgebra.comul x))
    exact h.symm.trans (congrArg (ofU 𝓡 x * ·) (hgen ω))

/-- **Jordan's algebra `D_U` is `A ⊗ U`**: multiplication of the generators in `O`, on which `D_U`
has the product of the reflection equation algebra `A`, with those in `U` is a linear bijection of
`O ⊗ U` onto `D_U`. -/
theorem bijective_mul_ofA_ofU : Function.Bijective
    (LinearMap.mul' k 𝓡.DiffOp ∘ₗ TensorProduct.map
      ((proj 𝓡).toLinearMap ∘ₗ TensorAlgebra.ι k ∘ₗ LinearMap.inl k 𝓡.coefficientSpace U)
      ((proj 𝓡).toLinearMap ∘ₗ TensorAlgebra.ι k ∘ₗ LinearMap.inr k 𝓡.coefficientSpace U)) := by
  refine ⟨injective_mul_ofA_ofU 𝓡, fun d => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := range_mul_range 𝓡
  set A := LinearMap.range (ofA 𝓡)
  set B := LinearMap.range (ofU 𝓡).toLinearMap
  have hA : (1 : 𝓡.DiffOp) ∈ A := by
    let ω : Module.Dual k (Module.End k (FDRep.trivial k U).V) := LinearMap.applyₗ (1 : k)
    refine ⟨𝓡.coefficient _ 𝓡.trivial_mem ω, (entry_matA 𝓡 _ _ _).symm.trans
      ((congrArg (entry _ ω) (isFusionFamily_matA 𝓡).trivial).trans ?_)⟩
    simp [entry, ω, Algebra.TensorProduct.one_def]
  have hB : (1 : 𝓡.DiffOp) ∈ B := ⟨1, map_one (ofU 𝓡)⟩
  have hmul : A * B * (A * B) ≤ A * B := by
    calc A * B * (A * B) = A * (B * A) * B := by simp only [mul_assoc]
      _ ≤ A * (A * B) * B := mul_le_mul' (mul_le_mul' le_rfl h₃) le_rfl
      _ = A * A * (B * B) := by simp only [mul_assoc]
      _ ≤ A * B := mul_le_mul' h₁ h₂
  have hd : d ∈ A * B := by
    obtain ⟨t, rfl⟩ : ∃ t, proj 𝓡 t = d := RingQuot.mkAlgHom_surjective k (Rel 𝓡) d
    induction t using TensorAlgebra.induction with
    | algebraMap r =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← mul_one (1 : 𝓡.DiffOp)]
      exact Submodule.smul_mem _ r (Submodule.mul_mem_mul hA hB)
    | ι p =>
      have e : proj 𝓡 (TensorAlgebra.ι k p) = ofA 𝓡 p.1 * 1 + 1 * ofU 𝓡 p.2 := by
        rw [mul_one, one_mul]
        have hp : p = (p.1, 0) + (0, p.2) := by simp
        exact (congrArg (fun q => proj 𝓡 (TensorAlgebra.ι k q)) hp).trans
          ((congrArg (proj 𝓡) (map_add _ _ _)).trans (map_add _ _ _))
      rw [e]
      exact add_mem (Submodule.mul_mem_mul ⟨_, rfl⟩ hB) (Submodule.mul_mem_mul hA ⟨_, rfl⟩)
    | mul s t hs ht => rw [map_mul]; exact hmul (Submodule.mul_mem_mul hs ht)
    | add s t hs ht => rw [map_add]; exact add_mem hs ht
  induction hd using Submodule.mul_induction_on' with
  | mem_mul_mem a ha b hb =>
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨x, rfl⟩ := hb
    exact ⟨c ⊗ₜ[k] x, rfl⟩
  | add a _ b _ ha hb =>
    obtain ⟨z, rfl⟩ := ha
    obtain ⟨z', rfl⟩ := hb
    exact ⟨z + z', map_add _ _ _⟩

end Hopf.RibbonCompletion.DiffOp

end
