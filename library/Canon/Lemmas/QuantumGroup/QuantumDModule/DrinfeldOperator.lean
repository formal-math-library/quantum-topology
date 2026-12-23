/-
The Drinfeld element of a universal R-matrix in a completion, acting on modules.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.RibbonRMatrix
import Canon.Lemmas.Hopf.Antipode
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# The Drinfeld element in a completion

Let `π` be a representation of a Hopf algebra `U` on `V` and `L = ∑ π a ⊗ b` an element of
`End V ⊗ U` that plays the part of `(π ⊗ id) R`. The Drinfeld element `u = ∑ S(b) a` acts on
`V` by `drinfeldOp π L`. If the square of the antipode is the conjugation by a group-like
element `g`, then `ν = g⁻¹ u` is the candidate for the ribbon element.

## Main definitions

* `Hopf.drinfeldOp`: the map `f ⊗ x ↦ π (S x) ∘ f`.
* `Hopf.twistOp`: the operator `π (S g) ∘ u` of a group-like `g`.

## Main results

* `Hopf.drinfeldOp_mul`: `u π(x) = π(S² x) u` if `R Δ(x) = Δᵒᵖ(x) R`.
* `Hopf.isRepHom_twistOp`, `Hopf.twistOp_natural`: `ν` is central and natural.
* `Hopf.twistOp_tensor`: `Δ(ν) R₂₁ R = ν ⊗ ν` if `(Δ ⊗ 1) R = R₁₃ R₂₃` and
  `(1 ⊗ Δ) R = R₁₃ R₁₂`.
-/

open scoped TensorProduct
open Coalgebra HopfAlgebra

noncomputable section

namespace Hopf

variable {k : Type*} [CommRing k] {U : Type*} [Ring U] [HopfAlgebra k U]
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {π : U →ₐ[k] Module.End k V} {σ : U →ₐ[k] Module.End k W}

/-- The map `f ⊗ x ↦ π (S x) ∘ f`; on `(π ⊗ id) R` it gives the action of the Drinfeld
element. -/
def drinfeldOp (π : U →ₐ[k] Module.End k V) : Module.End k V ⊗[k] U →ₗ[k] Module.End k V :=
  TensorProduct.lift
    ((LinearMap.mul k (Module.End k V) ∘ₗ π.toLinearMap ∘ₗ antipode k).flip)

/-- The value of `drinfeldOp` on a pure tensor. -/
@[simp]
theorem drinfeldOp_tmul (f : Module.End k V) (x : U) :
    drinfeldOp π (f ⊗ₜ[k] x) = π (antipode k x) * f := rfl

/-- A scalar matrix on the right comes out on the right. -/
theorem drinfeldOp_mul_tmul_one (Y : Module.End k V ⊗[k] U) (f : Module.End k V) :
    drinfeldOp π (Y * (f ⊗ₜ[k] 1)) = drinfeldOp π Y * f := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul g x => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
  | add a b ha hb => simp only [add_mul, map_add, ha, hb]

/-- The Drinfeld operator on a vector needs only the column of that vector. -/
theorem drinfeldOp_apply (Y : Module.End k V ⊗[k] U) (v : V) :
    drinfeldOp π Y v = TensorProduct.lift (π.toLinearMap ∘ₗ antipode k).flip
      ((LinearMap.applyₗ (R := k) v).rTensor U Y) := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul g x => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

/-- `∑ Δ(x₁) (1 ⊗ S x₂) = x ⊗ 1`. -/
theorem sum_comul_mul_tmul_antipode (x : U) :
    ∑ i ∈ (ℛ k x).index,
        comul (R := k) ((ℛ k x).left i) * ((1 : U) ⊗ₜ[k] antipode k ((ℛ k x).right i)) =
      x ⊗ₜ[k] 1 := by
  set r := ℛ k x
  set Φ : U ⊗[k] (U ⊗[k] U) →ₗ[k] U ⊗[k] U :=
    (LinearMap.mul' k U ∘ₗ (antipode k).lTensor U).lTensor U with hΦ
  have h1 : ∀ (y : U ⊗[k] U) (c : U),
      Φ (TensorProduct.assoc k U U U (y ⊗ₜ[k] c)) = y * ((1 : U) ⊗ₜ[k] antipode k c) := by
    intro y c
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hΦ, Algebra.TensorProduct.tmul_mul_tmul]
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, add_mul, ha, hb]
  have h := congrArg Φ (Coalgebra.coassoc_apply (R := k) x)
  rw [← r.eq] at h
  simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, h1] at h
  rw [h]
  simp only [hΦ, LinearMap.lTensor_tmul, LinearMap.comp_apply,
    mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]
  rw [← TensorProduct.sum_tmul]
  congr 1
  have h2 := congr(TensorProduct.rid k U $(Coalgebra.sum_tmul_counit_eq r))
  simp only [map_sum, TensorProduct.rid_tmul, one_smul] at h2
  exact h2

/-- `u π(x) = π(S² x) u` for the Drinfeld element. -/
theorem drinfeldOp_mul {L : Module.End k V ⊗[k] U}
    (hL : ∀ x, L * Algebra.TensorProduct.map π (AlgHom.id k U) (comul x) =
      Algebra.TensorProduct.map π (AlgHom.id k U) (TensorProduct.comm k U U (comul x)) * L)
    (x : U) :
    drinfeldOp π L * π x = π (antipode k (antipode k x)) * drinfeldOp π L := by
  set P := Algebra.TensorProduct.map π (AlgHom.id k U) with hP
  have hleft : ∑ i ∈ (ℛ k x).index,
      drinfeldOp π (L * P (comul ((ℛ k x).left i)) * P ((1 : U) ⊗ₜ[k] antipode k ((ℛ k x).right i))) =
      drinfeldOp π L * π x := by
    rw [← map_sum]
    simp only [mul_assoc, ← map_mul, ← Finset.mul_sum, ← map_sum, sum_comul_mul_tmul_antipode]
    rw [hP, Algebra.TensorProduct.map_tmul, map_one, drinfeldOp_mul_tmul_one]
  have key : ∀ (Y : Module.End k V ⊗[k] U) (y c : U),
      drinfeldOp π (P (TensorProduct.comm k U U (comul y)) * Y *
          P ((1 : U) ⊗ₜ[k] antipode k c)) =
        Coalgebra.counit (R := k) y • (π (antipode k (antipode k c)) * drinfeldOp π Y) := by
    intro Y y c
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul f b =>
      rw [← (ℛ k y).eq]
      simp only [map_sum, Finset.sum_mul, TensorProduct.comm_tmul, hP,
        Algebra.TensorProduct.map_tmul, map_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        drinfeldOp_tmul, antipode_mul_antidistrib, map_mul, AlgHom.id_apply]
      simp only [mul_assoc, ← Finset.mul_sum]
      rw [← mul_smul_comm, ← mul_smul_comm]
      congr 2
      simp only [← mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum]
      rw [sum_antipode_mul_eq_smul, map_smul, map_one, smul_one_mul]
    | add a b ha hb => simp only [mul_add, add_mul, map_add, ha, hb, smul_add]
  rw [← hleft]
  simp only [hL, key]
  rw [← Finset.sum_congr rfl fun i _ =>
    (smul_mul_assoc (Coalgebra.counit (R := k) ((ℛ k x).left i))
      (π (antipode k (antipode k ((ℛ k x).right i)))) (drinfeldOp π L)), ← Finset.sum_mul]
  congr 1
  simp only [← map_smul, ← map_sum, Coalgebra.sum_counit_smul]

/-- The Drinfeld operators are natural. -/
theorem drinfeldOp_natural {L : Module.End k V ⊗[k] U} {L' : Module.End k W ⊗[k] U}
    {f : V →ₗ[k] W} (hf : IsRepHom π σ f)
    (h : (LinearMap.llcomp k V V W f).rTensor U L = (LinearMap.lcomp k W f).rTensor U L') :
    f ∘ₗ drinfeldOp π L = drinfeldOp σ L' ∘ₗ f := by
  let Φ : (V →ₗ[k] W) ⊗[k] U →ₗ[k] (V →ₗ[k] W) :=
    TensorProduct.lift (LinearMap.llcomp k V W W ∘ₗ σ.toLinearMap ∘ₗ antipode k).flip
  have h1 : ∀ Y, Φ ((LinearMap.llcomp k V V W f).rTensor U Y) = f ∘ₗ drinfeldOp π Y := fun Y => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul g x =>
      simp only [Φ, LinearMap.rTensor_tmul, TensorProduct.lift.tmul, drinfeldOp_tmul]
      ext v
      simpa using (hf.apply (antipode k x) (g v)).symm
    | add a b ha hb => simp only [map_add, ha, hb, LinearMap.comp_add]
  have h2 : ∀ Y, Φ ((LinearMap.lcomp k W f).rTensor U Y) = drinfeldOp σ Y ∘ₗ f := fun Y => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul g x => ext v; simp [Φ]
    | add a b ha hb => simp only [map_add, ha, hb, LinearMap.add_comp]
  rw [← h1, h, h2]

variable {g : U} (hg : IsGroupLikeElem k g)
  (hS : ∀ x, antipode k (antipode k x) = g * x * antipode k g)

/-- The operator `π (g⁻¹) u`. -/
def twistOp (g : U) (π : U →ₐ[k] Module.End k V) (L : Module.End k V ⊗[k] U) :
    Module.End k V :=
  π (antipode k g) * drinfeldOp π L

include hg hS in
/-- `g⁻¹ u` is central. -/
theorem isRepHom_twistOp {L : Module.End k V ⊗[k] U}
    (hL : ∀ x, L * Algebra.TensorProduct.map π (AlgHom.id k U) (comul x) =
      Algebra.TensorProduct.map π (AlgHom.id k U) (TensorProduct.comm k U U (comul x)) * L) :
    IsRepHom π π (twistOp g π L) := fun x => by
  change π (antipode k g) * drinfeldOp π L * π x = π x * (π (antipode k g) * drinfeldOp π L)
  rw [mul_assoc, drinfeldOp_mul hL, ← mul_assoc, ← map_mul, hS, ← mul_assoc, ← mul_assoc,
    hg.antipode_mul_cancel, one_mul, map_mul, mul_assoc]

include hg in
/-- `u = g ν`. -/
theorem map_mul_twistOp (L : Module.End k V ⊗[k] U) : π g * twistOp g π L = drinfeldOp π L := by
  rw [twistOp, ← mul_assoc, ← map_mul, hg.mul_antipode_cancel, map_one, one_mul]

/-- `g⁻¹ u` is natural. -/
theorem twistOp_natural {L : Module.End k V ⊗[k] U} {L' : Module.End k W ⊗[k] U}
    {f : V →ₗ[k] W} (hf : IsRepHom π σ f)
    (h : (LinearMap.llcomp k V V W f).rTensor U L = (LinearMap.lcomp k W f).rTensor U L') :
    f ∘ₗ twistOp g π L = twistOp g σ L' ∘ₗ f := by
  rw [twistOp, twistOp, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
    hf, LinearMap.comp_assoc, drinfeldOp_natural hf h, LinearMap.comp_assoc]

section tensor

variable {L : Module.End k V ⊗[k] U} {L' : Module.End k W ⊗[k] U}

/-- The counit kills the second leg of `R`. -/
theorem map_counit_eq_one (hu : IsUnit L)
    (hc : Algebra.TensorProduct.map (AlgHom.id k (Module.End k V)) (Bialgebra.comulAlgHom k U) L =
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k V))
          (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U) L *
        Algebra.TensorProduct.map (AlgHom.id k (Module.End k V))
          (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U) L) :
    Algebra.TensorProduct.map (AlgHom.id k (Module.End k V)) (Bialgebra.counitAlgHom k U) L =
      1 := by
  let e : U ⊗[k] U →ₐ[k] k :=
    (Algebra.TensorProduct.lmul' k).comp
      (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k U) (Bialgebra.counitAlgHom k U))
  set ε := Algebra.TensorProduct.map (AlgHom.id k (Module.End k V)) (Bialgebra.counitAlgHom k U)
  have h1 : e.comp (Bialgebra.comulAlgHom k U) = Bialgebra.counitAlgHom k U :=
    AlgHom.ext fun x => by
      simp only [e, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ← (ℛ k x).eq, map_sum]
      have h2 := congrArg (Coalgebra.counit (R := k)) (Coalgebra.sum_counit_smul (ℛ k x))
      simp only [map_sum, map_smul, smul_eq_mul] at h2
      simpa using h2
  have h := congrArg (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V)) e) hc
  rw [map_mul] at h
  simp only [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id, h1] at h
  have h2 : e.comp (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U) =
      Bialgebra.counitAlgHom k U := AlgHom.ext fun x => by simp [e]
  have h3 : e.comp (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U) =
      Bialgebra.counitAlgHom k U := AlgHom.ext fun x => by simp [e]
  rw [h2, h3] at h
  exact (hu.map ε).mul_eq_right.mp h.symm

/-- Moving the Drinfeld element and the second leg past each other: `∑ a a' ⊗ S²(b) S(b') = 1`. -/
theorem lTensor_antipode_mul_eq_one (hu : IsUnit L)
    (hc : Algebra.TensorProduct.map (AlgHom.id k (Module.End k V)) (Bialgebra.comulAlgHom k U) L =
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k V))
          (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U) L *
        Algebra.TensorProduct.map (AlgHom.id k (Module.End k V))
          (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U) L) :
    ((antipode k).comp (antipode k (A := U))).lTensor (Module.End k V) L *
      (antipode k).lTensor (Module.End k V) L = 1 := by
  let Φ : Module.End k V ⊗[k] (U ⊗[k] U) →ₗ[k] Module.End k V ⊗[k] U :=
    (antipode k ∘ₗ LinearMap.mul' k U ∘ₗ (antipode k).lTensor U).lTensor _
  have h1 : ∀ Y Y', Φ (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V))
        (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U) Y *
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k V))
        (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U) Y') =
      ((antipode k).comp (antipode k (A := U))).lTensor (Module.End k V) Y *
        (antipode k).lTensor (Module.End k V) Y' := fun Y Y' => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul f b =>
      induction Y' using TensorProduct.induction_on with
      | zero => simp
      | tmul f' b' =>
        simp [Φ, Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib]
      | add a a' ha ha' => simp only [map_add, mul_add, ha, ha']
    | add a a' ha ha' => simp only [map_add, add_mul, ha, ha']
  have h2 : ∀ Y, Φ (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V))
        (Bialgebra.comulAlgHom k U) Y) =
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k V)) (Algebra.ofId k U)
        (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V))
          (Bialgebra.counitAlgHom k U) Y) := fun Y => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul f b => simp [Φ, Algebra.algebraMap_eq_smul_one, Algebra.ofId_apply]
    | add a a' ha ha' => simp only [map_add, ha, ha']
  have h := congrArg Φ hc
  rw [h1, h2, map_counit_eq_one hu hc, map_one] at h
  exact h.symm

include hg hS in
/-- `R (u ⊗ 1) = (u ⊗ 1) (1 ⊗ S²) R`. -/
theorem mul_drinfeldOp_tmul_one
    (hL : ∀ x, L * Algebra.TensorProduct.map π (AlgHom.id k U) (comul x) =
      Algebra.TensorProduct.map π (AlgHom.id k U) (TensorProduct.comm k U U (comul x)) * L)
    (hn : ∀ f, IsRepHom π π f → Commute (f ⊗ₜ[k] (1 : U)) L) :
    L * drinfeldOp π L ⊗ₜ[k] (1 : U) = drinfeldOp π L ⊗ₜ[k] (1 : U) *
      ((antipode k).comp (antipode k (A := U))).lTensor (Module.End k V) L := by
  have hconj : ∀ Y : Module.End k V ⊗[k] U,
      ((antipode k).comp (antipode k (A := U))).lTensor (Module.End k V) Y =
        (1 ⊗ₜ[k] g) * Y * (1 ⊗ₜ[k] antipode k g) := fun Y => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul f b => simp [Algebra.TensorProduct.tmul_mul_tmul, hS]
    | add a a' ha ha' => simp only [map_add, mul_add, add_mul, ha, ha']
  have h := hL g
  rw [hg.comul_eq_tmul_self, TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply] at h
  set ν := twistOp g π L
  set T := ν ⊗ₜ[k] (1 : U) with hT
  have hTL : Commute T L := hn ν (isRepHom_twistOp hg hS hL)
  have hTg : ∀ y : U, Commute T ((1 : Module.End k V) ⊗ₜ[k] y) := fun y => by
    simp [commute_iff_eq, hT, Algebra.TensorProduct.tmul_mul_tmul]
  have hu : drinfeldOp π L ⊗ₜ[k] (1 : U) = (π g ⊗ₜ[k] (1 : U)) * T := by
    rw [hT, Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_mul_twistOp hg]
  have hg1 : π g ⊗ₜ[k] (1 : U) = π g ⊗ₜ[k] g * (1 ⊗ₜ[k] antipode k g) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hg.mul_antipode_cancel]
  have hg2 : π g ⊗ₜ[k] g = π g ⊗ₜ[k] (1 : U) * (1 ⊗ₜ[k] g) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hT' := ((hTg g).mul_right hTL).mul_right (hTg (antipode k g))
  rw [hconj, hu, mul_assoc (π g ⊗ₜ[k] (1 : U)) T, hT'.eq]
  calc L * (π g ⊗ₜ[k] (1 : U) * T)
      = L * (π g ⊗ₜ[k] g * (1 ⊗ₜ[k] antipode k g)) * T := by rw [← hg1, mul_assoc]
    _ = π g ⊗ₜ[k] g * L * (1 ⊗ₜ[k] antipode k g) * T := by rw [← mul_assoc L, h]
    _ = _ := by rw [hg2]; simp only [mul_assoc]

/-- The map `f ⊗ (x ⊗ y) ↦ π (S y) f ⊗ S x`. -/
private def splitDrinfeld (π : U →ₐ[k] Module.End k V) :
    Module.End k V ⊗[k] (U ⊗[k] U) →ₗ[k] Module.End k V ⊗[k] U :=
  TensorProduct.map (drinfeldOp π) (antipode k) ∘ₗ
    (TensorProduct.assoc k _ U U).symm.toLinearMap ∘ₗ
      (TensorProduct.comm k U U).toLinearMap.lTensor _

include hg hS in
/-- `R (Δ-split u) = u ⊗ 1`. -/
private theorem mul_splitDrinfeld (hu : IsUnit L)
    (hL : ∀ x, L * Algebra.TensorProduct.map π (AlgHom.id k U) (comul x) =
      Algebra.TensorProduct.map π (AlgHom.id k U) (TensorProduct.comm k U U (comul x)) * L)
    (hn : ∀ f, IsRepHom π π f → Commute (f ⊗ₜ[k] (1 : U)) L)
    (hc : Algebra.TensorProduct.map (AlgHom.id k (Module.End k V)) (Bialgebra.comulAlgHom k U) L =
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k V))
          (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U) L *
        Algebra.TensorProduct.map (AlgHom.id k (Module.End k V))
          (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U) L) :
    L * splitDrinfeld π
        (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V)) (Bialgebra.comulAlgHom k U) L) =
      drinfeldOp π L ⊗ₜ[k] 1 := by
  have h1 : ∀ Y Y', splitDrinfeld π (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V))
        (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U) Y *
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k V))
        (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U) Y') =
      drinfeldOp π Y ⊗ₜ[k] 1 * (antipode k).lTensor (Module.End k V) Y' := fun Y Y' => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul f b =>
      induction Y' using TensorProduct.induction_on with
      | zero => simp
      | tmul f' b' => simp [splitDrinfeld, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
      | add a a' ha ha' => simp only [map_add, mul_add, ha, ha']
    | add a a' ha ha' => simp only [map_add, add_mul, TensorProduct.add_tmul, ha, ha']
  rw [hc, h1, ← mul_assoc, mul_drinfeldOp_tmul_one hg hS hL hn, mul_assoc,
    lTensor_antipode_mul_eq_one hu hc, mul_one]

/-- The flip turns a tensor of two maps over. -/
private theorem conj_comm_map (a : Module.End k W) (b : Module.End k V) :
    (TensorProduct.comm k W V).conj (TensorProduct.map a b) = TensorProduct.map b a :=
  TensorProduct.ext' fun v w => by simp [LinearEquiv.conj_apply]

/-- `actOn` on the image of a pure tensor. -/
private theorem actOn_map_tmul (x y : U) :
    actOn k V U σ (Algebra.TensorProduct.map π (AlgHom.id k U) (x ⊗ₜ[k] y)) =
      TensorProduct.map (π x) (σ y) := rfl

/-- The action on a tensor product through `actOn`. -/
private theorem tensorRep_eq_actOn (x : U) :
    tensorRep π σ x = actOn k V U σ (Algebra.TensorProduct.map π (AlgHom.id k U) (comul x)) := by
  rw [tensorRep_apply, ← (ℛ k x).eq]
  simp only [map_sum]
  exact Finset.sum_congr rfl fun i _ => rfl

/-- An endomorphism of the module of the second leg commutes with `actOn`. -/
private theorem commute_map_one_actOn {f : Module.End k W} (hf : IsRepHom σ σ f)
    (Y : Module.End k V ⊗[k] U) :
    Commute (TensorProduct.map (1 : Module.End k V) f) (actOn k V U σ Y) := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [actOn_tmul, commute_iff_eq, ← TensorProduct.map_mul, ← TensorProduct.map_mul, one_mul,
      mul_one]
    exact congrArg (TensorProduct.map a) (hf b)
  | add a a' ha ha' => rw [map_add]; exact ha.add_right ha'

/-- `R` with both legs on modules commutes with a group-like element. -/
private theorem commute_actOn_map {h : U} (hh : IsGroupLikeElem k h)
    (hL : ∀ x, L * Algebra.TensorProduct.map π (AlgHom.id k U) (comul x) =
      Algebra.TensorProduct.map π (AlgHom.id k U) (TensorProduct.comm k U U (comul x)) * L) :
    Commute (TensorProduct.map (π h) (σ h)) (actOn k V U σ L) := by
  have e := congrArg (actOn k V U σ) (hL h)
  rw [hh.comul_eq_tmul_self, TensorProduct.comm_tmul, map_mul, map_mul, actOn_map_tmul] at e
  exact e.symm

include hg hS in
/-- **`Δ(ν) R₂₁ R = ν ⊗ ν`** for `ν = g⁻¹ u`. -/
theorem twistOp_tensor (hu : IsUnit L) (hu' : IsUnit L')
    (hL : ∀ x, L * Algebra.TensorProduct.map π (AlgHom.id k U) (comul x) =
      Algebra.TensorProduct.map π (AlgHom.id k U) (TensorProduct.comm k U U (comul x)) * L)
    (hL' : ∀ x, L' * Algebra.TensorProduct.map σ (AlgHom.id k U) (comul x) =
      Algebra.TensorProduct.map σ (AlgHom.id k U) (TensorProduct.comm k U U (comul x)) * L')
    (hn : ∀ f, IsRepHom π π f → Commute (f ⊗ₜ[k] (1 : U)) L)
    (hn' : ∀ f, IsRepHom σ σ f → Commute (f ⊗ₜ[k] (1 : U)) L')
    (hc : Algebra.TensorProduct.map (AlgHom.id k (Module.End k V)) (Bialgebra.comulAlgHom k U) L =
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k V))
          (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U) L *
        Algebra.TensorProduct.map (AlgHom.id k (Module.End k V))
          (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U) L)
    (hc' : Algebra.TensorProduct.map (AlgHom.id k (Module.End k W)) (Bialgebra.comulAlgHom k U) L' =
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k W))
          (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U) L' *
        Algebra.TensorProduct.map (AlgHom.id k (Module.End k W))
          (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U) L') :
    twistOp g (tensorRep π σ) (firstLeg k V W U L * secondLeg k V W U L') *
        ((TensorProduct.comm k W V).conj (actOn k W U π L') * actOn k V U σ L) =
      TensorProduct.map (twistOp g π L) (twistOp g σ L') := by
  set T := tensorRep π σ with hT
  set u := drinfeldOp π L with hudef
  set u' := drinfeldOp σ L'
  set c := ((TensorProduct.comm k W V).conjAlgEquiv k).toAlgHom
  set R₁ := actOn k V U σ L with hR₁
  set R₂ := actOn k W U π L' with hR₂
  set A := firstLeg k V W U L
  -- the first leg
  have hA : R₁ * drinfeldOp T A = LinearMap.rTensor W u := by
    have e : ∀ Y, drinfeldOp T (firstLeg k V W U Y) = actOn k V U σ (splitDrinfeld π
        (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V)) (Bialgebra.comulAlgHom k U)
          Y)) := fun Y => by
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | tmul f b =>
        rw [firstLeg_tmul, drinfeldOp_tmul, hT, tensorRep_eq_actOn, comul_antipode,
          Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply, ← (ℛ k b).eq]
        simp only [AlgHom.id_apply, map_sum, TensorProduct.tmul_sum, Finset.sum_mul,
          TensorProduct.comm_tmul, TensorProduct.map_tmul]
        refine Finset.sum_congr rfl fun i _ => TensorProduct.ext' fun v w => ?_
        simp [splitDrinfeld, actOn_tmul]
      | add a a' ha ha' => simp only [map_add, ha, ha']
    rw [e, hR₁, ← map_mul, mul_splitDrinfeld hg hS hu hL hn hc, actOn_tmul_one]
  -- the second leg
  have hB : ∀ Y, R₁ * drinfeldOp T (A * secondLeg k V W U Y) =
      c (actOn k W U π (splitDrinfeld σ
          (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W)) (Bialgebra.comulAlgHom k U)
            Y)) * LinearMap.lTensor W u) := fun Y => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul f b =>
      have e1 : ∀ X : Module.End k (V ⊗[k] W) ⊗[k] U, drinfeldOp T
          (X * (LinearMap.lTensor V f ⊗ₜ[k] b)) =
          T (antipode k b) * drinfeldOp T X * LinearMap.lTensor V f := fun X => by
        induction X using TensorProduct.induction_on with
        | zero => simp
        | tmul a x =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, drinfeldOp_tmul,
            antipode_mul_antidistrib, map_mul, mul_assoc]
        | add a a' ha ha' => simp only [add_mul, mul_add, map_add, ha, ha']
      rw [secondLeg_tmul, e1, ← mul_assoc, ← mul_assoc, hT, tensorRep_eq_actOn, hR₁, ← map_mul,
        hL, map_mul, mul_assoc (actOn k V U σ _) (actOn k V U σ L), ← hR₁, ← hT, hA,
        comul_antipode, Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply,
        ← (ℛ k b).eq]
      simp only [AlgHom.id_apply, map_sum, TensorProduct.tmul_sum, Finset.sum_mul,
        TensorProduct.comm_tmul, TensorProduct.map_tmul]
      refine Finset.sum_congr rfl fun i _ => TensorProduct.ext' fun v w => ?_
      simp [c, splitDrinfeld, actOn_tmul, LinearEquiv.conjAlgEquiv_apply]
    | add a a' ha ha' => simp only [map_add, mul_add, add_mul, ha, ha']
  have hD : c R₂ * R₁ * drinfeldOp T (A * secondLeg k V W U L') = TensorProduct.map u u' := by
    rw [mul_assoc, hB, ← map_mul, ← mul_assoc, hR₂, ← map_mul,
      mul_splitDrinfeld hg hS hu' hL' hn' hc', actOn_tmul_one]
    exact TensorProduct.ext' fun v w => by
      simp [c, u', hudef, LinearEquiv.conjAlgEquiv_apply]
  -- the group-like element and the two operators commute with the monodromy
  set h := antipode k g
  have hh : IsGroupLikeElem k h := hg.antipode
  set M := c R₂ * R₁ with hM
  have hTh : T h = TensorProduct.map (π h) (σ h) := by
    rw [hT, tensorRep_eq_actOn, hh.comul_eq_tmul_self, actOn_map_tmul]
  have h1 : Commute (T h) M := by
    rw [hTh]
    refine Commute.mul_right ?_ (commute_actOn_map hh hL)
    rw [← conj_comm_map (σ h) (π h)]
    exact (commute_actOn_map hh hL').map c
  have hν := isRepHom_twistOp hg hS hL
  have hν' := isRepHom_twistOp hg hS hL'
  set P := TensorProduct.map (twistOp g π L) (twistOp g σ L')
  have e : P = TensorProduct.map (1 : Module.End k V) (twistOp g σ L') *
      TensorProduct.map (twistOp g π L) (1 : Module.End k W) := by
    rw [← TensorProduct.map_mul, one_mul, mul_one]
  have h2 : Commute P M := by
    have a1 : Commute (TensorProduct.map (twistOp g π L) (1 : Module.End k W)) R₁ := by
      have h := (hn _ hν).map (actOn k V U σ)
      rwa [actOn_tmul, map_one] at h
    have a2 : Commute (TensorProduct.map (twistOp g σ L') (1 : Module.End k V)) R₂ := by
      have h := (hn' _ hν').map (actOn k W U π)
      rwa [actOn_tmul, map_one] at h
    have b1 := (commute_map_one_actOn hν' L).symm
    have b2 := (commute_map_one_actOn hν L').symm
    rw [e]
    refine Commute.mul_left (Commute.mul_right ?_ b1.symm) (Commute.mul_right ?_ a1)
    · rw [← conj_comm_map]
      exact a2.map c
    · rw [← conj_comm_map]
      exact b2.symm.map c
  have hMu : IsUnit M := ((hu'.map (actOn k W U π)).map c).mul (hu.map (actOn k V U σ))
  have h3 : M * twistOp g T (A * secondLeg k V W U L') = P := by
    rw [twistOp, ← mul_assoc, ← h1.eq, mul_assoc, hD, hTh, ← TensorProduct.map_mul]
    rfl
  change twistOp g T (A * secondLeg k V W U L') * M = P
  refine hMu.mul_left_cancel ?_
  rw [← mul_assoc, h3]
  exact h2.eq

end tensor

end Hopf

end
