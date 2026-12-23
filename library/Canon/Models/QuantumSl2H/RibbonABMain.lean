import Canon.Models.QuantumSl2H.RibbonABGam


noncomputable section

open TensorProduct CompletedTensorProduct
open scoped PowerSeries

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥

namespace RibbonAB

section ExtB

variable {P Q N : Type*} [AddCommGroup P] [Module ℚ⟦X⟧ P] [AddCommGroup Q] [Module ℚ⟦X⟧ Q]
  [AddCommGroup N] [Module ℚ⟦X⟧ N]

def extB (Φ : P →ₗ[ℚ⟦X⟧] Q →ₗ[ℚ⟦X⟧] AdicCompletion 𝔥 N) :
    AdicCompletion 𝔥 (P ⊗[ℚ⟦X⟧] Q) →ₗ[ℚ⟦X⟧] AdicCompletion 𝔥 N :=
  extend (TensorProduct.lift Φ)

theorem extB_of (Φ : P →ₗ[ℚ⟦X⟧] Q →ₗ[ℚ⟦X⟧] AdicCompletion 𝔥 N) (p : P) (q : Q) :
    extB Φ (ιc _ (p ⊗ₜ q)) = Φ p q := by
  rw [extB, RibbonAlg.extend_of, TensorProduct.lift.tmul]

end ExtB

variable {A : Type} [Ring A] [Algebra ℚ⟦X⟧ A]

local notation "T2" => A ⊗[ℚ⟦X⟧] A
local notation "T3" => (A ⊗[ℚ⟦X⟧] A) ⊗[ℚ⟦X⟧] A
local notation "C2" => AdicCompletion 𝔥 (A ⊗[ℚ⟦X⟧] A)
local infixl:70 " ⋆ " => completedMul (A ⊗[ℚ⟦X⟧] A)


section Density

variable {M N : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M] [AddCommGroup N] [Module ℚ⟦X⟧ N]

theorem eq_of_of_fun [IsHausdorff 𝔥 N] (F G : AdicCompletion 𝔥 M →ₗ[ℚ⟦X⟧] N)
    {f g : AdicCompletion 𝔥 M → N} (hf : ∀ x, F x = f x) (hg : ∀ x, G x = g x)
    (h : ∀ m, F (ιc M m) = G (ιc M m)) (x : AdicCompletion 𝔥 M) : f x = g x := by
  rw [← hf, ← hg]
  exact eq_of_of F G h x

end Density


abbrev flipC : C2 →ₗ[ℚ⟦X⟧] C2 := map (TensorProduct.comm ℚ⟦X⟧ A A).toLinearMap

abbrev assocC : AdicCompletion 𝔥 T3 →ₗ[ℚ⟦X⟧] AdicCompletion 𝔥 (A ⊗[ℚ⟦X⟧] T2) :=
  map (TensorProduct.assoc ℚ⟦X⟧ A A A).toLinearMap

theorem comm_mul' (x y : T2) :
    TensorProduct.comm ℚ⟦X⟧ A A (x * y) =
      TensorProduct.comm ℚ⟦X⟧ A A x * TensorProduct.comm ℚ⟦X⟧ A A y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
    | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul]

theorem flipC_mul (x y : C2) : flipC (x ⋆ y) = flipC x ⋆ flipC y := by
  refine mulC_ext ((completedMul T2).compr₂ flipC)
    ((completedMul T2).compl₁₂ flipC flipC) (fun a b => ?_) x y
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply]
  simp only [mulC_of, map_of', LinearEquiv.coe_coe]
  rw [comm_mul']

theorem flipC_flipC (x : C2) : flipC (flipC x) = x := by
  rw [map_map']
  refine eq_of_of _ LinearMap.id (fun t => ?_) x
  simp only [map_of', LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_comm,
    LinearMap.id_apply]

theorem flipC_one : flipC (ιc T2 1) = ιc T2 1 := by
  rw [map_of']; simp [Algebra.TensorProduct.one_def]

theorem comul_mul_rr' {𝓗 : TopologicalHopfAlgebra ℚ A} {R : A ⊗̂[ℚ] A}
    (hR : 𝓗.IsQuasitriangularElement R) (x : A) :
    𝓗.comul x ⋆ (flipC R ⋆ R) = (flipC R ⋆ R) ⋆ 𝓗.comul x := by
  have h := congrArg (CompletedTensorProduct.map
    (TensorProduct.comm ℚ⟦X⟧ A A).toLinearMap) (hR.comul_op x)
  rw [flipC_mul, flipC_mul, flipC_flipC] at h
  rw [← mulC_assoc, h, mulC_assoc, hR.comul_op x, ← mulC_assoc]

variable (𝓗 : TopologicalHopfAlgebra ℚ A)

theorem flipC_sS (x : C2) : flipC (map (sS 𝓗) x) = map (sS 𝓗) (flipC x) := by
  rw [map_map', map_map']
  refine eq_of_of _ _ (fun t => ?_) x
  rw [map_of', map_of']
  congr 1
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp


def omegaC (M : C2) : AdicCompletion 𝔥 T3 →ₗ[ℚ⟦X⟧] C2 :=
  extB ((completedMul T2).compl₁₂
    ((completedMul T2).flip M ∘ₗ map (sS 𝓗) ∘ₗ 𝓗.comul) (ιc T2)).flip

theorem omegaC_tensor (M z : C2) (b : A) :
    omegaC 𝓗 M (tensor T2 A (z ⊗ₜ ιc A b)) = (map (sS 𝓗) (𝓗.comul b) ⋆ M) ⋆ z := by
  refine eq_of_of (omegaC 𝓗 M ∘ₗ tensor T2 A ∘ₗ (TensorProduct.mk _ _ _).flip (ιc A b))
    (completedMul T2 (map (sS 𝓗) (𝓗.comul b) ⋆ M)) (fun t => ?_) z
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
  rw [tensor_of_of, omegaC, extB_of]
  rfl

def psiLC (M : C2) : AdicCompletion 𝔥 (A ⊗[ℚ⟦X⟧] T2) →ₗ[ℚ⟦X⟧] C2 :=
  extB ((completedMul T2).compl₁₂ ((completedMul T2).flip M ∘ₗ map (sS 𝓗) ∘ₗ ιc T2)
    (ιc T2 ∘ₗ tOne)).flip

def psiRC (N : C2) : AdicCompletion 𝔥 (A ⊗[ℚ⟦X⟧] T2) →ₗ[ℚ⟦X⟧] C2 :=
  extB ((completedMul T2).compl₁₂ ((completedMul T2).flip N ∘ₗ map (sS 𝓗) ∘ₗ ιc T2)
    (ιc T2 ∘ₗ oneT)).flip

theorem psiLC_of (M : C2) (a : A) (B : T2) :
    psiLC 𝓗 M (ιc _ (a ⊗ₜ B)) = (map (sS 𝓗) (ιc T2 B) ⋆ M) ⋆ ιc T2 (a ⊗ₜ 1) := by
  rw [psiLC, extB_of]; rfl

theorem psiRC_of (N : C2) (a : A) (B : T2) :
    psiRC 𝓗 N (ιc _ (a ⊗ₜ B)) = (map (sS 𝓗) (ιc T2 B) ⋆ N) ⋆ ιc T2 (1 ⊗ₜ a) := by
  rw [psiRC, extB_of]; rfl

theorem psiLC_tensor (M z : C2) (a : A) :
    psiLC 𝓗 M (tensor A T2 (ιc A a ⊗ₜ z)) = (map (sS 𝓗) z ⋆ M) ⋆ ιc T2 (a ⊗ₜ 1) := by
  refine eq_of_of (psiLC 𝓗 M ∘ₗ tensor A T2 ∘ₗ TensorProduct.mk _ _ _ (ιc A a))
    ((completedMul T2).flip (ιc T2 (a ⊗ₜ 1)) ∘ₗ (completedMul T2).flip M ∘ₗ map (sS 𝓗))
    (fun t => ?_) z
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
  rw [tensor_of_of, psiLC_of]

theorem psiRC_tensor (N z : C2) (a : A) :
    psiRC 𝓗 N (tensor A T2 (ιc A a ⊗ₜ z)) = (map (sS 𝓗) z ⋆ N) ⋆ ιc T2 (1 ⊗ₜ a) := by
  refine eq_of_of (psiRC 𝓗 N ∘ₗ tensor A T2 ∘ₗ TensorProduct.mk _ _ _ (ιc A a))
    ((completedMul T2).flip (ιc T2 (1 ⊗ₜ a)) ∘ₗ (completedMul T2).flip N ∘ₗ map (sS 𝓗))
    (fun t => ?_) z
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
  rw [tensor_of_of, psiRC_of]

def sandC (N : C2) : C2 →ₗ[ℚ⟦X⟧] C2 :=
  extB ((completedMul T2).compl₁₂ ((completedMul T2).flip N ∘ₗ ιc T2 ∘ₗ tOne ∘ₗ 𝓗.antipode)
    (ιc T2 ∘ₗ tOne)).flip

theorem sandC_of (N : C2) (c d : A) :
    sandC 𝓗 N (ιc T2 (c ⊗ₜ d)) = (ιc T2 (𝓗.antipode d ⊗ₜ 1) ⋆ N) ⋆ ιc T2 (c ⊗ₜ 1) := by
  rw [sandC, extB_of]; rfl

theorem sandC_one (Y : C2) : sandC 𝓗 (ιc T2 1) Y = map (tOne ∘ₗ gamF 𝓗) Y := by
  refine eq_of_of (sandC 𝓗 (ιc T2 1)) (map (tOne ∘ₗ gamF 𝓗)) (fun t => ?_) Y
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c d =>
    rw [sandC_of, mulC_of, mulC_of, map_of']
    simp [Algebra.TensorProduct.tmul_mul_tmul]

def lamF (n : A) : T2 →ₗ[ℚ⟦X⟧] T2 :=
  TensorProduct.map (LinearMap.mulRight ℚ⟦X⟧ n ∘ₗ 𝓗.antipode) LinearMap.id ∘ₗ
    (TensorProduct.comm ℚ⟦X⟧ A A).toLinearMap

@[simp] theorem lamF_tmul (n c d : A) : lamF 𝓗 n (c ⊗ₜ d) = (𝓗.antipode d * n) ⊗ₜ c := by
  simp [lamF]

theorem comul_mul'' (x y : A) : 𝓗.comul (x * y) = 𝓗.comul x ⋆ 𝓗.comul y :=
  (𝓗.comul_mul x y).trans rfl


variable {𝓗}
variable (hS : ∀ x y : A, 𝓗.antipode (x * y) = 𝓗.antipode y * 𝓗.antipode x)
variable (hΔS : ∀ x : A, 𝓗.comul (𝓗.antipode x) = map (sS 𝓗) (flipC (𝓗.comul x)))

include hΔS in
theorem R_mul_comul_gamC {R : A ⊗̂[ℚ] A} (hR : 𝓗.IsQuasitriangularElement R) (Y : C2) :
    R ⋆ 𝓗.comul (gamC 𝓗 Y) = omegaC 𝓗 R (tensorMap 𝓗.comul (ιc A) Y) := by
  refine eq_of_of (completedMul T2 R ∘ₗ 𝓗.comul ∘ₗ gamC 𝓗)
    (omegaC 𝓗 R ∘ₗ tensorMap 𝓗.comul (ιc A)) (fun t => ?_) Y
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    simp only [LinearMap.comp_apply]
    rw [gamC_of, umapF_tmul, mul_one, comul_mul'', tensorMap_of', omegaC_tensor, ← mulC_assoc,
      ← hR.comul_op, hΔS, flipC_sS, flipC_flipC]

include hS in
theorem omegaC_mul_of (M X : C2) (c d : A) :
    omegaC 𝓗 M (completedMul T3 (map l13 X) (map l23 (ιc T2 (c ⊗ₜ d)))) =
      (map (sS 𝓗) (𝓗.comul d) ⋆ psiLC 𝓗 M (tensorMap (ιc A) 𝓗.comul X)) ⋆
        ιc T2 (1 ⊗ₜ c) := by
  refine eq_of_of_fun
    (omegaC 𝓗 M ∘ₗ (completedMul T3).flip (map l23 (ιc T2 (c ⊗ₜ d))) ∘ₗ map l13)
    ((completedMul T2).flip (ιc T2 (1 ⊗ₜ c)) ∘ₗ
      completedMul T2 (map (sS 𝓗) (𝓗.comul d)) ∘ₗ psiLC 𝓗 M ∘ₗ tensorMap (ιc A) 𝓗.comul)
    (f := fun x => omegaC 𝓗 M (completedMul T3 (map l13 x) (map l23 (ιc T2 (c ⊗ₜ d)))))
    (g := fun x => (map (sS 𝓗) (𝓗.comul d) ⋆ psiLC 𝓗 M (tensorMap (ιc A) 𝓗.comul x)) ⋆
      ιc T2 (1 ⊗ₜ c))
    (fun x => by simp only [LinearMap.comp_apply, LinearMap.flip_apply])
    (fun x => by simp only [LinearMap.comp_apply, LinearMap.flip_apply]) (fun t => ?_) X
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    simp only [LinearMap.comp_apply, LinearMap.flip_apply]
    rw [map_of', map_of', mulC_of, tensorMap_of', psiLC_tensor]
    have e : l13 (a ⊗ₜ b) * l23 (c ⊗ₜ d) = (a ⊗ₜ[ℚ⟦X⟧] c) ⊗ₜ[ℚ⟦X⟧] (b * d) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have e2 : ιc T2 (a ⊗ₜ c) = ιc T2 (a ⊗ₜ 1) ⋆ ιc T2 (1 ⊗ₜ c) := by
      rw [mulC_of]; simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [e, ← tensor_of_of, omegaC_tensor, comul_mul'', map_sS_mul hS, e2]
    simp only [mulC_assoc]

include hS in
theorem omegaC_mul (M X Y : C2) :
    omegaC 𝓗 M (completedMul T3 (map l13 X) (map l23 Y)) =
      psiRC 𝓗 (psiLC 𝓗 M (tensorMap (ιc A) 𝓗.comul X)) (tensorMap (ιc A) 𝓗.comul Y) := by
  refine eq_of_of_fun (omegaC 𝓗 M ∘ₗ completedMul T3 (map l13 X) ∘ₗ map l23)
    (psiRC 𝓗 (psiLC 𝓗 M (tensorMap (ιc A) 𝓗.comul X)) ∘ₗ tensorMap (ιc A) 𝓗.comul)
    (f := fun y => omegaC 𝓗 M (completedMul T3 (map l13 X) (map l23 y)))
    (g := fun y => psiRC 𝓗 (psiLC 𝓗 M (tensorMap (ιc A) 𝓗.comul X))
      (tensorMap (ιc A) 𝓗.comul y))
    (fun y => by simp only [LinearMap.comp_apply])
    (fun y => by simp only [LinearMap.comp_apply]) (fun t => ?_) Y
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c d =>
    simp only [LinearMap.comp_apply]
    rw [omegaC_mul_of hS, tensorMap_of', psiRC_tensor]

include hS in
theorem psiLC_assoc (M X Y : C2) :
    psiLC 𝓗 (map (sS 𝓗) M) (assocC (completedMul T3 (map l13 X) (map l12 Y))) =
      sandC 𝓗 (map (LinearMap.lTensor A 𝓗.antipode)
        (map (LinearMap.rTensor A 𝓗.antipode) M ⋆ X)) Y := by
  have key : ∀ c d : A,
      psiLC 𝓗 (map (sS 𝓗) M) (assocC (completedMul T3 (map l13 X) (map l12 (ιc T2 (c ⊗ₜ d))))) =
        (ιc T2 (𝓗.antipode d ⊗ₜ 1) ⋆ map (LinearMap.lTensor A 𝓗.antipode)
          (map (LinearMap.rTensor A 𝓗.antipode) M ⋆ X)) ⋆ ιc T2 (c ⊗ₜ 1) := by
    intro c d
    refine eq_of_of (psiLC 𝓗 (map (sS 𝓗) M) ∘ₗ assocC ∘ₗ
        (completedMul T3).flip (map l12 (ιc T2 (c ⊗ₜ d))) ∘ₗ map l13)
      ((completedMul T2).flip (ιc T2 (c ⊗ₜ 1)) ∘ₗ
        completedMul T2 (ιc T2 (𝓗.antipode d ⊗ₜ 1)) ∘ₗ map (LinearMap.lTensor A 𝓗.antipode) ∘ₗ
        completedMul T2 (map (LinearMap.rTensor A 𝓗.antipode) M)) (fun t => ?_) X
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      simp only [LinearMap.comp_apply, LinearMap.flip_apply]
      rw [map_of', map_of', mulC_of, map_of']
      have e : (TensorProduct.assoc ℚ⟦X⟧ A A A).toLinearMap (l13 (a ⊗ₜ b) * l12 (c ⊗ₜ d)) =
          (a * c) ⊗ₜ[ℚ⟦X⟧] (d ⊗ₜ[ℚ⟦X⟧] b) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [e, psiLC_of]
      refine eq_of_of ((completedMul T2).flip (ιc T2 ((a * c) ⊗ₜ 1)) ∘ₗ
          completedMul T2 (map (sS 𝓗) (ιc T2 (d ⊗ₜ b))) ∘ₗ map (sS 𝓗))
        ((completedMul T2).flip (ιc T2 (c ⊗ₜ 1)) ∘ₗ
          completedMul T2 (ιc T2 (𝓗.antipode d ⊗ₜ 1)) ∘ₗ
          map (LinearMap.lTensor A 𝓗.antipode) ∘ₗ (completedMul T2).flip (ιc T2 (a ⊗ₜ b)) ∘ₗ
          map (LinearMap.rTensor A 𝓗.antipode)) (fun s => ?_) M
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul m n =>
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, map_of', mulC_of]
        congr 1
        simp [Algebra.TensorProduct.tmul_mul_tmul, hS, mul_assoc]
  refine eq_of_of (psiLC 𝓗 (map (sS 𝓗) M) ∘ₗ assocC ∘ₗ completedMul T3 (map l13 X) ∘ₗ map l12)
    (sandC 𝓗 (map (LinearMap.lTensor A 𝓗.antipode)
      (map (LinearMap.rTensor A 𝓗.antipode) M ⋆ X))) (fun t => ?_) Y
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c d =>
    simp only [LinearMap.comp_apply]
    rw [key, sandC_of]

theorem psiRC_assoc (n : A) (X Y : C2) :
    psiRC 𝓗 (ιc T2 (n ⊗ₜ 1)) (assocC (completedMul T3 (map l13 X) (map l12 Y))) =
      map oneT (map (gamF 𝓗) X) ⋆ map (lamF 𝓗 n) Y := by
  have key : ∀ c d : A,
      psiRC 𝓗 (ιc T2 (n ⊗ₜ 1)) (assocC (completedMul T3 (map l13 X)
        (map l12 (ιc T2 (c ⊗ₜ d))))) =
        map oneT (map (gamF 𝓗) X) ⋆ map (lamF 𝓗 n) (ιc T2 (c ⊗ₜ d)) := by
    intro c d
    refine eq_of_of (psiRC 𝓗 (ιc T2 (n ⊗ₜ 1)) ∘ₗ assocC ∘ₗ
        (completedMul T3).flip (map l12 (ιc T2 (c ⊗ₜ d))) ∘ₗ map l13)
      ((completedMul T2).flip (map (lamF 𝓗 n) (ιc T2 (c ⊗ₜ d))) ∘ₗ map oneT ∘ₗ map (gamF 𝓗))
      (fun t => ?_) X
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      simp only [LinearMap.comp_apply, LinearMap.flip_apply]
      rw [map_of', map_of', mulC_of, map_of']
      have e : (TensorProduct.assoc ℚ⟦X⟧ A A A).toLinearMap (l13 (a ⊗ₜ b) * l12 (c ⊗ₜ d)) =
          (a * c) ⊗ₜ[ℚ⟦X⟧] (d ⊗ₜ[ℚ⟦X⟧] b) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [e, psiRC_of]
      simp only [map_of', mulC_of]
      congr 1
      simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
  refine eq_of_of (psiRC 𝓗 (ιc T2 (n ⊗ₜ 1)) ∘ₗ assocC ∘ₗ completedMul T3 (map l13 X) ∘ₗ
      map l12)
    (completedMul T2 (map oneT (map (gamF 𝓗) X)) ∘ₗ map (lamF 𝓗 n)) (fun t => ?_) Y
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c d =>
    simp only [LinearMap.comp_apply]
    rw [key]

theorem oneT_mul_lamF {u : A} (hu : ∀ x, 𝓗.antipode (𝓗.antipode x) * u = u * x) (X : C2) :
    ιc T2 (1 ⊗ₜ u) ⋆ map (lamF 𝓗 u) X =
      flipC (map (LinearMap.rTensor A 𝓗.antipode) (map (sS 𝓗) X)) ⋆ ιc T2 (u ⊗ₜ u) := by
  refine eq_of_of (completedMul T2 (ιc T2 (1 ⊗ₜ u)) ∘ₗ map (lamF 𝓗 u))
    ((completedMul T2).flip (ιc T2 (u ⊗ₜ u)) ∘ₗ flipC ∘ₗ
      map (LinearMap.rTensor A 𝓗.antipode) ∘ₗ map (sS 𝓗)) (fun t => ?_) X
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c d =>
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, map_of', mulC_of]
    congr 1
    simp [Algebra.TensorProduct.tmul_mul_tmul, hu]

include hS hΔS in
theorem rr_mul_comul_gamC {R : A ⊗̂[ℚ] A} (hR : 𝓗.IsQuasitriangularElement R) :
    flipC R ⋆ (R ⋆ 𝓗.comul (gamC 𝓗 R)) = ιc T2 (gamC 𝓗 R ⊗ₜ gamC 𝓗 R) := by
  have hL : tensorMap (ιc A) 𝓗.comul R = assocC (completedMul T3 (map l13 R) (map l12 R)) := by
    rw [← hR.comul_right, map_map']
    have e : (TensorProduct.assoc ℚ⟦X⟧ A A A).toLinearMap ∘ₗ
        (TensorProduct.assoc ℚ⟦X⟧ A A A).symm.toLinearMap = LinearMap.id := by
      ext; simp
    rw [e, map_id']
  have hmu : map (gamF 𝓗) R = ιc A (gamC 𝓗 R) := (of_ofC 𝓗 _).symm
  have h3 : psiLC 𝓗 R (tensorMap (ιc A) 𝓗.comul R) = ιc T2 (gamC 𝓗 R ⊗ₜ 1) := by
    have e : LinearMap.lTensor A 𝓗.antipode (1 : T2) = 1 := by
      rw [Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul, antipode_one']
    have h := psiLC_assoc hS R R R
    rw [map_sS_R hS hR, rTensorS_mul_R hR, map_of', e, sandC_one, ← map_map', hmu,
      map_of'] at h
    rw [hL, h]
    rfl
  rw [R_mul_comul_gamC hΔS hR, hR.comul_left, omegaC_mul hS, h3, hL, psiRC_assoc, hmu, map_of']
  have h5 := oneT_mul_lamF (antipode_antipode_mul hS hR) R
  simp only [oneT, TensorProduct.mk_apply] at h5 ⊢
  rw [h5, map_sS_R hS hR, ← mulC_assoc, ← flipC_mul, R_mul_rTensorS hR, flipC_one, one_mulC]

include hS hΔS in
theorem comul_drinfeldElement_mul_of {R : A ⊗̂[ℚ] A} (hR : 𝓗.IsQuasitriangularElement R) :
    completedMul _ (𝓗.comul (𝓗.drinfeldElement R)) (RibbonAlg.rrOf R) =
      ιc _ (𝓗.drinfeldElement R ⊗ₜ 𝓗.drinfeldElement R) := by
  rw [drinfeldElement_eq']
  unfold RibbonAlg.rrOf
  rw [comul_mul_rr' hR, mulC_assoc]
  exact rr_mul_comul_gamC hS hΔS hR

include hS hΔS in
theorem comul_antipode_mul_of {R : A ⊗̂[ℚ] A} (hR : 𝓗.IsQuasitriangularElement R) {v : A}
    (hv : completedMul _ (𝓗.comul v) (RibbonAlg.rrOf R) = ιc _ (v ⊗ₜ v)) :
    completedMul _ (𝓗.comul (𝓗.antipode v)) (RibbonAlg.rrOf R) =
      ιc _ (𝓗.antipode v ⊗ₜ 𝓗.antipode v) := by
  unfold RibbonAlg.rrOf at hv ⊢
  have h := congrArg (CompletedTensorProduct.map (sS 𝓗)) (congrArg flipC hv)
  rw [flipC_mul, flipC_mul, flipC_flipC, map_sS_mul hS, map_sS_mul hS, ← hΔS, ← flipC_sS,
    map_sS_R hS hR, map_of', map_of'] at h
  rw [comul_mul_rr' hR, h]
  rfl

end RibbonAB

end UhSl2
