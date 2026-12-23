/-
The maps between the products of dual steps of a pitchfork of cups.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.StepContraction
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.StepTransfer
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientCyclic

/-!
# The maps between the products of dual steps of a pitchfork of cups

On a composite of a crossing and a cup next to it, dual steps of the middle chain are, pair with,
or contract to dual steps of the outer chains.  The antisymmetric contraction of two forms and a
vector of the shorter chain moves the vector up; it lies in the dual step of the middle chain, and
bases of steps go to a coordinate that is a unit.

## Main results

* `KernelCalculus.CautisKamnitzer.contractUpMap`
* `KernelCalculus.CautisKamnitzer.Chain.contractUp_mem_den_of_step`,
  `Chain.isUnit_dot_contractUpMap` -/

noncomputable section

open Matrix AlgebraicGeometry GradedRingDiagram

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

section Maps

variable (C : Type) [CommRing C] {N : ℕ} {ι κ μ : Type}

/-- The coordinates of a product of the structure sheaf with another. -/
def unitLeftMap : (PUnit × ι → C) →ₗ[C] (ι → C) :=
  LinearMap.funLeft C C fun x => (PUnit.unit, x)

theorem unitLeftMap_mul (b : PUnit → C) (x : ι → C) :
    unitLeftMap C (fun p => b p.1 * x p.2) = b PUnit.unit • x := rfl

/-- The value of the last form on the middle vector times the first form. -/
def evalLastMap [Fintype ι] : ((ι × ι) × ι → C) →ₗ[C] (ι → C) :=
  ∑ y, LinearMap.funLeft C C fun z => ((z, y), y)

theorem evalLastMap_mul [Fintype ι] (a b c : ι → C) :
    evalLastMap C (fun p => a p.1.1 * b p.1.2 * c p.2) = (c ⬝ᵥ b) • a := by
  funext z
  simp only [evalLastMap, LinearMap.funLeft, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The last two factors exchanged. -/
def swapLastMap : ((ι × μ) × κ → C) →ₗ[C] ((ι × κ) × μ → C) :=
  LinearMap.funLeft C C fun s => ((s.1.1, s.2), s.1.2)

theorem swapLastMap_mul (a : ι → C) (b : μ → C) (c : κ → C) :
    swapLastMap C (fun p => a p.1.1 * b p.1.2 * c p.2) = fun s => a s.1.1 * c s.1.2 * b s.2 :=
  funext fun _ => mul_right_comm _ _ _

/-- The antisymmetric contraction of two forms with a vector moved up. -/
def contractUpMap :
    (((Fin 2 × Fin N) × (Fin 2 × Fin N)) × (Fin 2 × Fin N) → C) →ₗ[C]
      (PUnit × (Fin 2 × Fin N) → C) :=
  LinearMap.pi fun s => ∑ y, LinearMap.proj y ∘ₗ shiftUp C N ∘ₗ
    (LinearMap.funLeft C C (fun t => ((s.2, y), t)) -
      LinearMap.funLeft C C fun t => ((y, s.2), t))

theorem contractUpMap_mul (a b c : Fin 2 × Fin N → C) :
    contractUpMap C (fun p => a p.1.1 * b p.1.2 * c p.2) =
      fun s => ((b ⬝ᵥ shiftUp C N c) • a - (a ⬝ᵥ shiftUp C N c) • b) s.2 := by
  funext s
  simp only [contractUpMap, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.comp_apply, LinearMap.sub_apply, map_sub, LinearMap.proj_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, dotProduct, Finset.sum_mul]
  have key (r : C) (y : Fin 2 × Fin N) :
      shiftUp C N (fun t => r * c t) y = r * shiftUp C N c y :=
    congrFun (map_smul (shiftUp C N) r c) y
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun y _ => ?_)
    (Finset.sum_congr rfl fun y _ => ?_)
  · exact (key (a s.2 * b y) y).trans (by ring)
  · exact (key (a y * b s.2) y).trans (by ring)

theorem mem_productSubmodule_unit_left {T : Submodule C (ι → C)} {x : ι → C} (hx : x ∈ T) :
    (fun p : PUnit × ι => x p.2) ∈ Subquotient.productSubmodule (⊤ : Submodule C (PUnit → C)) T :=
  Submodule.subset_span ⟨fun _ => 1, Submodule.mem_top, x, hx, funext fun _ => (one_mul _).symm⟩

theorem dotProduct_unit_left [Fintype ι] (f g : ι → C) :
    ((fun p : PUnit × ι => 1 * f p.2) ⬝ᵥ fun p => g p.2) = f ⬝ᵥ g := by
  simp [dotProduct, Fintype.sum_prod_type]

end Maps

namespace Chain

open _root_.CautisKamnitzer.Chain

variable {A : Type} [CommRing A] {N n i : ℕ} {M : Chain A N n} {L K : Chain A N (n + 2)}
  {a b c e c' e' c₁ e₁ c₂ e₂ d₁ f₁ d₂ f₂ x cM eM : Fin 2 × Fin N → A}

/-- Bases of equal steps pair to a unit, as forms. -/
theorem isUnit_dot_unitLeftMap {k : ℕ} (hL : IsStepBasis L k c e) (hK : IsStepBasis K k c' e')
    (h₀ : L.member k = K.member k) (h₁ : L.member (k + 1) = K.member (k + 1)) :
    IsUnit (e' ⬝ᵥ unitLeftMap A (fun p : PUnit × _ => 1 * c p.2)) := by
  rw [unitLeftMap_mul A (fun _ => 1) c, one_smul, dotProduct_comm]
  exact IsUnit.of_mul_eq_one_right _ (dotProduct_mul_eq_one hL hK h₀.symm h₁.symm)

/-- A basis of a step and the dual of it leave the first basis. -/
theorem isUnit_dot_evalLastMap {k l : ℕ} (hL : IsStepBasis L k c e) (hK : IsStepBasis K l c' e') :
    IsUnit (e' ⬝ᵥ evalLastMap A (fun p => c' p.1.1 * e p.1.2 * c p.2)) := by
  rw [evalLastMap_mul, dotProduct_smul, hL.2.1, dotProduct_comm, hK.2.1, smul_eq_mul, mul_one]
  exact isUnit_one

/-- The vectors moved up lie in the middle chain. -/
theorem shiftUp_mem_middle (hN : n + 2 ≤ N) (h₁ : CapRel i M L) {k : ℕ} (hk : i ≤ k)
    (hkn : k ≤ n) (hx : x ∈ M.member k) : shiftUp A N x ∈ L.member (k + 2) :=
  mem_of_shiftUp hkn (by omega) (h₁.2 k hk hkn) hx

/-- At the left of a cup, bases of steps are carried to a unit coordinate. -/
theorem isUnit_dot_swapLastMap (hi : i + 1 ≤ n) (h₁ : CapRel (i + 1) M L) (h₂ : CrossRel i L K)
    (hM : IsStepBasis M i cM eM) (hL₀ : IsStepBasis L i c e) (hL₂ : IsStepBasis L (i + 2) c₂ e₂)
    (hK₁ : IsStepBasis K (i + 1) d₁ f₁) (hK₂ : IsStepBasis K (i + 2) d₂ f₂) :
    IsUnit ((fun s : ((Fin 2 × Fin N) × (Fin 2 × Fin N)) × (Fin 2 × Fin N) =>
        f₁ s.1.1 * f₂ s.1.2 * cM s.2) ⬝ᵥ
      swapLastMap A (fun p => d₁ p.1.1 * e p.1.2 * c₂ p.2)) := by
  rw [swapLastMap_mul,
    Subquotient.IsCyclicBy.dot_mul_mul
      (fun s : (Fin 2 × Fin N) × (Fin 2 × Fin N) => f₁ s.1 * f₂ s.2)
      (fun s => d₁ s.1 * c₂ s.2) cM e,
    Subquotient.IsCyclicBy.dot_mul_mul, dotProduct_comm f₁, hK₁.2.1, one_mul, dotProduct_comm f₂]
  exact IsUnit.mul
    (IsUnit.of_mul_eq_one_right _ (dotProduct_mul_eq_one hL₂ hK₂
      (h₂ (i + 2) (by omega) (by omega)).symm (h₂ (i + 2 + 1) (by omega) (by omega)).symm))
    (IsUnit.of_mul_eq_one _ (dotProduct_mul_eq_one hL₀ (hM.of_member_eq rfl rfl)
      (h₁.1 i (by omega)).symm (h₁.1 (i + 1) le_rfl).symm))

variable (hi : i + 1 ≤ n)

include hi in
/-- The contraction of two forms of the outer steps lies in the dual of the middle one. -/
theorem contractUp_mem (h₂ : CrossRel (i + 1) L K) (ha : a ∈ annihilatorVectors (K.member (i + 1)))
    (hb : b ∈ annihilatorVectors (K.member (i + 2))) :
    (b ⬝ᵥ shiftUp A N x) • a - (a ⬝ᵥ shiftUp A N x) • b ∈
      annihilatorVectors (L.member (i + 1)) := by
  rw [h₂ (i + 1) (by omega) (by omega)]
  exact sub_mem (Submodule.smul_mem _ _ ha)
    (Submodule.smul_mem _ _ fun v hv => hb v (K.member_mono (i + 1).le_succ hv))

include hi in
/-- The contraction of two forms of the upper outer step vanishes on the middle one. -/
theorem contractUp_mem_den_of_step (hN : n + 2 ≤ N) (h₁ : CapRel i M L)
    (h₂ : CrossRel (i + 1) L K) (hK₂ : IsStepBasis K (i + 2) d₂ f₂)
    (ha : a ∈ annihilatorVectors (K.member (i + 2)))
    (hb : b ∈ annihilatorVectors (K.member (i + 2)))
    (hx : x ∈ M.member (i + 1)) :
    (b ⬝ᵥ shiftUp A N x) • a - (a ⬝ᵥ shiftUp A N x) • b ∈
      annihilatorVectors (L.member (i + 2)) := by
  intro v hv
  show ((b ⬝ᵥ shiftUp A N x) • a - (a ⬝ᵥ shiftUp A N x) • b) ⬝ᵥ v = 0
  have hu := h₂ (i + 3) (by omega) (by omega) ▸ shiftUp_mem_middle hN h₁ (Nat.le_succ i) hi hx
  have hv' := h₂ (i + 3) (by omega) (by omega) ▸ L.member_mono (i + 2).le_succ hv
  rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, sub_eq_zero]
  exact hK₂.dotProduct_mul_comm hu hv' hb ha

include hi in
/-- The contraction with a form vanishing above the outer steps vanishes on the middle one. -/
theorem contractUp_mem_den_of_annihilator (hN : n + 2 ≤ N) (h₁ : CapRel i M L)
    (h₂ : CrossRel (i + 1) L K) (hb : b ∈ annihilatorVectors (K.member (i + 3)))
    (hx : x ∈ M.member (i + 1)) :
    (b ⬝ᵥ shiftUp A N x) • a - (a ⬝ᵥ shiftUp A N x) • b ∈
      annihilatorVectors (L.member (i + 2)) := by
  rw [← h₂ (i + 3) (by omega) (by omega)] at hb
  rw [show b ⬝ᵥ shiftUp A N x = 0 from
    hb _ (shiftUp_mem_middle hN h₁ (Nat.le_succ i) hi hx), zero_smul, zero_sub]
  exact neg_mem (Submodule.smul_mem _ _ fun v hv => hb v (L.member_mono (i + 2).le_succ hv))

include hi in
/-- The contraction with a vector moved into the middle step vanishes on it. -/
theorem contractUp_mem_den_of_member (hN : n + 2 ≤ N) (h₁ : CapRel i M L)
    (h₂ : CrossRel (i + 1) L K) (hL₁ : IsStepBasis L (i + 1) c₁ e₁)
    (ha : a ∈ annihilatorVectors (K.member (i + 1)))
    (hb : b ∈ annihilatorVectors (K.member (i + 2)))
    (hx : x ∈ M.member i) :
    (b ⬝ᵥ shiftUp A N x) • a - (a ⬝ᵥ shiftUp A N x) • b ∈
      annihilatorVectors (L.member (i + 2)) := by
  intro v hv
  show ((b ⬝ᵥ shiftUp A N x) • a - (a ⬝ᵥ shiftUp A N x) • b) ⬝ᵥ v = 0
  rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, sub_eq_zero]
  refine hL₁.dotProduct_mul_comm (shiftUp_mem_middle hN h₁ le_rfl (by omega) hx) hv ?_ ?_
  · rw [h₂ (i + 1) (by omega) (by omega)]
    exact fun y hy => hb y (K.member_mono (i + 1).le_succ hy)
  · rw [h₂ (i + 1) (by omega) (by omega)]
    exact ha

include hi in
/-- At the right of a cup, bases of steps contract to a unit coordinate. -/
theorem isUnit_dot_contractUpMap (hN : n + 2 ≤ N) (h₁ : CapRel i M L) (h₂ : CrossRel (i + 1) L K)
    (hM : IsStepBasis M i cM eM) (hL₁ : IsStepBasis L (i + 1) c₁ e₁)
    (hL₂ : IsStepBasis L (i + 2) c₂ e₂) (hK₁ : IsStepBasis K (i + 1) d₁ f₁)
    (hK₂ : IsStepBasis K (i + 2) d₂ f₂) :
    IsUnit ((fun s : PUnit × (Fin 2 × Fin N) => 1 * e₁ s.2) ⬝ᵥ
      contractUpMap A (fun p => d₁ p.1.1 * d₂ p.1.2 * eM p.2)) := by
  have e₁₂ := h₂ (i + 1) (by omega) (by omega)
  have hu := shiftUp_mem_middle hN h₁ (Nat.le_succ i) hi hM.1
  have hd₁ : d₁ ∈ annihilatorVectors (L.member (i + 1)) :=
    fun v hv => hK₁.2.2.1 v (e₁₂ ▸ hv)
  have hd₂ : d₂ ∈ annihilatorVectors (L.member (i + 1)) :=
    fun v hv => hK₂.2.2.1 v (K.member_mono (i + 1).le_succ (e₁₂ ▸ hv))
  have key := hL₁.dotProduct_mul_comm hL₁.1 (hL₂.2.2.2 _ hu) hd₁ hd₂
  rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul] at key
  have h : ((fun s : PUnit × (Fin 2 × Fin N) => 1 * e₁ s.2) ⬝ᵥ
      contractUpMap A (fun p => d₁ p.1.1 * d₂ p.1.2 * eM p.2)) =
      (c₂ ⬝ᵥ shiftUp A N eM) *
        ((d₁ ⬝ᵥ e₁) * (d₂ ⬝ᵥ e₂) - (d₁ ⬝ᵥ e₂) * (d₂ ⬝ᵥ e₁)) := by
    rw [contractUpMap_mul]
    refine (dotProduct_unit_left A e₁
      ((d₂ ⬝ᵥ shiftUp A N eM) • d₁ - (d₁ ⬝ᵥ shiftUp A N eM) • d₂)).trans ?_
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm e₁ d₁, dotProduct_comm e₁ d₂]
    linear_combination key
  rw [h]
  exact IsUnit.mul
    (IsUnit.of_mul_eq_one _ (dotProduct_shift_mul_eq_one hi (by omega) hM hL₂
      (h₁.2 i le_rfl (by omega)) (h₁.2 (i + 1) (Nat.le_succ i) hi)))
    (isUnit_dotProduct_det hK₁ hK₂ hL₁ hL₂ e₁₂.symm (h₂ (i + 3) (by omega) (by omega)).symm)

end Chain

end KernelCalculus.CautisKamnitzer

end
