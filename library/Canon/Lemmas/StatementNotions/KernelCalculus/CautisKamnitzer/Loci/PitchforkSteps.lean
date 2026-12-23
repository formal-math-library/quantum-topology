/-
The maps between the products of steps of a pitchfork.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.StepContraction
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.StepTransfer
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientCyclic

/-!
# The maps between the products of steps of a pitchfork

On a composite of a cap and a crossing next to it, steps of the middle chain pair with, move to, or
contract to steps of the outer chains.  The linear maps are natural in the ring of values, and
bases of steps go to a coordinate that is a unit.

## Main results

* `KernelCalculus.CautisKamnitzer.middleShiftMap`, `KernelCalculus.CautisKamnitzer.contractMap`
* `KernelCalculus.CautisKamnitzer.Chain.isUnit_dot_middleShiftMap`,
  `KernelCalculus.CautisKamnitzer.Chain.isUnit_dot_contractMap` -/

noncomputable section

open Matrix AlgebraicGeometry GradedRingDiagram

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

section Maps

variable (C : Type) [CommRing C] {N : ℕ} {ι : Type}

/-- The coordinates of a product with the structure sheaf. -/
def unitMap : (ι × PUnit → C) →ₗ[C] (ι → C) :=
  LinearMap.funLeft C C fun x => (x, PUnit.unit)

theorem unitMap_mul (x : ι → C) (b : PUnit → C) :
    unitMap C (fun p => x p.1 * b p.2) = b PUnit.unit • x :=
  funext fun _ => mul_comm _ _

theorem mem_productSubmodule_unit {T : Submodule C (ι → C)} {x : ι → C} (hx : x ∈ T) :
    (fun p : ι × PUnit => x p.1) ∈ Subquotient.productSubmodule T (⊤ : Submodule C (PUnit → C)) :=
  Submodule.subset_span ⟨x, hx, fun _ => 1, Submodule.mem_top, funext fun _ => (mul_one _).symm⟩

/-- The value of a form on one vector times another vector. -/
def evalMap [Fintype ι] : (ι × ι × ι → C) →ₗ[C] (ι → C) :=
  ∑ x, LinearMap.funLeft C C fun z => (x, x, z)

theorem evalMap_mul [Fintype ι] (a c b : ι → C) :
    evalMap C (fun p => a p.1 * (c p.2.1 * b p.2.2)) = (a ⬝ᵥ c) • b := by
  funext z
  simp [evalMap, LinearMap.funLeft, dotProduct, Finset.sum_mul, mul_assoc]

/-- Two vectors, and the form on the middle one moved by `z`. -/
def middleShiftMap :
    ((Fin 2 × Fin N) × (Fin 2 × Fin N) × (Fin 2 × Fin N) → C) →ₗ[C]
      (((Fin 2 × Fin N) × (Fin 2 × Fin N)) × (Fin 2 × Fin N) → C) :=
  LinearMap.pi fun s => LinearMap.proj s.2 ∘ₗ shift C N ∘ₗ
    LinearMap.funLeft C C fun t => (s.1.1, t, s.1.2)

theorem middleShiftMap_mul (a c b : Fin 2 × Fin N → C) :
    middleShiftMap C (fun p => a p.1 * (c p.2.1 * b p.2.2)) =
      fun s => a s.1.1 * b s.1.2 * shift C N c s.2 := by
  funext s
  show shift C N (fun t => a s.1.1 * (c t * b s.1.2)) s.2 = _
  rw [show (fun t => a s.1.1 * (c t * b s.1.2)) = (a s.1.1 * b s.1.2) • c from
    funext fun t => by simp only [Pi.smul_apply, smul_eq_mul]; ring, map_smul]
  rfl

/-- The antisymmetric contraction of two vectors and a form. -/
def contractMap [Fintype ι] : ((ι × ι) × ι → C) →ₗ[C] (ι × PUnit → C) :=
  ∑ y, (LinearMap.funLeft C C (fun p => ((y, p.1), y)) -
    LinearMap.funLeft C C fun p => ((p.1, y), y))

theorem contractMap_mul [Fintype ι] (a b c : ι → C) :
    contractMap C (fun p => a p.1.1 * b p.1.2 * c p.2) =
      fun p => ((c ⬝ᵥ a) • b - (c ⬝ᵥ b) • a) p.1 := by
  funext p
  simp only [contractMap, LinearMap.funLeft, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.sub_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Function.comp_apply,
    Pi.smul_apply, smul_eq_mul, dotProduct, Finset.sum_sub_distrib, Finset.sum_mul]
  exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun y _ => by ring)
    (Finset.sum_congr rfl fun y _ => by ring)

end Maps

namespace Chain

open _root_.CautisKamnitzer.Chain

variable {A : Type} [CommRing A] {N n i : ℕ} {M : Chain A N n} {L K : Chain A N (n + 2)}
  {c e c' e' c₁ e₁ d₀ f₀ d₁ f₁ cM eM : Fin 2 × Fin N → A}

/-- Bases of equal steps pair to a unit. -/
theorem isUnit_dot_unitMap (hL : IsStepBasis L i c e) (hK : IsStepBasis K i c' e')
    (h₀ : L.member i = K.member i) (h₁ : L.member (i + 1) = K.member (i + 1)) :
    IsUnit (c' ⬝ᵥ unitMap A (fun p : _ × PUnit => e p.1 * 1)) := by
  rw [unitMap_mul A e fun _ => 1, one_smul]
  exact IsUnit.of_mul_eq_one _ (dotProduct_mul_eq_one hL hK h₀.symm h₁.symm)

/-- A basis of a step and the dual of it contract to one. -/
theorem isUnit_dot_evalMap (hL : IsStepBasis L (i + 1) c e) (hK : IsStepBasis K i c' e') :
    IsUnit (c' ⬝ᵥ evalMap A (fun p => e p.1 * (c p.2.1 * e' p.2.2))) := by
  rw [evalMap_mul, dotProduct_smul, dotProduct_comm e c, hL.2.1, hK.2.1, smul_eq_mul, mul_one]
  exact isUnit_one

/-- At the right of a cap, bases of steps go to a unit coordinate. -/
theorem isUnit_dot_middleShiftMap (hi : i + 1 ≤ n) (hN : n + 2 ≤ N) (h₁ : CapRel i M L)
    (h₂ : CrossRel (i + 1) L K) (hM : IsStepBasis M i cM eM) (hL₀ : IsStepBasis L i c e)
    (hL₂ : IsStepBasis L (i + 2) c' e') (hK₀ : IsStepBasis K i d₀ f₀)
    (hK₁ : IsStepBasis K (i + 1) d₁ f₁) :
    IsUnit ((fun s : ((Fin 2 × Fin N) × (Fin 2 × Fin N)) × (Fin 2 × Fin N) =>
        d₀ s.1.1 * d₁ s.1.2 * eM s.2) ⬝ᵥ
      middleShiftMap A (fun p => e p.1 * (c' p.2.1 * f₁ p.2.2))) := by
  rw [middleShiftMap_mul,
    Subquotient.IsCyclicBy.dot_mul_mul
      (fun s : (Fin 2 × Fin N) × (Fin 2 × Fin N) => d₀ s.1 * d₁ s.2)
      (fun s => e s.1 * f₁ s.2) eM (shift A N c'),
    Subquotient.IsCyclicBy.dot_mul_mul, hK₁.2.1, mul_one, dotProduct_comm eM, dotProduct_shift]
  exact IsUnit.mul
    (IsUnit.of_mul_eq_one _ (dotProduct_mul_eq_one hL₀ hK₀ (h₂ i (by omega) (by omega)).symm
      (h₂ (i + 1) (by omega) (by omega)).symm))
    (IsUnit.of_mul_eq_one _ (dotProduct_shift_mul_eq_one hi (by omega) hM hL₂
      (h₁.2 i le_rfl (by omega)) (h₁.2 (i + 1) (by omega) hi)))

variable {a b x : Fin 2 × Fin N → A}

/-- The contraction of two vectors of the outer steps lies in the middle chain. -/
theorem contract_mem_member (hi : i + 1 ≤ n) (h₂ : CrossRel i L K) (ha : a ∈ K.member (i + 1))
    (hb : b ∈ K.member (i + 2)) : (x ⬝ᵥ a) • b - (x ⬝ᵥ b) • a ∈ L.member (i + 1 + 1) := by
  rw [h₂ (i + 2) (by omega) (by omega)]
  exact sub_mem (Submodule.smul_mem _ _ hb)
    (Submodule.smul_mem _ _ (K.member_mono (i + 1).le_succ ha))

/-- The contraction of a vector below the outer steps lies below the middle one. -/
theorem contract_mem_of_member (hi : i + 1 ≤ n) (h₁ : CapRel (i + 1) M L) (h₂ : CrossRel i L K)
    (hx : x ∈ annihilatorVectors (M.member i)) (ha : a ∈ K.member i) :
    (x ⬝ᵥ a) • b - (x ⬝ᵥ b) • a ∈ L.member (i + 1) := by
  rw [← h₂ i (by omega) (by omega)] at ha
  rw [show x ⬝ᵥ a = 0 from hx a (h₁.1 i (by omega) ▸ ha), zero_smul, zero_sub]
  exact neg_mem (Submodule.smul_mem _ _ (L.member_mono i.le_succ ha))

/-- The contraction of two vectors of the outer step lies below the middle one. -/
theorem contract_mem_of_step (hi : i + 1 ≤ n) (h₁ : CapRel (i + 1) M L) (h₂ : CrossRel i L K)
    (hK₀ : IsStepBasis K i d₀ f₀) (hx : x ∈ annihilatorVectors (M.member i))
    (ha : a ∈ K.member (i + 1)) (hb : b ∈ K.member (i + 1)) :
    (x ⬝ᵥ a) • b - (x ⬝ᵥ b) • a ∈ L.member (i + 1) := by
  refine L.member_mono i.le_succ ?_
  rw [h₂ i (by omega) (by omega)]
  exact hK₀.contract_mem ha hb (((h₁.1 i (by omega)).symm.trans (h₂ i (by omega) (by omega))) ▸ hx)

/-- The contraction by a form vanishing on the middle step lies below it. -/
theorem contract_mem_of_annihilator (hi : i + 1 ≤ n) (h₁ : CapRel (i + 1) M L)
    (h₂ : CrossRel i L K) (hL₁ : IsStepBasis L (i + 1) c₁ e₁)
    (hx : x ∈ annihilatorVectors (M.member (i + 1))) (ha : a ∈ K.member (i + 1))
    (hb : b ∈ K.member (i + 2)) : (x ⬝ᵥ a) • b - (x ⬝ᵥ b) • a ∈ L.member (i + 1) := by
  have e₂ : L.member (i + 1 + 1) = K.member (i + 2) := h₂ (i + 2) (by omega) (by omega)
  refine hL₁.contract_mem ?_ (e₂.symm ▸ hb) ((h₁.1 (i + 1) le_rfl).symm ▸ hx)
  rw [e₂]
  exact K.member_mono (i + 1).le_succ ha

/-- At the left of a cap, bases of steps contract to a unit coordinate. -/
theorem isUnit_dot_contractMap (hi : i + 1 ≤ n) (h₁ : CapRel (i + 1) M L) (h₂ : CrossRel i L K)
    (hM : IsStepBasis M i cM eM) (hL₁ : IsStepBasis L (i + 1) c₁ e₁)
    (hK₀ : IsStepBasis K i d₀ f₀) (hK₁ : IsStepBasis K (i + 1) d₁ f₁) :
    IsUnit ((fun s : (Fin 2 × Fin N) × PUnit => c₁ s.1 * 1) ⬝ᵥ
      contractMap A (fun p => f₀ p.1.1 * f₁ p.1.2 * cM p.2)) := by
  have h : ((fun s : (Fin 2 × Fin N) × PUnit => c₁ s.1 * 1) ⬝ᵥ
      contractMap A (fun p => f₀ p.1.1 * f₁ p.1.2 * cM p.2)) =
      (cM ⬝ᵥ f₀) * (c₁ ⬝ᵥ f₁) - (cM ⬝ᵥ f₁) * (c₁ ⬝ᵥ f₀) := by
    rw [contractMap_mul, ← smul_eq_mul, ← dotProduct_smul, ← smul_eq_mul, ← dotProduct_smul,
      ← dotProduct_sub]
    simp only [dotProduct, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton,
      mul_one]
  rw [h]
  exact isUnit_dotProduct_det (hM.of_member_eq (h₁.1 i (by omega)) (h₁.1 (i + 1) le_rfl)) hL₁
    hK₀ hK₁ (h₂ i (by omega) (by omega)) (h₂ (i + 2) (by omega) (by omega))

end Chain

end KernelCalculus.CautisKamnitzer

end
