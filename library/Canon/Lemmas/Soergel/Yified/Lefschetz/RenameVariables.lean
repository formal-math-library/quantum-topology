import Canon.Lemmas.Soergel.Yified.Lefschetz.Defs
import Canon.Lemmas.Soergel.Yified.Structure
import Canon.Lemmas.Soergel.Yified.Tautological
import Canon.Lemmas.Soergel.Yified.XIdentification
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic

/-!
# Identifying two variables

Renaming the variables `y` intertwines the tautological operators of linear forms that are
constant on the fibres. When the renaming identifies two variables `y a`, `y b` and nothing else,
its kernel is the range of `y a - y b`, which is injective. The tautological operator and the
differential of the extension have their tridegrees.

## Main results

* `Soergel.rename_comp_classOperator`, `Soergel.classOperator_sub_classOperator`.
* `Soergel.injective_coeffMulX_sub`, `Soergel.exact_coeffMulX_sub_rename`.
* `Soergel.classOperator_mem_extensionPiece`, `Soergel.extensionDifferential_mem_extensionPiece`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

section Chain

variable {k : Type} [CommRing k] {κ ι ι' : Type} [Fintype κ] [Fintype ι] {V : Type}
  [AddCommGroup V] [Module k V]

/-- The chain rule for a renaming of the variables. -/
theorem pderiv_rename_eq_sum [DecidableEq ι'] (q : ι → ι') (c' : ι') (p : MvPolynomial ι k) :
    MvPolynomial.pderiv c' (MvPolynomial.rename q p) =
      ∑ c, if q c = c' then MvPolynomial.rename q (MvPolynomial.pderiv c p) else 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr =>
    simp only [map_add, hp, hr, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, hp,
      MvPolynomial.pderiv_X, map_add, Finset.sum_mul, Pi.single_apply, ite_add_zero,
      Finset.sum_add_distrib, ite_mul, zero_mul]
    exact congrArg₂ _ rfl (by rw [Fintype.sum_eq_single j fun c hc => by simp [hc.symm]]; simp)

/-- Renaming the variables intertwines the tautological operators. -/
theorem rename_comp_classOperator [Fintype ι'] (q : ι → ι') (x ξ : κ → Module.End k V)
    (u : Module.End k V) (G : ι' → κ → k) (A : κ → κ → k) :
    LinearMap.rTensor V (MvPolynomial.rename (R := k) q).toLinearMap ∘ₗ
        classOperator x ξ u (G ∘ q) A =
      classOperator x ξ u G A ∘ₗ
        LinearMap.rTensor V (MvPolynomial.rename (R := k) q).toLinearMap := by
  classical
  refine TensorProduct.ext' fun p v => ?_
  simp only [classOperator, extensionClass, id, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.sum_apply, Module.End.mul_apply, scalarEnd_tmul, coeffDeriv, coeffEnd_tmul,
    LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_add, map_sum, Derivation.coeFn_coe,
    pderiv_rename_eq_sum, Function.comp_apply, sum_tmul, ite_tmul]
  refine congrArg₂ _ ?_ rfl
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => by simp

/-- The tautological operator is affine in the linear forms. -/
theorem classOperator_sub_classOperator (x ξ : κ → Module.End k V) (u : Module.End k V)
    (G G' : ι → κ → k) (A : κ → κ → k) :
    classOperator x ξ u G A - classOperator x ξ u G' A =
      ∑ c, coeffDeriv V c * scalarEnd ι (Fintype.linearCombination k x (G c - G' c)) := by
  simp only [classOperator, extensionClass, id, map_sub, mul_sub, Finset.sum_sub_distrib]
  abel

end Chain

section Merge

variable {k : Type} [Field k] {ι ι' : Type} {V : Type} [AddCommGroup V] [Module k V]
  {q : ι → ι'} {ρ : ι' → ι} {a b : ι}

theorem coeffMulX_sub_coeffMulX (a b : ι) :
    coeffMulX (k := k) V a - coeffMulX (k := k) V b =
      LinearMap.rTensor V (LinearMap.mulLeft k (MvPolynomial.X a - MvPolynomial.X b :
        MvPolynomial ι k)) := by
  refine TensorProduct.ext' fun p v => ?_
  simp [coeffMulX, coeffEnd_tmul, sub_mul, sub_tmul]

/-- The difference of two variables is injective. -/
theorem injective_coeffMulX_sub (hab : a ≠ b) :
    Function.Injective (coeffMulX (k := k) V a - coeffMulX (k := k) V b) := by
  rw [coeffMulX_sub_coeffMulX]
  exact Module.Flat.rTensor_preserves_injective_linearMap _
    (mul_right_injective₀ (sub_ne_zero.mpr fun h => hab (MvPolynomial.X_injective h)))

/-- The kernel of the identification of two variables is the range of their difference. -/
theorem exact_coeffMulX_sub_rename (hq : q a = q b) (hqρ : ∀ c, q (ρ c) = c)
    (hρq : ∀ c, c ≠ b → ρ (q c) = c) (hab : a ≠ b) :
    Function.Exact (coeffMulX (k := k) V a - coeffMulX (k := k) V b)
      (LinearMap.rTensor V (MvPolynomial.rename (R := k) q).toLinearMap) := by
  rw [coeffMulX_sub_coeffMulX]
  refine rTensor_exact V (fun p => ⟨fun hp => ?_, ?_⟩) (MvPolynomial.rename_surjective _ fun c =>
    ⟨ρ c, hqρ c⟩)
  · obtain ⟨w, hw⟩ : MvPolynomial.X a - MvPolynomial.X b ∣
        p - MvPolynomial.rename ρ (MvPolynomial.rename q p) := by
      clear hp
      induction p using MvPolynomial.induction_on with
      | C r => simp
      | add p r hp hr =>
        rw [map_add, map_add, add_sub_add_comm]
        exact dvd_add hp hr
      | mul_X p j hp =>
        have hj : MvPolynomial.X a - MvPolynomial.X b ∣
            (MvPolynomial.X j : MvPolynomial ι k) - MvPolynomial.X (ρ (q j)) := by
          by_cases h : j = b
          · rw [h, ← hq, hρq a hab]
            exact ⟨-1, by ring⟩
          · rw [hρq j h, sub_self]
            exact dvd_zero _
        simp only [map_mul, MvPolynomial.rename_X]
        convert dvd_add (hp.mul_right (MvPolynomial.X j))
          (hj.mul_left (MvPolynomial.rename ρ (MvPolynomial.rename q p))) using 1
        ring
    refine ⟨w, ?_⟩
    rw [AlgHom.toLinearMap_apply] at hp
    rw [hp, map_zero, sub_zero] at hw
    exact hw.symm
  · rintro ⟨w, rfl⟩
    simp [hq]

/-- Renaming with a section is surjective. -/
theorem surjective_rename_rTensor (hqρ : ∀ c, q (ρ c) = c) :
    Function.Surjective
      (LinearMap.rTensor V (MvPolynomial.rename (R := k) q).toLinearMap) :=
  LinearMap.rTensor_surjective V (MvPolynomial.rename_surjective _ fun c => ⟨ρ c, hqρ c⟩)

end Merge

section Degrees

variable {k : Type} [CommRing k] {κ ι : Type} [Fintype κ] {V : Type} [AddCommGroup V]
  [Module k V] {P : ℤ → ℤ → Submodule k V} {x η : κ → Module.End k V} {d u : Module.End k V}

/-- The differential `d + ∑ y η` has tridegree `(0, 0, 1)`. -/
theorem extensionDifferential_mem_extensionPiece (lab : κ → ι)
    (hd : ∀ a b v, v ∈ P a b → d v ∈ P a (b + 1))
    (hη : ∀ i a b v, v ∈ P a b → η i v ∈ P (a + 2) (b - 1)) {a b : ℤ}
    {t : MvPolynomial ι k ⊗[k] V} (ht : t ∈ extensionPiece P a b) :
    extensionDifferential lab d η t ∈ extensionPiece P a (b + 1) := by
  rw [extensionDifferential, LinearMap.add_apply, LinearMap.sum_apply]
  refine add_mem ?_ (sum_mem fun i _ => ?_)
  · simpa using scalarEnd_mem_extensionPiece (p := 0) (q := 1)
      (fun a b v hv => by simpa using hd a b v hv) ht
  · have := coeffMulX_mem_extensionPiece (lab i) (scalarEnd_mem_extensionPiece (p := 2) (q := -1)
      (fun a b v hv => hη i a b v hv) ht)
    rwa [show a + 2 - 2 = a by ring, show b + -1 + 2 = b + 1 by ring] at this

/-- The shifted pieces of the extension decompose it. -/
theorem isInternal_extensionPiece_shift {P : ℤ → ℤ → ℤ → Submodule k V}
    (hP : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => P p.1 p.2.1 p.2.2) (da db : ℤ) :
    DirectSum.IsInternal fun p : ℤ × ℤ × ℤ =>
      extensionPiece (ι := ι) (fun a b => P a p.2.1 b) (p.1 + da) (p.2.2 + db) := by
  have h := Internal.isInternal_comp_equiv _
    (isInternal_extensionPiece (ι := ι) (fun p : ℤ × ℤ × ℤ => P p.1 p.2.1 p.2.2) hP)
    (Equiv.addRight ((da, 0, db) : ℤ × ℤ × ℤ))
  simpa using h

/-- The pieces of the extension decompose it. -/
theorem isInternal_extensionPiece' {P : ℤ → ℤ → ℤ → Submodule k V}
    (hP : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => P p.1 p.2.1 p.2.2) :
    DirectSum.IsInternal fun p : ℤ × ℤ × ℤ =>
      extensionPiece (ι := ι) (fun a b => P a p.2.1 b) p.1 p.2.2 :=
  isInternal_extensionPiece (ι := ι) (fun p : ℤ × ℤ × ℤ => P p.1 p.2.1 p.2.2) hP

omit [Fintype κ] in
/-- The difference of two variables `x` has tridegree `(2, 0, 0)`. -/
theorem scalarEnd_sub_mem_extensionPiece {P : ℤ → ℤ → ℤ → Submodule k V}
    (hx : ∀ i a j b v, v ∈ P a j b → x i v ∈ P (a + 2) j b) (i i' : κ) {a j b : ℤ}
    {t : MvPolynomial ι k ⊗[k] V} (ht : t ∈ extensionPiece (fun a b => P a j b) a b) :
    scalarEnd ι (x i - x i') t ∈ extensionPiece (fun a b => P a j b) (a + 2) b := by
  have h := scalarEnd_mem_extensionPiece (p := 2) (q := 0) (f := x i - x i')
    (fun a b v hv => by
      rw [add_zero]; exact sub_mem (hx i a j b v hv) (hx i' a j b v hv)) ht
  rwa [add_zero] at h

/-- A linear form in the variables `x` has tridegree `(2, 0, 0)`. -/
theorem linearCombination_mem_piece (hx : ∀ i a b v, v ∈ P a b → x i v ∈ P (a + 2) b)
    (g : κ → k) {a b : ℤ} {v : V} (hv : v ∈ P a b) :
    Fintype.linearCombination k x g v ∈ P (a + 2) b := by
  rw [Fintype.linearCombination_apply, LinearMap.sum_apply]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (hx i a b v hv)

/-- The tautological operator has tridegree `(4, 0, -2)`. -/
theorem classOperator_mem_extensionPiece [Fintype ι]
    (hx : ∀ i a b v, v ∈ P a b → x i v ∈ P (a + 2) b)
    (hη : ∀ i a b v, v ∈ P a b → η i v ∈ P (a + 2) (b - 1))
    (hu : ∀ a b v, v ∈ P a b → u v ∈ P (a + 4) (b - 2)) (G : ι → κ → k) (A : κ → κ → k)
    {a b : ℤ} {t : MvPolynomial ι k ⊗[k] V} (ht : t ∈ extensionPiece P a b) :
    classOperator x η u G A t ∈ extensionPiece P (a + 4) (b - 2) := by
  rw [classOperator, extensionClass, LinearMap.add_apply, LinearMap.sum_apply]
  refine add_mem (sum_mem fun c _ => ?_) ?_
  · have := coeffDeriv_mem_extensionPiece c (scalarEnd_mem_extensionPiece (p := 2) (q := 0)
      (fun a b v hv => by simpa using linearCombination_mem_piece hx (G c) hv) ht)
    rwa [show a + 2 + 2 = a + 4 by ring, show b + 0 - 2 = b - 2 by ring] at this
  · refine scalarEnd_mem_extensionPiece (p := 4) (q := -2) (fun a b v hv => ?_) ht
    rw [LinearMap.add_apply, quadraticPart, LinearMap.sum_apply]
    refine add_mem (hu a b v hv) (sum_mem fun i _ => ?_)
    rw [LinearMap.sum_apply]
    refine sum_mem fun j _ => Submodule.smul_mem _ _ ?_
    have := hη i _ _ _ (hη j a b v hv)
    rwa [show a + 2 + 2 = a + 4 by ring, show b - 1 - 1 = b + -2 by ring] at this

end Degrees

end Soergel
