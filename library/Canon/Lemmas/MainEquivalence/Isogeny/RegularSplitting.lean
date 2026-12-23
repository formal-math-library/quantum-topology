import Canon.Comodule.Monoidal
import Canon.Lemmas.Comodule.Cofree
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The regular representation of a finite diagonalisable group

Functions on a diagonalisable group are sums of characters.  So the identity of the regular
representation of a finite one is a sum of maps through representations with vectors on which the
group acts by the characters.

## Main results

* `SatakeTheory.MainEquivalence.exists_regular_splitting`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct AddMonoidAlgebra

namespace SatakeTheory.MainEquivalence

open Comod

variable {k A : Type u} [Field k]

/-- The multiples of a vector by the coefficients at the character `c`. -/
def coefficientMap {V : Type*} [AddCommGroup V] [Module k V] (c : A) (x : V) :
    k ⊗[k] AddMonoidAlgebra k A →ₗ[k] V :=
  LinearMap.toSpanSingleton k V x ∘ₗ
    Finsupp.lapply c ∘ₗ (coeffLinearEquiv k).toLinearMap ∘ₗ (TensorProduct.lid k _).toLinearMap

theorem coefficientMap_tmul {V : Type*} [AddCommGroup V] [Module k V] (c : A) (x : V) (r : k)
    (h : AddMonoidAlgebra k A) : coefficientMap c x (r ⊗ₜ h) = (r * coeff h c) • x :=
  rfl

variable [AddMonoid A] {V : Comod.{u, u, u} k (AddMonoidAlgebra k A)} {c : A} {x : V}
  (hx : V.coact x = x ⊗ₜ single c 1)

include hx

/-- If the group acts on the vector by the character, this is a map of the regular
representation. -/
theorem coact_comp_coefficientMap : V.coact ∘ₗ coefficientMap c x =
    (coefficientMap c x).rTensor _ ∘ₗ (TensorProduct.assoc k k _ _).symm.toLinearMap ∘ₗ
      Coalgebra.comul.lTensor k := by
  classical
  refine TensorProduct.ext' fun r h => ?_
  induction h using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add h h' hh hh' => rw [tmul_add, map_add, map_add, hh, hh']
  | single a s =>
    obtain rfl | ha := eq_or_ne a c
    · have hs : (single a s : AddMonoidAlgebra k A) = s • single a 1 := by simp
      simp [coefficientMap_tmul, hx]
      rw [hs, tmul_smul, smul_tmul', smul_tmul', mul_comm, mul_smul]
    · simp [coefficientMap_tmul, ha]

/-- The projection of the regular representation to a character factors through each representation
with a vector on which the group acts by it. -/
theorem exists_comp_eq_single (hx₀ : x ≠ 0) :
    ∃ (α : (cofree k (AddMonoidAlgebra k A)).obj (ModuleCat.of k k) ⟶ V)
      (β : V ⟶ (cofree k (AddMonoidAlgebra k A)).obj (ModuleCat.of k k)),
      Hom.toLinearMap (α ≫ β) = coefficientMap c (1 ⊗ₜ[k] single c 1) ∧
        (Module.finrank k V = 1 → β ≫ α = 𝟙 _) := by
  obtain ⟨ξ, hξ⟩ := Module.Projective.exists_dual_eq_one k hx₀
  let β : V ⟶ (cofree k (AddMonoidAlgebra k A)).obj (ModuleCat.of k k) :=
    coactHom k _ V ≫ (cofree k _).map (ModuleCat.ofHom ξ)
  have hβ : Hom.toLinearMap β = ξ.rTensor _ ∘ₗ V.coact :=
    congrArg (ξ.rTensor _ ∘ₗ ·) (toLinearMap_coactHom V)
  have hβx : (ξ.rTensor _ ∘ₗ V.coact) x = 1 ⊗ₜ single c 1 := by
    rw [LinearMap.comp_apply, hx, LinearMap.rTensor_tmul, hξ]
  refine ⟨Comod.ofHom (coefficientMap c x) (coact_comp_coefficientMap hx), β,
    (congrArg (· ∘ₗ coefficientMap c x) hβ).trans (LinearMap.ext fun t =>
      (map_smul (ξ.rTensor _ ∘ₗ V.coact) _ x).trans (congrArg (_ • ·) hβx)), fun h => hom_ext ?_⟩
  · refine (congrArg (coefficientMap c x ∘ₗ ·) hβ).trans (LinearMap.ext fun v => ?_)
    obtain ⟨s, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ hx₀).1 h v
    change coefficientMap c x ((ξ.rTensor _ ∘ₗ V.coact) (s • x)) = s • x
    rw [map_smul, hβx, map_smul, coefficientMap_tmul]
    simp

omit hx

/-- The regular representation of a finite diagonalisable group is the sum of its characters. -/
theorem sum_coefficientMap_single [Fintype A] : ∑ c : A, coefficientMap c (1 ⊗ₜ[k] single c 1) =
    (LinearMap.id : k ⊗[k] AddMonoidAlgebra k A →ₗ[k] _) := by
  classical
  refine TensorProduct.ext' fun r h => ?_
  rw [LinearMap.sum_apply]
  induction h using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add h h' hh hh' => simp only [tmul_add, map_add, Finset.sum_add_distrib, hh, hh']
  | single a s =>
    have hs : (single a s : AddMonoidAlgebra k A) = s • single a 1 := by simp
    rw [Finset.sum_eq_single a (fun c _ hc => ?_) (by simp), coefficientMap_tmul]
    · rw [hs, tmul_smul]
      simp [smul_tmul', mul_comm r]
    · simp [coefficientMap_tmul, hc.symm]

/-- **The regular representation of a finite diagonalisable group** splits: one part is the trivial
representation, and the complement goes through representations with vectors on which the group acts
by the characters that are not trivial. -/
theorem exists_regular_splitting [Fintype A] [DecidableEq A]
    {V : {c : A // c ≠ 0} → Comod.{u, u, u} k (AddMonoidAlgebra k A)} {x : ∀ c, V c}
    (hx₀ : ∀ c, x c ≠ 0) (hx : ∀ c, (V c).coact (x c) = x c ⊗ₜ single c.1 1) :
    ∃ (i : (FDComod.unitObj k (AddMonoidAlgebra k A)).toComod ⟶
        (cofree k (AddMonoidAlgebra k A)).obj (ModuleCat.of k k)) (p : _ ⟶ _)
      (α : ∀ c, _ ⟶ V c) (β : ∀ c, V c ⟶ _), i ≫ p = 𝟙 _ ∧ p ≫ i + ∑ c, α c ≫ β c = 𝟙 _ := by
  obtain ⟨p, i, h₀, h₁⟩ := exists_comp_eq_single (c := 0) (x := (1 : k))
    (V := (FDComod.unitObj k (AddMonoidAlgebra k A)).toComod) rfl one_ne_zero
  choose α β hα using fun c => exists_comp_eq_single (hx c) (hx₀ c)
  refine ⟨i, p, α, β, h₁ (Module.finrank_self k), hom_ext ?_⟩
  rw [toLinearMap_add, toLinearMap_sum, h₀, Finset.sum_congr rfl fun c _ => (hα c).1]
  exact (Fintype.sum_eq_add_sum_subtype_ne (fun c : A => coefficientMap c (1 ⊗ₜ[k] single c 1))
    0).symm.trans sum_coefficientMap_single

end SatakeTheory.MainEquivalence
