import Canon.FieldTheory.Galois.Infinite
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.RamificationInertia.Ramification


namespace Ideal

variable {S : Type*} [CommRing S] (q : Ideal S) (R : Type*) [CommRing R] [Algebra R S] [q.IsPrime]

noncomputable def tameRamificationIdx : ℕ :=
  ordCompl[ringChar (q.under R).ResidueField] (q.ramificationIdx R)

noncomputable def wildRamificationIdx : ℕ :=
  ordProj[ringChar (q.under R).ResidueField] (q.ramificationIdx R)

variable {B : Type*} [CommRing B] (G : Type*) [Group G] [MulSemiringAction G B]

def ramificationGroup (P : Ideal B) (i : ℤ) : Subgroup G :=
  (P ^ (i + 1).toNat).toAddSubgroup.inertia G

def wildInertia (P : Ideal B) : Subgroup G :=
  ramificationGroup G P 1

end Ideal

namespace Field

variable {K Ks Kvs : Type*} (Kv : Type*) [Field K] [Field Ks] [Field Kv] [Field Kvs]
  [Algebra K Ks] [Algebra K Kv] [Algebra Kv Kvs] [Algebra K Kvs] [IsScalarTower K Kv Kvs]
  [IsSepClosure K Ks] [IsSepClosure Kv Kvs]

def decompositionSubgroup (σ : Ks →ₐ[K] Kvs) : Subgroup (absoluteGaloisGroupOf K Ks) where
  carrier := {g | ∃ τ : absoluteGaloisGroupOf Kv Kvs, ∀ x, σ (g x) = τ (σ x)}
  mul_mem' := by
    rintro g₁ g₂ ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩
    exact ⟨τ₁ * τ₂, fun x => by simp only [AlgEquiv.mul_apply, h₁, h₂]⟩
  one_mem' := ⟨1, fun _ => rfl⟩
  inv_mem' := by
    rintro g ⟨τ, h⟩
    refine ⟨τ⁻¹, fun x => ?_⟩
    have h' := h (g.symm x)
    rw [AlgEquiv.apply_symm_apply] at h'
    change σ (g.symm x) = τ.symm (σ x)
    rw [h', AlgEquiv.symm_apply_apply]


omit [Algebra K Kv] [IsScalarTower K Kv Kvs] in
@[simp] theorem mem_decompositionSubgroup (σ : Ks →ₐ[K] Kvs) (g : absoluteGaloisGroupOf K Ks) :
    g ∈ decompositionSubgroup Kv σ ↔ ∃ τ : absoluteGaloisGroupOf Kv Kvs, ∀ x, σ (g x) = τ (σ x) :=
  Iff.rfl

end Field

namespace IntermediateField

variable (A K Ks : Type*) [CommRing A] [Field K] [Field Ks] [Algebra A K] [Algebra K Ks]
  [Algebra A Ks] [IsScalarTower A K Ks]

def maxUnramified : IntermediateField K Ks :=
  ⨆ (L : IntermediateField K Ks) (_ : FiniteDimensional K L)
    (_ : Algebra.FormallyUnramified A (integralClosure A L)), L

def maxTamelyRamified : IntermediateField K Ks :=
  ⨆ (L : IntermediateField K Ks) (_ : FiniteDimensional K L)
    (_ : ∀ (Q : Ideal (integralClosure A L)) [Q.IsMaximal], Q.wildRamificationIdx A = 1 ∧
      letI := Localization.AtPrime.algebraOfLiesOver (Q.under A) Q
      Algebra.IsSeparable (Q.under A).ResidueField Q.ResidueField), L

end IntermediateField

noncomputable def discriminantIdeal (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Module.Free A B] [Module.Finite A B] : Ideal A :=
  Ideal.span {Algebra.discr A (Module.Free.chooseBasis A B)}

namespace IsDiscreteValuationRing

variable (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]

noncomputable def absoluteRamificationIdx : ℕ∞ :=
  addVal A (ringChar (IsLocalRing.ResidueField A) : A)

def IsAbsolutelyUnramified : Prop :=
  absoluteRamificationIdx A = 1

end IsDiscreteValuationRing
