import Canon.Other.Proofs.TQFT.FiniteGauge.Bundle
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Basic properties of principal bundles and their isomorphisms

Isomorphisms form a groupoid, the automorphisms of a bundle form a group, and two bundles have one
class exactly when they are isomorphic.
-/

universe u v

open MulOpposite

namespace Canon.FiniteGauge.PrincipalBundle

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] {P Q R : PrincipalBundle G X}

theorem isCoveringMap (P : PrincipalBundle G X) : IsCoveringMap P.proj :=
  P.isQuotientCoveringMap.isCoveringMap

theorem proj_smul (P : PrincipalBundle G X) (g : Gᵐᵒᵖ) (p : P.TotalSpace) :
    P.proj (g • p) = P.proj p :=
  P.isQuotientCoveringMap.map_smul g

namespace Iso

@[ext]
theorem ext {φ ψ : Iso P Q} (h : ∀ p, φ p = ψ p) : φ = ψ := by
  obtain ⟨φ, _, _⟩ := φ
  obtain ⟨ψ, _, _⟩ := ψ
  congr
  exact Homeomorph.ext h

theorem map_smul (φ : Iso P Q) (g : Gᵐᵒᵖ) (p : P.TotalSpace) : φ (g • p) = g • φ p :=
  φ.map_smul' g p

theorem proj_apply (φ : Iso P Q) (p : P.TotalSpace) : Q.proj (φ p) = P.proj p :=
  φ.proj_apply' p

/-- The identity isomorphism. -/
def refl (P : PrincipalBundle G X) : Iso P P :=
  ⟨Homeomorph.refl _, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- The inverse isomorphism. -/
def symm (φ : Iso P Q) : Iso Q P where
  toHomeomorph := φ.toHomeomorph.symm
  map_smul' g q := by
    apply φ.toHomeomorph.injective
    simp [φ.map_smul']
  proj_apply' q := by
    simpa using (φ.proj_apply' (φ.toHomeomorph.symm q)).symm

/-- The composite of two isomorphisms, the left one applied first. -/
def trans (φ : Iso P Q) (ψ : Iso Q R) : Iso P R where
  toHomeomorph := φ.toHomeomorph.trans ψ.toHomeomorph
  map_smul' g p := by simp [φ.map_smul', ψ.map_smul']
  proj_apply' p := by simp [φ.proj_apply', ψ.proj_apply']

end Iso

/-- Automorphisms compose: `φ * ψ` is `φ` after `ψ`. -/
instance (P : PrincipalBundle G X) : Group (Aut P) where
  one := Iso.refl P
  mul φ ψ := ψ.trans φ
  inv := Iso.symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel φ := Iso.ext fun p ↦ φ.toHomeomorph.symm_apply_apply p

/-- Being isomorphic is an equivalence relation. -/
theorem equivalence_nonempty_iso :
    Equivalence fun P Q : PrincipalBundle G X ↦ Nonempty (P.Iso Q) :=
  ⟨fun P ↦ ⟨Iso.refl P⟩, fun ⟨φ⟩ ↦ ⟨φ.symm⟩, fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩

theorem isoClass_eq_iff : P.isoClass = Q.isoClass ↔ Nonempty (P.Iso Q) :=
  ⟨fun h ↦ equivalence_nonempty_iso.eqvGen_iff.mp (Quot.eqvGen_exact h), fun h ↦ Quot.sound h⟩

theorem exists_isoClass_eq (c : IsoClasses G X) : ∃ P : PrincipalBundle G X, P.isoClass = c :=
  Quot.exists_rep c

/-- Isomorphic bundles have gauge groups of one order. -/
theorem card_aut_congr (φ : P.Iso Q) :
    Nat.card P.Aut = Nat.card Q.Aut :=
  Nat.card_congr
    { toFun := fun a ↦ φ.symm.trans (a.trans φ)
      invFun := fun b ↦ φ.trans (b.trans φ.symm)
      left_inv := fun a ↦ Iso.ext fun p ↦ by
        simp [Iso.trans, Iso.symm]
      right_inv := fun b ↦ Iso.ext fun p ↦ by
        simp [Iso.trans, Iso.symm] }

end Canon.FiniteGauge.PrincipalBundle
