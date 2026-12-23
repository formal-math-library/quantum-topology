/-
Sums and images of submodules of type 1 of a module over the restricted quantum group.
-/
import Canon.Lemmas.Tilting.Representation
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Submodules that are finitely generated and of type 1: sums and images

Let `U` be the restricted quantum group at a unit `ζ` of a commutative ring `B` and `M` a
`U`-module.

* `finite_range`, `isTypeOne_range`: the image of a homomorphism to `M` from a module that is
  finitely generated over `B`, or of type 1, has the same property.
* `finite_sup`, `isTypeOne_sup`: the sum of two `U`-submodules of `M` that are finitely
  generated over `B` is finitely generated over `B`, and the sum of two submodules of type 1 is
  of type 1: every element of the sum is a sum of elements of the two submodules.
-/

namespace QuantumGroup

namespace RestrictedUq

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ}
  {M : Type*} [AddCommGroup M] [Module B M]
  [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) M]
  [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) M]
  {N₁ N₂ : Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) M}

section Range

variable {V : Type*} [AddCommGroup V] [Module B V]
  [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]
  [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) V]

/-- The image of a homomorphism from a module that is finitely generated over the base ring is
finitely generated over the base ring. -/
theorem finite_range [Module.Finite B V]
    (φ : V →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] M) :
    Module.Finite B (LinearMap.range φ) :=
  Module.Finite.of_surjective (φ.rangeRestrict.restrictScalars B) φ.surjective_rangeRestrict

/-- The image of a homomorphism from a module of type 1 is of type 1. -/
theorem isTypeOne_range
    (hV : IsTypeOne (Algebra.lsmul B B V :
      RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V))
    (φ : V →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] M) :
    IsTypeOne (Algebra.lsmul B B (LinearMap.range φ) :
      RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B (LinearMap.range φ)) :=
  IsTypeOne.of_surjective (f := φ.rangeRestrict.restrictScalars B)
    (fun a => LinearMap.ext fun v => map_smul φ.rangeRestrict a v)
    φ.surjective_rangeRestrict hV

end Range

omit [Module B M] [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) M] in
/-- Every element of the sum of two submodules is the sum of the images of an element of the
first and of an element of the second. -/
theorem exists_inclusion_add_inclusion_eq (n : ↥(N₁ ⊔ N₂)) :
    ∃ (a : N₁) (b : N₂), Submodule.inclusion (le_sup_left : N₁ ≤ N₁ ⊔ N₂) a +
      Submodule.inclusion (le_sup_right : N₂ ≤ N₁ ⊔ N₂) b = n := by
  obtain ⟨n, hn⟩ := n
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hn
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

/-- The sum of two submodules that are finitely generated over the base ring is finitely
generated over the base ring. -/
theorem finite_sup (h₁ : Module.Finite B N₁) (h₂ : Module.Finite B N₂) :
    Module.Finite B ↥(N₁ ⊔ N₂) := by
  refine Module.Finite.of_surjective
    (((Submodule.inclusion (le_sup_left : N₁ ≤ N₁ ⊔ N₂)).restrictScalars B).coprod
      ((Submodule.inclusion (le_sup_right : N₂ ≤ N₁ ⊔ N₂)).restrictScalars B)) fun n => ?_
  obtain ⟨a, b, hab⟩ := exists_inclusion_add_inclusion_eq n
  exact ⟨(a, b), hab⟩

/-- The sum of two submodules of type 1 is of type 1. -/
theorem isTypeOne_sup
    (h₁ : IsTypeOne (Algebra.lsmul B B N₁ :
      RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B N₁))
    (h₂ : IsTypeOne (Algebra.lsmul B B N₂ :
      RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B N₂)) :
    IsTypeOne (Algebra.lsmul B B ↥(N₁ ⊔ N₂) :
      RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B ↥(N₁ ⊔ N₂)) := by
  have hι₁ : Hopf.IsRepHom (Algebra.lsmul B B N₁ :
      RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B N₁)
      (Algebra.lsmul B B ↥(N₁ ⊔ N₂) :
        RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B ↥(N₁ ⊔ N₂))
      ((Submodule.inclusion (le_sup_left : N₁ ≤ N₁ ⊔ N₂)).restrictScalars B) :=
    fun _ => LinearMap.ext fun _ => rfl
  have hι₂ : Hopf.IsRepHom (Algebra.lsmul B B N₂ :
      RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B N₂)
      (Algebra.lsmul B B ↥(N₁ ⊔ N₂) :
        RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B ↥(N₁ ⊔ N₂))
      ((Submodule.inclusion (le_sup_right : N₂ ≤ N₁ ⊔ N₂)).restrictScalars B) :=
    fun _ => LinearMap.ext fun _ => rfl
  unfold IsTypeOne at h₁ h₂ ⊢
  refine top_unique ?_
  calc (⊤ : Submodule B ↥(N₁ ⊔ N₂))
      ≤ (⊤ : Submodule B N₁).map
            ((Submodule.inclusion (le_sup_left : N₁ ≤ N₁ ⊔ N₂)).restrictScalars B) ⊔
          (⊤ : Submodule B N₂).map
            ((Submodule.inclusion (le_sup_right : N₂ ≤ N₁ ⊔ N₂)).restrictScalars B) := by
        intro n _
        obtain ⟨a, b, rfl⟩ := exists_inclusion_add_inclusion_eq n
        exact Submodule.add_mem_sup ⟨a, Submodule.mem_top, rfl⟩ ⟨b, Submodule.mem_top, rfl⟩
    _ = (⨆ y : I → ℤ, (weightSpace (Algebra.lsmul B B N₁ :
            RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B N₁) y).map
              ((Submodule.inclusion (le_sup_left : N₁ ≤ N₁ ⊔ N₂)).restrictScalars B)) ⊔
          ⨆ y : I → ℤ, (weightSpace (Algebra.lsmul B B N₂ :
            RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B N₂) y).map
              ((Submodule.inclusion (le_sup_right : N₂ ≤ N₁ ⊔ N₂)).restrictScalars B) := by
        rw [← h₁, ← h₂, Submodule.map_iSup, Submodule.map_iSup]
    _ ≤ ⨆ y : I → ℤ, weightSpace (Algebra.lsmul B B ↥(N₁ ⊔ N₂) :
          RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B ↥(N₁ ⊔ N₂)) y :=
        sup_le (iSup_mono fun y => map_weightSpace_le hι₁ y)
          (iSup_mono fun y => map_weightSpace_le hι₂ y)

end RestrictedUq

end QuantumGroup
