/-
The singular class of a peripheral class, and images of classes as equalities of singular classes.
-/
import Canon.Lemmas.SpineCalculus.Peripheral.Segment

/-!
# The singular class of a peripheral class

For an oriented ideal triangulation the chain of fluxes gives a homomorphism from the peripheral
homology to the one-chains modulo the boundaries of the surface.  Carrying a triangulation along
a homeomorphism turns images of classes into equalities of these classes.

## Main definitions

* `SpineCalculus.fluxHom`, `SpineCalculus.fluxClass`: the homomorphism on cycles and on classes.
* `SpineCalculus.transport`: a triangulation carried along a homeomorphism.

## Main results

* `SpineCalculus.isImageClass_iff`: a class is the image of another exactly when the singular
  classes agree.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra AlgebraicTopology
open Finset

universe u v

namespace SpineCalculus

variable {M : Type u} [TopologicalSpace M] {N : Type v} [TopologicalSpace N]

/-- The chain of a sum of fluxes is the sum of their chains. -/
theorem peripheralChain_add' (T : GluedTetrahedra M) (g : C(M, N))
    (φ ψ : T.Tet → Fin 4 → Fin 4 → ℤ) :
    T.peripheralChain g (φ + ψ) = T.peripheralChain g φ + T.peripheralChain g ψ := by
  simp only [peripheralChain, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

/-- A triangulation carried along a homeomorphism of the space. -/
@[reducible] def transport (T : GluedTetrahedra M) (f : M ≃ₜ N) : GluedTetrahedra N where
  Tet := T.Tet
  Face := T.Face
  side := T.side
  perm := T.perm
  perm_apex := T.perm_apex
  ideal := T.ideal
  ideal_perm := T.ideal_perm
  homeo := T.homeo.trans f

variable (T : GluedTetrahedra M) (S : Set M)

/-- The singular class of a cycle of fluxes. -/
def fluxHom : T.peripheralCycles →+ singularChain M 1 ⧸ boundariesIn S :=
  AddMonoidHom.mk' (fun φ => chainClass S (T.peripheralChain (ContinuousMap.id M) φ.1))
    fun φ ψ => by
      rw [show (φ + ψ : T.peripheralCycles).1 = φ.1 + ψ.1 from rfl, peripheralChain_add',
        map_add]

variable {T S} (h : T.IsOrientedIdeal) (hS : T.truncationSurface = S)

/-- The singular class of a peripheral class. -/
def fluxClass : T.PeripheralHomology →+ singularChain M 1 ⧸ boundariesIn S :=
  QuotientAddGroup.lift _ (fluxHom T S) fun φ hφ => by
    subst hS
    exact chainClass_peripheralChain_of_mem h (AddSubgroup.mem_addSubgroupOf.1 hφ)

/-- The singular class at a representative. -/
theorem fluxClass_mk (φ : T.peripheralCycles) :
    fluxClass h hS (QuotientAddGroup.mk φ) =
      chainClass S (T.peripheralChain (ContinuousMap.id M) φ.1) :=
  rfl

/-- **Images of classes under the identity** are equalities of singular classes. -/
theorem isImageClass_iff {T' : GluedTetrahedra M} (h' : T'.IsOrientedIdeal)
    (hS' : T'.truncationSurface = S) (x : T.PeripheralHomology) (x' : T'.PeripheralHomology) :
    T.IsImageClass (Homeomorph.refl M) T' x x' ↔ fluxClass h' hS' x' = fluxClass h hS x := by
  constructor
  · rintro ⟨φ, φ', rfl, rfl, z, hz, he⟩
    rw [fluxClass_mk, fluxClass_mk, chainClass_eq_iff]
    exact ⟨z, hS' ▸ hz, he⟩
  · intro he
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨φ', rfl⟩ := QuotientAddGroup.mk_surjective x'
    rw [fluxClass_mk, fluxClass_mk, chainClass_eq_iff] at he
    obtain ⟨z, hz, he⟩ := he
    exact ⟨φ, φ', rfl, rfl, z, hS'.symm ▸ hz, he⟩

end SpineCalculus

end
