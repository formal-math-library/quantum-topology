/-
The quotient of a quantum torus by central generators set equal to one.
-/
import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Passing to a quotient lattice

If a subgroup of the lattice is in the radical of the form on both sides, the form descends to
the quotient lattice and the quantum torus maps to that of the quotient.  The map sends the
generators of the subgroup to `1`, so it factors through the quotient of the torus by these
relations.
-/

namespace Skein.QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] (ω : Λ →+ Λ →+ ℤ)
  (L : AddSubgroup Λ) (hl : ∀ a ∈ L, ω a = 0) (hr : ∀ b, ∀ a ∈ L, ω b a = 0)

/-- The form induced on the quotient of the lattice by a subgroup in its radical. -/
noncomputable def quotientForm : Λ ⧸ L →+ Λ ⧸ L →+ ℤ :=
  QuotientAddGroup.lift L
    (AddMonoidHom.mk' (fun b => QuotientAddGroup.lift L (ω b) fun a ha => hr b a ha)
      fun b b' => by
        ext a
        simp only [AddMonoidHom.add_apply, QuotientAddGroup.lift_mk', map_add,
          AddMonoidHom.coe_comp, Function.comp_apply, QuotientAddGroup.mk'_apply]
        rfl)
    fun a ha => by
      rw [AddMonoidHom.mem_ker]
      ext x
      simp [hl a ha]

/-- The induced form takes on classes the value of the form. -/
@[simp]
theorem quotientForm_mk (a b : Λ) :
    quotientForm ω L hl hr (a : Λ ⧸ L) (b : Λ ⧸ L) = ω a b :=
  rfl

/-- The map of quantum tori to that of the quotient lattice. -/
noncomputable def toQuotient (q : Rˣ) :
    QuantumTorus R q ω →ₐ[R] QuantumTorus R q (quotientForm ω L hl hr) :=
  map (QuotientAddGroup.mk' L) fun a b => quotientForm_mk ω L hl hr a b

/-- The map to the torus of the quotient lattice sends a generator to that of the class. -/
theorem toQuotient_e (q : Rˣ) (a : Λ) :
    toQuotient ω L hl hr q (e q ω a) = e q (quotientForm ω L hl hr) (a : Λ ⧸ L) :=
  map_e _ _ a

/-- The generators of the subgroup go to `1`. -/
theorem toQuotient_e_of_mem (q : Rˣ) {a : Λ} (ha : a ∈ L) :
    toQuotient ω L hl hr q (e q ω a) = 1 := by
  rw [toQuotient_e, (QuotientAddGroup.eq_zero_iff a).2 ha, e_zero]

/-- An element of the closure of a family lies in the radical as soon as the family does. -/
theorem radical_closure_range {ι : Type*} (v : ι → Λ) (h : ∀ i, ω (v i) = 0)
    (h' : ∀ b i, ω b (v i) = 0) :
    (∀ a ∈ AddSubgroup.closure (Set.range v), ω a = 0) ∧
      ∀ b, ∀ a ∈ AddSubgroup.closure (Set.range v), ω b a = 0 :=
  ⟨fun _ ha => (AddSubgroup.closure_le ω.ker).2 (by rintro - ⟨i, rfl⟩; exact h i) ha,
    fun b _ ha => (AddSubgroup.closure_le (ω b).ker).2 (by rintro - ⟨i, rfl⟩; exact h' b i) ha⟩

end Skein.QuantumTorus
