/-
The laws of a cycle on the cusp tori.
-/
import Canon.ThreeDIndex.CuspTriangulation

/-!
# Laws of the cycles on the cusps

A cycle of fluxes vanishes at the unused entries and at the vertices without a truncation triangle,
has sum zero in each truncation triangle and opposite values on glued sides, and these laws make a
cycle.

## Main results

* `SpineCalculus.peripheralCycle_of_laws`: the laws make a cycle.
* `SpineCalculus.peripheralCycle_self`, `SpineCalculus.peripheralCycle_sum`,
  `SpineCalculus.peripheralCycle_glue`: a cycle has them.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
  {φ : T.Tet → Fin 4 → Fin 4 → ℤ}

/-- The unused entries of a cycle are zero. -/
theorem peripheralCycle_self (h : φ ∈ T.peripheralCycles) (t : T.Tet) (a : Fin 4) : φ t a a = 0 :=
  h.1 t a

/-- The fluxes of a cycle out of a truncation triangle add up to zero. -/
theorem peripheralCycle_sum (h : φ ∈ T.peripheralCycles) (t : T.Tet) (a : Fin 4) :
    ∑ b, φ t a b = 0 :=
  h.2.1 t a

/-- A cycle has opposite values on glued sides. -/
theorem peripheralCycle_glue (h : φ ∈ T.peripheralCycles) (f : T.Face) {a : Fin 4}
    (ha : a ≠ (T.side (f, false)).2) :
    φ (T.side (f, true)).1 (T.perm f a) (T.side (f, true)).2 =
      -φ (T.side (f, false)).1 a (T.side (f, false)).2 :=
  h.2.2.1 f a ha

/-- The laws make a cycle. -/
theorem peripheralCycle_of_laws (h₁ : ∀ t a, φ t a a = 0) (h₂ : ∀ t a, ∑ b, φ t a b = 0)
    (h₃ : ∀ f a, a ≠ (T.side (f, false)).2 →
      φ (T.side (f, true)).1 (T.perm f a) (T.side (f, true)).2 =
        -φ (T.side (f, false)).1 a (T.side (f, false)).2)
    (h₄ : ∀ t a b, ¬T.ideal t a → φ t a b = 0) : φ ∈ T.peripheralCycles :=
  ⟨h₁, h₂, h₃, h₄⟩

end SpineCalculus

end
