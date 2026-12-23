import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Units given on basic opens

Units on basic opens covering the spectrum of a ring that agree on the overlaps come from one
unit, and two units agreeing on such opens are equal.

## Main results

* `Localization.exists_unit_of_span_eq_top`, `Localization.unit_eq_of_span_eq_top`.
-/

universe u

noncomputable section

namespace Localization

variable {R : Type u} [CommRing R] {s : Set R}

/-- Units agreeing on basic opens covering the spectrum are equal. -/
theorem unit_eq_of_span_eq_top (hs : Ideal.span s = ⊤) {r r' : Rˣ}
    (h : ∀ a ∈ s, algebraMap R (Localization.Away a) r = algebraMap R (Localization.Away a) r') :
    r = r' :=
  Units.ext (algebraMap_injective_of_span_eq_top s hs (funext fun a => h a a.2))

/-- **Units on basic opens covering the spectrum that agree on the overlaps glue.** -/
theorem exists_unit_of_span_eq_top (hs : Ideal.span s = ⊤) (f : ∀ a : s, (Localization.Away a.1)ˣ)
    (h : ∀ a b : s, IsLocalization.Away.awayToAwayRight (P := Localization.Away (a * b : R)) a.1 b
        (f a : Localization.Away a.1) =
      IsLocalization.Away.awayToAwayLeft b.1 a (f b : Localization.Away b.1)) :
    ∃ r : Rˣ, ∀ a : s, algebraMap R (Localization.Away a.1) r = f a := by
  obtain ⟨r, hr, -⟩ := existsUnique_algebraMap_eq_of_span_eq_top s hs (fun a => (f a).val) h
  obtain ⟨r', hr', -⟩ := existsUnique_algebraMap_eq_of_span_eq_top s hs
    (fun a => ((f a)⁻¹ : (Localization.Away a.1)ˣ).val) fun a b => by
      refine left_inv_eq_right_inv (a := IsLocalization.Away.awayToAwayRight
        (P := Localization.Away (a * b : R)) a.1 b (f a : Localization.Away a.1)) ?_ ?_
      · rw [← map_mul, (f a).inv_mul, map_one]
      · rw [h, ← map_mul, (f b).mul_inv, map_one]
  have e : r * r' = 1 := algebraMap_injective_of_span_eq_top s hs (funext fun a => by
    change algebraMap R (Localization.Away a.1) (r * r') = algebraMap R (Localization.Away a.1) 1
    rw [map_mul, hr, hr', Units.mul_inv, map_one])
  exact ⟨⟨r, r', e, (mul_comm _ _).trans e⟩, hr⟩

end Localization

end
