/-
Isotopic tangles become fixed-end isotopic after one rescaling.
-/
import Canon.Lemmas.Tangle.Isotopy

/-!
# Isotopy of tangles by one rescaling

## Main results

* `TangleB.isotopicB_iff_exists_rescaling`.
-/

namespace TangleB

/-- Two tangles are isotopic exactly when the first becomes fixed-end isotopic to the second after a
rescaling `(x, y, z) ↦ (f x, y, g z)` of its box. -/
theorem isotopicB_iff_exists_rescaling {a c : ℕ} {T T' : TangleB a c} :
    T.IsotopicB T' ↔ ∃ (f g : ℝ → ℝ) (T₁ : TangleB a c),
      (IsIncrDiffeo f ∧ IsIncrDiffeo g ∧
        f 0 = 0 ∧ f T.width = T₁.width ∧ g 0 = 0 ∧ g T.height = T₁.height ∧
        (∀ i t, T₁.arc i t = (f (T.arc i t).1, (T.arc i t).2.1, g (T.arc i t).2.2)) ∧
        ∀ j t, T₁.circle j t = (f (T.circle j t).1, (T.circle j t).2.1, g (T.circle j t).2.2)) ∧
      T₁.FixedEndIsotopic T' :=
  ⟨fun h => let ⟨T₁, ⟨f, g, hr⟩, hT⟩ := h.exists_rescaling; ⟨f, g, T₁, hr, hT⟩,
    fun ⟨f, g, _, hr, hT⟩ => .of_rescaling ⟨f, g, hr⟩ hT⟩

end TangleB
