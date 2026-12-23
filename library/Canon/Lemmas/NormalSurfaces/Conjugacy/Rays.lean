/-
The order of the ends of rays which meet pairwise at most once.
-/
import Mathlib.Data.Bool.Basic
import Mathlib.Tactic

/-!
# The order of the ends of rays

Rays start at ordered points of a line, each has a side, and a ray meets another at most once,
changing its side of that one there.  Then the relation that one ray ends on the upper side of
another is transitive: of three rays whose ends are in cyclic order two meet although the third
separates them.  This gives the order of the ends of the lines across a lift of a curve.

## Main results

* `NormalSurfaces.Conjugacy.RayPair.upper_iff`: antisymmetry.
* `NormalSurfaces.Conjugacy.RayPair.upper_trans`: transitivity.
-/

namespace NormalSurfaces.Conjugacy

variable {E : Type*}

/-- Two rays `r`, `r'` with sides `σ`, `σ'`, the first starting below the second: either they do
not meet and each stays on the side of the other's start, or they meet once and then swap. -/
structure RayPair (r r' : ℝ → E) (σ σ' : E → Bool) : Prop where
  /-- A ray is on the lower side of itself. -/
  own : ∀ u, σ (r u) = false
  /-- The rays meet once and swap, or each keeps its side. -/
  meet : (∀ u, 0 ≤ u → σ' (r u) = false ∧ σ (r' u) = true) ∨
    ∃ u v, 0 ≤ u ∧ 0 ≤ v ∧ r u = r' v ∧ (∀ w, 0 ≤ w → w < u → σ' (r w) = false) ∧
      (∀ w, u < w → σ' (r w) = true) ∧ (∀ w, 0 ≤ w → w < v → σ (r' w) = true) ∧
        ∀ w, v < w → σ (r' w) = false

/-- The ray `r'` ends on the upper side of `σ`. -/
def EndsUpper (r' : ℝ → E) (σ : E → Bool) : Prop :=
  ∃ T, ∀ w, T ≤ w → σ (r' w) = true

namespace RayPair

variable {a b c : ℝ → E} {σa σb σc : E → Bool}

/-- Each of two rays ends on a side of the other, and on opposite ones. -/
theorem upper_iff (h : RayPair a b σa σb) : EndsUpper b σa ↔ ¬ EndsUpper a σb := by
  rcases h.meet with hk | ⟨u, v, hu, hv, -, -, h2, -, h4⟩
  · refine iff_of_true ⟨0, fun w hw => (hk w hw).2⟩ fun ⟨T, hT⟩ => ?_
    simpa [(hk _ (le_max_right T 0)).1] using hT _ (le_max_left T 0)
  · refine iff_of_false (fun ⟨T, hT⟩ => ?_) (not_not.2 ⟨u + 1, fun w hw => h2 w (by linarith)⟩)
    simpa [h4 _ (lt_of_lt_of_le (lt_add_one v) (le_max_right T (v + 1)))] using
      hT _ (le_max_left T (v + 1))

/-- **Transitivity.**  Rays starting in the order `a`, `b`, `c` have no cyclic order of ends. -/
theorem upper_trans (hab : RayPair a b σa σb) (hbc : RayPair b c σb σc)
    (hac : RayPair a c σa σc) :
    ¬ (EndsUpper b σa ∧ EndsUpper c σb ∧ EndsUpper a σc) ∧
      ¬ (EndsUpper a σb ∧ EndsUpper b σc ∧ EndsUpper c σa) := by
  refine ⟨fun ⟨hb, hc, ha⟩ => ?_, fun ⟨ha, hb, hc⟩ => ?_⟩
  · rcases hac.meet with hk | ⟨u, v, hu, hv, huv, -, -, -, -⟩
    · obtain ⟨T, hT⟩ := ha
      simpa [(hk _ (le_max_right T 0)).1] using hT _ (le_max_left T 0)
    have h1 : ∀ w, 0 ≤ w → σb (a w) = false := by
      rcases hab.meet with hk | ⟨u', v', -, -, -, -, -, -, h4⟩
      · exact fun w hw => (hk w hw).1
      · obtain ⟨T, hT⟩ := hb
        simpa [h4 _ (lt_of_lt_of_le (lt_add_one v') (le_max_right T (v' + 1)))] using
          hT _ (le_max_left T (v' + 1))
    have h2 : ∀ w, 0 ≤ w → σb (c w) = true := by
      rcases hbc.meet with hk | ⟨u', v', -, -, -, -, -, -, h4⟩
      · exact fun w hw => (hk w hw).2
      · obtain ⟨T, hT⟩ := hc
        simpa [h4 _ (lt_of_lt_of_le (lt_add_one v') (le_max_right T (v' + 1)))] using
          hT _ (le_max_left T (v' + 1))
    simpa [← huv, h1 u hu] using h2 v hv
  · rcases hab.meet with hk | ⟨u, v, hu, hv, huv, -, -, hv1, hv2⟩
    · obtain ⟨T, hT⟩ := ha
      simpa [(hk _ (le_max_right T 0)).1] using hT _ (le_max_left T 0)
    rcases hbc.meet with hk | ⟨u', v', hu', hv', huv', h1', h2', -, -⟩
    · obtain ⟨T, hT⟩ := hb
      simpa [(hk _ (le_max_right T 0)).1] using hT _ (le_max_left T 0)
    have h3 : ∀ w, 0 ≤ w → σc (a w) = false ∧ σa (c w) = true := by
      rcases hac.meet with hk | ⟨u₃, v₃, -, -, -, -, -, -, h4⟩
      · exact hk
      · obtain ⟨T, hT⟩ := hc
        simpa [h4 _ (lt_of_lt_of_le (lt_add_one v₃) (le_max_right T (v₃ + 1)))] using
          hT _ (le_max_left T (v₃ + 1))
    rcases lt_trichotomy v u' with hlt | rfl | hlt
    · simpa [huv', (h3 v' hv').2] using hv2 u' hlt
    · simpa [← huv', ← huv, hab.own u] using (h3 v' hv').2
    · simpa [← huv, (h3 u hu).1] using h2' v hlt

end RayPair

end NormalSurfaces.Conjugacy
