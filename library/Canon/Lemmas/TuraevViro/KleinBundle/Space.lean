/-
The orientable interval bundle over the Klein bottle.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# The orientable interval bundle over the Klein bottle

The free involution `(z, w, t) ↦ (z⁻¹, -w, 1 - t)` of the torus times the interval preserves the
orientation, and its quotient is the orientable interval bundle over the Klein bottle, with the
middle torus `t = 1/2` going to the Klein bottle.

## Main definitions

* `TuraevViro.KleinBundle.Space`: the quotient.
* `TuraevViro.KleinBundle.boundary`: its boundary torus.

## Main results

* `TuraevViro.KleinBundle.mk_eq_mk_iff`: the points with the same class.
-/

noncomputable section

open Set

namespace TuraevViro.KleinBundle

/-- The torus times the interval. -/
abbrev Cover : Type := (Circle × Circle) × unitInterval

/-- The free involution `(z, w, t) ↦ (z⁻¹, -w, 1 - t)`. -/
def turn (p : Cover) : Cover := ((p.1.1⁻¹, -p.1.2), unitInterval.symm p.2)

/-- The orientable interval bundle over the Klein bottle: the torus times the interval modulo the
involution `(z, w, t) ↦ (z⁻¹, -w, 1 - t)`. -/
def Space : Type := Quot fun p q : Cover => q = turn p

instance : TopologicalSpace Space :=
  inferInstanceAs (TopologicalSpace (Quot fun p q : Cover => q = turn p))

/-- The projection of the torus times the interval. -/
def mk (p : Cover) : Space := Quot.mk _ p

/-- The projection is onto. -/
theorem mk_surjective : Function.Surjective mk := Quot.exists_rep

/-- The projection is continuous. -/
theorem continuous_mk : Continuous mk := continuous_quot_mk

/-- The involution is continuous. -/
theorem continuous_turn : Continuous turn := by
  unfold turn
  fun_prop

/-- The involution is its own inverse. -/
theorem turn_turn (p : Cover) : turn (turn p) = p := by
  simp [turn]

/-- The two points of an orbit have the same class. -/
theorem mk_turn (p : Cover) : mk (turn p) = mk p :=
  (Quot.sound (r := fun p q : Cover => q = turn p) rfl).symm

/-- Three functions that the involution keeps: the real part of `z`, the product of `w` and the
number with the coordinates `2t - 1` and `Im z`, and the square of `w`. -/
def invariants (p : Cover) : ℝ × ℂ × ℂ :=
  ((p.1.1 : ℂ).re, (⟨2 * p.2 - 1, (p.1.1 : ℂ).im⟩ : ℂ) * p.1.2, (p.1.2 : ℂ) ^ 2)

/-- The three functions are continuous. -/
theorem continuous_invariants : Continuous invariants := by
  have h : Continuous fun p : Cover => (⟨2 * p.2 - 1, (p.1.1 : ℂ).im⟩ : ℂ) := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  unfold invariants
  fun_prop

/-- The involution keeps the three functions. -/
theorem invariants_turn (p : Cover) : invariants (turn p) = invariants p := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [invariants, turn]
  · refine Complex.ext ?_ ?_ <;> simp [invariants, turn, unitInterval.coe_symm_eq] <;> ring
  · simp [invariants, turn]

/-- The three functions separate the orbits. -/
theorem eq_or_eq_turn {p q : Cover} (h : invariants p = invariants q) : q = p ∨ q = turn p := by
  obtain ⟨⟨z, w⟩, t⟩ := p
  obtain ⟨⟨z', w'⟩, t'⟩ := q
  simp only [invariants, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ h3.symm with hw | hw
  · obtain rfl : w' = w := Circle.ext hw
    have h4 := mul_right_cancel₀ (Circle.coe_ne_zero _) h2
    simp only [Complex.mk.injEq] at h4
    exact Or.inl (Prod.ext (Prod.ext (Circle.ext (Complex.ext h1.symm h4.2.symm)) rfl)
      (Subtype.ext (by linarith [h4.1])))
  · obtain rfl : w' = -w := Circle.ext (by simpa using hw)
    have h4 : (⟨2 * t - 1, (z : ℂ).im⟩ : ℂ) = -⟨2 * t' - 1, (z' : ℂ).im⟩ := by
      refine mul_right_cancel₀ (Circle.coe_ne_zero w) (h2.trans ?_)
      simp
    rw [Complex.ext_iff] at h4
    simp only [Complex.neg_re, Complex.neg_im] at h4
    refine Or.inr (Prod.ext (Prod.ext (Circle.ext (Complex.ext ?_ ?_)) rfl) (Subtype.ext ?_))
    · simp [turn, h1]
    · simp [turn, h4.2]
    · simp only [turn, unitInterval.coe_symm_eq]
      linarith [h4.1]

/-- Two points have the same class when they agree or the involution exchanges them. -/
theorem mk_eq_mk_iff {p q : Cover} : mk p = mk q ↔ q = p ∨ q = turn p := by
  refine ⟨fun h => eq_or_eq_turn ?_, ?_⟩
  · exact congrArg (Quot.lift invariants fun p q h => by rw [h, invariants_turn]) h
  · rintro (rfl | rfl)
    · rfl
    · exact (mk_turn p).symm

instance : T2Space Space :=
  T2Space.of_injective_continuous
    (f := Quot.lift invariants fun p q h => by rw [h, invariants_turn])
    (fun x y h => by
      obtain ⟨p, rfl⟩ := mk_surjective x
      obtain ⟨q, rfl⟩ := mk_surjective y
      exact mk_eq_mk_iff.2 (eq_or_eq_turn h))
    (continuous_quot_lift _ continuous_invariants)

instance : CompactSpace Space := mk_surjective.compactSpace continuous_mk

instance : ConnectedSpace Space := mk_surjective.connectedSpace continuous_mk

/-- The torus `t = 0`, which the projection identifies with the torus `t = 1`: the boundary of the
bundle. -/
def boundary : Set Space := mk '' {p | p.2 = 0 ∨ p.2 = 1}

/-- The points over the ends of the interval lie on the boundary. -/
theorem mk_mem_boundary_iff {p : Cover} : mk p ∈ boundary ↔ p.2 = 0 ∨ p.2 = 1 := by
  refine ⟨?_, fun h => ⟨p, h, rfl⟩⟩
  rintro ⟨q, hq, h⟩
  rcases mk_eq_mk_iff.1 h with rfl | rfl
  · exact hq
  · exact hq.symm.imp (fun h => by simp [turn, h]) fun h => by simp [turn, h]

end TuraevViro.KleinBundle

end
