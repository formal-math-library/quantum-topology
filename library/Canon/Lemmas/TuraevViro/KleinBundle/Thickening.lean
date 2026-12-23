/-
The interval bundle over the Klein bottle as an oriented 3-manifold with boundary.
-/
import Canon.Lemmas.Manifold3.MappingTorus.KleinThickening
import Canon.Lemmas.TuraevViro.KleinBundle.Space

/-!
# The interval bundle over the Klein bottle as a quotient of the torus times the interval

The orientable interval bundle over the Klein bottle, which was made as the mapping torus of the
map `(z, u) ↦ (z⁻¹, 1 - u)` of the annulus, is the quotient of the torus times the interval by the
involution `(z, w, u) ↦ (z⁻¹, -w, 1 - u)`: the number `w` goes half around the circle while the
mapping torus is passed once.

## Main definitions

* `TuraevViro.KleinBundle.thickeningHomeo`: the homeomorphism of the two models.

## Main results

* `TuraevViro.KleinBundle.thickeningHomeo_mem_boundary_iff`: it preserves the boundary.
* `TuraevViro.KleinBundle.finrank_singularHomology_two`: the second homology with coefficients
  `ℤ/2` has dimension one.
-/

noncomputable section

open AlgebraicTopology Manifold MappingTorusB Real Set
open scoped Manifold

namespace TuraevViro.KleinBundle

/-- Half a turn later the point of the circle is the opposite one. -/
theorem exp_half_add_one (t : ℝ) :
    Circle.exp (2 * π * ((t + 1) / 2)) = -Circle.exp (2 * π * (t / 2)) := by
  rw [show 2 * π * ((t + 1) / 2) = 2 * π * (t / 2) + π by ring, Circle.exp_add,
    (Circle.ext (by simp) : Circle.exp π = -1), mul_neg_one]

/-- The class of `(z, exp (πit), u)`. -/
def halfTurn (a : (Circle × unitInterval) × ℝ) : Space :=
  mk ((a.1.1, Circle.exp (2 * π * (a.2 / 2))), a.1.2)

/-- The class does not change when the mapping torus is passed once. -/
theorem halfTurn_add_one (a : (Circle × unitInterval) × ℝ) :
    halfTurn ((twist circleInversion).toHomeomorph a.1, a.2 + 1) = halfTurn a := by
  rw [halfTurn, halfTurn, ← mk_turn ((a.1.1, _), a.1.2), exp_half_add_one]
  rfl

/-- The map of the mapping torus to the quotient of the torus times the interval. -/
def ofThickening : KleinThickening → Space :=
  MappingTorusB.lift _ halfTurn halfTurn_add_one

/-- The map is injective. -/
theorem ofThickening_injective : Function.Injective ofThickening := by
  intro b b' hb
  have h := isPresentation_mk (twist circleInversion).toHomeomorph
  obtain ⟨a, rfl, h0, h1⟩ : ∃ a, MappingTorusB.mk _ a = b ∧ 0 ≤ a.2 ∧ a.2 < 0 + 1 :=
    ⟨_, h.apply_rep 0 b, h.rep_mem 0 b⟩
  obtain ⟨a', rfl, h0', h1'⟩ : ∃ a, MappingTorusB.mk _ a = b' ∧ 0 ≤ a.2 ∧ a.2 < 0 + 1 :=
    ⟨_, h.apply_rep 0 b', h.rep_mem 0 b'⟩
  rcases mk_eq_mk_iff.1 hb with h | h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨n, hn⟩ := exp_two_pi_mul_eq_iff.1 h.1.2
    obtain rfl : n = 0 := by
      have h2 : (n : ℝ) < 1 := by linarith
      have h3 : (-1 : ℝ) < n := by linarith
      norm_cast at h2 h3
      omega
    refine congrArg _ (Prod.ext (Prod.ext h.1.1.symm h.2.symm) ?_)
    simp at hn
    linarith
  · simp only [turn, Prod.mk.injEq] at h
    rw [← exp_half_add_one] at h
    obtain ⟨n, hn⟩ := exp_two_pi_mul_eq_iff.1 h.1.2
    have h2 : (2 * n : ℝ) < 2 := by linarith
    have h3 : (0 : ℝ) < 2 * n := by linarith
    norm_cast at h2 h3
    omega

/-- The map is onto. -/
theorem ofThickening_surjective : Function.Surjective ofThickening := by
  intro x
  obtain ⟨⟨⟨z, w⟩, u⟩, rfl⟩ := mk_surjective x
  refine ⟨MappingTorusB.mk _ ((z, u), 2 * circleTurn 0 w), ?_⟩
  refine congrArg mk (Prod.ext (Prod.ext rfl ?_) rfl)
  simp [exp_circleTurn]

/-- The interval bundle over the Klein bottle is the quotient of the torus times the interval. -/
def thickeningHomeo : KleinThickening ≃ₜ Space :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective ofThickening ⟨ofThickening_injective, ofThickening_surjective⟩)
    (continuous_lift _ halfTurn_add_one (continuous_mk.comp (by fun_prop)))

/-- The boundary of the manifold is the image of the two tori at the ends of the interval. -/
theorem thickeningHomeo_mem_boundary_iff (x : KleinThickening) :
    thickeningHomeo x ∈ boundary ↔
      x ∈ (((𝓡 1).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)).boundary KleinThickening := by
  obtain ⟨a, rfl⟩ := MappingTorusB.mk_surjective _ x
  exact mk_mem_boundary_iff.trans (KleinThickening.mk_mem_boundary_iff a).symm

/-- The second homology of the interval bundle over the Klein bottle with coefficients `ℤ/2` has
dimension `1`. -/
theorem finrank_singularHomology_two :
    Module.finrank (ZMod 2) (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 2).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of Space)) = 1 := by
  rw [← KleinThickening.finrank_singularHomology_two_zmod_two]
  exact (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of (ZMod 2) (ZMod 2)) 2
    thickeningHomeo.symm.toHomotopyEquiv).finrank_eq

end TuraevViro.KleinBundle

end
