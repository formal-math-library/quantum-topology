/-
The two boundary circles of the closed annulus as one map, and the twists that fix them.
-/
import Canon.Lemmas.Surface.AnnulusTwist

/-!
# The boundary circles of the closed annulus

The boundary of the closed annulus `Circle × [0, 1]` consists of the bottom circle at height `0`
and the top circle at height `1`.  Here both are parametrised at once, by the product of the
circle and the two truth values.

## Main definitions

* `Surface.AnnulusTwist.boundaryCircles`: the map `(z, b) ↦ (z, 1)` for `b` true and `(z, 0)`
  for `b` false.

## Main statements

* `Surface.AnnulusTwist.range_boundaryCircles`: its image is the boundary of the annulus.
* `Surface.AnnulusTwist.twist_intCast_boundaryCircles`: a twist by a whole number of turns
  fixes it.
* `Surface.AnnulusTwist.exists_int_of_twist_comp_boundaryCircles`: a twist that fixes it is a
  twist by a whole number of turns.
* `Surface.AnnulusTwist.twist_one_ne_one`: the twist by one turn is not the identity map.
-/

open scoped Manifold
open Set

namespace Surface.AnnulusTwist

/-- The two boundary circles of the closed annulus `Circle × [0, 1]`, parametrised by the
product of the circle and the two truth values: the top circle for `true`, the bottom circle
for `false`. -/
def boundaryCircles (p : Circle × Bool) : Circle × Icc (0 : ℝ) 1 :=
  (p.1, cond p.2 ⊤ ⊥)

/-- The image of `Surface.AnnulusTwist.boundaryCircles` is the boundary of the annulus. -/
theorem range_boundaryCircles :
    range boundaryCircles = ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1) := by
  rw [boundary_product]
  ext p
  constructor
  · rintro ⟨⟨z, _ | _⟩, rfl⟩
    · exact ⟨mem_univ _, Or.inl rfl⟩
    · exact ⟨mem_univ _, Or.inr rfl⟩
  · rintro ⟨-, h | h⟩
    · exact ⟨(p.1, false), Prod.ext rfl h.symm⟩
    · exact ⟨(p.1, true), Prod.ext rfl h.symm⟩

/-- A map that fixes the two boundary circles fixes every boundary point of the annulus. -/
theorem apply_eq_of_comp_boundaryCircles {f : Circle × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1}
    (h : f ∘ boundaryCircles = boundaryCircles) {p : Circle × Icc (0 : ℝ) 1}
    (hp : p ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1)) : f p = p := by
  rw [← range_boundaryCircles] at hp
  obtain ⟨q, rfl⟩ := hp
  exact congrFun h q

/-- A twist by a whole number of turns fixes the two boundary circles. -/
theorem twist_intCast_boundaryCircles (n : ℤ) :
    ⇑(twist n) ∘ boundaryCircles = boundaryCircles :=
  funext fun q => twist_intCast_apply_of_mem_boundary n
    (by rw [← range_boundaryCircles]; exact mem_range_self q)

/-- A twist that fixes the two boundary circles is a twist by a whole number of turns. -/
theorem exists_int_of_twist_comp_boundaryCircles {c : ℝ}
    (h : ⇑(twist c) ∘ boundaryCircles = boundaryCircles) : ∃ n : ℤ, c = n :=
  exists_int_of_twist_apply_of_mem_boundary fun _ hp => apply_eq_of_comp_boundaryCircles h hp

/-- The twist of the annulus by one turn is not the identity map: it moves the points at
height `1 / 2`. -/
theorem twist_one_ne_one : twist 1 ≠ 1 := by
  intro h3
  have hhalf : ((1 / 2 : ℝ)) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h4 := congrArg Prod.fst (DFunLike.congr_fun h3 ((1 : Circle), ⟨1 / 2, hhalf⟩))
  rw [twist_apply] at h4
  change (1 : Circle) * Circle.exp (2 * Real.pi * 1 * profile (1 / 2)) = 1 at h4
  rw [one_mul, Circle.exp_eq_one] at h4
  obtain ⟨n, hn⟩ := h4
  have hp0 : 0 < profile (1 / 2) := Real.smoothTransition.pos_of_pos (by norm_num)
  have hp1 : profile (1 / 2) < 1 := Real.smoothTransition.lt_one_of_lt_one (by norm_num)
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hn' : (n : ℝ) = profile (1 / 2) := by
    have e : (n : ℝ) * (2 * Real.pi) = profile (1 / 2) * (2 * Real.pi) := by
      rw [← hn]
      ring
    exact mul_right_cancel₀ hpi.ne' e
  have hn0 : (0 : ℝ) < n := by rw [hn']; exact hp0
  have hn1 : (n : ℝ) < 1 := by rw [hn']; exact hp1
  have hn0' : (0 : ℤ) < n := by exact_mod_cast hn0
  have hn1' : n < (1 : ℤ) := by exact_mod_cast hn1
  omega

end Surface.AnnulusTwist
