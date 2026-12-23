import Canon.Bridge.Proofs.Knot.CoreStraightening.Degrees
import Canon.Published3.Manifold3.SolidTorusLinear

/-!
# Linear diffeomorphisms of the solid torus

The linear motion `Canon.CoreStraightening.turn` of the solid torus `S¹ × ℂ` is
`(z, w) ↦ (z ^ a, z ^ b σ w)`, for a sign `a`, an integer `b`, and for `σ` the identity or the
conjugation, as an integer `c` is one or not. It is the official diffeomorphism
`Published3.solidTorusLinear` with the same `a`, `b` and `σ`.

## Main results

* `Published3.Links.SolidTorusTurn.turn_eq_solidTorusLinear`: the two diffeomorphisms agree.
* `Published3.Links.SolidTorusTurn.exists_turn_eq`: every official one arises.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Published3.Links.SolidTorusTurn

attribute [local instance] finrank_real_complex_fact'

/-- The automorphism of the complex numbers that belongs to an integer: the identity for one, and
otherwise the conjugation. -/
def automorphism (c : ℤ) : ℂ ≃ₐ[ℝ] ℂ := if c = 1 then AlgEquiv.refl else Complex.conjAe

/-- It is the map that the linear motions use. -/
theorem automorphism_apply (c : ℤ) (w : ℂ) :
    automorphism c w = Canon.CoreStraightening.signConj c w := by
  by_cases h : c = 1 <;> simp [automorphism, Canon.CoreStraightening.signConj, h]

/-- **The linear diffeomorphisms agree.** The linear motion of the solid torus for a sign `a` and
integers `b` and `c` is the official linear diffeomorphism for `a`, `b` and the identity if `c = 1`
and the conjugation otherwise. -/
theorem turn_eq_solidTorusLinear (a : ℤˣ) (ha : (a : ℤ) = 1 ∨ (a : ℤ) = -1) (b c : ℤ) :
    Canon.CoreStraightening.turn ha b c = solidTorusLinear a b (automorphism c) :=
  Diffeomorph.ext fun p => Prod.ext rfl
    (congrArg (((p.1 ^ b : Circle) : ℂ) * ·) (automorphism_apply c p.2).symm)

/-- Every official linear diffeomorphism of the solid torus is a linear motion. -/
theorem exists_turn_eq (a : ℤˣ) (b : ℤ) (σ : ℂ ≃ₐ[ℝ] ℂ) :
    ∃ (ha : (a : ℤ) = 1 ∨ (a : ℤ) = -1) (c : ℤ), (c = 1 ∨ c = -1) ∧
      Canon.CoreStraightening.turn ha b c = solidTorusLinear a b σ := by
  have ha : (a : ℤ) = 1 ∨ (a : ℤ) = -1 := by rcases Int.units_eq_one_or a with rfl | rfl <;> simp
  rcases Complex.real_algHom_eq_id_or_conj σ.toAlgHom with h | h
  · refine ⟨ha, 1, .inl rfl, (turn_eq_solidTorusLinear a ha b 1).trans ?_⟩
    congr 1
    exact AlgEquiv.ext fun w => (DFunLike.congr_fun h w).symm
  · refine ⟨ha, -1, .inr rfl, (turn_eq_solidTorusLinear a ha b (-1)).trans ?_⟩
    congr 1
    exact AlgEquiv.ext fun w => (DFunLike.congr_fun h w).symm

end Published3.Links.SolidTorusTurn
