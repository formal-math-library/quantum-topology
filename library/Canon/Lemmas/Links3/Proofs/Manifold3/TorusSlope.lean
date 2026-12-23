/-
The curves on a torus with given winding numbers.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.Isotropy
import Canon.Skein.Torus

/-!
# Slope curves on a torus

For any two integers `p` and `q` the proofs on cyclic surgery use the closed curve
`z ↦ (z ^ p, z ^ q)` on a torus. Officially this curve has a slope if `p` and `q` are coprime.

## Main results

* `TorusSlope.circlesCurve_eq`: for coprime numbers the two curves are the same.
* `TorusSlope.exists_circlesCurve_eq`: in general the curve of the proofs runs several times along
  an official one.
-/

namespace Published3.Links.TorusSlope

/-- **Slope curves.** For coprime numbers the curve of the proofs is the official one. -/
theorem circlesCurve_eq {p q : ℤ} (h : IsCoprime p q) :
    ⇑(Manifold3.circlesCurve p q) = Skein.torusSlopeCurve p q h :=
  rfl

/-- Every curve of the proofs runs `g` times along an official curve, where `g` is the greatest
common divisor. -/
theorem exists_circlesCurve_eq (p q : ℤ) : ∃ (p' q' : ℤ) (h : IsCoprime p' q'), ∀ z,
    Manifold3.circlesCurve p q z = Skein.torusSlopeCurve p' q' h (z ^ p.gcd q) := by
  rcases (p.gcd q).eq_zero_or_pos with h | h
  · obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.1 h
    exact ⟨1, 0, isCoprime_one_left, fun z => by
      simp [Manifold3.circlesCurve, Skein.torusSlopeCurve, Circle.zpowMap]⟩
  · obtain ⟨p', q', h', hp, hq⟩ := Int.exists_gcd_one h
    refine ⟨p', q', Int.isCoprime_iff_gcd_eq_one.2 h', fun z => Prod.ext ?_ ?_⟩
    · show z ^ p = (z ^ p.gcd q) ^ p'
      rw [← zpow_natCast, ← zpow_mul, mul_comm, ← hp]
    · show z ^ q = (z ^ p.gcd q) ^ q'
      rw [← zpow_natCast, ← zpow_mul, mul_comm, ← hq]

end Published3.Links.TorusSlope
