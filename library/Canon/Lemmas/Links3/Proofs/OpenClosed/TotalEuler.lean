import Canon.Lemmas.OpenClosedTFT.Relations.Criterion
import Canon.Published3.OpenClosed.Invariants

/-!
# The total Euler characteristic of an open-closed surface

The proofs on open-closed surfaces work with a combinatorial datum of a surface and the sum
`OpenClosedTFT.SurfaceDatum.totalChar` of the Euler characteristics of its components. It is the
official Euler characteristic `Published3.OpenClosedInvariants.totalEulerChar` of the surface with
the same invariants.
-/

namespace Published3.Links

open OpenClosedTFT

/-- **The total Euler characteristic.** If a bijection of the components carries the invariants of
an open-closed surface to a combinatorial datum, then the Euler characteristic of the surface is the
sum of the Euler characteristics of the components of the datum. -/
theorem totalEulerChar_agreement {γ α : Type} [Finite γ] [Finite α]
    (S : OpenClosedInvariants γ α) (d : SurfaceDatum.{0, 0, 0} γ α) (e : S.Component ≃ d.Comp)
    (hcirc : ∀ c, e (S.circleComponent c) = d.circ c)
    (hintv : ∀ a, e (S.intervalComponent a) = d.intv a) (hsucc : S.next = d.succ)
    (hwindows : ∀ p, d.windows (e p) = S.windows p) (hgenus : ∀ p, d.genus (e p) = S.genus p) :
    S.totalEulerChar = d.totalChar := by
  refine finsum_eq_of_bijective e e.bijective fun p => ?_
  have h₁ : {c | S.circleComponent c = p} = d.circ ⁻¹' {e p} := by
    ext c
    simp [← hcirc]
  have h₂ : {a | S.intervalComponent a = p} = d.intv ⁻¹' {e p} := by
    ext a
    simp [← hintv]
  rw [OpenClosedInvariants.eulerChar, OpenClosedInvariants.boundaryCount, SurfaceDatum.eulerChar,
    SurfaceDatum.boundaryCount, SurfaceDatum.cycleCount, h₁, h₂, hwindows, hgenus, hsucc]

end Published3.Links
