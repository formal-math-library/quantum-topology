import Canon.AlgebraicTopology.TQFT.FiniteGauge.GroupoidRing

noncomputable section

namespace BoolComponents

/-- Two points of `Bool` are joined by a path only when they are equal.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
-/
theorem eq_of_joined {a b : Bool} (h : Joined a b) : a = b := by
  obtain ⟨γ⟩ := h
  have e := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
    γ.continuous (x := 0) (y := 1)
  simpa using e

/-- The base point chosen in the path component of `b : Bool` is `b`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
-/
theorem basepoint_mk (b : Bool) : GroupoidRing.basepoint (⟦b⟧ : ZerothHomotopy Bool) = b :=
  eq_of_joined (Quotient.mk_out (s := pathSetoid Bool) b)

/-- The path components of `true` and `false` differ.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
-/
theorem mk_true_ne_mk_false : (⟦true⟧ : ZerothHomotopy Bool) ≠ ⟦false⟧ := fun h =>
  Bool.noConfusion (eq_of_joined (Quotient.exact h))

/-- The correspondence `Bool → Bool × Bool`, `b ↦ (b, !b)`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
-/
abbrev swapPair : C(Bool, Bool × Bool) :=
  ⟨fun b => (b, !b), continuous_of_discreteTopology⟩

end BoolComponents
