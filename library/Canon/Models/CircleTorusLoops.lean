import Canon.AlgebraicTopology.FundamentalGroupoid.Circle

noncomputable section

namespace CircleTorusLoops

/-- The diagonal `S¹ → S¹ × S¹`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
-/
abbrev diag : C(Circle, Circle × Circle) :=
  (ContinuousMap.id Circle).prodMk (ContinuousMap.id Circle)

/-- The first-factor inclusion `S¹ → S¹ × S¹`, `z ↦ (z, 1)`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
-/
abbrev incl : C(Circle, Circle × Circle) :=
  (ContinuousMap.id Circle).prodMk (ContinuousMap.const Circle 1)

/-- The second-factor inclusion `S¹ → S¹ × S¹`, `z ↦ (1, z)`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
-/
abbrev incr : C(Circle, Circle × Circle) :=
  (ContinuousMap.const Circle 1).prodMk (ContinuousMap.id Circle)

/-- The base point `(1, 1)` of `S¹ × S¹`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
-/
abbrev base : Circle × Circle := (1, 1)

/-- The constant path at `diag 1 = (1, 1)`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
-/
abbrev basePath : Path (diag 1) base := Path.refl base

/-- The class of the loop that winds once around the circle.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
-/
abbrev gen : FundamentalGroup Circle 1 :=
  Circle.fundamentalGroupEquivZMultiples.symm
    (MulOpposite.op (Multiplicative.ofAdd ⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩))

/-- The generator is not trivial.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
-/
theorem gen_ne_one : gen ≠ 1 := by
  intro h
  have h' := congrArg Circle.fundamentalGroupEquivZMultiples h
  rw [MulEquiv.apply_symm_apply, map_one, MulOpposite.op_eq_one_iff, ofAdd_eq_one] at h'
  have h'' := congrArg Subtype.val h'
  simp [Real.pi_ne_zero] at h''

/-- The square of the generator is not trivial either.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
-/
theorem gen_sq_ne_one : gen * gen ≠ 1 := by
  intro h
  have h' := congrArg Circle.fundamentalGroupEquivZMultiples h
  rw [map_mul, MulEquiv.apply_symm_apply, map_one, ← MulOpposite.op_mul,
    MulOpposite.op_eq_one_iff, ← ofAdd_add, ofAdd_eq_one] at h'
  have h'' := congrArg Subtype.val h'
  simp [Real.pi_ne_zero] at h''

/-- The class `(g, 1)` in `π₁(S¹ × S¹, (1, 1))`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
-/
abbrev loopL (g : FundamentalGroup Circle 1) : FundamentalGroup (Circle × Circle) base :=
  FundamentalGroup.map incl 1 g

/-- The class `(1, g)` in `π₁(S¹ × S¹, (1, 1))`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
-/
abbrev loopR (g : FundamentalGroup Circle 1) : FundamentalGroup (Circle × Circle) base :=
  FundamentalGroup.map incr 1 g

/-- The diagonal class `(g, g)` in `π₁(S¹ × S¹, (1, 1))`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
-/
abbrev loopD (g : FundamentalGroup Circle 1) : FundamentalGroup (Circle × Circle) base :=
  FundamentalGroup.map diag 1 g

/-- In `π₁(S¹ × S¹, (1, 1))`, `(1, g) · (g, 1) = (g, g)`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
-/
theorem incr_mul_incl (g : FundamentalGroup Circle 1) :
    loopR g * loopL g = loopD g := by
  induction g using Quotient.inductionOn with | h ℓ => ?_
  refine Quotient.sound (?_ : (((ℓ.prod (Path.refl (1 : Circle))).trans
    ((Path.refl (1 : Circle)).prod ℓ))).Homotopic (ℓ.prod ℓ))
  rw [Path.trans_prod_eq_prod_trans]
  exact ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.transRefl ℓ) (Path.Homotopy.reflTrans ℓ)⟩

end CircleTorusLoops
