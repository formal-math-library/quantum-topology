import Mathlib.RingTheory.AdjoinRoot
import Canon.Lemmas.Soergel.Singular.TwoRoots

/-!
# The rings of a crossing of colours `a` and one, composed from two smaller crossings

A strand of colour one crosses `a` strands: first the last `a - 1` of them, as one strand, then
the first.  On the right there are the variables `γ`, `δ` and the monic polynomial `D` of the
other `a - 1`, over a ring `Q`; the left variable `β` of the strand of colour one is the variable
of `Q[X]`, over which everything is linear.

The two terms of the crossing of colours `a` and one, extended to the right ring, are
`Q[β] / ((β - δ) D β)` and `Q[β] / ((β - γ) (β - δ) D β)`.  The four terms of the composite are
quotients of `Q[β]` and of `W = Q[β, α] / ((α - γ) (α - δ))`, for the root `α` of the strand
between the two crossings; the other such root is `γ + δ - α`.

## Main definitions

* `Soergel.Singular.Base.lowTarget`, `highTarget`: the ideals of the two terms.
* `Soergel.Singular.Base.TwoValued`: the ring `W`, with `middle` its root and `middle'` the other.
* `Soergel.Singular.Base.fstCoeff`: the coefficient of `α`.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular.Base

variable {Q : Type*} [CommRing Q]

/-- A linear map out of an algebra that kills the multiples of an element descends to the
quotient by it. -/
def descend {S W M : Type*} [CommRing S] [CommRing W] [Algebra S W] [AddCommGroup M] [Module S M]
    (g : W) (f : W →ₗ[S] M) (h : ∀ c, f (c * g) = 0) : (W ⧸ Ideal.span {g}) →ₗ[S] M :=
  ((Ideal.span {g}).restrictScalars S).liftQ f (fun x hx => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    exact h c) ∘ₗ (Submodule.Quotient.restrictScalarsEquiv S (Ideal.span {g})).symm.toLinearMap

@[simp]
theorem descend_mk {S W M : Type*} [CommRing S] [CommRing W] [Algebra S W] [AddCommGroup M]
    [Module S M] (g : W) (f : W →ₗ[S] M) (h : ∀ c, f (c * g) = 0) (x : W) :
    descend g f h (Ideal.Quotient.mk _ x) = f x := rfl

/-- The generator of the ideal of the term of degree minus one: `(β - δ) D β`. -/
def highTarget (δ : Q) (D : Q[X]) : Q[X] := (X - C δ) * D

/-- The generator of the ideal of the term of degree zero: `(β - γ) (β - δ) D β`. -/
def lowTarget (γ δ : Q) (D : Q[X]) : Q[X] := (X - C γ) * highTarget δ D

/-- The polynomial `(α - γ) (α - δ)` over `Q[β]`. -/
def middlePoly (γ δ : Q) : Q[X][X] := (X - C (C γ)) * (X - C (C δ))

theorem monic_middlePoly (γ δ : Q) : (middlePoly γ δ).Monic :=
  (monic_X_sub_C _).mul (monic_X_sub_C _)

/-- The ring `Q[β, α] / ((α - γ) (α - δ))`. -/
abbrev TwoValued (γ δ : Q) : Type _ := AdjoinRoot (middlePoly γ δ)

/-- The root `α` between the two crossings. -/
def middle (γ δ : Q) : TwoValued γ δ := AdjoinRoot.root _

/-- The other root `γ + δ - α`. -/
def middle' (γ δ : Q) : TwoValued γ δ :=
  algebraMap Q[X] _ (C γ + C δ) - middle γ δ

/-- The variable `β` in `Q[β, α] / ((α - γ) (α - δ))`. -/
def outer (γ δ : Q) : TwoValued γ δ := algebraMap Q[X] _ X

/-- The two roots are the roots `γ` and `δ`. -/
theorem middle_sub_mul_middle_sub (γ δ : Q) :
    (middle γ δ - algebraMap Q[X] _ (C γ)) * (middle γ δ - algebraMap Q[X] _ (C δ)) = 0 := by
  have h : AdjoinRoot.mk (middlePoly γ δ) (middlePoly γ δ) = 0 := AdjoinRoot.mk_self
  rwa [middlePoly, map_mul, map_sub, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    AdjoinRoot.mk_C] at h

/-- `(β - α) (β - (γ + δ - α)) = (β - γ) (β - δ)`. -/
theorem outer_sub_middle_mul (γ δ : Q) :
    (outer γ δ - middle γ δ) * (outer γ δ - middle' γ δ) =
      algebraMap Q[X] _ ((X - C γ) * (X - C δ)) := by
  rw [middle', outer, map_mul, map_sub, map_sub, map_add]
  linear_combination -middle_sub_mul_middle_sub γ δ

/-- The coefficient of `α`. -/
def fstCoeff (γ δ : Q) : TwoValued γ δ →ₗ[Q[X]] Q[X] :=
  RootCoefficient.rootCoeff (monic_middlePoly γ δ) 1

theorem fstCoeff_algebraMap_mul (γ δ : Q) (s : Q[X]) (x : TwoValued γ δ) :
    fstCoeff γ δ (algebraMap Q[X] _ s * x) = s * fstCoeff γ δ x :=
  RootCoefficient.rootCoeff_algebraMap_mul _ _ _ _

theorem natDegree_middlePoly [Nontrivial Q] (γ δ : Q) : (middlePoly γ δ).natDegree = 2 := by
  rw [middlePoly, (monic_X_sub_C _).natDegree_mul (monic_X_sub_C _), natDegree_X_sub_C,
    natDegree_X_sub_C]

theorem fstCoeff_mk_of_natDegree_lt (γ δ : Q) {f : Q[X][X]} (hf : f.natDegree < 2) :
    fstCoeff γ δ (AdjoinRoot.mk _ f) = f.coeff 1 := by
  nontriviality Q
  rw [fstCoeff, RootCoefficient.rootCoeff_mk, (modByMonic_eq_self_iff (monic_middlePoly γ δ)).2]
  exact degree_lt_degree (by rwa [natDegree_middlePoly])

theorem fstCoeff_algebraMap (γ δ : Q) (s : Q[X]) :
    fstCoeff γ δ (algebraMap Q[X] _ s) = 0 := by
  rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, fstCoeff_mk_of_natDegree_lt γ δ (by simp),
    coeff_C_succ]

theorem fstCoeff_middle (γ δ : Q) : fstCoeff γ δ (middle γ δ) = 1 := by
  rw [middle, ← AdjoinRoot.mk_X,
    fstCoeff_mk_of_natDegree_lt γ δ (natDegree_X_le.trans_lt one_lt_two), coeff_X_one]

/-- The coefficient of `α` in `α - s`. -/
theorem fstCoeff_middle_sub (γ δ : Q) (s : Q[X]) :
    fstCoeff γ δ (middle γ δ - algebraMap Q[X] _ s) = 1 := by
  rw [map_sub, fstCoeff_middle, fstCoeff_algebraMap, sub_zero]

/-- The coefficient of `α` in `(α - β) (α - δ)`. -/
theorem fstCoeff_middle_sub_outer_mul (γ δ : Q) :
    fstCoeff γ δ ((middle γ δ - outer γ δ) * (middle γ δ - algebraMap Q[X] _ (C δ))) =
      C γ - X := by
  have h : (middle γ δ - outer γ δ) * (middle γ δ - algebraMap Q[X] _ (C δ)) =
      algebraMap Q[X] _ (C γ - X) * (middle γ δ - algebraMap Q[X] _ (C δ)) := by
    rw [outer, map_sub]
    linear_combination middle_sub_mul_middle_sub γ δ
  rw [h, fstCoeff_algebraMap_mul, fstCoeff_middle_sub, mul_one]

end Soergel.Singular.Base
