/-
Computation rules for the stated skein algebra.
-/
import Canon.Skein.StatedAlgebra
import Canon.Lemmas.Skein.TangleAlgebra

/-!
# The product of the stated skein algebra on classes of stated tangles

The product of the classes of two stated tangles is the class of their stack, the unit is the
class of the empty tangle, and the quotient map from the skein algebra of stated tangles without
boundary relations is a surjective homomorphism of algebras.

## Main statements

* `Skein.StatedSkein.mk_mul_mk`: `[T₁] * [T₂] = [T₁ stacked above T₂]`.
* `Skein.StatedSkein.one_def`, `Skein.StatedSkein.algebraMap_apply`: the unit and the
  scalars.
* `Skein.StatedSkein.span_range_mk`, `Skein.StatedSkein.induction_on`,
  `Skein.StatedSkein.linearMap_ext`, `Skein.StatedSkein.algHom_ext`: the classes of stated tangles
  span the stated skein module.
* `Skein.StatedSkein.ofTangleSkein_mk`, `Skein.StatedSkein.ofTangleSkein_surjective`,
  `Skein.StatedSkein.ofTangleSkein_mul`: the quotient map from the skein algebra of stated
  tangles.
* `Skein.StatedSkein.mk_eq_of_isotopic`, `Skein.StatedSkein.mk_trivialArc`,
  `Skein.StatedSkein.mk_trivialArc_eq_zero`, `Skein.StatedSkein.mk_stateExchange`: isotopy
  invariance and the boundary relations, as equations between classes.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.StatedSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)

/-- The product of the ring structure is the bilinear map `Skein.StatedSkein.mul`. -/
theorem mul_apply (x y : StatedSkein o R r) : mul o R r x y = x * y :=
  rfl

/-- The product of the classes of two stated tangles is the class of the first stacked above the
second. -/
theorem mk_mul_mk (T₁ T₂ : StatedTangle I (I.boundary S) ℤˣ) :
    mk o R r T₁ * mk o R r T₂ = mk o R r (T₁.stack T₂) := by
  have h := RelatorAlgebra.mul_mk_single (statedSkeinSubmodule o R r)
    (StatedStack.mapDomain_mul_left_mem o R r) (StatedStack.mapDomain_mul_right_mem o R r)
    (Quot.mk _ T₁) (Quot.mk _ T₂) 1 1
  rw [mul_one] at h
  exact h

/-- The unit of the stated skein algebra is the class of the empty tangle. -/
theorem one_def :
    (1 : StatedSkein o R r) = mk o R r (StatedTangle.empty I (I.boundary S) ℤˣ) :=
  rfl

/-- A scalar of the stated skein algebra is a multiple of the class of the empty tangle. -/
theorem algebraMap_apply (c : R) :
    algebraMap R (StatedSkein o R r) c =
      c • mk o R r (StatedTangle.empty I (I.boundary S) ℤˣ) := by
  rw [Algebra.algebraMap_eq_smul_one, one_def]

/-- The classes of stated tangles span the stated skein module. -/
theorem span_range_mk : Submodule.span R (Set.range (mk o R r)) = ⊤ := by
  have h : Submodule.span R (Set.range fun q : StatedTangle.Class I (I.boundary S) ℤˣ =>
      (Submodule.Quotient.mk (Finsupp.single q (1 : R)) : StatedSkein o R r)) = ⊤ :=
    RelatorAlgebra.span_range_mk_single (statedSkeinSubmodule o R r)
  refine eq_top_iff.2 (h.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨q, rfl⟩
  induction q using Quot.ind with | _ T =>
  exact ⟨T, rfl⟩

/-- A property of the elements of the stated skein module holds for all of them when it holds for
the classes of stated tangles and is stable under sums and scalar multiples. -/
theorem induction_on {p : StatedSkein o R r → Prop} (x : StatedSkein o R r)
    (hmk : ∀ T, p (mk o R r T)) (hzero : p 0) (hadd : ∀ x y, p x → p y → p (x + y))
    (hsmul : ∀ (c : R) x, p x → p (c • x)) : p x := by
  have hx : x ∈ Submodule.span R (Set.range (mk o R r)) := by
    rw [span_range_mk]
    trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨T, rfl⟩ := hx
    exact hmk T
  | zero => exact hzero
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsmul c x hx

/-- Two linear maps out of the stated skein module that agree on the classes of stated tangles
are equal. -/
theorem linearMap_ext {N : Type*} [AddCommGroup N] [Module R N] {f g : StatedSkein o R r →ₗ[R] N}
    (h : ∀ T, f (mk o R r T) = g (mk o R r T)) : f = g :=
  LinearMap.ext_on_range (span_range_mk o R r) h

/-- Two algebra maps out of the stated skein algebra that agree on the classes of stated tangles
are equal. -/
theorem algHom_ext {B : Type*} [Semiring B] [Algebra R B] {f g : StatedSkein o R r →ₐ[R] B}
    (h : ∀ T, f (mk o R r T) = g (mk o R r T)) : f = g :=
  AlgHom.toLinearMap_injective (LinearMap.ext_on_range (span_range_mk o R r) h)

/-- The quotient map from the skein module of stated tangles sends the class of a stated tangle
to its class. -/
theorem ofTangleSkein_mk (T : StatedTangle I (I.boundary S) ℤˣ) :
    ofTangleSkein o R r (TangleSkein.mk o (I.boundary S) ℤˣ R (r ^ 2) T) = mk o R r T :=
  rfl

/-- The quotient map from the skein module of stated tangles onto the stated skein module is
surjective. -/
theorem ofTangleSkein_surjective : Function.Surjective (ofTangleSkein o R r) := by
  intro x
  induction x using induction_on o R r with
  | hmk T => exact ⟨_, ofTangleSkein_mk o R r T⟩
  | hzero => exact ⟨0, map_zero _⟩
  | hadd x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | hsmul c x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨c • a, map_smul _ _ _⟩

/-- The quotient map from the skein algebra of stated tangles to the stated skein algebra is
multiplicative. -/
theorem ofTangleSkein_mul (x y : TangleSkein o (I.boundary S) ℤˣ R (r ^ 2)) :
    ofTangleSkein o R r (x * y) = ofTangleSkein o R r x * ofTangleSkein o R r y := by
  induction x using TangleSkein.induction_on o (I.boundary S) ℤˣ R (r ^ 2) with
  | hmk T₁ =>
    induction y using TangleSkein.induction_on o (I.boundary S) ℤˣ R (r ^ 2) with
    | hmk T₂ =>
      rw [TangleSkein.mk_mul_mk, ofTangleSkein_mk, ofTangleSkein_mk, ofTangleSkein_mk, mk_mul_mk]
    | hzero => rw [mul_zero, map_zero, mul_zero]
    | hadd x y hx hy => rw [mul_add, map_add, map_add, mul_add, hx, hy]
    | hsmul c x hx => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hx]
  | hzero => rw [zero_mul, map_zero, zero_mul]
  | hadd x x' hx hx' => rw [add_mul, map_add, map_add, add_mul, hx, hx']
  | hsmul c x hx => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]

variable {o R r}

/-- Isotopic stated tangles have the same class in the stated skein module. -/
theorem mk_eq_of_isotopic {T T' : StatedTangle I (I.boundary S) ℤˣ} (h : T.IsotopicB T') :
    mk o R r T = mk o R r T' := by
  unfold mk
  rw [Quot.sound h]

/-- **Trivial arc relation.**  A trivial arc at the boundary whose higher end has the state `+`
and whose lower end has the state `-`, the ends being consecutive and in positive order, has the
value `r⁻¹`, that is `q^(-1/2)`. -/
theorem mk_trivialArc {T T' : StatedTangle I (I.boundary S) ℤˣ}
    (h : StatedTangle.IsTrivialArcUnion o 1 (-1) T T') :
    mk o R r T' = ((r⁻¹ : Rˣ) : R) • mk o R r T :=
  sub_eq_zero.1 ((Submodule.Quotient.mk_eq_zero _).2
    (trivialArc_mem_statedSkeinSubmodule (r := r) h))

/-- **Trivial arc relation.**  A trivial arc at the boundary whose two ends have the same state
has the value `0`. -/
theorem mk_trivialArc_eq_zero {T T' : StatedTangle I (I.boundary S) ℤˣ}
    (h : StatedTangle.IsTrivialArcUnion o 1 1 T T' ∨
      StatedTangle.IsTrivialArcUnion o (-1) (-1) T T') :
    mk o R r T' = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (trivialArc_same_mem_statedSkeinSubmodule h)

/-- **State exchange relation.**  For two consecutive ends in positive order, the tangle `T₁`
with the state `-` on the higher and `+` on the lower end is `r⁴`, that is `q²`, times the
tangle `T₂` with the two states exchanged plus `r⁻¹`, that is `q^(-1/2)`, times the tangle `T₃`
with a cap in place of the two strands. -/
theorem mk_stateExchange {T₁ T₂ T₃ : StatedTangle I (I.boundary S) ℤˣ}
    (h : StatedTangle.IsStateExchange o (-1) 1 T₁ T₂ T₃) :
    mk o R r T₁ = ((r ^ 4 : Rˣ) : R) • mk o R r T₂ + ((r⁻¹ : Rˣ) : R) • mk o R r T₃ := by
  have h1 : mk o R r T₁ - ((r ^ 4 : Rˣ) : R) • mk o R r T₂ - ((r⁻¹ : Rˣ) : R) • mk o R r T₃ = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (stateExchange_mem_statedSkeinSubmodule (r := r) h)
  rw [sub_sub, sub_eq_zero] at h1
  exact h1

end Skein.StatedSkein
