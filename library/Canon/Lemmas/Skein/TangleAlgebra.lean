/-
Basic rules of the stacking product on the skein module of boundary tangles.
-/
import Canon.Skein.TangleAlgebra

/-!
# Rules of the skein algebra of tangles

The product of the classes of two stated boundary tangles is the class of their stack, the unit
is the class of the empty tangle, and the classes of tangles span the algebra.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.TangleSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (X : Set S) (L : Type*) (R : Type*) [CommRing R] (A : Rˣ)

/-- The product of the ring structure is the stacking product. -/
theorem mul_apply (x y : TangleSkein o X L R A) : mul o X L R A x y = x * y := rfl

/-- The product of the classes of two tangles is the class of the first stacked above the
second. -/
theorem mk_mul_mk (T₁ T₂ : StatedTangle I X L) :
    mk o X L R A T₁ * mk o X L R A T₂ = mk o X L R A (T₁.stack T₂) := by
  refine (RelatorAlgebra.mul_mk_single (TangleSkein.relSubmodule o X L R A)
    (TangleStack.mapDomain_mul_left_mem o R A) (TangleStack.mapDomain_mul_right_mem o R A)
    (Quot.mk _ T₁) (Quot.mk _ T₂) 1 1).trans ?_
  rw [mul_one]
  rfl

/-- The unit of the skein algebra of tangles is the class of the empty tangle. -/
theorem one_def : (1 : TangleSkein o X L R A) = mk o X L R A (StatedTangle.empty I X L) := rfl

/-- The structure map of the skein algebra of tangles sends a scalar to the corresponding
multiple of the class of the empty tangle. -/
theorem algebraMap_apply (r : R) :
    algebraMap R (TangleSkein o X L R A) r = r • mk o X L R A (StatedTangle.empty I X L) := by
  rw [Algebra.algebraMap_eq_smul_one, one_def]

/-- The classes of stated boundary tangles span the skein module of tangles. -/
theorem span_range_mk : Submodule.span R (Set.range (mk o X L R A)) = ⊤ := by
  refine eq_top_iff.2 (le_trans
    (RelatorAlgebra.span_range_mk_single (TangleSkein.relSubmodule o X L R A)).ge
    (Submodule.span_mono ?_))
  rintro _ ⟨q, rfl⟩
  induction q using Quot.ind with | _ T =>
  exact ⟨T, rfl⟩

/-- To prove a statement about all elements of the skein module of tangles, it suffices to prove
it for the classes of tangles and to show that it is stable under sums and scalar multiples. -/
theorem induction_on {p : TangleSkein o X L R A → Prop} (x : TangleSkein o X L R A)
    (hmk : ∀ T, p (mk o X L R A T)) (hzero : p 0) (hadd : ∀ x y, p x → p y → p (x + y))
    (hsmul : ∀ (r : R) x, p x → p (r • x)) : p x := by
  have hx : x ∈ Submodule.span R (Set.range (mk o X L R A)) := by
    rw [span_range_mk]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨T, rfl⟩ := hx
    exact hmk T
  | zero => exact hzero
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul r x _ hx => exact hsmul r x hx

/-- Two linear maps out of the skein module of tangles that agree on the classes of stated
boundary tangles are equal. -/
theorem linearMap_ext {N : Type*} [AddCommGroup N] [Module R N]
    {f g : TangleSkein o X L R A →ₗ[R] N}
    (h : ∀ T, f (mk o X L R A T) = g (mk o X L R A T)) : f = g :=
  LinearMap.ext_on_range (span_range_mk o X L R A) h

/-- Two algebra maps out of the skein algebra of tangles that agree on the classes of stated
boundary tangles are equal. -/
theorem algHom_ext {B : Type*} [Semiring B] [Algebra R B]
    {f g : TangleSkein o X L R A →ₐ[R] B}
    (h : ∀ T, f (mk o X L R A T) = g (mk o X L R A T)) : f = g :=
  AlgHom.toLinearMap_injective (LinearMap.ext_on_range (span_range_mk o X L R A) h)

end Skein.TangleSkein
