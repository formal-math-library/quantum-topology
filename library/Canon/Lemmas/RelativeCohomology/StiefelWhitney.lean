/-
Steenrod squares of step classes and the unit class as a class of the space.
-/
import Canon.AlgebraicTopology.CohomologySeries
import Canon.Lemmas.AlgebraicTopology.SteenrodSquare
import Canon.Lemmas.RelativeCohomology.StepGenerator

/-!
# Steenrod squares of step classes

Facts on classes of degree `0` and `1` that the computation of Stiefel–Whitney classes of line
bundles uses.

* `AlgebraicTopology.steenrodSq_one_stepClass`: the square `Sq¹` of the step class of a
  continuous function is zero.  The step class comes from a class of degree `0` under the
  connecting homomorphism of the triple `(X, f ≠ 0, f < 0)`, the squares commute with the
  connecting homomorphisms and `Sq¹` vanishes in degree `0`.
* `AlgebraicTopology.relativeCohomology.forget_unitClass`: the unit class, read as a class of the
  space, is the class of the constant cocycle `1`.
* `AlgebraicTopology.relativeCohomology.forget_smul_unitClass_eq_zero_iff`: in a nonempty space,
  a multiple of the unit class is zero as a class of the space only for the multiplier zero.
* `AlgebraicTopology.CohomologySeries.one_apply_zero_ne_zero`: the term of degree `0` of the unit
  formal cohomology series of a nonempty space is not zero.
-/

universe u w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- **The square `Sq¹` of a step class is zero.**  For a continuous real function `f` on `X` and
a subset `S` on which `f` has no zero, the Steenrod square `Sq¹` of the step class of `f` in
`H^1(X, S; ℤ/2)` vanishes. -/
theorem steenrodSq_one_stepClass {f : X → ℝ} (hf : Continuous f) {S : Set X}
    (hS : ∀ x ∈ S, f x ≠ 0) {m : ℕ} (h : 1 + 1 = m) :
    steenrodSq 1 S h (relativeCohomology.stepClass (ZMod 2) hf hS) = 0 := by
  subst h
  have h0 : steenrodSq 1 (f ⁻¹' ({0}ᶜ : Set ℝ)) (rfl : 1 + 1 = 1 + 1)
      (relativeCohomology.stepClass (ZMod 2) hf (ne_zero_of_mem_preimage_compl_zero f)) = 0 := by
    rw [← relativeCohomology.connecting_symm_unitClass_eq_stepClass_of f (ZMod 2) hf,
      steenrodSq_connecting 1 _ _ (rfl : 0 + 1 = 1) (rfl : 0 + 1 + 1 = 1 + 1),
      steenrodSq_eq_zero_of_lt _ (rfl : 0 + 1 = 1) Nat.zero_lt_one, LinearMap.zero_apply,
      map_zero]
  have hmaps : Set.MapsTo (ContinuousMap.id X) S (f ⁻¹' ({0}ᶜ : Set ℝ)) := fun x hx => hS x hx
  have hstep : relativeCohomology.map (ZMod 2) (ZMod 2) 1 (ContinuousMap.id X) hmaps
      (relativeCohomology.stepClass (ZMod 2) hf (ne_zero_of_mem_preimage_compl_zero f)) =
      relativeCohomology.stepClass (ZMod 2) hf hS :=
    relativeCohomology.map_stepClass (ZMod 2) (ContinuousMap.id X) hmaps hf _ hf hS
  rw [← hstep, ← map_steenrodSq 1 (rfl : 1 + 1 = 1 + 1) (ContinuousMap.id X) hmaps, h0, map_zero]

namespace relativeCohomology

variable (R : Type w) [CommRing R]

/-- The unit class, read as a class of the space, is the class of the constant cocycle `1`. -/
theorem forget_unitClass :
    forget R X R ∅ 0 (unitClass R rfl) =
      Submodule.Quotient.mk ⟨fun _ => (1 : R), const_mem_singularCocycles_zero 1⟩ :=
  rfl

/-- In a nonempty space, a multiple of the unit class is zero as a class of the space only for
the multiplier zero. -/
theorem forget_smul_unitClass_eq_zero_iff [Nonempty X] (r : R) :
    forget R X R ∅ 0 (r • unitClass R rfl) = 0 ↔ r = 0 := by
  constructor
  · intro h
    rw [map_smul, forget_unitClass] at h
    have h2 : (Submodule.Quotient.mk ⟨fun _ => (0 : R), const_mem_singularCocycles_zero 0⟩ :
        singularCohomologyB R X R 0) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.zero_mem _
    have h3 : (Submodule.Quotient.mk ⟨fun _ => r, const_mem_singularCocycles_zero r⟩ :
        singularCohomologyB R X R 0) =
        r • Submodule.Quotient.mk ⟨fun _ => (1 : R), const_mem_singularCocycles_zero 1⟩ := by
      rw [← Submodule.Quotient.mk_smul]
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      funext σ
      exact (mul_one r).symm
    exact mk_constantCocycle_injective (R := R) (X := X) (h3.trans (h.trans h2.symm))
  · rintro rfl
    rw [zero_smul, map_zero]

end relativeCohomology

/-- The term of degree `0` of the unit formal cohomology series of a nonempty space is not
zero. -/
theorem CohomologySeries.one_apply_zero_ne_zero [Nonempty X] :
    (1 : CohomologySeries X) 0 ≠ 0 := fun h =>
  one_ne_zero ((relativeCohomology.forget_smul_unitClass_eq_zero_iff (X := X) (ZMod 2) 1).1
    (by rw [one_smul]; exact h))

end AlgebraicTopology
