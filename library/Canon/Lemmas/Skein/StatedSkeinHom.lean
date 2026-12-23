/-
Homomorphisms out of the stated skein algebra of a surface without boundary.
-/
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Lemmas.Skein.TangleSkeinHom
import Mathlib.Data.ZMod.Basic

/-!
# The constant augmentation of the stated skein algebra of a surface without boundary

A surface without boundary has no boundary relations: its stated skein algebra is its skein
algebra of tangles at `q = r²`.  So when `r² + r⁻² = 1`, the homomorphism of the skein algebra of
tangles to the ground ring that is `1` on every tangle induces such a homomorphism of the stated
skein algebra.  It tells the class of a tangle apart from `0`, from its multiples and from sums
of such classes.

## Main results

* `Skein.StatedSkein.exists_algHom_mk_eq_one`: the homomorphism to the ground ring that is `1` on
  the class of every stated tangle.
* `Skein.twoZMod13`: the unit `r = 2` of `ZMod 13`, for which `r² + r⁻² = 1`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

omit [FiniteDimensional ℝ E] in
/-- A surface without boundary has no chart at a boundary point. -/
theorem not_isOrientedHalfDisc_of_boundary_eq_empty (h : I.boundary S = ∅)
    (ψ : EuclideanHalfSpace 2 → S) : ¬IsOrientedHalfDisc o ψ := by
  intro hψ
  have h1 : ψ 0 ∈ I.boundary S := (hψ.2.2.2 0).2 rfl
  rw [h] at h1
  exact h1

/-- **The constant augmentation of the stated skein algebra.**  If the surface has no boundary
and `r² + r⁻² = 1` in the ground ring, there is a homomorphism of algebras from the stated skein
algebra to the ground ring that sends the class of every stated tangle to `1`. -/
theorem StatedSkein.exists_algHom_mk_eq_one (h : I.boundary S = ∅) {R : Type*} [CommRing R]
    (r : Rˣ) (hr : ((r ^ 2 : Rˣ) : R) + (((r ^ 2)⁻¹ : Rˣ) : R) = 1) :
    ∃ f : StatedSkein o R r →ₐ[R] R,
      ∀ T : StatedTangle I (I.boundary S) ℤˣ, f (StatedSkein.mk o R r T) = 1 := by
  obtain ⟨g, hg⟩ := TangleSkein.exists_algHom_mk_eq_one o (I.boundary S) ℤˣ (r ^ 2) hr
  have hker : statedSkeinSubmodule o R r ≤ LinearMap.ker
      (g.toLinearMap.comp (TangleSkein.relSubmodule o (I.boundary S) ℤˣ R (r ^ 2)).mkQ) := by
    refine Submodule.span_le.2 ?_
    rintro x (((hx | ⟨T, T', ⟨ψ, f, hψ, -⟩, -⟩) | ⟨T, T', hT, -⟩) | ⟨T₁, T₂, T₃, ⟨ψ, f, hψ, -⟩, -⟩)
    · have h0 : (Submodule.Quotient.mk x : TangleSkein o (I.boundary S) ℤˣ R (r ^ 2)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hx)
      exact (congrArg g h0).trans (map_zero g)
    · exact absurd hψ (not_isOrientedHalfDisc_of_boundary_eq_empty o h ψ)
    · rcases hT with ⟨ψ, f, hψ, -⟩ | ⟨ψ, f, hψ, -⟩ <;>
        exact absurd hψ (not_isOrientedHalfDisc_of_boundary_eq_empty o h ψ)
    · exact absurd hψ (not_isOrientedHalfDisc_of_boundary_eq_empty o h ψ)
  let f₀ : StatedSkein o R r →ₗ[R] R := (statedSkeinSubmodule o R r).liftQ _ hker
  have hmk : ∀ T : StatedTangle I (I.boundary S) ℤˣ, f₀ (StatedSkein.mk o R r T) = 1 :=
    fun T => hg T
  have hmul : ∀ x y : StatedSkein o R r, f₀ (x * y) = f₀ x * f₀ y := by
    intro x y
    refine StatedSkein.induction_on (p := fun x => f₀ (x * y) = f₀ x * f₀ y) o R r x
      (fun T₁ => ?_) (by rw [zero_mul, map_zero, zero_mul])
      (fun x₁ x₂ h₁ h₂ => by rw [add_mul, map_add, h₁, h₂, map_add, add_mul])
      (fun c x₁ h₁ => by
        rw [smul_mul_assoc, map_smul, h₁, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc])
    refine StatedSkein.induction_on
      (p := fun y => f₀ (StatedSkein.mk o R r T₁ * y) = f₀ (StatedSkein.mk o R r T₁) * f₀ y)
      o R r y (fun T₂ => ?_) (by rw [mul_zero, map_zero, mul_zero])
      (fun y₁ y₂ h₁ h₂ => by rw [mul_add, map_add, h₁, h₂, map_add, mul_add])
      (fun c y₁ h₁ => by
        rw [mul_smul_comm, map_smul, h₁, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm])
    rw [StatedSkein.mk_mul_mk, hmk, hmk, hmk, mul_one]
  exact ⟨AlgHom.ofLinearMap f₀ (by rw [StatedSkein.one_def, hmk]) hmul, hmk⟩

/-- The unit `2` of `ZMod 13`, with inverse `7`.  Its square `q = 4` satisfies `q + q⁻¹ = 1`. -/
def twoZMod13 : (ZMod 13)ˣ :=
  ⟨2, 7, by decide, by decide⟩

/-- The square `q = 4` of the unit `2` of `ZMod 13` satisfies `q + q⁻¹ = 1`. -/
theorem twoZMod13_sq_add_inv :
    ((twoZMod13 ^ 2 : (ZMod 13)ˣ) : ZMod 13) + (((twoZMod13 ^ 2)⁻¹ : (ZMod 13)ˣ) : ZMod 13) =
      1 := by
  decide

end Skein
