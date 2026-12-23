/-
Homomorphisms out of the reduced stated skein algebra of a surface without boundary.
-/
import Canon.Skein.ReducedStated
import Canon.Lemmas.Skein.StatedSkeinHom
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# The constant augmentation of the reduced stated skein algebra of a surface without boundary

A surface without boundary has no boundary punctures: its reduced stated skein algebra is its
stated skein algebra.  So when `r² + r⁻² = 1`, the homomorphism of the stated skein algebra to
the ground ring that is `1` on every tangle (`Skein.StatedSkein.exists_algHom_mk_eq_one`) induces
such a homomorphism of the reduced stated skein algebra.

## Main results

* `Skein.ReducedStatedSkein.exists_algHom_mk_eq_one`: the homomorphism to the ground ring that is
  `1` on the class of every stated tangle.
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
/-- A surface without boundary has no boundary puncture. -/
theorem not_isOrientedCorner_of_boundary_eq_empty (h : I.boundary S = ∅)
    (ψ : EuclideanHalfSpace 2 → S) : ¬IsOrientedCorner o ψ := by
  intro hψ
  set x : EuclideanHalfSpace 2 := ⟨!₂[0, 1], by simp⟩ with hx
  have hne : x ≠ 0 := by
    intro h0
    have h1 : x.1 1 = (0 : EuclideanHalfSpace 2).1 1 := by rw [h0]
    have h2 : (0 : EuclideanHalfSpace 2).1 1 = 0 := rfl
    rw [h2] at h1
    simp [hx] at h1
  have h1 : ψ x ∈ I.boundary S := (hψ.2.2.2.1 x hne).2 (by simp [hx])
  rw [h] at h1
  exact h1

/-- **The constant augmentation of the reduced stated skein algebra.**  If the surface has no
boundary and `r² + r⁻² = 1` in the ground ring, there is a homomorphism of algebras from the
reduced stated skein algebra to the ground ring that sends the class of every stated tangle to
`1`. -/
theorem ReducedStatedSkein.exists_algHom_mk_eq_one (h : I.boundary S = ∅) {R : Type*}
    [CommRing R] (r : Rˣ) (hr : ((r ^ 2 : Rˣ) : R) + (((r ^ 2)⁻¹ : Rˣ) : R) = 1) :
    ∃ f : ReducedStatedSkein o R r →ₐ[R] R, ∀ T : StatedTangle I (I.boundary S) ℤˣ,
      f (ReducedStatedSkein.ofStatedSkein o R r (StatedSkein.mk o R r T)) = 1 := by
  obtain ⟨g, hg⟩ := StatedSkein.exists_algHom_mk_eq_one o h r hr
  have hle : TwoSidedIdeal.span (StatedSkein.badArcs o R r) ≤ TwoSidedIdeal.ker g.toRingHom := by
    rw [TwoSidedIdeal.span_le]
    rintro _ ⟨T, ⟨T₀, ⟨ψ, -, hψ, -⟩, -⟩, -⟩
    exact absurd hψ (not_isOrientedCorner_of_boundary_eq_empty o h ψ)
  have hcon : (TwoSidedIdeal.span (StatedSkein.badArcs o R r)).ringCon ≤
      RingCon.ker g.toRingHom := by
    intro x y hxy
    have h1 := (TwoSidedIdeal.mem_ker _).1 (hle ((TwoSidedIdeal.rel_iff _ x y).1 hxy))
    rw [map_sub, sub_eq_zero] at h1
    exact h1
  exact ⟨RingCon.liftₐ _ g hcon, fun T => hg T⟩

end Skein
