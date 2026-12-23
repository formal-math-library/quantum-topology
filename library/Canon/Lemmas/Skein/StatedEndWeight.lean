/-
A linear form on the stated skein module of a surface with connected boundary, at `q = -1` in
characteristic three: the end weight.
-/
import Canon.Lemmas.Skein.EndWeightSkein
import Canon.Lemmas.Skein.EndWeightBoundary
import Canon.Lemmas.Skein.RelatorFunctional
import Canon.Lemmas.Skein.F9

/-!
# The end weight as a linear form on the stated skein module

Let `R` be a commutative ring with `3 = 0` and `r` a unit of `R` with `r² = -1`, so that
`q = r² = -1`, `q + q⁻¹ = 1`, `-(q² + q⁻²) = 1` and `q² = 1`.  Let `S` be an oriented surface
with connected boundary.  The end weight of a stated tangle, for the constant `c₀ = r⁻¹`, is
invariant under isotopy and vanishes on the defining relations of the stated skein module of
`S`: the skein relation, the trivial loop relation, the trivial arc relations and the state
exchange relation.  It therefore defines a linear form on the stated skein module, with the
value `1` on the class of the empty tangle.

The ring `Skein.F9`, the field with nine elements `𝔽₃[i]`, and its unit `Skein.F9.i` are such a
pair `(R, r)` (see `Canon.Lemmas.Skein.F9`).

## Main definitions and statements

* `Skein.StatedTangle.Class.endWeight`: the end weight of an isotopy class.
* `Skein.linearCombination_endWeight_eq_zero`: the end weight kills the defining relations.
* `Skein.StatedSkein.endWeightFunctional`, `Skein.StatedSkein.endWeightFunctional_mk`: the linear
  form and its values on the classes of stated tangles.
* `Skein.F9`, `Skein.F9.i`, `Skein.F9.three_eq_zero`, `Skein.F9.i_sq`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

section Functional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : Set S} {R : Type*} [CommRing R]

omit [FiniteDimensional ℝ E] in
/-- The end weight of an isotopy class of stated tangles with connected end locus. -/
def StatedTangle.Class.endWeight (hX : IsPreconnected X) (c₀ : R) :
    StatedTangle.Class I X ℤˣ → R :=
  Quot.lift (fun T => T.endWeight c₀) fun _ _ h => h.endWeight_eq c₀ hX

/-- **The end weight kills the defining relations of the stated skein module**, for `c₀ = r⁻¹`,
when `3 = 0` and `r² = -1` in the ring of coefficients and the boundary of the surface is
connected. -/
theorem linearCombination_endWeight_eq_zero (o : Manifold.Orientation I S)
    (hX : IsPreconnected (I.boundary S)) (r : Rˣ) (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) :
    ∀ ρ ∈ statedSkeinRelators o R r, Finsupp.linearCombination R
      (StatedTangle.Class.endWeight hX ((r⁻¹ : Rˣ) : R)) ρ = 0 := by
  have hq : ((r ^ 2 : Rˣ) : R) = -1 := by rw [Units.val_pow_eq_pow_val, hr]
  have hqi : (((r ^ 2)⁻¹ : Rˣ) : R) = -1 := by
    have h1 := Units.inv_mul (r ^ 2)
    rw [hq] at h1
    linear_combination -h1
  have hr4 : ((r ^ 4 : Rˣ) : R) = 1 := by
    rw [Units.val_pow_eq_pow_val]
    linear_combination ((r : R) ^ 2 - 1) * hr
  rintro ρ ((((⟨Tp, T0, Ti, h, rfl⟩ | ⟨T, T', h, rfl⟩) | ⟨T, T', h, rfl⟩) |
    ⟨T, T', h, rfl⟩) | ⟨T₁, T₂, T₃, h, rfl⟩)
  · refine (RelatorFunctional.linearCombination_triple _ (Quot.mk _ Tp) (Quot.mk _ T0)
      (Quot.mk _ Ti) _ _).trans ?_
    have h1 := h.endWeight_add_add ((r⁻¹ : Rˣ) : R) h3 hX
    change Tp.endWeight ((r⁻¹ : Rˣ) : R) - ((r ^ 2 : Rˣ) : R) * T0.endWeight ((r⁻¹ : Rˣ) : R) -
      (((r ^ 2)⁻¹ : Rˣ) : R) * Ti.endWeight ((r⁻¹ : Rˣ) : R) = 0
    rw [hq, hqi]
    linear_combination h1
  · refine (linearCombination_single_add_smul _ (Quot.mk _ T) (Quot.mk _ T') _).trans ?_
    have h1 := h.endWeight_eq ((r⁻¹ : Rˣ) : R) hX
    change T'.endWeight ((r⁻¹ : Rˣ) : R) + (((r ^ 2 : Rˣ) : R) * ((r ^ 2 : Rˣ) : R) +
      (((r ^ 2)⁻¹ : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R)) * T.endWeight ((r⁻¹ : Rˣ) : R) = 0
    rw [h1, hq, hqi]
    linear_combination T.endWeight ((r⁻¹ : Rˣ) : R) * h3
  · refine (RelatorFunctional.linearCombination_pair _ (Quot.mk _ T) (Quot.mk _ T') _).trans ?_
    have h1 := h.endWeight_eq ((r⁻¹ : Rˣ) : R) hX
    change T'.endWeight ((r⁻¹ : Rˣ) : R) -
      ((r⁻¹ : Rˣ) : R) * T.endWeight ((r⁻¹ : Rˣ) : R) = 0
    rw [h1]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    linear_combination (-((r⁻¹ : Rˣ) : R) * T.endWeight ((r⁻¹ : Rˣ) : R)) * h3
  · refine (Finsupp.linearCombination_single R 1 (Quot.mk _ T')).trans ?_
    rw [one_smul]
    change T'.endWeight ((r⁻¹ : Rˣ) : R) = 0
    rcases h with h | h
    · rw [h.endWeight_eq ((r⁻¹ : Rˣ) : R) hX]
      ring
    · rw [h.endWeight_eq ((r⁻¹ : Rˣ) : R) hX]
      ring
  · refine (RelatorFunctional.linearCombination_triple _ (Quot.mk _ T₁) (Quot.mk _ T₂)
      (Quot.mk _ T₃) _ _).trans ?_
    have h1 := h.endWeight_eq ((r⁻¹ : Rˣ) : R) h3 hX
    change T₁.endWeight ((r⁻¹ : Rˣ) : R) - ((r ^ 4 : Rˣ) : R) * T₂.endWeight ((r⁻¹ : Rˣ) : R) -
      ((r⁻¹ : Rˣ) : R) * T₃.endWeight ((r⁻¹ : Rˣ) : R) = 0
    rw [h1, hr4]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    linear_combination (-((r⁻¹ : Rˣ) : R) * T₃.endWeight ((r⁻¹ : Rˣ) : R)) * h3

/-- **The end weight as a linear form on the stated skein module** of a surface with connected
boundary, over a ring with `3 = 0` and for a unit `r` with `r² = -1`: it sends the class of a
stated tangle to its end weight for the constant `r⁻¹`. -/
def StatedSkein.endWeightFunctional (o : Manifold.Orientation I S)
    (hX : IsPreconnected (I.boundary S)) (r : Rˣ) (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) :
    StatedSkein o R r →ₗ[R] R :=
  RelatorFunctional.lift (statedSkeinRelators o R r)
    (StatedTangle.Class.endWeight hX ((r⁻¹ : Rˣ) : R))
    (linearCombination_endWeight_eq_zero o hX r h3 hr)

/-- The value of the linear form on the class of a stated tangle. -/
theorem StatedSkein.endWeightFunctional_mk (o : Manifold.Orientation I S)
    (hX : IsPreconnected (I.boundary S)) (r : Rˣ) (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1)
    (T : StatedTangle I (I.boundary S) ℤˣ) :
    StatedSkein.endWeightFunctional o hX r h3 hr (StatedSkein.mk o R r T) =
      T.endWeight ((r⁻¹ : Rˣ) : R) := by
  have h1 : Finsupp.linearCombination R (StatedTangle.Class.endWeight hX ((r⁻¹ : Rˣ) : R))
      (Finsupp.single (Quot.mk _ T : StatedTangle.Class I (I.boundary S) ℤˣ) 1) = _ :=
    Finsupp.linearCombination_single R 1 _
  exact h1.trans (one_smul _ _)

/-- The value of the linear form on the class of an element of the free module on the isotopy
classes. -/
theorem StatedSkein.endWeightFunctional_mkQ (o : Manifold.Orientation I S)
    (hX : IsPreconnected (I.boundary S)) (r : Rˣ) (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1)
    (x : StatedTangle.Class I (I.boundary S) ℤˣ →₀ R) :
    StatedSkein.endWeightFunctional o hX r h3 hr
        ((statedSkeinSubmodule o R r).mkQ x : StatedSkein o R r) =
      Finsupp.linearCombination R (StatedTangle.Class.endWeight hX ((r⁻¹ : Rˣ) : R)) x :=
  rfl

end Functional

end Skein
