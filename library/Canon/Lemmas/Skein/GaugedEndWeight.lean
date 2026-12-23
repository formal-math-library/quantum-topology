/-
A linear form on the stated skein module of a surface, at `q = -1` in characteristic three: the
gauged end weight.
-/
import Canon.Lemmas.Skein.EndGaugeSkein
import Canon.Lemmas.Skein.EndGaugeBoundary
import Canon.Lemmas.Skein.RelatorFunctional

/-!
# The gauged end weight as a linear form on the stated skein module

Let `R` be a commutative ring with `3 = 0` and `r` a unit of `R` with `r² = -1`, so that
`q = r² = -1`, `q + q⁻¹ = 1`, `-(q² + q⁻²) = 1` and `q² = 1`.  Let `S` be an oriented surface,
`G` a gauge of the ends over its boundary (`Skein.EndGauge`) and `ρ` a function on the signs with
`ρ(s)² s = 1`.  The gauged end weight of a stated tangle, for the constant `c₀ = r⁻¹`, is
invariant under isotopy and vanishes on the defining relations of the stated skein module of
`S`: the skein relation, the trivial loop relation, the trivial arc relations and the state
exchange relation.  It therefore defines a linear form on the stated skein module, with the
value `1` on the class of the empty tangle.

For a surface with connected boundary and the gauge without signs this is the linear form
`Skein.StatedSkein.endWeightFunctional`.

## Main definitions and statements

* `Skein.StatedTangle.Class.gaugedEndWeight`: the gauged end weight of an isotopy class.
* `Skein.linearCombination_gaugedEndWeight_eq_zero`: the gauged end weight kills the defining
  relations.
* `Skein.StatedSkein.gaugedEndWeightFunctional`,
  `Skein.StatedSkein.gaugedEndWeightFunctional_mk`: the linear form and its values on the
  classes of stated tangles.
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
/-- The gauged end weight of an isotopy class of stated tangles. -/
def StatedTangle.Class.gaugedEndWeight (G : EndGauge X) (ρ : ℤˣ → R) (c₀ : R) :
    StatedTangle.Class I X ℤˣ → R :=
  Quot.lift (fun T => T.gaugedEndWeight G ρ c₀) fun _ _ h => h.gaugedEndWeight_eq G ρ c₀

/-- **The gauged end weight kills the defining relations of the stated skein module**, for
`c₀ = r⁻¹`, when `3 = 0` and `r² = -1` in the ring of coefficients and `ρ(s)² s = 1` for both
signs `s`. -/
theorem linearCombination_gaugedEndWeight_eq_zero (o : Manifold.Orientation I S)
    (G : EndGauge (I.boundary S)) (ρ : ℤˣ → R) (hρ : ∀ s : ℤˣ, ρ s ^ 2 * ((s : ℤ) : R) = 1)
    (r : Rˣ) (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) :
    ∀ x ∈ statedSkeinRelators o R r, Finsupp.linearCombination R
      (StatedTangle.Class.gaugedEndWeight G ρ ((r⁻¹ : Rˣ) : R)) x = 0 := by
  have hq : ((r ^ 2 : Rˣ) : R) = -1 := by rw [Units.val_pow_eq_pow_val, hr]
  have hqi : (((r ^ 2)⁻¹ : Rˣ) : R) = -1 := by
    have h1 := Units.inv_mul (r ^ 2)
    rw [hq] at h1
    linear_combination -h1
  have hr4 : ((r ^ 4 : Rˣ) : R) = 1 := by
    rw [Units.val_pow_eq_pow_val]
    linear_combination ((r : R) ^ 2 - 1) * hr
  rintro x ((((⟨Tp, T0, Ti, h, rfl⟩ | ⟨T, T', h, rfl⟩) | ⟨T, T', h, rfl⟩) |
    ⟨T, T', h, rfl⟩) | ⟨T₁, T₂, T₃, h, rfl⟩)
  · refine (RelatorFunctional.linearCombination_triple _ (Quot.mk _ Tp) (Quot.mk _ T0)
      (Quot.mk _ Ti) _ _).trans ?_
    have h1 := h.gaugedEndWeight_add_add G ρ ((r⁻¹ : Rˣ) : R) h3
    change Tp.gaugedEndWeight G ρ ((r⁻¹ : Rˣ) : R) -
      ((r ^ 2 : Rˣ) : R) * T0.gaugedEndWeight G ρ ((r⁻¹ : Rˣ) : R) -
      (((r ^ 2)⁻¹ : Rˣ) : R) * Ti.gaugedEndWeight G ρ ((r⁻¹ : Rˣ) : R) = 0
    rw [hq, hqi]
    linear_combination h1
  · refine (linearCombination_single_add_smul _ (Quot.mk _ T) (Quot.mk _ T') _).trans ?_
    have h1 := h.gaugedEndWeight_eq G ρ ((r⁻¹ : Rˣ) : R)
    change T'.gaugedEndWeight G ρ ((r⁻¹ : Rˣ) : R) +
      (((r ^ 2 : Rˣ) : R) * ((r ^ 2 : Rˣ) : R) +
        (((r ^ 2)⁻¹ : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R)) *
          T.gaugedEndWeight G ρ ((r⁻¹ : Rˣ) : R) = 0
    rw [h1, hq, hqi]
    linear_combination T.gaugedEndWeight G ρ ((r⁻¹ : Rˣ) : R) * h3
  · refine (RelatorFunctional.linearCombination_pair _ (Quot.mk _ T) (Quot.mk _ T') _).trans ?_
    have h1 := h.gaugedEndWeight_eq G ρ hρ ((r⁻¹ : Rˣ) : R)
    change T'.gaugedEndWeight G ρ ((r⁻¹ : Rˣ) : R) -
      ((r⁻¹ : Rˣ) : R) * T.gaugedEndWeight G ρ ((r⁻¹ : Rˣ) : R) = 0
    rw [h1]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    linear_combination (-((r⁻¹ : Rˣ) : R) * T.gaugedEndWeight G ρ ((r⁻¹ : Rˣ) : R)) * h3
  · refine (Finsupp.linearCombination_single R 1 (Quot.mk _ T')).trans ?_
    rw [one_smul]
    change T'.gaugedEndWeight G ρ ((r⁻¹ : Rˣ) : R) = 0
    rcases h with h | h
    · rw [h.gaugedEndWeight_eq G ρ hρ ((r⁻¹ : Rˣ) : R)]
      ring
    · rw [h.gaugedEndWeight_eq G ρ hρ ((r⁻¹ : Rˣ) : R)]
      ring
  · refine (RelatorFunctional.linearCombination_triple _ (Quot.mk _ T₁) (Quot.mk _ T₂)
      (Quot.mk _ T₃) _ _).trans ?_
    have h1 := h.gaugedEndWeight_eq G ρ hρ ((r⁻¹ : Rˣ) : R) h3
    change T₁.gaugedEndWeight G ρ ((r⁻¹ : Rˣ) : R) -
      ((r ^ 4 : Rˣ) : R) * T₂.gaugedEndWeight G ρ ((r⁻¹ : Rˣ) : R) -
      ((r⁻¹ : Rˣ) : R) * T₃.gaugedEndWeight G ρ ((r⁻¹ : Rˣ) : R) = 0
    rw [h1, hr4]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    linear_combination (-((r⁻¹ : Rˣ) : R) * T₃.gaugedEndWeight G ρ ((r⁻¹ : Rˣ) : R)) * h3

/-- **The gauged end weight as a linear form on the stated skein module** of a surface, over a
ring with `3 = 0` and for a unit `r` with `r² = -1`, when `ρ(s)² s = 1` for both signs `s`: it
sends the class of a stated tangle to its gauged end weight for the constant `r⁻¹`. -/
def StatedSkein.gaugedEndWeightFunctional (o : Manifold.Orientation I S)
    (G : EndGauge (I.boundary S)) (ρ : ℤˣ → R) (hρ : ∀ s : ℤˣ, ρ s ^ 2 * ((s : ℤ) : R) = 1)
    (r : Rˣ) (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) :
    StatedSkein o R r →ₗ[R] R :=
  RelatorFunctional.lift (statedSkeinRelators o R r)
    (StatedTangle.Class.gaugedEndWeight G ρ ((r⁻¹ : Rˣ) : R))
    (linearCombination_gaugedEndWeight_eq_zero o G ρ hρ r h3 hr)

/-- The value of the linear form on the class of a stated tangle. -/
theorem StatedSkein.gaugedEndWeightFunctional_mk (o : Manifold.Orientation I S)
    (G : EndGauge (I.boundary S)) (ρ : ℤˣ → R) (hρ : ∀ s : ℤˣ, ρ s ^ 2 * ((s : ℤ) : R) = 1)
    (r : Rˣ) (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1)
    (T : StatedTangle I (I.boundary S) ℤˣ) :
    StatedSkein.gaugedEndWeightFunctional o G ρ hρ r h3 hr (StatedSkein.mk o R r T) =
      T.gaugedEndWeight G ρ ((r⁻¹ : Rˣ) : R) := by
  have h1 : Finsupp.linearCombination R
      (StatedTangle.Class.gaugedEndWeight G ρ ((r⁻¹ : Rˣ) : R))
      (Finsupp.single (Quot.mk _ T : StatedTangle.Class I (I.boundary S) ℤˣ) 1) = _ :=
    Finsupp.linearCombination_single R 1 _
  exact h1.trans (one_smul _ _)

end Functional

end Skein
