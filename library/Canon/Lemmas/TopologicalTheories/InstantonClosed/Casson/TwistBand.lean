/-
Bands on a surface along which the values on generators are twisted.
-/
import Canon.Lemmas.SU2Rep.Ergodicity.TwistFlow
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Twist bands

A twist band of a curve `T` for generators of the group of a surface is a band about a simple
closed curve with two paths from its sides to the base point.  The loop along one of the
generators crosses the band once; the others, in the combinations fixed by the twist, have
representatives off the inner strip of the band.  So a change of transport on the band twists the
values on the generators along `T`.

## Main definitions

* `SU2Rep.TwistCurve.crossingIndex`, `SU2Rep.TwistCurve.fixedElements`: the generator which
  crosses, and the elements which do not.
* `FarTopology.InstantonClosed.Casson.TwistBand`: the bands.

## Main statements

* `SU2Rep.TwistCurve.eq_twistMove_of_fixed`: the change of values across a band is the twist.
-/

noncomputable section

open Set
open scoped Manifold ContDiff unitInterval

namespace SU2Rep.TwistCurve

variable {g : ℕ} {G : Type*} [Group G]

/-- The generator which crosses the curve once. -/
def crossingIndex : TwistCurve g → Fin g × Fin 2
  | .first i => (i, 1)
  | .second i => (i, 0)
  | .mix i _ _ => (i, 0)

/-- Products of generators which a twist along the curve does not move and which, with the
crossing generator, generate: twists by elements commuting with the curve fix them. -/
def fixedElements : TwistCurve g → (Fin g × Fin 2 → G) → Set G
  | .first i, x => x '' {(i, 1)}ᶜ
  | .second i, x => x '' {(i, 0)}ᶜ
  | .mix i j _, x => x '' {p | p.1 ≠ i ∧ p.1 ≠ j} ∪
      {x (j, 1), x (i, 0) * x (i, 1) * (x (i, 0))⁻¹, x (i, 0) * x (j, 0)}

/-- The fixed elements commute with homomorphisms. -/
theorem map_fixedElements {H : Type*} [Group H] (φ : G →* H) (T : TwistCurve g)
    (x : Fin g × Fin 2 → G) : T.fixedElements (φ ∘ x) = φ '' T.fixedElements x := by
  cases T <;> simp [fixedElements, image_insert_eq, image_image]

/-- Two tuples with the same fixed elements, the second with the crossing generator turned by
`h⁻¹`, differ by the twist by `h`. -/
theorem eq_twistMove_of_fixed (T : TwistCurve g) {x y : Fin g × Fin 2 → G} {h : G}
    (hcross : y T.crossingIndex = x T.crossingIndex * h⁻¹)
    (hfix : ∀ q ∈ T.fixedElements fun p => (x p, y p), q.1 = q.2) : y = twistMove T h x := by
  cases T with
  | first i =>
    funext p
    by_cases hp : p = (i, 1)
    · subst hp; simpa [twistMove, crossingIndex] using hcross
    · simpa [twistMove, hp] using (hfix _ ⟨p, hp, rfl⟩).symm
  | second i =>
    funext p
    by_cases hp : p = (i, 0)
    · subst hp; simpa [twistMove, crossingIndex] using hcross
    · simpa [twistMove, hp] using (hfix _ ⟨p, hp, rfl⟩).symm
  | mix i j hij =>
    have hne : i ≠ j := TwistCurve.ne_of_mix hij
    have h0 : y (i, 0) = x (i, 0) * h⁻¹ := hcross
    have h1 : x (j, 1) = y (j, 1) := hfix (x (j, 1), y (j, 1)) (Or.inr (Or.inl rfl))
    have h2 : x (i, 0) * x (i, 1) * (x (i, 0))⁻¹ = y (i, 0) * y (i, 1) * (y (i, 0))⁻¹ :=
      hfix ((x (i, 0), y (i, 0)) * (x (i, 1), y (i, 1)) * (x (i, 0), y (i, 0))⁻¹)
        (Or.inr (Or.inr (Or.inl rfl)))
    have h3 : x (i, 0) * x (j, 0) = y (i, 0) * y (j, 0) :=
      hfix ((x (i, 0), y (i, 0)) * (x (j, 0), y (j, 0))) (Or.inr (Or.inr (Or.inr rfl)))
    rw [h0] at h2 h3
    have hb : y (i, 1) = h * x (i, 1) * h⁻¹ := by
      calc y (i, 1) = h * (x (i, 0))⁻¹ * (x (i, 0) * h⁻¹ * y (i, 1) * (x (i, 0) * h⁻¹)⁻¹) *
            x (i, 0) * h⁻¹ := by group
        _ = _ := by rw [← h2]; group
    have hc : y (j, 0) = h * x (j, 0) := by
      calc y (j, 0) = h * (x (i, 0))⁻¹ * (x (i, 0) * h⁻¹ * y (j, 0)) := by group
        _ = _ := by rw [← h3]; group
    have hk : ∀ k l, k ≠ i → k ≠ j → x (k, l) = y (k, l) := fun k l hki hkj =>
      hfix (x (k, l), y (k, l)) (Or.inl ⟨(k, l), ⟨hki, hkj⟩, rfl⟩)
    funext ⟨k, l⟩
    fin_cases l <;> by_cases hki : k = i <;> by_cases hkj : k = j <;>
      simp_all [twistMove, Prod.ext_iff, Ne.symm]

end SU2Rep.TwistCurve

namespace FarTopology.InstantonClosed.Casson

open SU2Rep

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {g : ℕ}

/-- The inner strip of a band. -/
def innerStrip (band : ℝ × ℝ → S) : Set S :=
  band '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2))

/-- A band for the twist curve `T` and the values `x` of the generators at the base point `x₀`:
the time around it has period `2π`, a path from the base point to its lower side carries the lower
side to the value of `T`, and followed by the crossing arc and a path back it is the crossing
generator. -/
structure TwistBand (x₀ : S) (x : Fin g × Fin 2 → FundamentalGroup S x₀) (T : TwistCurve g) where
  /-- The band, by time around and position across. -/
  band : ℝ × ℝ → S
  /-- It is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ band
  /-- It closes up. -/
  periodic : ∀ u, Function.Periodic (fun τ => band (τ, u)) (2 * Real.pi)
  /-- It is embedded modulo the period. -/
  injective_mod : ∀ p p', band p = band p' →
    p.2 = p'.2 ∧ ∃ k : ℤ, p'.1 = p.1 + k * (2 * Real.pi)
  /-- It keeps away from the base point. -/
  base_notMem : x₀ ∉ closure (band '' (univ ×ˢ Icc (-1) 1))
  /-- The path to the lower side. -/
  start : Path x₀ (band (0, -1))
  /-- The arc across the band. -/
  across : Path (band (0, -1)) (band (0, 1))
  /-- The arc is the straight one. -/
  across_apply : ∀ τ : I, across τ = band (0, 2 * τ - 1)
  /-- The loop along the lower side. -/
  lower : Path (band (0, -1)) (band (0, -1))
  /-- It runs once in positive time. -/
  lower_apply : ∀ τ : I, lower τ = band (2 * Real.pi * τ, -1)
  /-- The path back from the upper side. -/
  finish : Path (band (0, 1)) x₀
  /-- The first path keeps off the inner strip. -/
  start_notMem : ∀ τ, start τ ∉ innerStrip band
  /-- So does the second. -/
  finish_notMem : ∀ τ, finish τ ∉ innerStrip band
  /-- The crossing loop is the crossing generator. -/
  crossing_eq : FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk ((start.trans across).trans finish)) = x T.crossingIndex
  /-- The lower side, based by the first path, is the curve. -/
  lower_eq : FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk ((start.trans lower).trans start.symm)) = curveValue T x
  /-- The fixed elements are represented off the inner strip. -/
  fixed_notMem : ∀ y ∈ T.fixedElements x, ∃ p : Path x₀ x₀,
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = y ∧
      ∀ τ, p τ ∉ innerStrip band

end FarTopology.InstantonClosed.Casson

end
