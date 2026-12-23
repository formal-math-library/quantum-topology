/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.AngleBandGerm
import Canon.Lemmas.QuantumTrace.Unique.AngleBandFamily

/-!
# Twist data without full turns

The band over a curve whose transversal makes the angle `0` with the vertical is the vertical
band of half-width `1`.  Twist data over a diagram none of whose components makes a full turn
are deformed to the angles `0` along the straight path of angles, so that the thin bands of the
twist data are isotopic to the thin bands of the vertical germ over the diagram.

## Main results

* `Skein.angleBand_zero`, `Skein.loopAngleBands_zero`, `Skein.arcAngleBands_zero`: the bands
  with the angle `0` are the vertical bands of half-width `1`.
* `Skein.twistTotal_eq_zero_iff`: the total number of full turns vanishes exactly if no
  component makes a full turn.
* `Skein.IsTwistData.thinIsotopic_vertical`: twist data without full turns have thin bands
  isotopic to those of the vertical germ over the diagram.
-/

open scoped Manifold ContDiff
open Set

universe u v t

noncomputable section


namespace Skein

section Zero

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {n m : ℕ}

/-- The band whose transversal makes the angle `0` with the vertical is the vertical band of
half-width `1`. -/
theorem angleBand_zero (lam : Surface.IdealTriangulation S F E) (f : F) (y : ℝ → Fin 3 → ℝ)
    (η : ℝ → ℝ) : angleBand lam f y η (fun _ => 0) = verticalBand (lam.arcCurve f y) η 1 := by
  funext p
  have hs : angleShadow y (fun _ => 0) p = y p.1 := by
    simp [angleShadow]
  simp only [angleBand, verticalBand, hs, Real.cos_zero, mul_one, one_mul]
  rfl

/-- The bands over the closed curves of a diagram with the angles `0` are the vertical annuli of
half-width `1`. -/
theorem loopAngleBands_zero (lam : Surface.IdealTriangulation S F E) (g : Fin n → F)
    (y : Fin n → ℝ → Fin 3 → ℝ) (ηc : Fin n → ℝ → ℝ) :
    loopAngleBands lam g y ηc (fun _ _ => 0) = loopBands lam g y ηc 1 :=
  funext fun i => angleBand_zero lam (g i) (y i) (ηc i)

/-- The bands over the arcs of a diagram with the angles `0` are the vertical bands of
half-width `1`. -/
theorem arcAngleBands_zero (lam : Surface.IdealTriangulation S F E) (f : Fin m → F)
    (x : Fin m → ℝ → Fin 3 → ℝ) (ηa : Fin m → ℝ → ℝ) :
    arcAngleBands lam f x ηa (fun _ _ => 0) = arcBands lam f x ηa 1 :=
  funext fun j => angleBand_zero lam (f j) (x j) (ηa j)

/-- Twist data have no full turn exactly if no component makes a full turn. -/
theorem twistTotal_eq_zero_iff {kc : Fin n → ℤ} {ka : Fin m → ℤ} :
    twistTotal kc ka = 0 ↔ (∀ i, kc i = 0) ∧ ∀ j, ka j = 0 := by
  simp [twistTotal, Finset.sum_eq_zero_iff]

end Zero

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  {lam : Surface.IdealTriangulation S F E} {n m : ℕ}
  {g : Fin n → F} {y : Fin n → ℝ → Fin 3 → ℝ} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}
  {ηc φc : Fin n → ℝ → ℝ} {ηa φa : Fin m → ℝ → ℝ} {kc : Fin n → ℤ} {ka : Fin m → ℤ}

/-- **Twist data without full turns are vertical up to isotopy.**  If no component of twist
data makes a full turn, the vertical bands of half-width `1` over the diagram, with the same
heights, form a germ of a tangle, and the thin bands of the twist data are isotopic to the thin
bands of this germ: the angles are deformed to `0` along a straight path. -/
theorem IsTwistData.thinIsotopic_vertical [Subsingleton F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hT : IsTwistData lam g y f x ηc ηa φc φa kc ka) (hk : twistTotal kc ka = 0) :
    KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary S) (loopBands lam g y ηc 1)
        (arcBands lam f x ηa 1) ∧
      KRel.ThinIsotopic (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ (loopAngleBands lam g y ηc φc)
        (loopBands lam g y ηc 1) (arcAngleBands lam f x ηa φa) (arcBands lam f x ηa 1) := by
  obtain ⟨hkc, hka⟩ := twistTotal_eq_zero_iff.1 hk
  have hT₀ : IsTwistData lam g y f x ηc ηa (fun _ _ => 0) (fun _ _ => 0) kc ka :=
    hT.of_angle h hside (fun _ => contDiff_const) (fun i τ => by simp [hkc i])
      (fun _ => contDiff_const) fun j => ⟨1, one_pos, fun _ _ => rfl, fun τ _ => by simp [hka j]⟩
  have hiso := hT.thinIsotopic h hside hT₀
  have hg := hT₀.isTangleGerm
  rw [loopAngleBands_zero, arcAngleBands_zero] at hiso hg
  exact ⟨hg, hiso⟩

end Skein
