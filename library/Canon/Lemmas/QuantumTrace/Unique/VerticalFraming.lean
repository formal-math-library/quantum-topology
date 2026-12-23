/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.AngleBandEntry
import Canon.Lemmas.QuantumTrace.Unique.AngleBandVertical
import Canon.Lemmas.QuantumTrace.Unique.TwistStep
import Canon.Lemmas.QuantumTrace.Unique.VerticalGerm

/-!
# Vertical framing: every tangle over a diagram is vertical over a diagram with curls

A parametrisation of a stated tangle of a triangulated surface whose cores lie over a diagram
(`Skein.IsCoreDiagram`) is isotopic to the tangle of the vertical bands over a diagram: the
bands of the given parametrisation turn against the vertical along their cores, and every full
turn is traded for a curl of the diagram.

The proof passes through the bands over a diagram whose transversals make prescribed angles
with the vertical (`Skein.IsTwistData`).  The thin bands of the given parametrisation are
isotopic to such bands (`Skein.exists_isTwistData_of_isCoreDiagram`); one full turn of a
component is traded for a curl of its curve, which lowers the total number of full turns
(`Skein.IsTwistData.exists_step`); and bands without full turns have thin bands isotopic to
those of the vertical bands (`Skein.IsTwistData.thinIsotopic_vertical`), which are the tangle of
the diagram (`Skein.exists_isDiagramParam_of_thinIsotopic`).

## Main results

* `Skein.IsTwistData.exists_vertical`: twist data have thin bands isotopic to those of the
  vertical bands over a diagram, by induction on the total number of full turns.
* `Skein.exists_faceDiagramTangle_of_isCoreDiagram`: the vertical framing.
-/

open scoped Manifold ContDiff
open Set

universe u v t

noncomputable section

namespace Skein

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  {lam : Surface.IdealTriangulation S F E} {n m : ℕ} {g : Fin n → F} {f : Fin m → F}

/-- **Twist data are made vertical.**  Twist data over a diagram have thin bands isotopic to
those of the vertical bands of half-width `1` over a diagram, which form a germ of a tangle:
by induction on the total number of full turns, each full turn is traded for a curl. -/
theorem IsTwistData.exists_vertical [Subsingleton F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) (N : ℕ) :
    ∀ {y : Fin n → ℝ → Fin 3 → ℝ} {x : Fin m → ℝ → Fin 3 → ℝ} {ηc φc : Fin n → ℝ → ℝ}
      {ηa φa : Fin m → ℝ → ℝ} {kc : Fin n → ℤ} {ka : Fin m → ℤ},
      IsTwistData lam g y f x ηc ηa φc φa kc ka → twistTotal kc ka = N →
      ∃ (y' : Fin n → ℝ → Fin 3 → ℝ) (x' : Fin m → ℝ → Fin 3 → ℝ) (ηc' : Fin n → ℝ → ℝ)
        (ηa' : Fin m → ℝ → ℝ), IsTangleDiagram lam g y' f x' ∧ (∀ j, ContDiff ℝ ∞ (ηa' j)) ∧
        KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary S) (loopBands lam g y' ηc' 1)
          (arcBands lam f x' ηa' 1) ∧
        KRel.ThinIsotopic (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ (loopAngleBands lam g y ηc φc)
          (loopBands lam g y' ηc' 1) (arcAngleBands lam f x ηa φa) (arcBands lam f x' ηa' 1) := by
  have := lam.t2Space
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro y x ηc φc ηa φa kc ka hT hN
    by_cases hk : twistTotal kc ka = 0
    · obtain ⟨hg, hiso⟩ := hT.thinIsotopic_vertical h hside hk
      exact ⟨y, x, ηc, ηa, hT.isTangleDiagram, hT.contDiff_arcHeight, hg, hiso⟩
    · obtain ⟨y₁, x₁, ηc₁, φc₁, ηa₁, φa₁, kc₁, ka₁, hT₁, hlt, hiso₁⟩ := hT.exists_step h hside hk
      obtain ⟨y', x', ηc', ηa', hd', h3, hg', hiso'⟩ :=
        ih (twistTotal kc₁ ka₁) (hN ▸ hlt) hT₁ rfl
      exact ⟨y', x', ηc', ηa', hd', h3, hg', hiso₁.trans hT₁.isTangleGerm hiso'⟩

/-- **Vertical framing.**  A parametrisation of a tangle whose cores lie over a diagram is
isotopic, for every state, to the tangle of the vertical bands over a diagram with admissible
heights: the new diagram is the old one with curls added on the components whose band makes
full turns with respect to the vertical direction. -/
theorem exists_faceDiagramTangle_of_isCoreDiagram [Subsingleton F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hca : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a)
    {y : Fin n → ℝ → Fin 3 → ℝ} {x : Fin m → ℝ → Fin 3 → ℝ}
    (hd : IsTangleDiagram lam g y f x) (hcore : IsCoreDiagram lam g y f x c a) :
    ∃ (y' : Fin n → ℝ → Fin 3 → ℝ) (x' : Fin m → ℝ → Fin 3 → ℝ) (ηc : Fin n → ℝ → ℝ)
      (ηa : Fin m → ℝ → ℝ) (r : ℝ) (_ : IsTangleDiagram lam g y' f x')
      (hp : IsDiagramParam lam g y' f x' ηc ηa r),
      ∀ σ : Fin m → Bool → ℤˣ,
        (StatedTangle.ofParam hca σ).IsotopicB (faceDiagramTangle hp σ) := by
  have := lam.t2Space
  obtain ⟨ηc₀, φc₀, ηa₀, φa₀, kc, ka, hT, hiso₀⟩ :=
    exists_isTwistData_of_isCoreDiagram h hside hca hd hcore
  obtain ⟨y', x', ηc, ηa, hd', h3, hg, hiso⟩ :=
    hT.exists_vertical h hside (twistTotal kc ka) rfl
  obtain ⟨r, hp, hr⟩ := exists_isDiagramParam_of_thinIsotopic hca h3 hg one_pos
    (fun _ _ _ _ _ => rfl) (hiso₀.trans hT.isTangleGerm hiso)
  exact ⟨y', x', ηc, ηa, r, hd', hp, hr⟩

end Skein
