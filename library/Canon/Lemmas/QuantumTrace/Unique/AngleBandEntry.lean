/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.AngleBandEntryLoop
import Canon.Lemmas.QuantumTrace.Unique.AngleBandFrame
import Canon.Lemmas.QuantumTrace.Unique.AngleReadingArc
import Canon.Lemmas.QuantumTrace.Unique.DiagramVertical
import Canon.Lemmas.Skein.Wall.ThinIsotopic
import Canon.Lemmas.Surface.IdealRealization.Hausdorff

/-!
# A tangle over a diagram has thin bands isotopic to angle bands

Let `lam` be a smooth ideal triangulation of a surface with one face and three boundary sides,
and let a parametrisation `(c, a)` of a stated tangle have its cores over a diagram
(`Skein.IsCoreDiagram`).  The bands of the tangle need not be vertical: along each core the
transversal direction turns against the vertical.  This file shows that the thin bands of the
tangle are isotopic to the thin bands of angle bands over the diagram (`Skein.angleBand`), with
the heights of the cores and with smooth angles which make a whole number of full turns along
each component: twist data in the sense of `Skein.IsTwistData`.

The angle of a component is a smooth lift of the direction of the transversal derivative of
its band in the frame of the vertical and the quarter turn of the velocity of its curve
(`Skein.IsFaceLoop.exists_angle`, `Skein.IsFaceStrand.exists_angle`), read in the barycentric
coordinates of the face.  With this angle the framing of the angle band is nowhere opposite to
the framing of the band (`Skein.pos_of_angleFrame_eq`), so that the two germs are joined by a
family of germs with constant cores (`Skein.KRel.framingHomotopic_of_not_opposite`).

## Main statements

* `Skein.exists_arcAngle_of_isTangleGerm`: the angle of a band with ends whose core lies over a
  strand of the face and which is vertical near its two ends.
* `Skein.exists_isTwistData_of_isCoreDiagram`: a tangle whose cores lie over a diagram has thin
  bands isotopic to those of angle bands over the diagram.
-/

open scoped Manifold ContDiff
open Set

universe u v t

noncomputable section

namespace Skein

open Surface Surface.IdealTriangulation KRel

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  {lam : Surface.IdealTriangulation S F E} {n m : ℕ}

/-! ### A band with ends -/

/-- **The angle of a band with ends.**  Let the band `a j` of a germ of a tangle have its core
over the regular strand `γ` of the face `f`, at the smooth heights `η`, and let it be vertical
near its two ends.  Then there is a smooth angle, `0` near the time `0` and a whole number of
full turns near the time `1`, such that the framing of the angle band over `γ` with the heights
`η` and this angle is nowhere opposite to the framing of `a j`: whenever the transversal
derivative of the angle band on the core is a combination of the two partial derivatives of
`a j`, the coefficient of the transversal one is positive. -/
theorem exists_arcAngle_of_isTangleGerm [Subsingleton F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) (j : Fin m) (f : F)
    {γ : ℝ → Fin 3 → ℝ} (hγ : IsFaceStrand lam.side f γ) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hcore : ∀ τ ∈ Icc (0 : ℝ) 1, a j (τ, 0) = (lam.arcCurve f γ τ, η τ))
    (hvert : ∀ b : Bool, ∃ δ h₀ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧ ∀ τ ∈ Icc (0 : ℝ) 1,
      |τ - endParam b| ≤ δ → ∀ s, a j (τ, s) = (lam.arcCurve f γ τ, h₀ + ρ * bandClamp s)) :
    ∃ (φ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ φ ∧
      (∃ δ : ℝ, 0 < δ ∧ (∀ τ ≤ δ, φ τ = 0) ∧ ∀ τ, 1 - δ ≤ τ → φ τ = k * (2 * Real.pi)) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ α β : ℝ,
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (angleBand lam f γ η φ)
            (Icc (0 : ℝ) 1 ×ˢ univ) (τ, 0) (0, 1) =
          α • mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ)
              (τ, 0) (1, 0) +
            β • mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ)
              (τ, 0) (0, 1) → 0 < β := by
  obtain ⟨par, pl, hP, hpar⟩ :=
    h.exists_isTrianglePlane f (hside.comp (Prod.mk_right_injective f))
  obtain ⟨β, hβ, hβa⟩ := hg.exists_isBaryGerm hP
  -- the reading of the band in barycentric coordinates
  have hco : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, baryCo pl (a j (t, s)) = β j (t, s) := fun t ht s => by
    rw [hβa j t ht s, baryCo_baryUnco hP (hβ.mem j t ht s)]
  have hcoreβ : ∀ τ ∈ Icc (0 : ℝ) 1, (β j (τ, 0)).1 = γ τ := fun τ hτ => by
    rw [← hco τ hτ 0, hcore τ hτ, baryCo_arcCurve hP hpar (hγ.mem τ hτ)]
  have hzone : ∀ b : Bool, ∃ δ h₀ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧ ∀ τ ∈ Icc (0 : ℝ) 1,
      |τ - endParam b| ≤ δ → ∀ s, β j (τ, s) = (γ τ, h₀ + ρ * bandClamp s) := by
    intro b
    obtain ⟨δ, h₀, ρ, hδ, hρ, hv⟩ := hvert b
    refine ⟨δ, h₀, ρ, hδ, hρ, fun τ hτ hτδ s => ?_⟩
    rw [← hco τ hτ s, hv τ hτ hτδ s, baryCo_arcCurve hP hpar (hγ.mem τ hτ)]
  obtain ⟨φ, k, hφ, hends, hframe⟩ := hγ.exists_angle (hβ.contDiff j) hcoreβ
    (fun τ hτ s => idealTriangle_sum_three (hβ.mem j τ hτ s)) (hβ.injective_fderiv j) hzone
  refine ⟨φ, k, hφ, hends, fun τ hτ α β' hαβ => ?_⟩
  obtain ⟨a₀, r, hr, hfr⟩ := hframe τ hτ
  have hp : ((τ, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hτ, mem_univ _⟩
  exact pos_of_angleFrame_eq hP hpar hτ
    (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) _ hp)
    ((hg.contMDiffOn j _ hp).mdifferentiableWithinAt (by simp))
    ((contMDiffOn_angleBand h hside f hγ.contDiff hη hφ hγ.mem _ hp).mdifferentiableWithinAt
      (by simp))
    (hg.injective_mfderivWithin j τ hτ) ((hβ.contDiff j).differentiable (by simp) _)
    (fun p hp' => hco p.1 hp'.1 p.2) hγ.contDiff hγ.mem hη hφ (hcore τ hτ) hr hfr hαβ

/-! ### The theorem -/

variable {g : Fin n → F} {y : Fin n → ℝ → Fin 3 → ℝ} {f : Fin m → F}
  {x : Fin m → ℝ → Fin 3 → ℝ}

/-- **A tangle over a diagram has thin bands isotopic to angle bands.**  Let `lam` be a smooth
ideal triangulation with one face and three boundary sides, and let the parametrisation
`(c, a)` of a stated tangle have its cores over the diagram of the closed curves `y i` and the
arcs `x j`.  Then there are heights and angles which are twist data over the diagram, such
that the thin bands of the tangle, its bands with ends being clamped, are isotopic to the thin
bands of the angle bands over the diagram with these heights and angles. -/
theorem exists_isTwistData_of_isCoreDiagram [Subsingleton F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hca : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a)
    (hd : IsTangleDiagram lam g y f x) (hcore : IsCoreDiagram lam g y f x c a) :
    ∃ (ηc φc : Fin n → ℝ → ℝ) (ηa φa : Fin m → ℝ → ℝ) (kc : Fin n → ℤ) (ka : Fin m → ℤ),
      IsTwistData lam g y f x ηc ηa φc φa kc ka ∧
      KRel.ThinIsotopic (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ c (loopAngleBands lam g y ηc φc)
        (KRel.clampArc a) (arcAngleBands lam f x ηa φa) := by
  have := lam.t2Space
  have hg₀ := hca.isTangleGerm_clampArc
  obtain ⟨ηc, ηa, hηc, hηc1, hηa, hc, ha⟩ := hcore.exists_coreHeights hca
  have ha' : ∀ j, ∀ τ ∈ Icc (0 : ℝ) 1,
      clampArc a j (τ, 0) = (lam.arcCurve (f j) (x j) τ, ηa j τ) := fun j τ hτ => by
    rw [clampArc_apply, bandClamp_zero]
    exact ha j τ hτ
  have hvert : ∀ (j : Fin m) (b : Bool), ∃ δ h₀ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧ ∀ τ ∈ Icc (0 : ℝ) 1,
      |τ - endParam b| ≤ δ → ∀ s,
        clampArc a j (τ, s) = (lam.arcCurve (f j) (x j) τ, h₀ + ρ * bandClamp s) := by
    intro j b
    obtain ⟨δ, h₀, ρ, hδ, hρ, hv⟩ := hcore.vertical_ends j b
    refine ⟨δ, h₀, ρ, hδ, hρ, fun τ hτ hτδ s => ?_⟩
    rw [clampArc_apply]
    exact hv τ hτ hτδ _ (abs_le.1 (abs_bandClamp_le s))
  choose φc kc hφc hφc1 hposc using fun i =>
    exists_loopAngle_of_isBandGerm h hside hg₀.closed i (g i) (hd.isFaceLoop i) (hηc i) (hc i)
  choose φa ka hφa hφa1 hposa using fun j =>
    exists_arcAngle_of_isTangleGerm h hside hg₀ j (f j) (hd.isFaceStrand j) (hηa j) (ha' j)
      (hvert j)
  have hT : IsTwistData lam g y f x ηc ηa φc φa kc ka :=
    IsTwistData.of_isTangleGerm h hside hd hg₀ hc ha' hηc hηc1 hηa hφc hφc1 hφa hφa1
  have hsame : SameCores c (loopAngleBands lam g y ηc φc) (clampArc a)
      (arcAngleBands lam f x ηa φa) := by
    rintro (i | j) s hs
    · exact (hc i s).trans (angleBand_core lam (g i) (y i) (ηc i) (φc i) s).symm
    · exact (ha' j s hs).trans (angleBand_core lam (f j) (x j) (ηa j) (φa j) s).symm
  exact ⟨ηc, φc, ηa, φa, kc, ka, hT,
    (framingHomotopic_of_not_opposite hg₀ hT.isTangleGerm hsame hposc hposa).thinIsotopic⟩

end Skein
