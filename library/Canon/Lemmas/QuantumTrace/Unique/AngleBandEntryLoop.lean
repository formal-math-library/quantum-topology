/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.AngleBandGerm
import Canon.Lemmas.QuantumTrace.Unique.AngleReadingLoop

/-!
# The angle of a closed band over a closed curve of a diagram

A closed band of a germ of a tangle of a smooth triangulated surface with one face whose core
lies over a regular closed curve of the open triangle is compared with the bands over this
curve whose transversals make a prescribed angle with the vertical (`Skein.angleBand`).  Read
in the barycentric coordinates of the face, the band has a transversal derivative along its
core which is independent of the velocity of the core; its direction in the plane spanned by
the vertical and the quarter turn of the velocity of the curve has a smooth angle with a whole
number of full turns (`Skein.IsFaceLoop.exists_angle`).  The angle band with this angle is
nowhere opposite to the given band along the common core.

## Main statement

* `Skein.exists_loopAngle_of_isBandGerm`: the angle of a closed band over a closed curve, with
  the hypothesis of `Skein.KRel.framingHomotopic_of_not_opposite` along the core.
-/

open scoped Manifold ContDiff
open Set

universe u v t

noncomputable section

namespace Skein

open Surface Surface.IdealTriangulation KRel

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  {lam : Surface.IdealTriangulation S F E} {n : ℕ}

/-- **The angle of a closed band over a closed curve.**  Let the core of the closed band `c i`
of a germ of bands of a smooth triangulated surface with one face and three boundary sides lie
over the regular closed curve `γ` of the open triangle, at the heights `η`.  Then there is a
smooth angle with a whole number of full turns such that the transversal derivative of the
angle band over `γ` with the heights `η` and this angle is, all along the core, a combination
of the two partial derivatives of `c i` only with a positive coefficient of the transversal
one: the two bands are nowhere opposite framings of the core. -/
theorem exists_loopAngle_of_isBandGerm [Subsingleton F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    {c : Fin n → ℝ × ℝ → S × ℝ} (hc : IsBandGerm ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c) (i : Fin n) (f : F)
    {γ : ℝ → Fin 3 → ℝ} (hγ : IsFaceLoop γ) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hcore : ∀ τ, c i (τ, 0) = (lam.arcCurve f γ τ, η τ)) :
    ∃ (φ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ φ ∧ (∀ τ, φ (τ + 1) = φ τ + k * (2 * Real.pi)) ∧
      ∀ τ α β : ℝ,
        mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (angleBand lam f γ η φ) (τ, 0) (0, 1) =
          α • mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (c i) (τ, 0) (1, 0) +
            β • mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (c i) (τ, 0) (0, 1) → 0 < β := by
  obtain ⟨par, pl, hP, hpar⟩ :=
    h.exists_isTrianglePlane f (hside.comp (Prod.mk_right_injective f))
  -- the band read in barycentric coordinates
  have hR : ContDiff ℝ ∞ (baryCo pl ∘ c i) :=
    contMDiff_iff_contDiff.1 ((contMDiff_baryCo hP).comp (hc.1 i))
  have hRcore : ∀ τ, (baryCo pl ∘ c i) (τ, 0) = (γ τ, η τ) := fun τ => by
    show baryCo pl (c i (τ, 0)) = _
    rw [hcore, baryCo_arcCurve hP hpar (hγ.mem τ)]
  have hRsum : ∀ p, ((baryCo pl ∘ c i) p).1 0 + ((baryCo pl ∘ c i) p).1 1 +
      ((baryCo pl ∘ c i) p).1 2 = 1 := fun p => by
    have h1 := (baryCo_fst_mem hP (c i p)).1.2
    rwa [Fin.sum_univ_three] at h1
  have hu : ∀ τ : ℝ, UniqueDiffWithinAt ℝ (univ : Set (ℝ × ℝ)) (τ, 0) := fun τ =>
    uniqueDiffWithinAt_univ
  have hbd : ∀ τ : ℝ, MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (c i) univ
      (τ, 0) := fun τ => ((hc.1 i _).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  have hinj : ∀ τ : ℝ, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (c i) univ (τ, 0)) := fun τ => by
    rw [mfderivWithin_univ]
    exact hc.2.2.1 i τ
  have hRinj : ∀ τ, Function.Injective (fderiv ℝ (baryCo pl ∘ c i) (τ, 0)) := fun τ => by
    have h1 := injective_fderivWithin_baryCo_comp hP (hbd τ) (hu τ) (hinj τ)
    rwa [fderivWithin_univ] at h1
  -- the angle of the transversal, and the frame equation
  obtain ⟨φ, k, hφ, hφ1, hfr⟩ := hγ.exists_angle hR
    (fun τ s => by
      show baryCo pl (c i (τ + 1, s)) = baryCo pl (c i (τ, s))
      rw [hc.2.1 i τ s])
    (fun τ => by rw [hRcore]) hRsum hRinj
  refine ⟨φ, k, hφ, hφ1, fun τ α β' hαβ => ?_⟩
  obtain ⟨a₀, r, hr, hfr⟩ := hfr τ
  have hb' : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (angleBand lam f γ η φ) univ (τ, 0) := by
    have h1 := contMDiffOn_angleBand h hside f hγ.contDiff hη hφ (D := univ)
      fun τ _ => hγ.mem τ
    rw [univ_prod_univ] at h1
    exact (h1 _ (mem_univ _)).mdifferentiableWithinAt (by simp)
  refine pos_of_mfderivWithin_eq_of_baryCo (a₀ := a₀) hP (hbd τ) hb' (hu τ)
    ((angleBand_core lam f γ η φ τ).trans (hcore τ).symm) (hinj τ) hr ?_
    (by simp only [mfderivWithin_univ]; exact hαβ)
  have hfun : baryCo pl ∘ angleBand lam f γ η φ =
      fun p : ℝ × ℝ => (angleShadow γ φ p, η p.1 + p.2 * Real.cos (φ p.1)) :=
    funext fun p => baryCo_angleBand hP hpar η φ (hγ.mem p.1)
  rw [hfun, fderivWithin_univ, fderivWithin_univ, fderiv_angleBary_core_snd hγ.contDiff hη hφ τ]
  exact hfr

end Skein
