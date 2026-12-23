/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.TrivialKnot
import Canon.Lemmas.Skein.Wall.Spectator

/-!
# A trivial loop beside a tangle as a standing cylinder

A stated tangle `T'` which is the union of a stated tangle `T` with the flat annulus of an
oriented coordinate ball that `T` does not meet is isotopic to the tangle of a parametrisation of
`T` together with the standing cylinder over the circle of radius `3/2` of the ball: the annulus
is tilted, inside the ball, through the bands `φ ∘ tiltedBand α`, `0 ≤ α ≤ π / 2`.

## Main statements

* `Skein.Bigon.exists_param_loop_standing`: the parametrisation and the isotopy.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

namespace Bigon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **A union with a trivial loop in a given ball.**  Let the stated tangle `T` miss the oriented
coordinate ball `φ`, and let `T'` be its union with the flat annulus of the ball, with the same
ends.  Then `T` has a parametrisation `(c, a)` with states `σ`, and `T'` is isotopic to the
stated tangle of this parametrisation together with the standing cylinder
`φ ∘ tiltedBand (π / 2)` over the circle of radius `3/2` in the ball. -/
theorem exists_param_loop_standing {o : Manifold.Orientation I S}
    {T T' : StatedSurfaceTangle I S} {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hdisj : Disjoint (φ '' standardBall) T.1.1)
    (hT' : T'.1.1 = T.1.1 ∪ φ '' standardAnnulus) (he : T'.1.2 = T.1.2) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
      (σ : Fin m → Bool → ℤˣ) (hc : IsTangleParam I (I.boundary S) c a)
      (hc' : IsTangleParam I (I.boundary S)
        (Fin.append c fun _ : Fin 1 => φ ∘ tiltedBand (Real.pi / 2)) a),
      T = StatedTangle.ofParam hc σ ∧ T'.IsotopicB (StatedTangle.ofParam hc' σ) := by
  obtain ⟨n, m, c, a, σ, hpar, hB, hE⟩ := T.2
  -- the annulus, tilted by the angle `u π / 2`
  set ℓ : ℝ → Fin 1 → ℝ × ℝ → S × ℝ := fun u _ p => φ (tiltedBand (u * (Real.pi / 2)) p) with hℓ
  have hℓband : ∀ u, IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (ℓ u) := fun u =>
    SkeinModule.isBandFamily_comp_tiltedBand hφ _
  have hℓsub : ∀ u, bandSet (ℓ u) ⊆ φ '' standardBall := by
    rintro u _ ⟨-, s, t, ht, rfl⟩
    exact mem_image_of_mem φ (tiltedBand_mem_standardBall _ ht)
  have hℓs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × ℝ × ℝ => ℓ p.1 i p.2 := fun _ =>
    hφ.1.comp (ContDiff.contMDiff
      (f := fun p : ℝ × ℝ × ℝ => tiltedBand (p.1 * (Real.pi / 2)) p.2)
      (contDiff_tiltedBand.comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd)))
  have hparℓ : ∀ u, IsTangleParam I (I.boundary S) (Fin.append c (ℓ u)) a := fun u =>
    hpar.append_closed (hℓband u) ((hB ▸ hdisj.symm).mono_right (hℓsub u))
  have hℓ0 : ℓ 0 = fun _ p => φ (tiltedBand 0 p) := by
    funext i p
    show φ (tiltedBand (0 * (Real.pi / 2)) p) = φ (tiltedBand 0 p)
    rw [zero_mul]
  have hℓ1 : ℓ 1 = fun _ : Fin 1 => φ ∘ tiltedBand (Real.pi / 2) := by
    funext i p
    show φ (tiltedBand (1 * (Real.pi / 2)) p) = φ (tiltedBand (Real.pi / 2) p)
    rw [one_mul]
  have hc' : IsTangleParam I (I.boundary S)
      (Fin.append c fun _ : Fin 1 => φ ∘ tiltedBand (Real.pi / 2)) a := hℓ1 ▸ hparℓ 1
  refine ⟨n, m, c, a, σ, hpar, hc', Subtype.ext (Prod.ext hB hE), ?_⟩
  -- the tilt is an isotopy
  refine ⟨n + 1, m, fun u => Fin.append c (ℓ u), fun _ => a, σ,
    IsSmoothBandDeformation.append_closed (TangleStack.isSmoothBandDeformation_const hpar.1) hℓs,
    fun u _ => hparℓ u, Prod.ext ?_ (he.trans hE), ?_⟩
  · show T'.1.1 = bandSystemSet (Fin.append c (ℓ 0)) a
    rw [hT', bandSystemSet_append_closed, hB, hℓ0, ← bandSet_tiltedBand_zero]
    exact congrArg _ (bandSet_comp φ fun _ : Fin 1 => tiltedBand 0).symm
  · show (bandSystemSet (Fin.append c fun _ : Fin 1 => φ ∘ tiltedBand (Real.pi / 2)) a,
      bandEnds a σ) = (bandSystemSet (Fin.append c (ℓ 1)) a, bandEnds a σ)
    rw [hℓ1]

end Bigon

end Skein
