/-
Diffeomorphisms which carry coloured banded points onto each other or preserve them.
-/
import Canon.Lemmas.WRT.PointStateSpace.Relabel

/-!
# Diffeomorphisms and coloured banded points

Officially a diffeomorphism of a surface preserves coloured banded points when it carries their
intervals onto each other, with the colours and the directions. In the proofs it carries one
collection of banded points onto another, and the parametrisations of the intervals are kept too.
So it preserves banded points exactly when it carries them onto the same points with other
parametrisations of their intervals, and it carries them onto themselves exactly when it preserves
them and their parametrisations.

## Main definitions

* `CarriedBandedPoints.IsReparametrized P Q`: the banded points `P` and `Q` are the same up to the
  parametrisations of the intervals, which keep the directions.
* `CarriedBandedPoints.pushBandedPoints P f`: the image of banded points under a diffeomorphism.

## Main results

* `CarriedBandedPoints.isPreserved_iff_exists_isCarried`, `CarriedBandedPoints.isCarried_self_iff`:
  the two notions.
-/

open scoped Manifold ContDiff
open Set WRT

noncomputable section

namespace Published3.Links.CarriedBandedPoints

variable {S : BordismB.ExtendedSurface}

/-- Two collections of coloured banded points are the same up to numbering and to the
parametrisations of the intervals, which keep the directions. -/
def IsReparametrized (P Q : BandedPoints S) : Prop :=
  ∃ σ : Fin P.count ≃ Fin Q.count, (∀ i, Q.colour (σ i) = P.colour i) ∧
    ∀ i, P.interval i '' Icc (-1) 1 = Q.interval (σ i) '' Icc (-1) 1 ∧
      P.interval i (-1) = Q.interval (σ i) (-1)

/-- The image of coloured banded points under a diffeomorphism of the surface. -/
def pushBandedPoints (P : BandedPoints S)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) : BandedPoints S where
  count := P.count
  interval i t := f (P.interval i t)
  colour := P.colour
  contMDiffOn_interval i := f.contMDiff.comp_contMDiffOn (P.contMDiffOn_interval i)
  mfderivWithin_interval_ne_zero i t ht h0 := by
    refine P.mfderivWithin_interval_ne_zero i t ht (ContinuousLinearMap.ext fun v => ?_)
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) t :=
      (uniqueDiffOn_Icc (by norm_num) t ht).uniqueMDiffWithinAt
    have h := mfderiv_comp_mfderivWithin t (f.mdifferentiable (by simp) (P.interval i t))
      (((P.contMDiffOn_interval i).mdifferentiableOn (by simp)) t ht) hu
    exact (f.mfderivToContinuousLinearEquiv (by simp) (P.interval i t)).injective
      ((congrArg (fun A => A v) (h.symm.trans h0)).trans (map_zero _).symm)
  interval_injective i j t ht s hs h := P.interval_injective i j t ht s hs (f.injective h)

/-- **Preserved banded points.** A diffeomorphism officially preserves coloured banded points
exactly when it carries them, in the sense of the proofs, onto the same points with other
parametrisations of their intervals. -/
theorem isPreserved_iff_exists_isCarried (P : BandedPoints S)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) :
    P.IsPreserved f ↔ ∃ Q, P.IsCarried Q f ∧ IsReparametrized Q P := by
  constructor
  · rintro ⟨σ, hσ, h⟩
    refine ⟨pushBandedPoints P f, ⟨Equiv.refl _, fun _ => rfl, fun _ _ _ => rfl⟩, σ, hσ,
      fun i => ⟨?_, (h i).2⟩⟩
    exact (image_image f (P.interval i) _).symm.trans (h i).1
  · rintro ⟨Q, ⟨σ, hσ, h⟩, τ, hτ, h'⟩
    refine ⟨σ.trans τ, fun i => (hτ _).trans (hσ i), fun i => ⟨?_, ?_⟩⟩
    · rw [image_image]
      exact (image_congr (h i)).trans (h' (σ i)).1
    · exact (h i (-1) (by norm_num)).trans (h' (σ i)).2

/-- **Banded points carried onto themselves.** A diffeomorphism carries coloured banded points onto
themselves, in the sense of the proofs, exactly when it officially preserves them and keeps the
parametrisation of every interval. -/
theorem isCarried_self_iff (P : BandedPoints S)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) :
    P.IsCarried P f ↔ P.IsPreserved f ∧ ∀ i j,
      f '' (P.interval i '' Icc (-1) 1) = P.interval j '' Icc (-1) 1 →
        ∀ t ∈ Icc (-1 : ℝ) 1, f (P.interval i t) = P.interval j t := by
  refine ⟨fun h => ⟨h.isPreserved, fun i j hij t ht => ?_⟩, fun ⟨⟨σ, hσ, h⟩, hp⟩ =>
    ⟨σ, hσ, fun i => hp i (σ i) (h i).1⟩⟩
  obtain ⟨σ, -, h⟩ := h
  have hmem : f (P.interval i t) ∈ P.interval j '' Icc (-1) 1 :=
    hij ▸ mem_image_of_mem _ ⟨t, ht, rfl⟩
  obtain ⟨s, hs, e⟩ := hmem
  rw [h i t ht] at e ⊢
  obtain ⟨rfl, -⟩ := P.interval_injective j (σ i) s hs t ht e
  rfl

end Published3.Links.CarriedBandedPoints

end
