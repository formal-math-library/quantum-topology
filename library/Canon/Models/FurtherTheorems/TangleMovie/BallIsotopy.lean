/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.Cobordism.FamilyInverse
import Canon.Models.FurtherTheorems.TangleMovie.BallEnds
import Canon.Topology.Knot.KhovanovRozansky.Cobordism.Sanity

/-!
# Isotopic tangle cobordisms of a box are isotopic in the ball

The diffeomorphism of the box into the ball takes an isotopy of tangle cobordisms relative to the
boundary to an isotopy of their images.

## Main results

* `FurtherTheorems.TangleMovieBall.isIsotopic_ballCobordism`: isotopic cobordisms have isotopic images.
-/

open Set Filter Topology KhovanovRozansky KhovanovRozansky.IsotopyCalculus FurtherTheorems.TangleMovie
  Knot
open KhovanovRozansky.CobordismSanity (uniqueDiffOn_cylinder)
open FurtherTheorems.TangleCobordism (EndsAgree)
open scoped ContDiff Manifold

namespace FurtherTheorems.TangleMovieBall

/-- Pushing forward an exterior product of two vectors. -/
theorem push_bivector (L : (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] (((ℝ × ℝ) × ℝ) × ℝ))
    (u v : ((ℝ × ℝ) × ℝ) × ℝ) : push L (bivector u v) = bivector (L u) (L v) := by
  funext i j
  simp only [push, bivector, coords_map L u, coords_map L v, Fin.sum_univ_four]
  ring

/-- A diffeomorphism takes the unit bivector of a parametrization to a positive multiple of that of
the image. -/
theorem exists_chartBivector_comp {M : Set (((ℝ × ℝ) × ℝ) × ℝ)}
    {c : ((ℝ × ℝ) × ℝ) × ℝ → ((((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ) × ((((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ)}
    {M' : Set (((ℝ × ℝ) × ℝ) × ℝ)}
    {c' : ((ℝ × ℝ) × ℝ) × ℝ → ((((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ) × ((((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ)}
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ((ℝ × ℝ) × ℝ) × ℝ} {q : ℝ × ℝ}
    {h : ((ℝ × ℝ) × ℝ) × ℝ → ((ℝ × ℝ) × ℝ) × ℝ} (hh : DifferentiableAt ℝ h (φ q))
    (hφ : IsPositiveChart M c V φ) (hφ' : IsPositiveChart M' c' V (h ∘ φ)) (hq : q ∈ V) :
    ∃ r > 0, tangentBivector M' c' (h (φ q)) =
      fun i j => r * push (fderiv ℝ h (φ q)) (tangentBivector M c (φ q)) i j := by
  have h1 : fderiv ℝ (h ∘ φ) q = (fderiv ℝ h (φ q)).comp (fderiv ℝ φ q) :=
    fderiv_comp q hh (hφ.differentiableAt hq)
  obtain ⟨s, hs, h2⟩ : ∃ s : ℝ, 0 < s ∧ tangentBivector M c (φ q) =
      s • bivector (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) := by
    rw [tangentBivector_eq hφ hq]
    exact ⟨_, Real.sqrt_pos.2 (div_pos two_pos (size_pos (hφ.wedge_pos hq))), rfl⟩
  obtain ⟨s', hs', h3⟩ : ∃ s' : ℝ, 0 < s' ∧ tangentBivector M' c' ((h ∘ φ) q) =
      s' • bivector (fderiv ℝ (h ∘ φ) q (1, 0)) (fderiv ℝ (h ∘ φ) q (0, 1)) := by
    rw [tangentBivector_eq hφ' hq]
    exact ⟨_, Real.sqrt_pos.2 (div_pos two_pos (size_pos (hφ'.wedge_pos hq))), rfl⟩
  refine ⟨s' / s, div_pos hs' hs, ?_⟩
  refine h3.trans ?_
  rw [h2, h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← push_bivector]
  funext i j
  have h4 : push (fderiv ℝ h (φ q)) (s • bivector (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1))) i j =
      s * push (fderiv ℝ h (φ q)) (bivector (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1))) i j :=
    congrFun₂ (push_smul _ _ _) i j
  rw [h4, ← mul_assoc, div_mul_cancel₀ _ hs.ne', Pi.smul_apply, Pi.smul_apply, smul_eq_mul]

/-- The derivatives of a smooth family of maps are continuous on the solid cylinder. -/
theorem continuousOn_fderivWithin {G : ℝ → ((ℝ × ℝ) × ℝ) × ℝ → ((ℝ × ℝ) × ℝ) × ℝ}
    (hG : ContDiff ℝ ∞ fun p : ℝ × (((ℝ × ℝ) × ℝ) × ℝ) => G p.1 p.2) :
    ContinuousOn (fun q : unitInterval × (((ℝ × ℝ) × ℝ) × ℝ) =>
      fderivWithin ℝ (G q.1) (unitBall ×ˢ Icc 0 1) q.2) (univ ×ˢ (unitBall ×ˢ Icc 0 1)) := by
  have h1 : ContDiff ℝ 0 fun p : ℝ × (((ℝ × ℝ) × ℝ) × ℝ) => fderiv ℝ (G p.1) p.2 :=
    ContDiff.fderiv (f := fun p : ℝ × (((ℝ × ℝ) × ℝ) × ℝ) => G p.1)
      (hG.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd (by simp)
  have h2 : Continuous fun q : unitInterval × (((ℝ × ℝ) × ℝ) × ℝ) => fderiv ℝ (G q.1) q.2 :=
    h1.continuous.comp (f := fun q : unitInterval × (((ℝ × ℝ) × ℝ) × ℝ) => ((q.1 : ℝ), q.2))
      (by fun_prop)
  refine h2.continuousOn.congr fun q hq => fderivWithin_eq_fderiv (uniqueDiffOn_cylinder _ hq.2) ?_
  exact (hG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) q.2

variable {k l k' l' : ℕ} {T₀ : TangleB k l} {T₁ : TangleB k' l'}
  {S S' : TangleMovie.TangleCobordism T₀ T₁} {a b : Fin k' ≃ Fin k}

/-- A bijection that fixes all points outside the open box at the times between `0` and `1` takes
the surface of a cobordism to that of another if it takes the prolonged surface to the prolonged
one. -/
theorem image_surface {ψ : (ℝ × ℝ × ℝ) × ℝ ≃ (ℝ × ℝ × ℝ) × ℝ}
    (hψ : ∀ p ∉ TangleB.openBox T₀.width T₀.height ×ˢ Ioo 0 1, ψ p = p)
    (h : ψ '' S.carrier = S'.carrier) : ψ '' S.surface = S'.surface := by
  have hB : TangleB.openBox T₀.width T₀.height ×ˢ Ioo (0 : ℝ) 1 ⊆
      closure (TangleB.openBox T₀.width T₀.height) ×ˢ Icc 0 1 :=
    prod_mono subset_closure Ioo_subset_Icc_self
  have h1 : ψ '' (closure (TangleB.openBox T₀.width T₀.height) ×ˢ Icc 0 1) =
      closure (TangleB.openBox T₀.width T₀.height) ×ˢ Icc 0 1 :=
    (mapsTo_of_fixes ψ hB hψ).image_subset.antisymm fun p hp =>
      ⟨ψ.symm p, mapsTo_of_fixes ψ.symm hB (symm_fixes ψ hψ) hp, ψ.apply_symm_apply p⟩
  rw [TangleMovie.TangleCobordism.surface, image_inter ψ.injective, h, h1]
  rfl

/-- A point of space at a time lies in the open ball at a time between `0` and `1` if its preimage
lies in the open box. -/
theorem timeMap_mem {p : (ℝ × ℝ × ℝ) × ℝ}
    (hp : p ∈ TangleB.openBox T₀.width T₀.height ×ˢ Ioo (0 : ℝ) 1) :
    timeMap T₀ p ∈ interior unitBall ×ˢ Ioo (0 : ℝ) 1 := by
  refine ⟨not_not.1 fun h => ?_, hp.2⟩
  obtain ⟨e, he⟩ := (ballMap_mem (subset_closure hp.1)).2.1 h
  exact endPoint_notMem e (he ▸ hp.1)

/-- Isotopic cobordisms between tangles of a box have isotopic images in the ball. -/
theorem isIsotopic_ballCobordism (h : S.IsotopicB S') (he : EndsAgree T₀ T₁ a b) :
    (ballCobordism S he).IsIsotopic (ballCobordism S' he) := by
  obtain ⟨ψ, hψ, h0, hfix, himg, hch⟩ := h
  have hG : ContDiff ℝ ∞ fun p : ℝ × (((ℝ × ℝ) × ℝ) × ℝ) =>
      timeMap T₀ (ψ p.1 ((timeMap T₀).symm p.2)) :=
    contDiff_timeMap.comp (hψ.comp (contDiff_fst.prodMk (contDiff_timeMap_symm.comp contDiff_snd)))
  have hG' : ContDiff ℝ ∞ fun p : ℝ × (((ℝ × ℝ) × ℝ) × ℝ) =>
      timeMap T₀ ((ψ p.1).symm ((timeMap T₀).symm p.2)) :=
    contDiff_timeMap.comp ((contDiff_symm_family ψ hψ).comp
      (contDiff_fst.prodMk (contDiff_timeMap_symm.comp contDiff_snd)))
  have hG1 : ∀ u : ℝ, ContDiff ℝ ∞ fun q => timeMap T₀ (ψ u ((timeMap T₀).symm q)) := fun u =>
    hG.comp (contDiff_const.prodMk contDiff_id)
  have hG1' : ∀ u : ℝ, ContDiff ℝ ∞ fun q => timeMap T₀ ((ψ u).symm ((timeMap T₀).symm q)) :=
    fun u => hG'.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun u => (timeMap T₀).symm.trans ((ψ u).toHomeomorph.trans (timeMap T₀)),
    hG.continuous.comp (f := fun q : unitInterval × (((ℝ × ℝ) × ℝ) × ℝ) => ((q.1 : ℝ), q.2))
      (by fun_prop), fun u => ⟨((hG1 u).of_le (by simp)).contDiffOn,
        ((hG1' u).of_le (by simp)).contDiffOn⟩,
    ⟨continuousOn_fderivWithin (G := fun u q => timeMap T₀ (ψ u ((timeMap T₀).symm q))) hG,
      continuousOn_fderivWithin
        (G := fun u q => timeMap T₀ ((ψ u).symm ((timeMap T₀).symm q))) hG'⟩,
    fun q => ?_, fun u q hq => ?_, ?_, ?_⟩
  · exact (congrArg (timeMap T₀) (h0 _)).trans ((timeMap T₀).apply_symm_apply q)
  · refine (congrArg (timeMap T₀) (hfix u _ fun hp => hq ?_)).trans
      ((timeMap T₀).apply_symm_apply q)
    exact (timeMap T₀).apply_symm_apply q ▸ timeMap_mem hp
  · show (fun q => timeMap T₀ (ψ 1 ((timeMap T₀).symm q))) '' (timeMap T₀ '' S.surface) =
      timeMap T₀ '' S'.surface
    rw [← image_surface (ψ := (ψ 1).toEquiv) (hfix 1) himg, image_image, image_image]
    simp
  · rintro ⟨_, p, hp, rfl⟩ ⟨q', hq'⟩ rfl
    obtain ⟨V, φ, hφ, x, hx, rfl⟩ := S.exists_chart' p hp.1
    have h1 : (fun q => timeMap T₀ (ψ 1 ((timeMap T₀).symm q))) ∘ (timeMap T₀ ∘ φ) =
        timeMap T₀ ∘ (ψ 1 ∘ φ) := by
      funext x
      simp
    obtain ⟨r, hr, h2⟩ := exists_chartBivector_comp (hG1 1 |>.differentiable (by simp) _)
      (isPositiveChart_image contDiff_timeMap contDiff_timeMap_symm hφ)
      (h1 ▸ isPositiveChart_image contDiff_timeMap contDiff_timeMap_symm (hch V φ hφ)) hx
    refine ⟨r, hr, h2.trans ?_⟩
    have h3 := fderivWithin_eq_fderiv
      (uniqueDiffOn_cylinder _ ((ballCobordism S he).subset ⟨_, hp, rfl⟩))
      (hG1 1 |>.differentiable (by simp) (timeMap T₀ (φ x)))
    have h4 := congrArg (fun L i j => r * push L (tangentBivector (timeMap T₀ '' S.carrier)
      (pushCoframe (timeMap T₀) S.coframe) (timeMap T₀ (φ x))) i j) h3
    exact h4.symm

end FurtherTheorems.TangleMovieBall
