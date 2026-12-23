/-
The maps into the model family, and limits of isomorphisms between its curves near the origin.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.IsoLimit
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Curve

/-!
# Limits near the origin of the model family

Near the origin the model curves are nearly within `C` by one family of maps, for every radius and
bound.  So these maps are eventually injective on compact sets of smooth points, and isomorphisms
between model curves whose parameters tend to the origin have limits along subsequences.

## Main results

* `CoverDiscs.eventually_isNearlyWithinBy_curveFamily`
* `CoverDiscs.eventually_injOn_curveFamily`, `CoverDiscs.exists_tendsToIso_curveFamily`
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {C : StableNodalCurve g n}

namespace CoverDiscs

variable (F : CoverDiscs C) (hN : ∃ f P r, F.Normalises f P r)
  {H : ∀ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8), C.carrier → F.Carrier w hw}
  (hH : ∀ r, 0 < r → r ≤ 1 / 2 → ∀ ε > (0 : ℝ), ∀ᶠ w in 𝓝 0, ∀ (hw : ‖w‖ < 1 / 8)
    (D : StableNodalCurve g n) (e : F.Carrier w hw ≃ₜ D.carrier)
    (ι : Fin D.nodes ≃ F.keptNode w), F.IsModelCurve w hw D e ι →
      IsNearlyWithinBy F.isModelCurve_base.modelCoord r ε D fun x => e (H w hw x))

include hH

/-- Near the origin the curves of the model family are nearly within `C` outside every radius, up
to every bound. -/
theorem eventually_isNearlyWithinBy_curveFamily {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 (0 : Fin F.paramDim → ℂ), IsNearlyWithinBy F.isModelCurve_base.modelCoord r ε
      (F.curveFamily hN a) (H (F.familyParam a) (F.norm_familyParam_lt a)) := by
  have hsmall : Tendsto F.familyParam (𝓝 0) (𝓝 0) :=
    (F.paramEquiv.continuous.tendsto' 0 0 (map_zero _)).congr'
      (F.eventually_familyParam.mono fun a ha => ha.symm)
  filter_upwards [hsmall.eventually
    (hH (min r (1 / 2)) (lt_min hr.1 one_half_pos) (min_le_right _ _) ε hε)] with a ha
  have h : IsNearlyWithinBy F.isModelCurve_base.modelCoord (min r (1 / 2)) ε
      (F.curveFamily hN a) (H (F.familyParam a) (F.norm_familyParam_lt a)) :=
    ha (F.norm_familyParam_lt a) (F.curveFamily hN a) (Homeomorph.refl _)
      (F.keptEquiv (F.familyParam a)) (isModelCurve_curve hN _)
  exact h.of_le F.isModelCurve_base.isCoordinateSystem_modelCoord (lt_min hr.1 one_half_pos)
    (min_le_left _ _) hr.2

include hN in
/-- The maps into the curves of the model family are eventually injective on a compact set of
smooth points. -/
theorem eventually_injOn_curveFamily {K : Set C.carrier} (hK : IsCompact K)
    (hKs : Disjoint K (C.branchSet ∪ range C.mark)) :
    ∀ᶠ a in 𝓝 (0 : Fin F.paramDim → ℂ),
      InjOn (H (F.familyParam a) (F.norm_familyParam_lt a)) K :=
  Moduli.eventually_injOn F.isModelCurve_base.isCoordinateSystem_modelCoord
    (fun _ hr _ hε => F.eventually_isNearlyWithinBy_curveFamily hN hH hr hε) hK hKs

/-- **Limits of isomorphisms near the origin.**  Isomorphisms between curves of the model family
with parameters tending to the origin tend, along a subsequence, to an automorphism of `C`. -/
theorem exists_tendsToIso_curveFamily (p p' : ℕ → Fin F.paramDim → ℂ)
    (e : ∀ k, RiemannSurface.Biholomorph (F.curveFamily hN (p k)).carrier
      (F.curveFamily hN (p' k)).carrier)
    (hp : Tendsto p atTop (𝓝 0)) (hp' : Tendsto p' atTop (𝓝 0))
    (he : ∀ k, IsNodalIso (F.curveFamily hN (p k)) (F.curveFamily hN (p' k)) (e k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ γ ∈ automorphisms C,
      TendsToIso atTop (D := F.curveFamily hN)
        (fun a => H (F.familyParam a) (F.norm_familyParam_lt a)) (p := p ∘ φ) (p' := p' ∘ φ)
        (fun k => ⇑(e (φ k)).toEquiv) ⇑γ :=
  exists_subseq_tendsToIso F.isModelCurve_base.isCoordinateSystem_modelCoord
    (fun _ hr _ hε => F.eventually_isNearlyWithinBy_curveFamily hN hH hr hε) p p' e hp hp' he

end CoverDiscs

end StableMappingClass.Moduli
