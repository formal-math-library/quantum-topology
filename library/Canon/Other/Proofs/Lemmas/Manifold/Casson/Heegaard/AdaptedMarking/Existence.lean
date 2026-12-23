import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AdaptedMarking.HandleEmbedding
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AdaptedMarking.TorusSurface
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.EulerChar
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SurfaceType

/-!
# Fitting generators for every punctured torus

Every punctured torus embedded as an open set in a closed oriented surface of positive genus has
fitting standard generators, in particular with pairs of crossing loops of the sign of the torus.

Route: a homeomorphism with the standard surface carries the torus, up to a reflection, to the
punctured torus of the first handle, and the standard generators are carried back.

## Main results

* `Canon.CassonHeegaard.hasTorusGenerators_of_isOpenEmbedding`
-/

noncomputable section

open Set Function Topology

namespace Canon.CassonHeegaard

open HandlebodyProfile

/-- An open punctured torus in a surface of positive genus has fitting standard generators. -/
theorem hasTorusGenerators_of_isOpenEmbedding {S : Type*} [TopologicalSpace S] {g : ℕ}
    (f : S ≃ₜ Surface g) (hg : 0 < g) {e : Circle × Circle → S}
    (he : IsOpenEmbedding fun z : (punctureᶜ : Set (Circle × Circle)) => e z) :
    HasTorusGenerators g e := by
  obtain ⟨ι, hι, hgen⟩ := exists_handleEmbedding hg
  have hS := StandardSurface.isSurfaceOfType g
  have := hS.compactSpace
  have := hS.connectedSpace
  have := hS.orientable.1.t2Space
  have h1 : ({1}ᶜ : Set (Circle × Circle)) ⊇ punctureᶜ := compl_subset_compl.2
    (singleton_subset_iff.2 ⟨0, by norm_num, by simp [Prod.ext_iff]⟩)
  have hι' : IsOpenEmbedding fun z : (punctureᶜ : Set (Circle × Circle)) => ι z :=
    hι.comp (IsOpenEmbedding.inclusion h1
      ((puncture_eq ▸ isClosed_image_closedBall 1).isOpen_compl.preimage continuous_subtype_val))
  obtain ⟨h, hh⟩ := exists_homeomorph_eqOn_outerTorus (e := f ∘ e)
    (f.isOpenEmbedding.comp he) hι' hS.orientable manifoldInterior_eq_univ_of_chartedSpace
    (StandardSurface.hasEulerChar_surface g)
  rcases hh with hh | hh
  · exact hgen.comp_homeomorph (h.trans f.symm) fun z hz =>
      (f.symm_apply_apply (e z)).symm.trans (congrArg f.symm (hh z hz))
  · exact (hgen.reflect hι).comp_homeomorph (h.trans f.symm) fun z hz =>
      (f.symm_apply_apply (e z)).symm.trans (congrArg f.symm (hh z hz))

end Canon.CassonHeegaard

end
