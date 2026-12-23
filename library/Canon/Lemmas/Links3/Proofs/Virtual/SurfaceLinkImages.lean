import Canon.Lemmas.Knot.OrientedSkeinTriple
import Canon.Lemmas.Links3.Proofs.Knot.Reparametrization
import Canon.Lemmas.Links3.Proofs.Virtual.ThickenedSurface
import Canon.Published3.Virtual.SurfaceLinkImage

/-!
# Images of links in thickened surfaces in the two parts of the library

A map `f` of surfaces carries a link in a thickened surface to another one by `f × id`, up to the
numbering and the parameters of the components.  `Canon.SurfaceLink.IsImageUnder` says this of links
in `S × (0, 1)` with components of period one, and `Published3.SurfaceLink.IsImageUnder` of their
official forms in `S × [0, 1]`.

`Canon.LinkInThickenedSurface.IsIsomorphicUnoriented` compares unoriented links up to
orientation-preserving diffeomorphisms of the surfaces and up to isotopy.  Officially an isotopy is
a separate move: the relation is `Published3.SurfaceLink.IsIsomorphicUnoriented` followed by an
isotopy.

## Main results

* `Published3.Links.ThickenedSurface.isImageUnder_official_iff`
* `Published3.Links.ThickenedSurface.isIsomorphicUnoriented_iff_exists`
-/

noncomputable section

open scoped Manifold ContDiff
open Real

namespace Published3.Links.ThickenedSurface

open Reparametrization

variable {L M : Canon.LinkInThickenedSurface}

/-- **Images of links.** For every map `f` of the surfaces, a link in a thickened surface is the
image of another one under `f × id` exactly when its official form is that of the other official
form. -/
theorem isImageUnder_official_iff (f : L.surface.carrier → M.surface.carrier) :
    SurfaceLink.IsImageUnder (official L) (official M) f ↔
      Canon.SurfaceLink.IsImageUnder f L.link M.link := by
  have h2π : (2 * π) ≠ 0 := by positivity
  constructor
  · rintro ⟨K, e, hK, hr⟩
    obtain ⟨σ, θ, hθ⟩ := hr.symm
    choose h hh _ using fun i => existsUnique_lift_eq (hθ i).1 (hθ i).2.1 (hθ i).2.2.1
    refine ⟨e.symm.trans σ, fun j => h (e.symm j), fun j t => ?_⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    have h1 := (hθ i).2.2.2 (2 * π * t)
    rw [hK, ← hh i, lift, inv_mul_cancel_left₀ h2π] at h1
    have h2 := official_link_apply (L := M) (σ i) ((h i).toFun t)
    have h3 := official_link_apply (L := L) (e i) t
    refine (congrArg (fun k => M.link.curve (σ k) ((h k).toFun t)) (e.symm_apply_apply i)).trans
      (Prod.ext (h2.1.symm.trans ?_) (Subtype.ext (h2.2.symm.trans ?_)))
    · exact (congrArg Prod.fst h1).symm.trans (congrArg f h3.1)
    · exact (congrArg (fun p => (p.2 : ℝ)) h1).symm.trans h3.2
  · rintro ⟨e, h, H⟩
    let K := reparametrizedLink (official M).link (fun i => lift (h (e.symm i)))
      (fun i => contDiff_lift _) (fun i => deriv_lift_pos _) fun i => lift_add_two_pi _
    have hr : (official M).link.IsReparametrization K :=
      ⟨1, fun i => lift (h (e.symm i)), fun i => ⟨contDiff_lift _, deriv_lift_pos _,
        lift_add_two_pi _, fun _ => rfl⟩⟩
    refine ⟨K, e.symm, fun i t => ?_, hr.symm⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    obtain ⟨t, rfl⟩ : ∃ s, 2 * π * s = t := ⟨_, mul_inv_cancel_left₀ h2π t⟩
    have h1 : K (e j) (2 * π * t) = (official M).link (e j) (2 * π * (h j).toFun t) := by
      show (official M).link (e j) (lift (h (e.symm (e j))) (2 * π * t)) = _
      rw [lift, inv_mul_cancel_left₀ h2π, e.symm_apply_apply]
    have h2 := official_link_apply (L := M) (e j) ((h j).toFun t)
    have h3 := official_link_apply (L := L) j t
    rw [H] at h2
    refine h1.trans (Eq.trans ?_ (congrArg (fun k => (f ((official L).link k (2 * π * t)).1,
      ((official L).link k (2 * π * t)).2)) (e.symm_apply_apply j)).symm)
    exact Prod.ext (h2.1.trans (congrArg f h3.1.symm)) (Subtype.ext (h2.2.trans h3.2.symm))

/-- **Isomorphisms of unoriented links.** Two links in thickened surfaces are isomorphic as
unoriented links exactly when the official form of the first one is officially isomorphic, as an
unoriented link, to a link that is isotopic to the official form of the second one. -/
theorem isIsomorphicUnoriented_iff_exists : L.IsIsomorphicUnoriented M ↔
    ∃ P, SurfaceLink.IsIsomorphicUnoriented (official L) P ∧ P.IsIsotopic (official M) := by
  constructor
  · rintro ⟨r, f, N, hf, hN, hi⟩
    refine ⟨official (M.replaceLink N hi.symm), ⟨r, ?_⟩, isIsotopic_official ⟨rfl, hi⟩⟩
    rw [← official_reverseComponents]
    exact ⟨f, (Manifold.Orientation.preserves_ofOther_iff _ _ _).2 hf,
      (isImageUnder_official_iff (L := L.reverseComponents r) (M := M.replaceLink N hi.symm) f).2
        hN⟩
  · rintro ⟨P, ⟨ε, f, hf, K, e, hK, hr⟩, hi⟩
    refine isIsomorphic_official_iff.1 (hi.isIsomorphic.comp ?_)
    refine Virtual.SurfaceLink.IsIsomorphic.comp ?_ ((official L).isIsomorphic_reorient ε)
    refine ⟨f.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞),
      hf.prodMap (Manifold.Orientation.preserves_diffeomorph_refl _) (f.mdifferentiable (by simp))
        mdifferentiable_id, fun _ => Iff.rfl, ?_⟩
    rw [hr.carrier_eq]
    ext x
    simp only [Set.mem_image, Knot.Link.mem_carrier]
    constructor
    · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
      exact ⟨e.symm i, t, (hK _ t).trans (congrArg (fun j => (f (((official L).reorient ε).link j
        t).1, (((official L).reorient ε).link j t).2)) (e.apply_symm_apply i))⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, ⟨e i, t, rfl⟩, (hK i t).symm⟩

end Published3.Links.ThickenedSurface
