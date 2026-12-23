import Canon.Other.Proofs.Knot.Virtual.Basic
import Canon.Other.Proofs.Knot.Virtual.StableEquivalence
import Canon.Other.Proofs.Lemmas.Knot.GaussTransport
import Canon.Other.Proofs.Lemmas.Knot.Virtual.GeneralPosition
import Canon.Other.Proofs.Lemmas.Knot.Virtual.Isotopy
import Canon.Other.Proofs.Lemmas.Knot.Virtual.IsotopyInvariance

/-!
# Gauss diagrams of stably equivalent links

A link in a thickened surface may be put in general position away from a circle that misses its
projection. So the two links of a destabilisation, as well as those of an isomorphism, are
isotopic to links with one and the same Gauss diagram. As isotopic links have virtually equivalent
diagrams, so do stably equivalent ones.

## Main result

* `Canon.LinkInThickenedSurface.IsStablyEquivalent.isVirtuallyEquivalent`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

namespace SurfaceLink

variable {S S' : ClosedOrientedManifold 2} {L : SurfaceLink S} {L' : SurfaceLink S'}
  {f : S.carrier → S'.carrier}

/-- A link and its image under an orientation-preserving embedding of an open part of the surface
that contains the projection are isotopic to links with a common Gauss diagram. -/
theorem IsImageUnder.exists_isGaussDiagramOf (h : IsImageUnder f L L') {U : Set S.carrier}
    (hU : IsOpen U) (hL : L.shadowImage ⊆ U) (hf : ContMDiffOn (𝓡 2) (𝓡 2) ∞ f U)
    (hinj : InjOn f U)
    (ho : ∀ x ∈ U, PreservesOrientation (differential (𝓡 2) (𝓡 2) f x).toLinearMap
      (S.orientation.orient x) (S'.orientation.orient (f x))) :
    ∃ (M : SurfaceLink S) (M' : SurfaceLink S') (G : GaussDiagram), L.IsIsotopic M ∧
      L'.IsIsotopic M' ∧ G.IsGaussDiagramOf M ∧ G.IsGaussDiagramOf M' := by
  obtain ⟨e, r, hr⟩ := h
  obtain ⟨Φ, hΦ, hs, h0, hΦU, hgen⟩ := L.exists_isotopy_isGeneric_mapsTo hU hL
  let M : SurfaceLink S := ⟨_, fun i t => Φ i (1, t), hΦ 1⟩
  obtain ⟨G, hG⟩ := hgen.exists_isGaussDiagramOf
  have hfam : ∀ s, IsSurfaceLinkFamily fun i t =>
      ((f (Φ i (s, t)).1, (Φ i (s, t)).2) : ThickenedSurface S') := fun s =>
    (hΦ s).map hU (fun i t => hΦU i (s, t)) hf hinj fun x hx => (ho x hx).bijective.1
  let M' : SurfaceLink S' := ⟨_, _, hfam 1⟩
  refine ⟨M, M', G, ⟨Equiv.refl _, fun _ => CircleReparam.id, Φ, hs, hΦ, h0, fun _ _ => rfl⟩,
    ⟨e.symm, fun j => (r (e.symm j)).symm, fun j z =>
      (f (Φ (e.symm j) (z.1, (r (e.symm j)).symm.toFun z.2)).1,
        (Φ (e.symm j) (z.1, (r (e.symm j)).symm.toFun z.2)).2),
      fun j => ?_, fun s => (hfam s).reparam e.symm fun j => (r (e.symm j)).symm,
      fun j t => ?_, fun _ _ => rfl⟩, hG, ?_⟩
  · exact ((hf.comp_contMDiff (contMDiff_fst.comp (hs _)) (hΦU _)).prodMk
      (contMDiff_snd.comp (hs _))).comp
        (contDiff_fst.prodMk ((r (e.symm j)).symm.smooth.comp contDiff_snd)).contMDiff
  · have := hr (e.symm j) ((r (e.symm j)).symm.toFun t)
    rw [e.apply_symm_apply] at this
    simp only [h0, ← this]
    exact congrArg _ ((r (e.symm j)).toFun_symm t)
  · exact hG.map hU (iUnion_subset fun i => range_subset_iff.2 fun t => hΦU i (1, t)) hf
      hinj ho (Equiv.refl _) (fun _ => CircleReparam.id) fun _ _ => rfl

end SurfaceLink

namespace LinkInThickenedSurface

variable {L L' : LinkInThickenedSurface}

/-- The two links of an isomorphism are isotopic to links with a common Gauss diagram. -/
theorem IsIsomorphic.exists_isGaussDiagramOf (h : L.IsIsomorphic L') :
    ∃ (M : SurfaceLink L.surface) (M' : SurfaceLink L'.surface) (G : GaussDiagram),
      L.link.IsIsotopic M ∧ L'.link.IsIsotopic M' ∧ G.IsGaussDiagramOf M ∧
        G.IsGaussDiagramOf M' := by
  obtain ⟨f, N, ho, hN, hiso⟩ := h
  obtain ⟨M, M', G, hM, hM', hG, hG'⟩ := hN.exists_isGaussDiagramOf isOpen_univ
    (subset_univ _) f.contMDiff.contMDiffOn f.injective.injOn fun x _ => ho x
  exact ⟨M, M', G, hM, hiso.symm.trans hM', hG, hG'⟩

/-- The two links of a destabilisation are isotopic to links with a common Gauss diagram. -/
theorem IsDestabilisation.exists_isGaussDiagramOf (h : L.IsDestabilisation L') :
    ∃ (M : SurfaceLink L.surface) (M' : SurfaceLink L'.surface) (G : GaussDiagram),
      L.link.IsIsotopic M ∧ L'.link.IsIsotopic M' ∧ G.IsGaussDiagramOf M ∧
        G.IsGaussDiagramOf M' := by
  obtain ⟨C, p, q, f, g, hC, -, hf, -, -, -, hgf, -, ho, hL⟩ := h
  exact hL.exists_isGaussDiagramOf
    (Function.Periodic.compact_of_continuous C.periodic one_ne_zero
      C.contMDiff_toFun.continuous).isClosed.isOpen_compl
    (subset_compl_iff_disjoint_left.2 hC) hf hgf.injOn ho

/-- Stably equivalent links are isotopic only to links with virtually equivalent Gauss
diagrams. -/
theorem IsStablyEquivalent.isVirtuallyEquivalent
    (h : L.IsStablyEquivalent L') {M : SurfaceLink L.surface} {M' : SurfaceLink L'.surface}
    {G G' : GaussDiagram} (hM : L.link.IsIsotopic M) (hM' : L'.link.IsIsotopic M')
    (hG : G.IsGaussDiagramOf M) (hG' : G'.IsGaussDiagramOf M') :
    G.IsVirtuallyEquivalent G' := by
  induction h generalizing G G' with
  | rel x y hxy =>
    obtain ⟨N, N', H, hN, hN', hH, hH'⟩ : ∃ (N : SurfaceLink x.surface)
        (N' : SurfaceLink y.surface) (H : GaussDiagram), x.link.IsIsotopic N ∧
          y.link.IsIsotopic N' ∧ H.IsGaussDiagramOf N ∧ H.IsGaussDiagramOf N' := by
      rcases hxy with ⟨hS, hiso⟩ | hiso | hdest
      · obtain ⟨S, l, hm⟩ := x
        obtain ⟨S', l', hm'⟩ := y
        obtain rfl : S = S' := hS
        obtain ⟨N, H, hN, hH⟩ := l.exists_isIsotopic_isGaussDiagramOf
        exact ⟨N, N, H, hN, hiso.symm.trans hN, hH, hH⟩
      · exact hiso.exists_isGaussDiagramOf
      · exact hdest.exists_isGaussDiagramOf
    exact .trans _ _ _ (SurfaceLink.IsIsotopic.isVirtuallyEquivalent (hM.symm.trans hN) hG hH) (SurfaceLink.IsIsotopic.isVirtuallyEquivalent (hN'.symm.trans hM') hH' hG')
  | refl x => exact SurfaceLink.IsIsotopic.isVirtuallyEquivalent (hM.symm.trans hM') hG hG'
  | symm x y _ ih => exact .symm _ _ (ih hM' hM hG' hG)
  | trans x y z _ _ ih₁ ih₂ =>
    obtain ⟨N, H, hN, hH⟩ := y.link.exists_isIsotopic_isGaussDiagramOf
    exact .trans _ _ _ (ih₁ hM hN hG hH) (ih₂ hN hM' hH hG')

end LinkInThickenedSurface

end Canon
