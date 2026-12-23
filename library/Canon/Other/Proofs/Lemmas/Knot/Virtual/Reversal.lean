import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Virtual.Isomorphism

/-!
# Reversing components of links in thickened surfaces

Reversing some of the components commutes with isomorphism and destabilisation, so it keeps
irreducibility.

## Main results

* `Canon.LinkInThickenedSurface.IsIrreducible.reverseComponents`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {S S' : ClosedOrientedManifold 2}

namespace SurfaceLink

variable {L : SurfaceLink S}

/-- Reversing components keeps the projection. -/
theorem shadowImage_reverseComponents (L : SurfaceLink S)
    (r : Fin L.numComponents → Bool) :
    (L.reverseComponents r).shadowImage = L.shadowImage := by
  refine iUnion_congr fun i => ?_
  show range (fun t => (if r i = true then L.curve i (-t) else L.curve i t).1) = _
  cases r i
  · rfl
  · exact (neg_surjective).range_comp (L.shadow i)

/-- Images stay images when corresponding components are reversed. -/
theorem IsImageUnder.reverseComponents {L' : SurfaceLink S'} {f : S.carrier → S'.carrier}
    (h : IsImageUnder f L L') (r : Fin L.numComponents → Bool) :
    ∃ r', IsImageUnder f (L.reverseComponents r) (L'.reverseComponents r') := by
  obtain ⟨e, g, H⟩ := h
  refine ⟨fun j => r (e.symm j), e, fun i => if r i then (g i).flip else g i,
    fun (i : Fin L.numComponents) t => ?_⟩
  show (if r (e.symm (e i)) = true then L'.curve (e i) (-(if r i = true then (g i).flip else g i :
      CircleReparam).toFun t) else L'.curve (e i) ((if r i = true then (g i).flip else g i :
      CircleReparam).toFun t)) = (f (if r i = true then L.curve i (-t) else L.curve i t).1,
      (if r i = true then L.curve i (-t) else L.curve i t).2)
  rw [e.symm_apply_apply]
  cases r i <;> simp [CircleReparam.flip, H]

/-- Isotopic links stay isotopic when corresponding components are reversed. -/
theorem IsIsotopic.reverseComponents {L' : SurfaceLink S} (h : L.IsIsotopic L')
    (r : Fin L.numComponents → Bool) :
    ∃ r', (L.reverseComponents r).IsIsotopic (L'.reverseComponents r') := by
  obtain ⟨e, g, Φ, hs, hfam, h0, h1⟩ := h
  refine ⟨fun j => r (e.symm j), e, fun i => if r i then (g i).flip else g i,
    fun i p => if r i then Φ i (p.1, -p.2) else Φ i p, fun (i : Fin L.numComponents) => ?_,
    fun s => ((SurfaceLink.mk L.numComponents (fun i t => Φ i (s, t)) (hfam s)).reverseComponents
      r).isFamily, fun (i : Fin L.numComponents) t => ?_, fun (i : Fin L.numComponents) t => ?_⟩
  · show ContMDiff _ _ _ fun p : ℝ × ℝ => if r i = true then Φ i (p.1, -p.2) else Φ i p
    cases r i
    · simpa using hs i
    · simpa [Function.comp_def] using
        (hs i).comp (contDiff_fst.prodMk contDiff_snd.neg).contMDiff
  · show (if r i = true then Φ i (0, -t) else Φ i (0, t)) =
      if r i = true then L.curve i (-t) else L.curve i t
    simp only [h0]
  · show (if r i = true then Φ i (1, -t) else Φ i (1, t)) =
      if r (e.symm (e i)) = true then L'.curve (e i) (-(if r i = true then (g i).flip else g i :
        CircleReparam).toFun t) else L'.curve (e i) ((if r i = true then (g i).flip else g i :
        CircleReparam).toFun t)
    rw [e.symm_apply_apply]
    cases r i <;> simp [CircleReparam.flip, h1]

end SurfaceLink

namespace LinkInThickenedSurface

variable {L L' : LinkInThickenedSurface}

/-- Reversing the same components twice changes nothing. -/
theorem reverseComponents_self (L : LinkInThickenedSurface)
    (r : Fin L.link.numComponents → Bool) : (L.reverseComponents r).reverseComponents r = L := by
  obtain ⟨S, ⟨n, γ, hγ⟩, hm⟩ := L
  simp only [LinkInThickenedSurface.reverseComponents, SurfaceLink.reverseComponents,
    LinkInThickenedSurface.mk.injEq, SurfaceLink.mk.injEq, heq_eq_eq, true_and]
  funext i t
  cases r i <;> simp

/-- Isomorphism commutes with reversal. -/
theorem IsIsomorphic.reverseComponents (h : L.IsIsomorphic L')
    (r : Fin L.link.numComponents → Bool) :
    ∃ r', (L.reverseComponents r).IsIsomorphic (L'.reverseComponents r') := by
  obtain ⟨f, M, ho, hM, hiso⟩ := h
  obtain ⟨s, hM'⟩ := hM.reverseComponents r
  obtain ⟨s', hiso'⟩ := hiso.reverseComponents s
  exact ⟨s', f, _, ho, hM', hiso'⟩

/-- Destabilisation commutes with reversal. -/
theorem IsDestabilisation.reverseComponents (h : L.IsDestabilisation L')
    (r : Fin L.link.numComponents → Bool) :
    ∃ r', (L.reverseComponents r).IsDestabilisation (L'.reverseComponents r') := by
  obtain ⟨C, p, q, f, g, hd, hpq, hf, hg, hfm, hgm, hl, hri, ho, hL⟩ := h
  obtain ⟨s, hL'⟩ := hL.reverseComponents r
  exact ⟨s, C, p, q, f, g, (L.link.shadowImage_reverseComponents r).symm ▸ hd, hpq, hf, hg, hfm,
    hgm, hl, hri, ho, hL'⟩

/-- Reversing components keeps irreducibility. -/
theorem IsIrreducible.reverseComponents (hL : L.IsIrreducible)
    (r : Fin L.link.numComponents → Bool) : (L.reverseComponents r).IsIrreducible := by
  intro L₁ L₂ h₁ h₂
  obtain ⟨s, hs⟩ := h₁.reverseComponents r
  obtain ⟨s', hs'⟩ := h₂.reverseComponents s
  rw [L.reverseComponents_self r] at hs
  exact hL _ _ hs hs'

end LinkInThickenedSurface

end Canon
