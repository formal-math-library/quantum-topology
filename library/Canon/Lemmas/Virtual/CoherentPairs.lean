/-
Links in thickened surfaces one component of which is passed over once, in the same direction, by
each of the others: an invariant of the moves of stable equivalence of oriented links.
-/
import Canon.Virtual.StableEquivalence
import Canon.Knot.Complement
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Virtual.Winding
import Canon.Lemmas.Virtual.SurfaceIsotopyExtension

/-!
# Coherently over-linked links in thickened surfaces

A link in a thickened surface is coherently over-linked when its components form a coherently
over-linked family in the sense of `Virtual.IsCoherentlyOverLinked`: for some component, a
continuous map from its complement in the thickened surface to the punctured plane, equal to `1`
on the lower boundary surface, winds exactly once, in the positive sense, around the origin along
every other component.  The property does not depend on the labels of the components, and from
three components on it depends on their orientations.

* `Virtual.SurfaceLink.IsCoherentlyOverLinked`: the property;
* `Virtual.SurfaceLink.IsIsotopic.isCoherentlyOverLinked_iff`: isotopic pairs share it, by the
  isotopy extension theorem in the thickened surface;
* `Virtual.SurfaceLink.IsProductIsomorphic.isCoherentlyOverLinked_iff`: so do pairs which differ
  by a diffeomorphism of product form;
* `Virtual.SurfaceLink.IsVerticalDestabilisation.isCoherentlyOverLinked_iff`: so do a pair and its
  destabilisation along a vertical annulus;
* `Virtual.SurfaceLink.OrientedStablyEquivalent.isCoherentlyOverLinked_iff`: hence it is an
  invariant of stable equivalence of oriented links in thickened surfaces.
-/

open scoped Manifold ContDiff
open Set

namespace Virtual

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']

/-- Two families of closed curves which correspond under a homeomorphism of thickened spaces that
keeps the lower boundary below, and under a relabelling, are coherently over-linked together. -/
theorem isCoherentlyOverLinked_iff_of_homeomorph {ι ι' : Type*} {L : ι → ℝ → S × unitInterval}
    {L' : ι' → ℝ → S' × unitInterval} (Φ : S × unitInterval ≃ₜ S' × unitInterval)
    (hΦ : ∀ p, (Φ p).2 = 0 ↔ p.2 = 0) (e : ι' ≃ ι) (hL : ∀ j t, L' j t = Φ (L (e j) t)) :
    IsCoherentlyOverLinked L ↔ IsCoherentlyOverLinked L' := by
  refine ⟨fun h => h.image_homeomorph Φ hΦ e hL, fun h => h.image_homeomorph Φ.symm ?_ e.symm ?_⟩
  · intro q
    have h2 := hΦ (Φ.symm q)
    rw [Φ.apply_symm_apply] at h2
    exact h2.symm
  · intro i t
    rw [hL, e.apply_symm_apply, Φ.symm_apply_apply]

namespace SurfaceLink

/-- For some component of the link of `P`, a continuous map from the complement of this component
in the thickened surface to the punctured plane, equal to `1` on the lower boundary surface, winds
exactly once, in the positive sense, around the origin along every other component: each of the
other components passes once over this one, counted with signs, and all of them in the same
direction. -/
def IsCoherentlyOverLinked (P : SurfaceLink) : Prop :=
  Virtual.IsCoherentlyOverLinked fun i => P.link i

/-- Pairs which differ by a diffeomorphism of product form are coherently over-linked together:
the diffeomorphism of the surfaces times the identity of the interval carries along the map that
shows it. -/
theorem IsProductIsomorphic.isCoherentlyOverLinked_iff {P Q : SurfaceLink}
    (h : IsProductIsomorphic P Q) : P.IsCoherentlyOverLinked ↔ Q.IsCoherentlyOverLinked := by
  obtain ⟨f, hn, -, hlink⟩ := h
  refine isCoherentlyOverLinked_iff_of_homeomorph
    (f.toHomeomorph.prodCongr (Homeomorph.refl unitInterval)) (fun p => Iff.rfl)
    (finCongr hn.symm) fun j t => ?_
  have h1 := hlink (Fin.cast hn.symm j) t
  rw [Fin.cast_cast, Fin.cast_eq_self] at h1
  exact h1

/-- Isotopic pairs are coherently over-linked together: a homeomorphism of the thickened surface
which fixes the two boundary surfaces carries each component of the first link, as a parametrised
curve, to a component of the second, and it carries along the map that shows the property. -/
theorem IsIsotopic.isCoherentlyOverLinked_iff {P Q : SurfaceLink} (h : P.IsIsotopic Q) :
    P.IsCoherentlyOverLinked ↔ Q.IsCoherentlyOverLinked := by
  obtain ⟨L, h₁, h₂, hE, rfl⟩ := h
  obtain ⟨σ, Φ, h0, -, hΦ⟩ := P.exists_perm_homeomorph_of_equivalent L h₁ hE
  have hbot : ∀ p, (Φ p).2 = 0 ↔ p.2 = 0 := by
    intro p
    constructor
    · intro hp
      have h2 : Φ p = Φ ((Φ p).1, 0) := by
        rw [h0]
        exact Prod.ext rfl hp
      rw [Φ.injective h2]
    · intro hp
      have h2 : p = (p.1, 0) := Prod.ext rfl hp
      rw [h2, h0]
  exact isCoherentlyOverLinked_iff_of_homeomorph Φ hbot σ fun j t => (hΦ j t).symm

/-- A pair and its destabilisation along a vertical annulus are coherently over-linked together.
The map that shows it is made equal to `1` near the annulus, or near the two caps, by lifting a
homotopy through the exponential map; then it passes through the cut. -/
theorem IsVerticalDestabilisation.isCoherentlyOverLinked_iff {P Q : SurfaceLink}
    (h : IsVerticalDestabilisation P Q) : P.IsCoherentlyOverLinked ↔ Q.IsCoherentlyOverLinked := by
  obtain ⟨c, g, hn, hcut, hmiss, hlink⟩ := h
  have hsrc : ∀ i t, (P.link i t).1 ∈ g.toOpenPartialHomeomorph.source := by
    intro i t
    change (P.link i t).1 ∈ g.source
    rw [hcut.1]
    exact hmiss i t
  have hL : ∀ j t, Q.link j t =
      (g.toOpenPartialHomeomorph (P.link (finCongr hn.symm j) t).1,
        (P.link (finCongr hn.symm j) t).2) := by
    intro j t
    have h1 := hlink (Fin.cast hn.symm j) t
    rw [Fin.cast_cast, Fin.cast_eq_self] at h1
    exact h1
  have hbot : ∀ (R : SurfaceLink) (i : Fin R.n) (t : ℝ), (R.link i t).2 ≠ 0 := by
    intro R i t h0
    have h1 := (R.mem_interior i t).1
    rw [h0] at h1
    exact lt_irrefl _ h1
  constructor
  · intro hP
    exact Virtual.IsCoherentlyOverLinked.image_openPartialHomeomorph hP
      (fun i => (P.link.isCompact_range_component i).isClosed) P.link.isClosed_carrier (hbot P)
      g.toOpenPartialHomeomorph hsrc (finCongr hn.symm) hL
  · intro hQ
    refine Virtual.IsCoherentlyOverLinked.image_openPartialHomeomorph hQ
      (fun i => (Q.link.isCompact_range_component i).isClosed) Q.link.isClosed_carrier (hbot Q)
      g.toOpenPartialHomeomorph.symm (fun j t => ?_) (finCongr hn.symm).symm fun i t => ?_
    · rw [hL]
      exact g.toOpenPartialHomeomorph.map_source (hsrc _ t)
    · rw [hL, Equiv.apply_symm_apply]
      exact Prod.ext (g.toOpenPartialHomeomorph.left_inv (hsrc i t)).symm rfl

/-- Stably equivalent oriented links in thickened surfaces are coherently over-linked together:
the property is kept by each of the three moves. -/
theorem OrientedStablyEquivalent.isCoherentlyOverLinked_iff {P Q : SurfaceLink}
    (h : OrientedStablyEquivalent P Q) : P.IsCoherentlyOverLinked ↔ Q.IsCoherentlyOverLinked := by
  induction h with
  | rel P Q h =>
    rcases h with h | h | h
    · exact h.isCoherentlyOverLinked_iff
    · exact h.isCoherentlyOverLinked_iff
    · exact h.isCoherentlyOverLinked_iff
  | refl P => exact Iff.rfl
  | symm P Q _ ih => exact ih.symm
  | trans P Q R _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end SurfaceLink

end Virtual
