/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Spider.Drawing.SameLabels
import Canon.Lemmas.WebCategory.Slices

/-!
# The moves of webs generate planar isotopy

Exchanging the heights of distant pieces, straightening zigzags and turning vertices, in a slab of
a web and between vertical strands, joins two webs exactly when their drawings are isotopic.

## Main results

* `Skein.PlanarWebSignature.isotopyStep_iff`: a move inside a web.
* `Skein.PlanarWebSignature.exists_carriesLabels_iff_eqvGen_isotopyMove`: isotopy of drawings.
-/

namespace Skein.PlanarWebSignature

variable {S : PlanarWebSignature} {s t u : List S.Colour} {d e : List S.Layer}

/-- A web of two lists of layers is cut between them. -/
private theorem exists_isWeb_of_append (h : S.IsWeb s t (d ++ e)) :
    ∃ u, S.IsWeb s u d ∧ S.IsWeb u t e := by
  induction d generalizing s with
  | nil => exact ⟨s, rfl, h⟩
  | cons x d ih =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨u, h5, h6⟩ := ih h4
    exact ⟨u, ⟨h1, h2, h3, h5⟩, h6⟩

/-- The upper word of a web is determined by its layers and its lower word. -/
private theorem eq_of_isWeb (h : S.IsWeb s t d) (h' : S.IsWeb s u d) : t = u := by
  induction d generalizing s with
  | nil => exact h.symm.trans h'
  | cons x d ih => exact ih h.2.2.2 h'.2.2.2

/-- A step of isotopy is a move in a slab of a web, between the same vertical strands. -/
theorem isotopyStep_iff {w w' : S.Web s t} :
    IsotopyStep w w' ↔ ∃ l r a b x y below above, S.IsotopyMove a b x y ∧
      w.1 = below ++ whiskLayers l r x ++ above ∧ w'.1 = below ++ whiskLayers l r y ++ above := by
  constructor
  · rintro ⟨l, r, a, b, x, y, below, above, h, -, -, -, -, h1, h2⟩
    exact ⟨l, r, a, b, x, y, below, above, h, h1, h2⟩
  rintro ⟨l, r, a, b, x, y, below, above, h, h1, h2⟩
  obtain ⟨n, h3, h4⟩ := exists_isWeb_of_append (h1 ▸ w.2)
  obtain ⟨m, h5, h6⟩ := exists_isWeb_of_append h3
  obtain rfl : m = l ++ a ++ r := by
    have h7 := h.isWeb.1
    cases x with
    | nil => cases h
    | cons z x =>
      rw [h7.2.2.1, h6.2.2.1]
      simp
  obtain rfl := eq_of_isWeb h6 (h.isWeb.1.whisk l r)
  exact ⟨l, r, a, b, x, y, below, above, h, h.isWeb.1, h.isWeb.2, h5, h4, h1, h2⟩

/-- **The moves generate planar isotopy.**  The drawings of two webs, with their labels, are carried
onto each other by a homeomorphism of the plane that fixes the upper half plane exactly when the
webs are joined by finitely many moves, each in a slab of a web between vertical strands. -/
theorem exists_carriesLabels_iff_eqvGen_isotopyMove (w w' : S.Web [] t) :
    (∃ ψ : ℂ ≃ₜ ℂ, CarriesLabels ψ w.1 w'.1) ↔
      Relation.EqvGen (fun v v' : S.Web [] t => ∃ l r a b x y below above,
        S.IsotopyMove a b x y ∧ v.1 = below ++ whiskLayers l r x ++ above ∧
          v'.1 = below ++ whiskLayers l r y ++ above) w w' := by
  simp only [← isotopic_iff, ← isotopyStep_iff, Isotopic]

end Skein.PlanarWebSignature
