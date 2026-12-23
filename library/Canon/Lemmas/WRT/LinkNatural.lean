/-
The sum and the invariant of Reshetikhin and Turaev of a framed link do not depend on the
numbering and on the directions of its components.
-/
import Canon.WRT.LinkSum
import Canon.WRT.LinkValue
import Canon.Lemmas.Diagram.FramedNatural
import Canon.Lemmas.WRT.LinkSum
import Canon.Lemmas.WRT.LinkValue
import Canon.Lemmas.WRT.OrientationChange

/-!
# Isotopies of framed links

The framed links of the sources have neither numbered nor directed components, while a
`Knot.IntFramedLink` is a parametrized link with numbered components.  The values of the sum
`I_ζ` and of the invariant `τ_ζ` do not see the difference: they pass along the isotopies of
framed links `Knot.IntFramedLink.IsotopicB`, which may permute the components and reverse some of
them.

## Main results

* `WRT.IsLinkSum.reorient`, `WRT.IsLinkSum.reindex`, `WRT.IsLinkSum.of_framedIsotopic`.
* `WRT.IsLinkValue.reorient`, `WRT.IsLinkValue.reindex`, `WRT.IsLinkValue.of_framedIsotopic`.
* `WRT.isLinkSum_reorient_iff`, `WRT.isLinkSum_reindex_iff`, `WRT.isLinkValue_reorient_iff`,
  `WRT.isLinkValue_reindex_iff`: the same as equivalences.
-/

open scoped Manifold ContDiff
open Metric

namespace WRT

variable {n r : ℕ} {A : ℂˣ}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {s t : ℂ}

/-- The sums of a framed link are sums of the framed link with some components reversed. -/
theorem IsLinkSum.reorient (h : IsLinkSum r A L s) (ε : Fin n → Bool) :
    IsLinkSum r A ⟨L.toLink.reorient ε, L.framing⟩ s := by
  obtain ⟨hr, D, o, f, hD, rfl⟩ := h
  obtain ⟨o', hD'⟩ := hD.exists_reorient ε
  exact ⟨hr, D, o', f, hD', colouredSum_orientation A _ D o o' f⟩

/-- The sums of a framed link are sums of the framed link with its components numbered
differently. -/
theorem IsLinkSum.reindex (h : IsLinkSum r A L s) (σ : Equiv.Perm (Fin n)) :
    IsLinkSum r A ⟨L.toLink.reindex σ, fun i => L.framing (σ i)⟩ s := by
  obtain ⟨hr, D, o, f, hD, rfl⟩ := h
  exact ⟨hr, D, o, f, hD.reindex σ, rfl⟩

/-- The values of a framed link are values of the framed link with some components reversed. -/
theorem IsLinkValue.reorient (h : IsLinkValue r A L t) (ε : Fin n → Bool) :
    IsLinkValue r A ⟨L.toLink.reorient ε, L.framing⟩ t := by
  rcases h with h | ⟨hr, D, o, f, hD, rfl⟩
  · exact Or.inl h
  · obtain ⟨o', hD'⟩ := hD.exists_reorient ε
    exact Or.inr ⟨hr, D, o', f, hD', diagramInvariant_orientation A r D o o' f⟩

/-- The values of a framed link are values of the framed link with its components numbered
differently. -/
theorem IsLinkValue.reindex (h : IsLinkValue r A L t) (σ : Equiv.Perm (Fin n)) :
    IsLinkValue r A ⟨L.toLink.reindex σ, fun i => L.framing (σ i)⟩ t := by
  rcases h with h | ⟨hr, D, o, f, hD, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨hr, D, o, f, hD.reindex σ, rfl⟩

/-- **Isotopy invariance of the sum.**  The sums of a framed link are sums of every framed link
isotopic to it, where the isotopy may permute the components and reverse some of them. -/
theorem IsLinkSum.of_framedIsotopic {m : ℕ}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsLinkSum r A L s) (hiso : L.IsotopicB L') : IsLinkSum r A L' s := by
  obtain ⟨e, ε, h1, h2⟩ := hiso
  obtain rfl : m = n := Fin.equiv_iff_eq.1 ⟨e⟩
  exact ((h.reindex e).reorient ε).of_isotopic h1.symm (funext h2)

/-- **Isotopy invariance of the invariant.**  The values of a framed link are values of every
framed link isotopic to it, where the isotopy may permute the components and reverse some of
them. -/
theorem IsLinkValue.of_framedIsotopic {m : ℕ}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsLinkValue r A L t) (hiso : L.IsotopicB L') : IsLinkValue r A L' t := by
  obtain ⟨e, ε, h1, h2⟩ := hiso
  obtain rfl : m = n := Fin.equiv_iff_eq.1 ⟨e⟩
  exact ((h.reindex e).reorient ε).of_isotopic h1.symm (funext h2)

/-- A framed link with some components reversed twice is the framed link itself. -/
theorem reorient_reorient_framed (L : Knot.IntFramedLink (𝓡 3)
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (ε : Fin n → Bool) :
    (⟨(L.toLink.reorient ε).reorient ε, L.framing⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) = L := by
  obtain ⟨K, f⟩ := L
  rw [Knot.Link.reorient_reorient_self]

/-- A framed link relabelled by a permutation and then by its inverse is the framed link
itself. -/
theorem reindex_reindex_symm_framed (L : Knot.IntFramedLink (𝓡 3)
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (σ : Equiv.Perm (Fin n)) :
    (⟨(L.toLink.reindex σ).reindex σ.symm, fun i => L.framing (σ (σ.symm i))⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) = L := by
  obtain ⟨K, f⟩ := L
  have h1 : (K.reindex σ).reindex σ.symm = K := by
    rw [Knot.Link.reindex_reindex, show σ * σ.symm = 1 from mul_inv_cancel σ,
      Knot.Link.reindex_one]
  have h2 : (fun i => f (σ (σ.symm i))) = f := funext fun i => by rw [Equiv.apply_symm_apply]
  rw [h1, h2]

/-- Reversing some components of a framed link does not change its sums. -/
theorem isLinkSum_reorient_iff (ε : Fin n → Bool) :
    IsLinkSum r A ⟨L.toLink.reorient ε, L.framing⟩ s ↔ IsLinkSum r A L s := by
  constructor
  · intro h
    have h' := h.reorient ε
    rwa [reorient_reorient_framed L ε] at h'
  · exact fun h => h.reorient ε

/-- Numbering the components of a framed link differently does not change its sums. -/
theorem isLinkSum_reindex_iff (σ : Equiv.Perm (Fin n)) :
    IsLinkSum r A ⟨L.toLink.reindex σ, fun i => L.framing (σ i)⟩ s ↔ IsLinkSum r A L s := by
  constructor
  · intro h
    have h' := h.reindex σ.symm
    rwa [reindex_reindex_symm_framed L σ] at h'
  · exact fun h => h.reindex σ

/-- Reversing some components of a framed link does not change its values. -/
theorem isLinkValue_reorient_iff (ε : Fin n → Bool) :
    IsLinkValue r A ⟨L.toLink.reorient ε, L.framing⟩ t ↔ IsLinkValue r A L t := by
  constructor
  · intro h
    have h' := h.reorient ε
    rwa [reorient_reorient_framed L ε] at h'
  · exact fun h => h.reorient ε

/-- Numbering the components of a framed link differently does not change its values. -/
theorem isLinkValue_reindex_iff (σ : Equiv.Perm (Fin n)) :
    IsLinkValue r A ⟨L.toLink.reindex σ, fun i => L.framing (σ i)⟩ t ↔ IsLinkValue r A L t := by
  constructor
  · intro h
    have h' := h.reindex σ.symm
    rwa [reindex_reindex_symm_framed L σ] at h'
  · exact fun h => h.reindex σ

end WRT
