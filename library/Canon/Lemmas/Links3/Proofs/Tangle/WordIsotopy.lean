import Canon.Lemmas.Links3.Proofs.Tangle.CouponIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Tangle.WordIsotopy

/-!
# Isotopy of words of slices

The proofs also speak of isotopic words of slices, `Canon.SlicedTangle.WordIsotopic`, so that no
ends have to be rewritten.  Two words are isotopic between two rows of ends when they are the words
of two diagrams with these ends which are isotopic in the official sense.

## Main results

* `Published3.Links.wordIsotopic_iff`: isotopy of words.
* `Published3.Links.wordIsotopic_slices_iff`: isotopy of the words of two diagrams.
-/

universe u v

namespace Published3.Links

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {s t : List (TangleEnd κ)}

/-- **The words of two diagrams are isotopic** exactly when the corresponding official diagrams
are. -/
theorem wordIsotopic_slices_iff (d d' : Canon.SlicedTangle κ Coupon s t) :
    Canon.SlicedTangle.WordIsotopic s t d.slices d'.slices ↔
      SlicedTangle.Isotopic (slicedTangleEquiv d) (slicedTangleEquiv d') :=
  ⟨fun ⟨_, _, h⟩ => CouponIsotopy.isotopic_iff.1 h,
    fun h => ⟨d.isPath, d'.isPath, CouponIsotopy.isotopic_iff.2 h⟩⟩

/-- **Isotopy of words of slices**: two words are isotopic between the rows of ends `s` and `t`
exactly when they are the words of two official diagrams from `s` to `t` which are isotopic. -/
theorem wordIsotopic_iff {w w' : List (Canon.SlicedTangle.Slice κ Coupon)} :
    Canon.SlicedTangle.WordIsotopic s t w w' ↔
      ∃ T T' : SlicedTangle (fun k : CouponName Coupon => k.1) (fun k => k.2.1) s t,
        T.1 = w.map simpleEquiv ∧ T'.1 = w'.map simpleEquiv ∧ T.Isotopic T' := by
  constructor
  · rintro ⟨h, h', e⟩
    exact ⟨slicedTangleEquiv ⟨w, h⟩, slicedTangleEquiv ⟨w', h'⟩, rfl, rfl,
      CouponIsotopy.isotopic_iff.1 e⟩
  · rintro ⟨T, T', h, h', e⟩
    obtain ⟨d, rfl⟩ := slicedTangleEquiv.surjective T
    obtain ⟨d', rfl⟩ := slicedTangleEquiv.surjective T'
    have hinj := List.map_injective_iff.2 (simpleEquiv (κ := κ) (Coupon := Coupon)).injective
    exact hinj h ▸ hinj h' ▸ (wordIsotopic_slices_iff d d').2 e

end Published3.Links
