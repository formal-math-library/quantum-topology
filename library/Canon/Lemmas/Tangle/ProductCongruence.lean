/-
The product of tangles is well defined on fixed-end isotopy classes and on classes up to isotopy
with free ends, for arbitrary factors.
-/
import Canon.Lemmas.Tangle.JunctionPull
import Canon.Lemmas.Tangle.JunctionTilt
import Canon.Lemmas.Tangle.ProductFreeIsotopy

/-!
# The product of isotopy classes, without collars

`TangleB.IsProduct.fixedEndIsotopic` of `Canon.Lemmas.Tangle.ProductIsotopy` and
`TangleB.IsProduct.freeEndIsotopic` of `Canon.Lemmas.Tangle.ProductFreeIsotopy` show that products
of isotopic factors are isotopic, with fixed ends and with free ends, when the four factors are
vertical near their end points.  Here the factors of a product are first brought into that form
together with the product: they are made transversal to the faces
(`TangleB.IsProduct.exists_transversal`) and then pulled onto vertical lines
(`TangleB.IsProduct.exists_hasVerticalEnds_of_transversal`).  This removes the hypothesis.

* `TangleB.IsProduct.exists_hasVerticalEnds`: the normal form of a product.  The factors and the
  product are fixed-end isotopic to tangles `S₁'`, `S₂'`, `T'` with `T'` a product of `S₁'` and
  `S₂'` and the arcs of `S₁'` and `S₂'` vertical near their end points.
* `TangleB.IsProduct.fixedEndIsotopic_congr`: if `T` is a product of `S₁` and `S₂`, `T'` is a
  product of `S₁'` and `S₂'`, `S₁` is fixed-end isotopic to `S₁'` and `S₂` to `S₂'`, then `T` is
  fixed-end isotopic to `T'`.
* `TangleB.IsProduct.freeEndIsotopic_congr`: the same up to isotopy with free ends, the relation
  in which the boxes may be rescaled and the end points may slide.
-/

namespace TangleB

variable {a c a₁ c₁ a₂ c₂ : ℕ}

/-- **The normal form of a product.**  Let `T` be a product of `S₁` and `S₂`.  Then `S₁`, `S₂`
and `T` are fixed-end isotopic to tangles `S₁'`, `S₂'` and `T'` such that `T'` is a product of
`S₁'` and `S₂'` and the arcs of `S₁'` and `S₂'` are vertical near their end points.  Nothing is
assumed on the way the arcs of `S₁` and `S₂` meet the faces of their boxes: they may be slanted
there, or tangent to the faces. -/
theorem IsProduct.exists_hasVerticalEnds {S₁ : TangleB a₁ c₁} {S₂ : TangleB a₂ c₂} {T : TangleB a c}
    (h : IsProduct S₁ S₂ T) :
    ∃ (S₁' : TangleB a₁ c₁) (S₂' : TangleB a₂ c₂) (T' : TangleB a c),
      S₁.FixedEndIsotopic S₁' ∧ S₂.FixedEndIsotopic S₂' ∧ T.FixedEndIsotopic T' ∧
      IsProduct S₁' S₂' T' ∧ S₁'.HasVerticalEnds ∧ S₂'.HasVerticalEnds := by
  obtain ⟨R₁, R₂, R, j₁, j₂, j, hR, ht₁, ht₂⟩ := h.exists_transversal
  obtain ⟨Q₁, Q₂, Q, k₁, k₂, k, hQ, hv₁, hv₂⟩ := hR.exists_hasVerticalEnds_of_transversal ht₁ ht₂
  exact ⟨Q₁, Q₂, Q, j₁.trans k₁, j₂.trans k₂, j.trans k, hQ, hv₁, hv₂⟩

/-- **The product is well defined on fixed-end isotopy classes.**  Let `T` be a product of `S₁`
and `S₂` and `T'` a product of `S₁'` and `S₂'`.  If `S₁` is fixed-end isotopic to `S₁'` and `S₂`
to `S₂'`, then `T` is fixed-end isotopic to `T'`.  Nothing is assumed on the way the arcs of the
four factors meet the faces of their boxes. -/
theorem IsProduct.fixedEndIsotopic_congr {S₁ S₁' : TangleB a₁ c₁} {S₂ S₂' : TangleB a₂ c₂}
    {T T' : TangleB a c} (h : IsProduct S₁ S₂ T) (h' : IsProduct S₁' S₂' T')
    (i₁ : S₁.FixedEndIsotopic S₁') (i₂ : S₂.FixedEndIsotopic S₂') : T.FixedEndIsotopic T' := by
  obtain ⟨R₁, R₂, R, j₁, j₂, j, hR, hv₁, hv₂⟩ := h.exists_hasVerticalEnds
  obtain ⟨R₁', R₂', R', j₁', j₂', j', hR', hv₁', hv₂'⟩ := h'.exists_hasVerticalEnds
  exact j.trans ((hR.fixedEndIsotopic hR' hv₁ hv₁' hv₂ hv₂' (j₁.symm.trans (i₁.trans j₁'))
    (j₂.symm.trans (i₂.trans j₂'))).trans j'.symm)

/-- **The product is well defined on classes up to isotopy with free ends.**  Let `T` be a
product of `S₁` and `S₂` and `T'` a product of `S₁'` and `S₂'`.  If `S₁` is isotopic with free
ends to `S₁'` and `S₂` to `S₂'`, then `T` is isotopic with free ends to `T'`.  The boxes of the
factors may differ, the end points may slide along the top and bottom lines, and nothing is
assumed on the way the arcs of the four factors meet the faces of their boxes. -/
theorem IsProduct.freeEndIsotopic_congr {S₁ S₁' : TangleB a₁ c₁} {S₂ S₂' : TangleB a₂ c₂}
    {T T' : TangleB a c} (h : IsProduct S₁ S₂ T) (h' : IsProduct S₁' S₂' T')
    (i₁ : S₁.FreeEndIsotopic S₁') (i₂ : S₂.FreeEndIsotopic S₂') : T.FreeEndIsotopic T' := by
  obtain ⟨R₁, R₂, R, j₁, j₂, j, hR, hv₁, hv₂⟩ := h.exists_hasVerticalEnds
  obtain ⟨R₁', R₂', R', j₁', j₂', j', hR', hv₁', hv₂'⟩ := h'.exists_hasVerticalEnds
  have k₁ : R₁.FreeEndIsotopic R₁' :=
    j₁.isotopic.freeEndIsotopic.symm.trans (i₁.trans j₁'.isotopic.freeEndIsotopic)
  have k₂ : R₂.FreeEndIsotopic R₂' :=
    j₂.isotopic.freeEndIsotopic.symm.trans (i₂.trans j₂'.isotopic.freeEndIsotopic)
  exact j.isotopic.freeEndIsotopic.trans
    ((hR.freeEndIsotopic hR' hv₁ hv₁' hv₂ hv₂' k₁ k₂).trans j'.isotopic.freeEndIsotopic.symm)

end TangleB
