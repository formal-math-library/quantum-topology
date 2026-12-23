/-
The product of framed tangles is well defined on fixed-end isotopy classes and on classes up to
isotopy with free ends, for arbitrary factors.
-/
import Canon.Lemmas.Tangle.FramedJunction
import Canon.Lemmas.Tangle.FramedProductFreeIsotopy

/-!
# The product of isotopy classes of framed tangles

`FramedTangleB.IsProduct.fixedEndIsotopic` of `Canon.Lemmas.Tangle.FramedProductIsotopy` and
`FramedTangleB.IsProduct.freeEndIsotopic` of `Canon.Lemmas.Tangle.FramedProductFreeIsotopy` show
that products of isotopic framed tangles are isotopic, with fixed ends and with free ends, when
the four factors are in normal form near the faces of their boxes: their arcs are vertical near
their end points and their framing is `(0, -1, 0)` there.  Every product can be brought into
this form together with its factors (`FramedTangleB.IsProduct.exists_normal`), so the hypothesis
can be dropped.

* `FramedTangleB.IsProduct.fixedEndIsotopic_congr`: products of fixed-end isotopic framed tangles
  are fixed-end isotopic.
* `FramedTangleB.IsProduct.freeEndIsotopic_congr`: products of framed tangles that are isotopic
  with free ends are isotopic with free ends.  This is the statement that the composition of
  the category of framed tangles is well defined on classes with the same numbers of
  components.
-/

namespace FramedTangleB

variable {a c a₁ c₁ a₂ c₂ : ℕ}

/-- **The product of framed tangles is well defined on fixed-end isotopy classes.**  Let `T` be
a product of `S₁` and `S₂` and `T'` a product of `S₁'` and `S₂'`.  If `S₁` is fixed-end isotopic
to `S₁'` and `S₂` to `S₂'`, then `T` is fixed-end isotopic to `T'`.  Nothing is assumed on the
way the arcs of the four factors meet the faces of their boxes, nor on their framing near the
faces, and the factors may have closed components. -/
theorem IsProduct.fixedEndIsotopic_congr {S₁ S₁' : FramedTangleB a₁ c₁}
    {S₂ S₂' : FramedTangleB a₂ c₂} {T T' : FramedTangleB a c} (h : S₁.IsProduct S₂ T)
    (h' : S₁'.IsProduct S₂' T') (i₁ : S₁.FixedEndIsotopic S₁')
    (i₂ : S₂.FixedEndIsotopic S₂') : T.FixedEndIsotopic T' := by
  obtain ⟨R₁, R₂, R, j₁, j₂, j, hR, hv₁, hv₂, hb₁, hb₂⟩ := h.exists_normal
  obtain ⟨R₁', R₂', R', j₁', j₂', j', hR', hv₁', hv₂', hb₁', hb₂'⟩ := h'.exists_normal
  exact j.trans ((hR.fixedEndIsotopic hR' hv₁ hv₁' hv₂ hv₂' hb₁ hb₁' hb₂ hb₂'
    (j₁.symm.trans (i₁.trans j₁')) (j₂.symm.trans (i₂.trans j₂'))).trans j'.symm)

/-- **The product of framed tangles is well defined on classes up to isotopy with free ends.**
Let `T` be a product of `S₁` and `S₂` and `T'` a product of `S₁'` and `S₂'`.  If `S₁` is isotopic
with free ends to `S₁'` and `S₂` to `S₂'`, then `T` is isotopic with free ends to `T'`.  The
boxes of the factors may differ, the end points may slide along the top and bottom lines,
nothing is assumed on the way the arcs of the four factors meet the faces of their boxes, nor on
their framing near the faces, and the factors may have closed components. -/
theorem IsProduct.freeEndIsotopic_congr {S₁ S₁' : FramedTangleB a₁ c₁}
    {S₂ S₂' : FramedTangleB a₂ c₂} {T T' : FramedTangleB a c} (h : S₁.IsProduct S₂ T)
    (h' : S₁'.IsProduct S₂' T') (i₁ : S₁.FreeEndIsotopic S₁')
    (i₂ : S₂.FreeEndIsotopic S₂') : T.FreeEndIsotopic T' := by
  obtain ⟨R₁, R₂, R, j₁, j₂, j, hR, hv₁, hv₂, hb₁, hb₂⟩ := h.exists_normal
  obtain ⟨R₁', R₂', R', j₁', j₂', j', hR', hv₁', hv₂', hb₁', hb₂'⟩ := h'.exists_normal
  have k₁ : R₁.FreeEndIsotopic R₁' :=
    j₁.isotopic.freeEndIsotopic.symm.trans (i₁.trans j₁'.isotopic.freeEndIsotopic)
  have k₂ : R₂.FreeEndIsotopic R₂' :=
    j₂.isotopic.freeEndIsotopic.symm.trans (i₂.trans j₂'.isotopic.freeEndIsotopic)
  exact j.isotopic.freeEndIsotopic.trans
    ((hR.freeEndIsotopic hR' hv₁ hv₁' hv₂ hv₂' hb₁ hb₁' hb₂ hb₂' k₁ k₂).trans
      j'.isotopic.freeEndIsotopic.symm)

end FramedTangleB
