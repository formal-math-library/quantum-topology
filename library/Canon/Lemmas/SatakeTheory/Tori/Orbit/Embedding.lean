import Canon.Lemmas.SatakeTheory.Tori.Orbit.IntoSections

/-!
# A family among the sections of right adjoints

Let `g` carry the objects of a family, with the objects above them of a fibred category, to a
family with a map `ρ` to another one.  The values of `ρ` form a map to the sections along the
fibred category.  It keeps coCartesian edges as soon as `g` does and `ρ` does over cartesian
arrows.  In the application `ρ` is right adjoint to an orbit map.

See more: Lurie, *Higher topos theory*, Corollary 3.2.2.13.

## Main results

* `SatakeTheory.SectionFamily.isCoCartesianEdge_lift_comp`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace SatakeTheory.SectionFamily

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {E E' R' : SSet.{u}} {q : E ⟶ nerve O}
  {pE : E' ⟶ nerve D} {pR : R' ⟶ nerve D} {π : D ⥤ O}
  {g : (matchedPairs q (nerveMap π) : SSet.{u}) ⟶ E'}
  (hg : g ≫ pE = (matchedPairs q (nerveMap π)).ι ≫ snd _ _) {ρ : E' ⟶ R'} (hρ : ρ ≫ pR = pE)

include hg hρ in
/-- The values of `ρ` lie over the fibred category. -/
theorem comp_comp_proj : (g ≫ ρ) ≫ pR = (matchedPairs q (nerveMap π)).ι ≫ snd _ _ := by
  rw [Category.assoc, hρ, hg]

/-- **The criterion for coCartesian edges**: the values of `g` and, over cartesian arrows, those of
`ρ` are coCartesian. -/
theorem isCoCartesianEdge_lift_comp [π.IsFibered] (hR : IsCoCartesianFibration pR)
    (hgc : ∀ z : (matchedPairs q (nerveMap π) : SSet.{u}) _⦋1⦌, IsCoCartesianEdge q z.1.1 →
      IsCoCartesianEdge pE (g.app _ z))
    (hρc : ∀ {x y : D} (f : x ⟶ y), π.IsCartesian (π.map f) f → ∀ e : E' _⦋1⦌,
      pE.app _ e = ComposableArrows.mk₁ f → IsCoCartesianEdge pE e →
        IsCoCartesianEdge pR (ρ.app _ e))
    {e : E _⦋1⦌} (he : IsCoCartesianEdge q e) :
    IsCoCartesianEdge (proj (nerveMap π) pR) ((lift (g ≫ ρ) (comp_comp_proj hg hρ)).app _ e) := by
  refine isCoCartesianEdge_lift hR _ _ e fun f h hf => ?_
  exact hρc f hf _ (ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋1⦌)) ⟨(e, _), h⟩)
    (hgc ⟨(e, ComposableArrows.mk₁ f), h⟩ he)

end SatakeTheory.SectionFamily
