import Canon.InfinityCat.PrR
import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.PrLLimits.DualityCones

/-!
# Colimits computed by the diagram of right adjoints

An equivalence `Φ` from the opposite of `L` to `R`, with `L` and `R` over the infinity-category
of infinity-categories by maps `iL` and `iR`, passes to right adjoints when equivalences `e x`
identify the values and the functor of the image of each edge is right adjoint to that of the
edge.  If `iR` keeps limits, the image of a colimit in `L` is then equivalent to the limit of the
diagram of right adjoints, each structure functor being left adjoint to the projection (Lurie,
*Higher topos theory*, Corollary 5.5.3.4 and Theorem 5.5.3.18).
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

/-- An equivalence has a right adjoint that is an equivalence. -/
theorem exists_rightAdjoint_isEquivalence {C D : SSet.QCat.{u}} {F : C ⟶ D}
    (hF : IsEquivalence F.hom) :
    ∃ G : D ⟶ C, Nonempty (InfinityCat.Adjunction F G) ∧ IsEquivalence G.hom := by
  obtain ⟨G, hadj, -, -, ⟨ε⟩⟩ := exists_adjoints_of_isEquivalence hF
  have := D.property
  have h : AreNaturallyEquivalent (G.hom ≫ F.hom) (𝟙 D.obj) :=
    areNaturallyEquivalent_of_isIso ε.hom (hm := ε.isIso_hom)
  exact ⟨G, (Adjunction.nonempty_iff_bicategory F G).2 hadj,
    hF.of_comp_right ((isEquivalence_of_isIso (𝟙 D.obj)).of_areNaturallyEquivalent h.symm)⟩

end SatakeTheory.RankOne.InfinityCat
