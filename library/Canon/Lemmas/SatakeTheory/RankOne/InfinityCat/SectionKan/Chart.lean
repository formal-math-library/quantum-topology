import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.Monadicity.Deformation
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.EquivalenceLifting
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.LastVertexEdges

/-!
# A chart for the sections over a base change that is a product

Let `r : M ⟶ A` preserve coCartesian edges over `N(D)`, let `α` be a section of `A ⟶ N(D)` and
let `j : T ⟶ N(D)` have a homotopy to the constant map at `o` along which the base change of `M`
becomes a product.  Then there is a family of sections over `α` on `T`, indexed by the fibre of
`M` over `α o` and equal to it at a vertex over `o`, all of whose edges are coCartesian over the
base change along `α`: for the maps that keep the last vertex this is the chart of the free
modules (compare Lurie, *Higher algebra*, Remark 4.2.2.19 and Corollary 4.2.4.8).
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace SatakeTheory.RankOne.InfinityCat.SectionKan

open _root_.InfinityCat

/-- An invertible transformation of maps into a fibre is one of the maps followed by its
inclusion. -/
theorem areNaturallyEquivalent_lift_fibre {S X K : SSet.{u}} {q : X ⟶ S} [InnerFibration q]
    {s : S _⦋0⦌} {f g : K ⟶ (fibre q s : SSet.{u})} (h : K ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ h = f ≫ (fibre q s).ι) (h₁ : ι₁ ≫ h = g ≫ (fibre q s).ι)
    (hq : h ≫ q = SSet.const s) (hh : IsInvertibleTransformation h) :
    AreNaturallyEquivalent f g := by
  let h' : K ⊗ Δ[1] ⟶ (fibre q s : SSet.{u}) := Subcomplex.lift h (range_le_fibre q s h hq)
  have hι : h' ≫ (fibre q s).ι = h := Subcomplex.lift_ι _ _
  refine ⟨h', ?_, ?_, fun k => ?_⟩
  · rw [← cancel_mono (fibre q s).ι, Category.assoc, hι, h₀]
  · rw [← cancel_mono (fibre q s).ι, Category.assoc, hι, h₁]
  · obtain ⟨e, he, hei⟩ := exists_invertible_fibre_edge (q := q) (s := s) (hh k) (by
      change q.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)) = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hq, comp_const]
      exact SSet.yonedaEquiv_const_one s)
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' e) (Subtype.ext (he.trans ?_)) hei
    change SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h) =
      ((fibre q s).ι).app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h'))
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hι]

end SatakeTheory.RankOne.InfinityCat.SectionKan
