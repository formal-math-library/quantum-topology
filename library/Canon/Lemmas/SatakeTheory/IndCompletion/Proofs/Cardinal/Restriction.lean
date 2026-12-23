import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Restriction
import Canon.SatakeTheory.CardinalFilteredColimits

/-!
# Restriction is an equivalence on `κ`-continuous functors

Let `f : C ⟶ D` be fully faithful with small source, dense, and with `κ`-filtered slices
`C ×_D D_{/d}`, as the inclusion of a small infinity-category in its Ind-category for `κ` is.  A
`κ`-continuous functor out of `D` is then a pointwise left extension along `f`, and into a target
with small `κ`-filtered colimits every functor out of `C` has such an extension.  If these
extensions are `κ`-continuous, restriction along `f` from the `κ`-continuous functors to all
functors out of `C` is an equivalence.

See more: Lurie, *Higher topos theory*, Lemma 5.3.5.8 and Proposition 5.3.5.10.

## Main result

* `SatakeTheory.IndCompletion.isEquivalence_restriction`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite MonoidalClosed
open SSet (mapCollage)
open SSet.mapCollage (IsSource inclSource inclBase proj toSlice)
open InfinityCat
open InfinityCat.KanExtensions (IsExtendedAt HasColimitsAlong comma commaProj)

universe w u

noncomputable section

namespace SatakeTheory.IndCompletion

variable {κ : Cardinal.{w}} {C D E : SSet.{u}}

/-- A `κ`-continuous functor carries colimit cylinders on small `κ`-filtered shapes to colimit
cylinders. -/
theorem isColimitCocone_comp_of_isCardinalContinuous [SSet.Quasicategory E] {G : D ⟶ E}
    (hG : IsCardinalContinuous κ G) {K : SSet.{u}} (hK : ∀ n, Small.{w} (K.obj n))
    (hfil : SSet.IsCardinalFiltered.{w} κ K) {h : K ⊗ Δ[1] ⟶ D} {x : D _⦋0⦌}
    (hh : InfinityCat.IsColimitCocone h x) : InfinityCat.IsColimitCocone (h ≫ G) (G.app _ x) := by
  obtain ⟨c, hc, hx⟩ := SSet.exists_coconeCylinder_eq (p := SSet.ι₀ ≫ h) h x rfl hh.choose
  rw [← hc, ← hx] at hh ⊢
  exact (mapsToColimit_iff_isColimitCocone G c).1 (hG K hK _ c hfil hh.sset)

variable (f : C ⟶ D)

/-- **Restriction to the generators.**  Restriction along a dense fully faithful functor with
`κ`-filtered slices, from the `κ`-continuous functors to all functors out of the source, is an
equivalence as soon as pointwise extensions are `κ`-continuous. -/
theorem isEquivalence_restriction [SSet.Quasicategory C] [SSet.Quasicategory D]
    [SSet.Quasicategory E] [∀ n, Small.{w} (C.obj n)] (hD : HasSmallSimplices.{w} D)
    (hf : IsFullyFaithful f) (hfil : ∀ d, SSet.IsCardinalFiltered.{w} κ (comma f d))
    (hdense : ∀ d, IsExtendedAt (IsSource f) (proj f) ((inclBase f).app _ d))
    (hE : HasCardinalFilteredColimits κ E)
    (hext : ∀ K : mapCollage f ⟶ E,
      (∀ d, IsExtendedAt (IsSource f) K ((inclBase f).app _ d)) →
        IsCardinalContinuous κ (inclBase f ≫ K)) :
    IsEquivalence ((cardinalContinuousFunctors κ D E).ι ≫ (pre f).app E) := by
  refine isEquivalence_restriction_of_extended f _ (fun F d ↦ ?_)
    (KanExtensions.isInvertibleTransformation_toBase hf) (fun K hK ↦ ?_) fun G hG d ↦ ?_
  · obtain ⟨c, hc⟩ := hE _ (small_baseChange_slice f hD d) (hfil d) (commaProj f d ≫ F)
    exact ⟨_, _, (SSet.ι₀_coconeCylinder c).trans (Category.assoc _ _ _),
      isColimitCocone_iff_isColimitCylinder.1 (isColimitCocone_of_sset hc)⟩
  · show IsCardinalContinuous κ (SSet.homOfVertex (SSet.diagramVertex (inclBase f ≫ K)))
    rw [SSet.homOfVertex_diagramVertex_eq]
    exact hext K hK
  · have h := isColimitCocone_comp_of_isCardinalContinuous hG (small_collage_slice f hD d)
      ((hfil d).of_iso (asIso (toSlice f d))) (isColimitCocone_iff_isColimitCylinder.2 (hdense d))
    rw [Category.assoc] at h
    exact isColimitCocone_iff_isColimitCylinder.1 h

end SatakeTheory.IndCompletion

end
