import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveTransport
import Canon.Lemmas.DerivedGeometry.MappingPrestack.CoverDescent

/-!
# Restricting the ends of a mapping object to a part

Let `N` be a quasicategory over a quasicategory and `R` a simplicial subset of `N`.  When
restriction of maps into a left fibration `W` from the arrows out of any point of `N` to those that
end in `R` is a trivial fibration, so is restriction of the mapping object of `N` and `W` to that of
`R` and `W`.

## Main results

* `SatakeTheory.rlp_precomp_part`: the criterion.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat InfinityCat.LeftLocalization
  InfinityCat.mappingFibration

noncomputable section

namespace SatakeTheory

variable {S : SSet.{u}} {N W : Over S}

/-- A simplicial subset of a simplicial set over `S`, with its inclusion. -/
abbrev partι (N : Over S) (R : N.left.Subcomplex) : Over.mk (R.ι ≫ N.hom) ⟶ N :=
  Over.homMk R.ι rfl

instance (R : N.left.Subcomplex) : Mono (partι N R).left :=
  inferInstanceAs (Mono R.ι)

/-- **Restriction to a part of the ends** is a trivial fibration on the arrows out of a point of
the base, as soon as it is on the arrows out of every end. -/
theorem restricts_arrowsOutMap_part [SSet.Quasicategory N.left] (R : N.left.Subcomplex)
    (hW : SSet.leftFibrations W.hom)
    (h : ∀ n : N.left _⦋0⦌, Restricts (subι (sliceEnd n ≫ N.hom) (R.preimage (sliceEnd n))) W)
    [SSet.Quasicategory S] (s : S _⦋0⦌) :
    Restricts ((arrowsOutMap (partι N R)).app (Over.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)))
      W := by
  let p := pullback.snd (sliceEnd s) N.hom
  have hp : SSet.leftFibrations p := MorphismProperty.of_isPullback
    (P := SSet.leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _) (leftFibrations_sliceEnd s)
  let W' : Over N.left := Over.mk (pullback.snd W.hom N.hom)
  have hW' : SSet.leftFibrations W'.hom := MorphismProperty.of_isPullback
    (P := SSet.leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _) hW
  have key : Restricts (subι p (R.preimage p)) W' := restricts_of_slices hp _ hW' fun x =>
    ⟨R.preimage (sliceEnd (p.app _ x)), by
      rw [← SSet.Subcomplex.preimage_comp, ← SSet.Subcomplex.preimage_comp, sliceMap_sliceEnd], by
      rw [restricts_over_pullback_iff]
      exact Restricts.of_arrowIso (Arrow.isoMk (Over.isoMk (Iso.refl _))
        (Over.isoMk (Iso.refl _))) (h (p.app _ x))⟩
  rw [restricts_over_pullback_iff] at key
  refine Restricts.of_arrowIso ?_ key
  have hR := (LeftLocalization.isPullback_fromPreimage p R).paste_horiz
    (IsPullback.of_hasPullback (sliceEnd s) N.hom)
  refine Arrow.isoMk (Over.isoMk hR.isoPullback ?_) (Over.isoMk (Iso.refl _) ?_) ?_
  · change hR.isoPullback.hom ≫ pullback.snd _ _ ≫ R.ι ≫ N.hom = ((R.preimage p).ι ≫ p) ≫ N.hom
    rw [IsPullback.isoPullback_hom_snd_assoc, SSet.Subcomplex.fromPreimage_ι_assoc, Category.assoc]
  · exact Category.id_comp _
  · ext1
    refine pullback.hom_ext ?_ ?_
    · change (hR.isoPullback.hom ≫ pullback.lift _ _ _) ≫ pullback.fst _ N.hom =
        ((R.preimage p).ι ≫ 𝟙 _) ≫ pullback.fst _ _
      rw [Category.assoc, pullback.lift_fst, Category.comp_id]
      exact hR.isoPullback_hom_fst
    · change (hR.isoPullback.hom ≫ pullback.lift _ _ _) ≫ pullback.snd _ N.hom =
        ((R.preimage p).ι ≫ 𝟙 _) ≫ pullback.snd _ _
      rw [Category.assoc, pullback.lift_snd, Category.comp_id]
      exact (hR.isoPullback_hom_snd_assoc _).trans (SSet.Subcomplex.fromPreimage_ι _ _)

/-- **Restriction to a part of the ends** is a trivial fibration on mapping objects, as soon as it
is one on maps out of the arrows out of every end. -/
theorem rlp_precomp_part [SSet.Quasicategory S] [SSet.Quasicategory N.left]
    (R : N.left.Subcomplex) (hW : SSet.leftFibrations W.hom)
    (h : ∀ n : N.left _⦋0⦌, Restricts (subι (sliceEnd n ≫ N.hom) (R.preimage (sliceEnd n))) W) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (precomp (partι N R) W).left :=
  rlp_precomp_of_restricts (partι N R) hW fun s => restricts_arrowsOutMap_part R hW h s

end SatakeTheory
