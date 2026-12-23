import Canon.Lemmas.SatakeTheory.Tori.Mates.ColourMates
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.CrystalWords

/-!
# The part of colours at crystals

Let a torus act on colours through sheaves on the spread prestack of its classifying stack.  The
values of crystals on the unit colour are their pullbacks.  So the arrows of colours that are
colocal for these values are the arrows that the pushforward to tuples of points inverts, and this
pushforward preserves small colimits.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.Tori.nonempty_wordValues_crystals_iso`: the values of crystals on the unit colour.
* `SatakeTheory.Tori.exists_crystalPart`: arrows that are colocal for crystals.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory LanglandsSpectral
  SegalAction
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo mapHo_comp fibreHoAt)

noncomputable section

namespace SatakeTheory.Tori

open LabelledOperator ColourEmbedding

/-- Objects of a fibre of a base change, over a third family. -/
theorem mapHo_comp_fibreHoAt_eq {D : Type (u + 1)} [Category.{0} D] {C M K R S : SSet.{u + 1}}
    {p : C ⟶ nerve D} {κ : M ⟶ C} {pM : M ⟶ nerve D} (hκ : κ ≫ p = pM) {t : M ⟶ R} {r : R ⟶ S}
    {g : nerve D ⟶ S} (s : IsPullback t pM r g) {o : D}
    {f' : K ⟶ (fibre (κ ≫ p) (nerveEquiv.symm o) : SSet.{u + 1})}
    {f : K ⟶ (fibre pM (nerveEquiv.symm o) : SSet.{u + 1})}
    (h : f' ≫ (fibre _ _).ι ≫ t = f ≫ (fibre _ _).ι ≫ t) :
    mapHo f' ⋙ fibreHoAt p κ (nerveEquiv.symm o) = mapHo f ⋙ hoFibre hκ o := by
  subst hκ
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback s (s := nerveEquiv.symm o) rfl
  obtain rfl : f' = f := (cancel_mono e.hom).1 ((cancel_mono (fibre _ _).ι).1 (by
    rw [Category.assoc, Category.assoc, he]
    exact h))
  rfl

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {B : Prestack k}
  {m : ℕ} {E : SSet.{u + 1}} {q : E ⟶ nerve PlainOperator.{u + 1}}
  {col : E ⟶ representationFamily X B} (Y : ColourEmbedding q (representationFamily.proj X B) col)
  (hten : IsTensored (indexFunctor (relabelledProj (representationFamily.proj X B)))
    (mapHo Y.keptMap) (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
  (ht : ForgetsColours m (toModuleAlone
    (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)))
  {P : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (relabelledProj (representationFamily.proj X B))
        (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))}
  (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X B m ≫ (fibre _ _).ι)
  {J : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (Y.keptMap ≫ relabelledProj (representationFamily.proj X B))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
  (hJ : J ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X B m ≫ (fibre _ _).ι)

include hP hJ

/-- The values of crystals on the unit colour are their pullbacks. -/
theorem nonempty_wordValues_crystals_iso : Nonempty (wordValues hten
    ((mapHo (underlyingPullback (spreadProj X B (Labels.{u} m)) ≫ P) ⋙ fibreToFiber _ _) ⋙
      fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht)
        ((mapHo J ⋙ fibreHoAt _ _ _).obj (hoObj (structureSheaf _))) ≅
    mapHo (underlyingPullback (spreadProj X B (Labels.{u} m))) ⋙ mapHo J ⋙ fibreHoAt _ _ _) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨Φ, hΦ, ⟨j⟩, ⟨β⟩⟩ := exists_wordAction_colours_iso Y hten ht hP hJ
  obtain ⟨β'⟩ := nonempty_comp_wordAction_iso β
    (mapHo (underlyingPullback (spreadProj X B (Labels.{u} m))))
  rw [mapHo_comp]
  obtain ⟨i⟩ := nonempty_wordValues_iso β' (j.app _ ≪≫ (LanglandsSpectral.RankOne.colourUnit
    (isCoCartesianFamily_moduleFamilyProj k) _).symm)
  exact ⟨Functor.fullyFaithfulCancelRight Φ (i ≪≫ Functor.isoWhiskerLeft _ j.symm)⟩

variable [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
  [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  (hL : IsPerfectArtinStack (localSystems X B))

include hη hH hL

/-- **Arrows of colours that are colocal for crystals** are those that a functor inverts which
preserves small colimits. -/
theorem exists_crystalPart :
    let t := wordValues hten ((mapHo (underlyingPullback (spreadProj X B (Labels.{u} m)) ≫ P) ⋙
      fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht)
        ((mapHo J ⋙ fibreHoAt _ _ _).obj (hoObj (structureSheaf _)))
    ∃ G : (fibre (pullback.snd (representationFamily.proj X B) (nerveMap colours))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)) : SSet.{u + 1}) ⟶
          QCoh (tuplesDeRham X (Labels.{u} m)), SSet.PreservesSmallColimits.{u} G ∧
      ∀ {x y} (f : x ⟶ y),
        IsColocal t ((hoFibre Y.keptMap_comp _).map f) ↔ IsIso ((mapHo G).map f) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hR := isCoCartesianFibration_representationFamily X B
  obtain ⟨t⟩ := nonempty_wordValues_crystals_iso Y hten ht hP hJ
  obtain ⟨E, hE, hE'⟩ := exists_newColours_of_spreadSheaves X B fun i : Fin (m + 1) => i
  have hJE := mapHo_comp_fibreHoAt_eq Y.keptMap_comp (.of_hasPullback _ _)
    (o := labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (hJ.trans hE'.symm)
  obtain ⟨G, adj, hG, -⟩ :=
    CoarseFunctor.exists_cocontinuous_pushforward_reductive (J := Labels.{u} m) hη hH hL hq
  obtain ⟨F, ⟨a⟩, ⟨a'⟩, -⟩ := exists_adjoints_of_isEquivalence
    (C := underlyingQCat (qcohMonoidal hq (spreadPrestack X B (Labels.{u} m))))
    (D := ⟨_, hE.2.1⟩) (Φ := ObjectProperty.homMk E) hE
  obtain ⟨a⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨a⟩
  obtain ⟨a'⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨a'⟩
  obtain ⟨b⟩ := adj.nonempty_comp a
  have := hE.2.1
  have : Quasicategory (underlyingQCat (qcohMonoidal hq (spreadPrestack X B (Labels.{u} m)))).obj :=
    hE.1
  have := Y.quasicategory_newColours
  have : InnerFibration (pullback.snd (representationFamily.proj X B) (nerveMap colours)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hR).1
  have hp : mapHo (underlyingPullback (spreadProj X B (Labels.{u} m)) ≫ E) ⋙
      hoFibre Y.keptMap_comp _ = mapHo (underlyingPullback (spreadProj X B (Labels.{u} m))) ⋙
        mapHo J ⋙ fibreHoAt _ _ _ :=
    (congrArg (· ⋙ hoFibre Y.keptMap_comp _) (mapHo_comp _ E)).trans
      (congrArg (mapHo (underlyingPullback (spreadProj X B (Labels.{u} m))) ⋙ ·) hJE.symm)
  refine ⟨F.hom ≫ G.hom, PresentableObj.preservesSmallColimits_comp
    (InfinityCat.preservesSmallColimits_of_adjunction a') hG, fun f => ?_⟩
  exact (isColocal_map_iff (E := 𝟭 _) (eqToIso hp ≪≫ t.symm ≪≫ (Functor.leftUnitor _).symm)).trans
    (isColocal_iff_isIso b.homotopyCategoryAdjunction)

end SatakeTheory.Tori
