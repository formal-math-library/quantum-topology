import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.ReductiveFaithful
import Canon.Lemmas.SatakeTheory.Tori.Mates.ColourMates
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.SpreadActions

/-!
# Crystals that act on colours

Let the sheaves on the spread prestack of the classifying stack of a reductive group be colours.
Crystals on the tuples of points act on them by tensor products with their pullbacks, and these
pullbacks form a full subcategory.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.CoarseFunctor.exists_crystalColours`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory LanglandsSpectral
  SegalAction
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo fibreHoAt)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open LabelledOperator ColourEmbedding

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {B : Prestack k} {m : ℕ} {E : SSet.{u + 1}}
  {q : E ⟶ nerve PlainOperator.{u + 1}} {col : E ⟶ representationFamily X B}
  (Y : ColourEmbedding q (representationFamily.proj X B) col)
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
  {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
  (hH : HopfAlgebra.IsReductive k H) (hL : IsPerfectArtinStack (localSystems X B))

include hP hJ hη hH hL

/-- **Crystals on the tuples of points act on colours** by tensor products with their pullbacks,
which form a full subcategory. -/
theorem exists_crystalColours :
    let p := LanglandsSpectral.colourPullback (spreadProj X B (Labels.{u} m))
    p.Full ∧ p.Faithful ∧
      ∃ Φ : (mapHo Y.keptMap ⋙ indexFunctor (relabelledProj (representationFamily.proj X B))).Fiber
          (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) ⥤ sheafColours (spreadPrestack X B (Labels.{u} m)),
        Φ.IsEquivalence ∧
        Nonempty (Φ.obj ((mapHo J ⋙ fibreHoAt _ _ _).obj (hoObj (structureSheaf _))) ≅ 𝟙_ _) ∧
        Nonempty (wordAction hten
          ((mapHo (underlyingPullback (spreadProj X B (Labels.{u} m)) ≫ P) ⋙ fibreToFiber _ _) ⋙
            fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht) (𝟭 _) ⋙ Φ ≅
              CategoryTheory.Prod.swap _ _ ⋙ Φ.prod (toSheafColours _ ⋙ p) ⋙ tensor _) := by
  intro p
  obtain ⟨h⟩ := nonempty_fullyFaithful_reductive (J := Labels.{u} m) hη hH hL
  obtain ⟨Φ, hΦ, e, -, ⟨β⟩⟩ := Tori.exists_wordAction_crystals_iso Y hten ht hP hJ
  let K := toSheafColours (tuplesDeRham X (Labels.{u} m))
  have (Z : Prestack k) : (toSheafColours Z).IsEquivalence := isEquivalence_underlyingToColours _
  let κ : K ⋙ p ≅ sheafPullback (spreadProj X B (Labels.{u} m)) ⋙ toSheafColours _ :=
    underlyingToColoursIso (LanglandsSpectral.isSymmetricMonoidalFunctor_pullback _)
  have hp : p.FullyFaithful := ((Functor.FullyFaithful.ofFullyFaithful K.inv).comp
    ((h.comp (.ofFullyFaithful (toSheafColours _))).ofIso κ.symm)).ofIso
      (Functor.isoWhiskerRight K.asEquivalence.counitIso p)
  exact ⟨hp.full, hp.faithful, Φ, hΦ, e, ⟨β ≪≫ Functor.isoWhiskerLeft (CategoryTheory.Prod.swap _ _)
    (Functor.isoWhiskerRight (NatIso.prod (Iso.refl Φ) κ.symm) (tensor _))⟩⟩

end SatakeTheory.CoarseFunctor
