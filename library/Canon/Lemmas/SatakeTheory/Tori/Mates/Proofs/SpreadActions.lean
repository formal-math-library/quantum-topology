import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourClasses
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.ColourWords

/-!
# Sheaves on the spread prestack as words that act on colours

Let sheaves on the spread prestack act on colours with the same labels.  After an equivalence of the
colours with the monoidal category of sheaves this is the tensor product, for all sheaves and for
the pullbacks of crystals on tuples of points.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.Tori.exists_wordAction_crystals_iso`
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

open LabelledOperator

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {B : Prestack k}
  {m : ℕ} {E : SSet.{u + 1}} {q : E ⟶ nerve PlainOperator.{u + 1}}
  {col : E ⟶ representationFamily X B} (Y : ColourEmbedding q (representationFamily.proj X B) col)
  (hten : IsTensored (indexFunctor (pullback.snd (representationFamily.proj X B)
    (nerveMap (relabel ⋙ PlainOperator.colours)))) (mapHo Y.keptMap)
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
  (ht : ForgetsColours m (toModuleAlone
    (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)))
  {P : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (pullback.snd (representationFamily.proj X B)
      (nerveMap (relabel ⋙ PlainOperator.colours)))
        (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))}
  (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X B m ≫ (fibre _ _).ι)
  {J : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (Y.keptMap ≫ pullback.snd (representationFamily.proj X B)
      (nerveMap (relabel ⋙ PlainOperator.colours)))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
  (hJ : J ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X B m ≫ (fibre _ _).ι)

include hP hJ

/-- Sheaves on the spread prestack, and crystals, act on colours by tensor products. -/
theorem exists_wordAction_crystals_iso :
    ∃ Φ : (mapHo Y.keptMap ⋙ indexFunctor (pullback.snd (representationFamily.proj X B)
        (nerveMap (relabel ⋙ PlainOperator.colours)))).Fiber
          (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) ⥤ sheafColours (spreadPrestack X B (Labels.{u} m)),
      Φ.IsEquivalence ∧
        Nonempty (Φ.obj ((mapHo J ⋙ fibreHoAt _ _ _).obj (hoObj (structureSheaf _))) ≅ 𝟙_ _) ∧
        Nonempty (wordAction hten ((mapHo P ⋙ fibreToFiber _ _) ⋙
          fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht) (𝟭 _) ⋙ Φ ≅
            CategoryTheory.Prod.swap _ _ ⋙ Φ.prod (toSheafColours _) ⋙ tensor _) ∧
        Nonempty (wordAction hten
          ((mapHo (underlyingPullback (spreadProj X B (Labels.{u} m)) ≫ P) ⋙ fibreToFiber _ _) ⋙
            fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht) (𝟭 _) ⋙ Φ ≅
              CategoryTheory.Prod.swap _ _ ⋙ Φ.prod
                (sheafPullback (spreadProj X B (Labels.{u} m)) ⋙ toSheafColours _) ⋙ tensor _) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨Φ, hΦ, ⟨j⟩, ⟨β⟩⟩ := exists_wordAction_colours_iso Y hten ht hP hJ
  obtain ⟨β'⟩ := nonempty_comp_wordAction_iso β
    (mapHo (underlyingPullback (spreadProj X B (Labels.{u} m))))
  refine ⟨Φ, hΦ, ⟨j.app _ ≪≫ (LanglandsSpectral.RankOne.colourUnit
    (isCoCartesianFamily_moduleFamilyProj k) _).symm⟩, ⟨β⟩, ?_⟩
  rw [mapHo_comp]
  exact ⟨β'⟩

end SatakeTheory.Tori
