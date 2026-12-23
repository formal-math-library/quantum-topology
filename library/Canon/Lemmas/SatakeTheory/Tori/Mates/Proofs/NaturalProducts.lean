import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.SheafProducts
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.SectionCoproducts

/-!
# Products of the words of crystals

The words that crystals on tuples of points give beside a module with labels have natural products,
which preserve coproducts.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main results

* `SatakeTheory.preservesCoproducts_tensor_const`: tensor products of families of sheaves.
* `SatakeTheory.exists_wordProducts`: natural products of the words of crystals.
-/

universe w u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory LanglandsSpectral
  LanglandsSpectral.RankOne SegalAction
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open LanglandsTheory.RanTuples (Labels wholeObj)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory

open LabelledOperator

/-- Tensoring with a sheaf preserves coproducts of the homotopy category. -/
theorem preservesCoproducts_tensor_const {k : Type u} [Field k] [CharZero k]
    [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)} {Z : Prestack k}
    {T : (QCoh Z : SSet.{u + 1}) ⊗ (QCoh Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})}
    (hT : (qcohMonoidal hq Z).IsTensorProduct T) (V : (QCoh Z : SSet.{u + 1}) _⦋0⦌) (J : Type u) :
    PreservesColimitsOfShape (Discrete J)
      (mapHo (lift (𝟙 (QCoh Z : SSet.{u + 1})) (SSet.const V) ≫ T)) := by
  let U := underlyingToColours (qcohMonoidal hq Z)
  have : U.IsEquivalence := isEquivalence_underlyingToColours _
  obtain ⟨i⟩ := nonempty_tensor_families_iso hT (𝟙 (QCoh Z : SSet.{u + 1})) (SSet.const V)
  have h₁ : mapHomotopyCategory ((truncation 2).map (𝟙 (QCoh Z : SSet.{u + 1}))) = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)
  rw [h₁, mapHomotopyCategory_const] at i
  let c := U.obj (HomotopyCategory.mk V)
  have := Tori.preservesCoproducts_tensorLeft (hq := hq) c J
  have : PreservesColimitsOfShape (Discrete J) (tensorRight c) :=
    preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight c)
  let e : U ⋙ tensorRight c ≅ mapHo (lift (𝟙 (QCoh Z : SSet.{u + 1})) (SSet.const V) ≫ T) ⋙ U :=
    NatIso.ofComponents (fun M => Iso.refl _) (fun f => by simp) ≪≫ i
  have : PreservesColimitsOfShape (Discrete J)
      (mapHo (lift (𝟙 (QCoh Z : SSet.{u + 1})) (SSet.const V) ≫ T) ⋙ U) :=
    preservesColimitsOfShape_of_natIso e
  exact preservesColimitsOfShape_of_reflects_of_preserves _ U

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {n : ℕ}

/-- **Products of the words of crystals.** -/
theorem exists_wordProducts
    {P : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X W)
        (nerveMap (relabel ⋙ PlainOperator.colours)))
          (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n))}
    (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W n ≫ (fibre _ _).ι)
    (ht : ForgetsColours n (toModuleAlone
      (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ n) n)))
    (V : hoFunctor.obj (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1})) :
    ∃ Q : WordProducts ((fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ n) ht).obj
        ((mapHo (underlyingPullback (spreadProj X W (Labels n)) ≫ P) ⋙ fibreToFiber _ _).obj V))
        ((mapHo (underlyingPullback (spreadProj X W (Labels n)) ≫ P) ⋙ fibreToFiber _ _) ⋙
          fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ n) ht),
      ∀ J : Type u, PreservesColimitsOfShape (Discrete J) Q.shift := by
  have := quasicategory_dgAlgebra k
  obtain ⟨V, rfl⟩ : ∃ V' : (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌,
    HomotopyCategory.mk V' = V := HomotopyCategory.mk_surjective V
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) (tuplesDeRham X (Labels.{u} n)))
  obtain ⟨Q, hQ⟩ := exists_wordProducts_pullback (spreadProj X W (Labels.{u} n)) hT hP ht V
  exact ⟨Q, hQ ▸ preservesCoproducts_tensor_const hT V⟩

end SatakeTheory

end
