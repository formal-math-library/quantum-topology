import Canon.Lemmas.LanglandsStatement.RestrictionSquares
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Parts
import Canon.Lemmas.SatakeTheory.Tori.Orbit.PartColimits

/-!
# Parts of the colours of a torus

Colours with labels are sheaves on a spread prestack, and have parts for the families of characters.
On local systems with tuples of points a crystal with a character goes to its pullback tensored with
an invertible sheaf, and the right adjoint of this functor preserves small colimits.  So two
families embedded by the values of colours have parts if these are restrictions to tuples in one of
them and correspond in both.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.Tori.hasParts_of_restriction`
-/

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry InfinityCat DerivedGeometry
  MonoidalCategory CartesianMonoidalCategory
open InfinityCat.SymmetricMonoidalInfinityCategory DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral
open Limits (IsZero pullback.snd pullback.fst)

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) (X : Over (Spec (CommRingCat.of k)))
  [LocallyOfFiniteType X.hom] [IsSeparated X.hom] {B : Prestack k} {Λ : Type u} [AddCommGroup Λ]
  (χ : Multiplicative Λ →* (SheafClasses B)ˣ) {ι : Type u} [Fintype ι]
  {R E₁ E₂ : SSet.{u + 1}} {r : R ⟶ nerve FactorisationOperad.{u + 1}}
  {q₁ : E₁ ⟶ nerve PlainOperator.{u + 1}} {q₂ : E₂ ⟶ nerve PlainOperator.{u + 1}} {col₁ : E₁ ⟶ R}
  {col₂ : E₂ ⟶ R}
  [InnerFibration q₁] [InnerFibration q₂] [InnerFibration r]
  (Y₁ : ColourEmbedding q₁ r col₁) (Y₂ : ColourEmbedding q₂ r col₂)
  {t : (nerve LabelledOperator.{u + 1}) _⦋0⦌}

/-- **The colours of a torus have parts.** -/
theorem hasParts_of_restriction (hW : IsPerfectArtinStack (localSystems X B))
    {hB₀ : Quasicategory (QCoh (spreadPrestack X B ι) : SSet.{u + 1})}
    (hB : InfinityCat.IsPresentable.{u} (QCoh (spreadPrestack X B ι) : SSet.{u + 1}))
    (h : ∀ Z : qcohHo.obj (op (spreadPrestack X B ι)),
      (∀ l N, Subsingleton ((characterFunctor X χ l).obj N ⟶ Z)) → IsZero Z)
    {T : (QCoh (spreadPrestack X B ι) : SSet.{u + 1}) ⊗ (QCoh (spreadPrestack X B ι) :
      SSet.{u + 1}) ⟶ (QCoh (spreadPrestack X B ι) : SSet.{u + 1})}
    (hT : (qcohMonoidal hq (spreadPrestack X B ι)).IsTensorProduct T)
    {O : (ι → Λ) → (QCoh (spreadPrestack X B ι) : SSet.{u + 1}) _⦋0⦌}
    (hO : ∀ l, sheafClass (O l) = characterClass X χ ι (.ofAdd l))
    {E : (QCoh (spreadPrestack X B ι) : SSet.{u + 1}) ⟶
      fibre (pullback.snd r (nerveMap LabelledOperator.colours)) t} (hE : IsEquivalence E)
    (h₂ : ∃ M : (QCoh (localSystemsWithTuples X B ι) : SSet.{u + 1}) ⟶
        fibre (pullback.snd q₂ (nerveMap LabelledOperator.relabel)) t,
      IsEquivalence M ∧ AreNaturallyEquivalent (underlyingPullback (restrictToTuple X B ι) ≫ M)
        (E ≫ fibreMap Y₂.orbit Y₂.orbit_comp t))
    (h₁ : ∀ l, ∃ N, IsEquivalence N ∧ AreNaturallyEquivalent
      ((twistedPullback hq (spreadProj X B ι) T (O l)).hom ≫ E ≫
        fibreMap Y₁.orbit Y₁.orbit_comp t)
      (((twistedPullback hq (spreadProj X B ι) T (O l)).hom ≫ E ≫
        fibreMap Y₂.orbit Y₂.orbit_comp t) ≫ N)) :
    ColourEmbedding.HasParts.{u, u} Y₁ Y₂ t := by
  have hC := hE.2.1
  obtain ⟨P, hP, hP'⟩ := exists_characterParts hq X χ hB h hT hO
  obtain ⟨M, hM, hMv⟩ := h₂
  -- the pullbacks of the characters to local systems with tuples
  have hs : restrictToTuple X B ι ≫ spreadProj X B ι =
      prod.snd (localSystems X B) (tuplesDeRham X ι) :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (restrictToTuple_spreadProj X B ι))
  obtain ⟨T', hT'⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (localSystemsWithTuples X B ι))
  let c : (ι → Λ) → (SheafClasses (localSystemsWithTuples X B ι))ˣ := fun l =>
    Units.map (pullbackClass (restrictToTuple X B ι)) (characterClass X χ ι (.ofAdd l))
  choose N hN using fun l => exists_sheafClass_eq (c l).val
  choose N' hN' using fun l => exists_sheafClass_eq ((c l)⁻¹).val
  have hk : ∀ l, ∃ κ, Nonempty (InfinityCat.Adjunction (twistedPullback hq
      (prod.snd (localSystems X B) (tuplesDeRham X ι)) T' (N l)) κ) ∧
        SSet.PreservesSmallColimits.{u} κ.hom := fun l =>
    exists_adjunction_twistedPullback_prodSnd hq hW (tuplesDeRham X ι) hT'
      ((congrArg₂ (· * ·) (hN l) (hN' l)).trans (c l).mul_inv)
  choose κ hκ hκ' using hk
  refine ColourEmbedding.hasParts_of_equivalence (C := underlyingQCat (qcohMonoidal hq _))
    (E := ObjectProperty.homMk E) hE hP hP' hκ hκ' (fun l => ⟨M, hM, ?_⟩) h₁
  have := hM.1
  have := hM.2.1
  have e := areNaturallyEquivalent_twistedPullback_comp hq (f := spreadProj X B ι) hT
    (restrictToTuple X B ι) hT' (O := O l) (N := N l)
    ((hN l).trans (congrArg (pullbackClass _) (hO l).symm))
  rw [hs] at e
  exact (e.symm.comp_right M).trans (hMv.comp_left (twistedPullback hq (spreadProj X B ι) T
    (O l)).hom)

end SatakeTheory.Tori

end
