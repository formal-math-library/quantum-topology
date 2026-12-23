import Canon.Lemmas.LanglandsSpectral.SL.Proofs.SpreadPresentable
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.DistinctCharacters
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Generation
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Parts

/-!
# The functors of families of characters

For a classifying stack of a torus with its characters, the functor from crystals on the tuples of
points to sheaves on the spread prestack that is given by a family of characters has a right
adjoint.  It comes from a map of infinity-categories, and maps that agree after this one are
isomorphic on the values of the functor.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.Tori.nonempty_twistedPullback_iso_characterFunctor`
* `SatakeTheory.Tori.nonempty_characterFunctor_comp_iso`
* `SatakeTheory.Tori.isZero_of_characters`
* `SatakeTheory.Tori.isLeftAdjoint_characterFunctor`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SSet LanglandsSpectral DerivedGeometry.Prestack
open SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.Tori

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) {B : Prestack k}
  {Λ : Type u} [AddCommGroup Λ] (χ : Multiplicative Λ →* (SheafClasses B)ˣ) {ι : Type u} [Fintype ι]

section Values

variable [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))
  {T : (QCoh (spreadPrestack X B ι) : SSet.{u + 1}) ⊗ (QCoh (spreadPrestack X B ι) :
    SSet.{u + 1}) ⟶ (QCoh (spreadPrestack X B ι) : SSet.{u + 1})}
  (hT : (qcohMonoidal hq (spreadPrestack X B ι)).IsTensorProduct T) {l : ι → Λ}
  {O : (QCoh (spreadPrestack X B ι) : SSet.{u + 1}) _⦋0⦌}
  (hO : sheafClass O = characterClass X χ ι (.ofAdd l))

include hT hO

/-- **The functor of a family of characters** comes from a map of infinity-categories. -/
theorem nonempty_twistedPullback_iso_characterFunctor :
    Nonempty ((hoFunctor.map (twistedPullback hq (spreadProj X B ι) T O).hom).toFunctor ≅
      characterFunctor X χ l) := by
  obtain ⟨i⟩ := nonempty_twist_iso_tensorClass hq hT O
  rw [hO] at i
  exact ⟨eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)) ≪≫
    Functor.isoWhiskerLeft (sheafPullback (spreadProj X B ι)) i⟩

/-- Maps that agree on sheaves with a family of characters. -/
theorem nonempty_characterFunctor_comp_iso {V : SSet.{u + 1}} [Quasicategory V]
    {f g : (QCoh (spreadPrestack X B ι) : SSet.{u + 1}) ⟶ V}
    (h : AreNaturallyEquivalent ((twistedPullback hq (spreadProj X B ι) T O).hom ≫ f)
      ((twistedPullback hq (spreadProj X B ι) T O).hom ≫ g)) :
    Nonempty (characterFunctor X χ l ⋙ (hoFunctor.map f).toFunctor ≅
      characterFunctor X χ l ⋙ (hoFunctor.map g).toFunctor) := by
  have := (underlyingQCat (qcohMonoidal hq (tuplesDeRham X ι))).property
  obtain ⟨i⟩ := nonempty_twistedPullback_iso_characterFunctor X χ hq hT hO
  obtain ⟨j⟩ := h.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_comp] at j
  exact ⟨Functor.isoWhiskerRight i.symm _ ≪≫ j ≪≫ Functor.isoWhiskerRight i _⟩

end Values

variable [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
  (hχ : HasWeights B fun l : Λ => (χ (.ofAdd l) : SheafClasses B))

include hη hχ

/-- **Characters detect sheaves on the spread prestack** of a classifying stack. -/
theorem isZero_of_characters {Z : qcohHo.obj (op (spreadPrestack X B ι))}
    (hZ : ∀ l N, Subsingleton ((characterFunctor X χ l).obj N ⟶ Z)) : IsZero Z :=
  isZero_of_characterFunctor X χ
    (fun _ _ _ hG => isZero_of_distinctCharacters X hη.2.1 χ hχ hG) hZ

/-- **The functors of families of characters have right adjoints.** -/
theorem isLeftAdjoint_characterFunctor [Nonempty ι] (hH : HopfAlgebra.IsReductive k H) (l : ι → Λ) :
    (characterFunctor X χ l).IsLeftAdjoint := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (spreadPrestack X B ι))
  choose O hO using fun l : ι → Λ => exists_sheafClass_eq
    (characterClass X χ ι (.ofAdd l) : SheafClasses (spreadPrestack X B ι))
  have : Quasicategory ((spreadSheaves X B).obj (ULift.up ⟨ι⟩)) := quasicategory_qcoh _
  obtain ⟨P, hP, -⟩ := exists_characterParts hq X χ
    (isPresentable_spreadSheaves X hη hH (ULift.up ⟨ι⟩))
    (fun _ => isZero_of_characters X χ hη hχ) hT hO
  obtain ⟨a⟩ := hP l
  obtain ⟨i⟩ := nonempty_twistedPullback_iso_characterFunctor X χ hq hT (hO l)
  exact (a.homotopyCategoryAdjunction.ofNatIsoLeft i).isLeftAdjoint

end SatakeTheory.Tori

end
