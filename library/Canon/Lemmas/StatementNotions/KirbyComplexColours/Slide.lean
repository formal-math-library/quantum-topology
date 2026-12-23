/-
A slide among colours gives one among complexes of colours.
-/
import Canon.Lemmas.StatementNotions.KirbyComplexColours.IndExtensions
import Canon.Lemmas.StatementNotions.KirbyComplexColours.MatExtension
import Canon.Lemmas.StatementNotions.KirbyComplexColours.SlideStages
import Canon.Lemmas.StatementNotions.KirbyComplexColours.Termwise

/-!
# From colours to complexes of colours

Let the extensions of two functors to colours agree with the formal colimit of a sequence at one
place, naturally in the others.  Then the stages of the two towers of total complexes with the
sequence in degree zero there have isomorphic degreewise colimits, hence isomorphic colimits up to
homotopy, and so do the extensions of the two functors to complexes of colours and their formal
colimits.

## Main results

* `FoamCat.KirbyComplexes.nonempty_iso_complexSlide`.
-/

noncomputable section

universe u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

attribute [local instance] FoamCat.Indization.preadditive
  FoamCat.KirbyComplexes.yonedaMatAdditive

namespace FoamCat.KirbyComplexes

section Classes

variable {C : Type u} [Category.{0} C] [Preadditive C] {E : Type u'} [Category.{0} E]
  [Preadditive E] {m : ℕ} {T : Type*} [Category T]

/-- Natural isomorphisms on tuples of complexes descend to homotopy classes. -/
theorem nonempty_iso_of_pi_strictClass
    {F G : (Fin m → BoundedHomotopyCategory (Mat_ C)) ⥤ T}
    (e : Functor.pi (fun _ : Fin m => strictClass C) ⋙ F ≅
      Functor.pi (fun _ : Fin m => strictClass C) ⋙ G) : Nonempty (F ≅ G) :=
  ⟨NatIso.ofComponents (fun X => e.app (strictOf X)) fun {X Y} φ => by
    have h : (Functor.pi fun _ : Fin m => strictClass C).map (representatives φ) = φ :=
      funext fun j => ObjectProperty.hom_ext _ (quotient_representatives φ j)
    have key := e.hom.naturality (representatives φ)
    simp only [Functor.comp_map, h] at key
    exact key⟩

variable {r : ℕ} {Φ : (Fin r → C) ⥤ E} (hΦ : AdditiveInEach Φ)

/-- On classes of chain maps the functor on homotopy classes is the total complex. -/
def totalClassIso :
    Functor.pi (fun _ : Fin r => strictClass C) ⋙ totalFunctor hΦ ≅
      totalStrict hΦ ⋙ strictClass E :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {X Y} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact ObjectProperty.hom_ext _
      (quotient_totalMap_eq hΦ _ f fun j => quotient_representatives _ j)

variable {n : ℕ} (i : Fin (n + 1)) (S : ℕ ⥤ Mat_ C) {Φ : (Fin (n + 1) → C) ⥤ E}
  (hΦ : AdditiveInEach Φ) {S' : ℕ ⥤ BoundedHomotopyCategory (Mat_ C)}

/-- The colimit up to homotopy of the stage towers, on classes. -/
def stageClassIso (e : (S ⋙ zeroComplex C) ⋙ strictClass C ≅ S') :
    stageTowers i S hΦ ⋙ classColim E ≅
      Functor.pi (fun _ : Fin n => strictClass C) ⋙
        stageColim i S' (totalFunctor hΦ ⋙ Ind.yoneda) :=
  Functor.isoWhiskerLeft (insertStages i (S ⋙ zeroComplex C))
      (Functor.isoWhiskerRight ((Functor.whiskeringRight ℕ _ _).mapIso
        (Functor.isoWhiskerRight (totalClassIso hΦ).symm Ind.yoneda)) colim) ≪≫
    Functor.isoWhiskerRight (insertStagesIso i (strictClass C) e)
      ((Functor.whiskeringRight ℕ _ _).obj (totalFunctor hΦ ⋙ Ind.yoneda) ⋙ colim)

end Classes

variable {k : Type} [CommRing k] {D : Type 1} [Category.{0} D] [Preadditive D]
  [HasFiniteBiproducts D] {n : ℕ} (i : Fin (n + 1)) (S : ℕ ⥤ AnnularBarNatan k)
  {Φ Φ' : (Fin (n + 1) → ShiftedDottedTL k) ⥤ D}
  {Ψ₀ Ψ₀' : (Fin (n + 1) → AnnularColour k) ⥤ Ind D}

/-- The colimit of the sequence at the place `i` among colours, at the stages. -/
theorem nonempty_iso_stageValues (hΦ : AdditiveInEach Φ)
    (hΨ : IsColourExtension (Φ ⋙ Ind.yoneda) Ψ₀) :
    Nonempty (Functor.pi (fun _ : Fin n => toKaroubi (AnnularBarNatan k) ⋙ Ind.yoneda) ⋙
        otherPlaces (AnnularColour k) i ⋙
        Prod.sectL ({j : Fin (n + 1) // j ≠ i} → AnnularColour k)
          (colimit (S ⋙ toKaroubi _ ⋙ Ind.yoneda)) ⋙ colourInsert i ⋙ Ψ₀ ⋙ indToMat D ≅
      stageValues i S hΦ) := by
  obtain ⟨t⟩ := nonempty_iso_tupleMatrix hΦ hΨ
  refine ⟨stageColimIso i S (toKaroubi (AnnularBarNatan k) ⋙ Ind.yoneda) (fun Y => ⟨?_⟩) t⟩
  intro J _ _
  have := (hΨ.preservesFilteredColimits i Y).preserves_filtered_colimits J
  exact inferInstanceAs (PreservesColimitsOfShape J
    ((Prod.sectR Y _ ⋙ colourInsert i ⋙ Ψ₀) ⋙ indToMat D))

/-- **A slide among colours at the colimit of a sequence gives one among complexes of colours.** -/
theorem nonempty_iso_complexSlide (hΦ : AdditiveInEach Φ) (hΦ' : AdditiveInEach Φ')
    (hΨ₀ : IsColourExtension (Φ ⋙ Ind.yoneda) Ψ₀) (hΨ₀' : IsColourExtension (Φ' ⋙ Ind.yoneda) Ψ₀')
    (slide : Prod.sectL ({j : Fin (n + 1) // j ≠ i} → AnnularColour k)
        (colimit (S ⋙ toKaroubi _ ⋙ Ind.yoneda)) ⋙ colourInsert i ⋙ Ψ₀ ≅
      Prod.sectL ({j : Fin (n + 1) // j ≠ i} → AnnularColour k)
        (colimit (S ⋙ toKaroubi _ ⋙ Ind.yoneda)) ⋙ colourInsert i ⋙ Ψ₀')
    {Θ Θ' : (Fin (n + 1) → ComplexColour k) ⥤ BoundedHomotopyCategory (Mat_ D)}
    {Ψ Ψ' : (Fin (n + 1) → Ind (ComplexColour k)) ⥤ Ind (BoundedHomotopyCategory (Mat_ D))}
    (hΘ : IsTermwiseExtension Φ Θ) (hΨ : IsIndExtension Θ Ψ)
    (hΘ' : IsTermwiseExtension Φ' Θ') (hΨ' : IsIndExtension Θ' Ψ') :
    Nonempty (Prod.sectL ({j : Fin (n + 1) // j ≠ i} → Ind (ComplexColour k))
        (colimit (S ⋙ ComplexColour.inDegreeZero k ⋙ Ind.yoneda)) ⋙ colourInsert i ⋙ Ψ ≅
      Prod.sectL ({j : Fin (n + 1) // j ≠ i} → Ind (ComplexColour k))
        (colimit (S ⋙ ComplexColour.inDegreeZero k ⋙ Ind.yoneda)) ⋙ colourInsert i ⋙ Ψ') := by
  obtain ⟨v⟩ := nonempty_iso_stageValues i S hΦ hΨ₀
  obtain ⟨v'⟩ := nonempty_iso_stageValues i S hΦ' hΨ₀'
  let η : stageValues i S hΦ ≅ stageValues i S hΦ' :=
    v.symm ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
      (Functor.isoWhiskerRight slide (indToMat D))) ≪≫ v'
  obtain ⟨β⟩ := nonempty_iso_towerColimit_stageTowers i S hΦ hΦ' η
  obtain ⟨γ⟩ := nonempty_iso_classColim β
  let e : (S ⋙ zeroComplex (ShiftedDottedTL k)) ⋙ strictClass (ShiftedDottedTL k) ≅
      S ⋙ ComplexColour.inDegreeZero k :=
    NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm
  obtain ⟨stages⟩ := nonempty_iso_of_pi_strictClass
    ((stageClassIso i S hΦ e).symm ≪≫ γ ≪≫ stageClassIso i S hΦ' e)
  obtain ⟨θ⟩ := nonempty_iso_totalFunctor hΦ hΘ
  obtain ⟨θ'⟩ := nonempty_iso_totalFunctor hΦ' hΘ'
  obtain ⟨ρ⟩ := hΨ.restriction
  obtain ⟨ρ'⟩ := hΨ'.restriction
  let z := stageColimIso i (S ⋙ ComplexColour.inDegreeZero k) (Ind.yoneda (C := ComplexColour k))
    (hΨ.preservesFilteredColimits i) (ρ ≪≫ Functor.isoWhiskerRight θ Ind.yoneda)
  let z' := stageColimIso i (S ⋙ ComplexColour.inDegreeZero k) (Ind.yoneda (C := ComplexColour k))
    (hΨ'.preservesFilteredColimits i) (ρ' ≪≫ Functor.isoWhiskerRight θ' Ind.yoneda)
  exact nonempty_iso_otherObjects i _ hΨ.preservesFilteredColimits hΨ'.preservesFilteredColimits
    (z ≪≫ stages ≪≫ z'.symm)

end FoamCat.KirbyComplexes

end
