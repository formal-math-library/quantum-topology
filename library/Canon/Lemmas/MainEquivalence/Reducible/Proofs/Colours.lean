import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableDetection
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.EvaluationFibres
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.DeterminedPowers
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.EntryRestriction

/-!
# Colours of a family of local systems

Let `σ` be a family over `T` of local systems with values in `B` on a curve `X`.  A colour is a
sheaf on `T` that is the homology along the tuples of points of `X` of the product of a crystal on
the tuples with the values of `σ` at the points in some sheaves on `B`.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsColour σ v N E`: the sheaf `E` is the colour of `v` and `N`.
* `SatakeTheory.MainEquivalence.exists_isColour`: colours exist.
* `SatakeTheory.MainEquivalence.IsColour.pullback`: pullbacks of colours are colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
open SatakeTheory.CoarseFunctor SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A composite with a functor that commutes with another one. -/
theorem nonempty_comp_iso_of_square {A C D : Type*} [Category* A] [Category* C] [Category* D]
    {F : A ⥤ C} {G : C ⥤ C} {R : C ⥤ D} {G' : D ⥤ D} {K : A ⥤ D} (h : F ⋙ R = K)
    (i : Nonempty (G ⋙ R ≅ R ⋙ G')) : Nonempty ((F ⋙ G) ⋙ R ≅ K ⋙ G') := by
  subst h
  exact i.map fun i => Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F i ≪≫
    (Functor.associator _ _ _).symm

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {T T' B B' : Prestack k} {ι : Type u} [Fintype ι]

/-- The class on `T × X^ι` of a family of classes on `B`: the product of their pullbacks along the
values at the entries. -/
def valuesClass (σ : prod T (schemeDeRham X) ⟶ B) (v : ι → SheafClasses B) :
    SheafClasses (prod T (tuplesDeRham X ι)) :=
  ∏ i, pullbackClass (prod.map (𝟙 T) (entryPoint X i) ≫ σ) (v i)

/-- The functor from crystals on the tuples that tensors with the values of `σ`. -/
abbrev valuesFunctor (σ : prod T (schemeDeRham X) ⟶ B) (v : ι → SheafClasses B) :
    qcohHo.obj (op (tuplesDeRham X ι)) ⥤ qcohHo.obj (op (prod T (tuplesDeRham X ι))) :=
  sheafPullback (prod.snd T (tuplesDeRham X ι)) ⋙ tensorClass (valuesClass σ v)

/-- The sheaf `E` on `T` is **the colour** of the sheaves `v` on `B` and the crystal `N` on the
tuples of points: its homology along the tuples of the product of `N` with the values of `σ` at the
points. -/
def IsColour (σ : prod T (schemeDeRham X) ⟶ B) (v : ι → SheafClasses B)
    (N : qcohHo.obj (op (tuplesDeRham X ι))) (E : qcohHo.obj (op T)) : Prop :=
  ∃ η : (valuesFunctor σ v).obj N ⟶ (sheafPullback (prod.fst T (tuplesDeRham X ι))).obj E,
    (sheafPullback (prod.fst T (tuplesDeRham X ι))).IsUniversalArrowTo η

/-- Values after a map of the sheaves on `B`. -/
theorem valuesClass_comp (σ : prod T (schemeDeRham X) ⟶ B) (f : B ⟶ B')
    (v : ι → SheafClasses B') :
    valuesClass (σ ≫ f) v = valuesClass σ fun i => pullbackClass f (v i) :=
  Finset.prod_congr rfl fun i _ => by
    rw [pullbackClass_pullbackClass, Category.assoc]

/-- Values of a pullback of the family. -/
theorem valuesClass_prodMap (r : T' ⟶ T) (σ : prod T (schemeDeRham X) ⟶ B)
    (v : ι → SheafClasses B) : valuesClass (prod.map r (𝟙 _) ≫ σ) v =
      pullbackClass (prod.map r (𝟙 (tuplesDeRham X ι))) (valuesClass σ v) := by
  rw [valuesClass, valuesClass, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pullbackClass_pullbackClass, ← Category.assoc, ← Category.assoc, prod.map_map, prod.map_map,
    Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]

/-- **Colours exist** on a proper curve. -/
theorem exists_isColour [IsProper X.hom] (σ : prod T (schemeDeRham X) ⟶ B) (v : ι → SheafClasses B)
    (N : qcohHo.obj (op (tuplesDeRham X ι))) : ∃ E, IsColour σ v N E :=
  have ⟨E, η, h, _⟩ := (isUniversallyLeftAdjointable_prodFst_tuplesDeRham
    (S := T) X ι).exists_isKeptUniversal (isEquivalence_toAnimated k) _
  ⟨E, η, h⟩

/-- Sheaves on the tuples with a map to `B` near their points, restricted to a family. -/
theorem nonempty_spreadFunctor_iso {ρ : prod T (tuplesDeRham X ι) ⟶ spreadPrestack X B ι}
    {σ : prod T (schemeDeRham X) ⟶ B} (h₀ : ρ ≫ spreadProj X B ι = prod.snd T _)
    (h : ∀ i, ρ ≫ entryValue X B i = prod.map (𝟙 T) (entryPoint X i) ≫ σ)
    (v : ι → SheafClasses B) :
    Nonempty (spreadFunctor X v ⋙ sheafPullback ρ ≅ valuesFunctor σ v) := by
  have h' : pullbackClass ρ (spreadClass X v) = valuesClass σ v := by
    rw [spreadClass, map_prod]
    exact Finset.prod_congr rfl fun j _ => by rw [pullbackClass_pullbackClass, h]
  refine nonempty_comp_iso_of_square ((sheafPullback_comp _ _).symm.trans
    (congrArg sheafPullback h₀)) ?_
  rw [← h']
  exact nonempty_tensorClass_comp_sheafPullback_iso ρ (spreadClass X v)

/-- The values of the universal local system. -/
theorem nonempty_restrictToTuple_iso (v : ι → SheafClasses B) :
    Nonempty (spreadFunctor X v ⋙ sheafPullback (restrictToTuple X B ι) ≅
      valuesFunctor (universalMap X B) v) :=
  nonempty_spreadFunctor_iso (restrictToTuple_comp_spreadProj X B ι)
    (fun i => restrictToTuple_entryValue X B i) v

/-- **Pullbacks of colours** are colours. -/
theorem IsColour.pullback [IsProper X.hom] {σ : prod T (schemeDeRham X) ⟶ B}
    {v : ι → SheafClasses B} {N : qcohHo.obj (op (tuplesDeRham X ι))} {E : qcohHo.obj (op T)}
    (h : IsColour σ v N E) (r : T' ⟶ T) :
    IsColour (prod.map r (𝟙 _) ≫ σ) v N ((sheafPullback r).obj E) := by
  obtain ⟨η, hη⟩ := h
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hT := isUniversallyLeftAdjointable_prodFst_tuplesDeRham (S := T) X ι
  have w : prod.map r (𝟙 (tuplesDeRham X ι)) ≫ prod.fst T _ = prod.fst T' _ ≫ r :=
    prod.map_fst _ _
  have hk := (hT.isLeftAdjointableAt_field (𝟙 T)).isKeptUniversal_of_isPullback
    (leftFibrations_points_prodFst T _) (isPullback_prodMap_fst r _) w hη
  obtain ⟨i⟩ : Nonempty (valuesFunctor σ v ⋙ sheafPullback (prod.map r (𝟙 _)) ≅
      valuesFunctor (prod.map r (𝟙 _) ≫ σ) v) := by
    refine nonempty_comp_iso_of_square ((sheafPullback_comp _ _).symm.trans
      (congrArg sheafPullback ((prod.map_snd _ _).trans (Category.comp_id _)))) ?_
    rw [valuesClass_prodMap]
    exact nonempty_tensorClass_comp_sheafPullback_iso _ _
  exact ⟨i.inv.app N ≫ _, (Functor.IsUniversalArrowTo.precomp_iff _ _).2 hk⟩

end SatakeTheory.MainEquivalence
