import Canon.Lemmas.MainEquivalence.Hecke.LinearFunctors
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourProducts
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.NaturalArrow
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.BundleCrystals
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.BaseTensorAction
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HalfTwistedTensors

/-!
# The action of Hecke colours is linear over crystals on the curve

The Hecke colours of sheaves on the spread prestack act on half-twisted crystals.  The tensor
product of a sheaf with the inverse image of a crystal on a power of the curve acts as the tensor
product of the value of the sheaf with this crystal, naturally in the crystal.  So a map of sheaves
that is the tensor product with a section of a crystal acts as such a tensor product.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.MainEquivalence.IsHeckeValue.exists_areNaturallyEquivalent_tensor`: values of tensor
  products.
* `SatakeTheory.MainEquivalence.IsHeckeValue.nonempty_baseTensor_iso`: on homotopy categories.
* `SatakeTheory.MainEquivalence.exists_hoHeckeValue_tensor_iso`: maps.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat InfinityCat.Operators LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre SatakeTheory.Tori
  SatakeTheory.CoarseFunctor
open Functor.LaxMonoidal (ε)
open LanglandsTheory.RanTuples (Labels)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **Tensor products of inverse images with an object**, on homotopy categories. -/
theorem nonempty_pullback_tensorRight_iso {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}
    (φ : Y ⟶ Z) {T} (hT : (sheafTensor Y).IsTensorProduct T) (O : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (toSheafColours Z ⋙ colourPullback φ ⋙ tensorRight ((toSheafColours Y).obj (hoObj O)) ≅
      (hoFunctor.map (lift (underlyingPullback φ) (SSet.const O) ≫ T)).toFunctor ⋙
        toSheafColours Y) := by
  obtain ⟨i⟩ := nonempty_tensor_families_iso hT (underlyingPullback φ) (SSet.const O)
  let I : toSheafColours Z ⋙ colourPullback φ ≅
      (hoFunctor.map (underlyingPullback φ)).toFunctor ⋙ toSheafColours Y :=
    underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ)
  obtain ⟨j⟩ := nonempty_tensorRight_iso_const (hoFunctor.map (underlyingPullback φ)).toFunctor
    (toSheafColours Y) (𝟭 (sheafColours Y)) (toSheafColours Y) O
  exact ⟨Functor.isoWhiskerRight I (tensorRight _) ≪≫ j ≪≫ i⟩

section Values

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {n : ℕ}
  {a : heckeColours k H X n ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} n))} (ha : IsHeckeValue hC a)
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) (hI : IsIdentityOnTuples S)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {T} (hT : (sheafTensor (spreadPrestack X BG (Labels.{u} n))).IsTensorProduct T)
  (O : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌)
  (y : (halfTwisted L : SSet.{u + 1}) _⦋0⦌)

include ha hI hL hA hT

/-- **Values of tensor products with crystals on the tuples**, naturally in the crystal. -/
theorem IsHeckeValue.exists_areNaturallyEquivalent_tensor
    {T'} (hT' : (sheafTensor (rootedTuples L (n + 1)).deRham).IsTensorProduct T') :
    let F := fromSpreadSheaves X BG n ≫ fibreMap S hS.choose _
    ∃ N : (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X (Labels.{u} n)),
      N ≫ (halfTwistedProd L _).ι = lift (underlyingPullback (actingTuple L id))
        (SSet.const ((lift F (SSet.const y) ≫ a).app _ O).1) ≫ T' ∧
      AreNaturallyEquivalent N ((lift (underlyingPullback (spreadProj X BG (Labels.{u} n)))
        (SSet.const O) ≫ T) ≫ lift F (SSet.const y) ≫ a) := by
  intro F
  have := quasicategory_dgAlgebra k
  let K : SSet.{u + 1} := QCoh (tuplesDeRham X (Labels.{u} n))
  let V := (lift F (SSet.const y) ≫ a).app _ O
  let N : K ⟶ halfTwistedProd L (pointsStack X (Labels.{u} n)) :=
    Subcomplex.lift (lift (underlyingPullback (actingTuple L id)) (SSet.const V.1) ≫ T')
      (range_le_fullSubcomplex _ fun v => (vertex_mem_fullSubcomplex_iff _).1
        (mem_halfTwistedProd_tuplePart V.2 v (by
          rw [sheafClass_lift_tensor (hq := isCoCartesianFamily_moduleFamilyProj k) hT',
            const_app_zero, mul_comm, pullbackClass_sheafClass, actingTuple_eq_tuplePart])))
  have hN : N ≫ (halfTwistedProd L _).ι =
      lift (underlyingPullback (actingTuple L id)) (SSet.const V.1) ≫ T' := Subcomplex.lift_ι _ _
  refine ⟨N, hN, ?_⟩
  let t := lift (𝟙 K ≫ underlyingPullback (spreadProj X BG (Labels.{u} n))) (SSet.const O) ≫ T
  obtain ⟨_, _, _, ht⟩ := exists_isPointwiseTensorOf_pair hT (areNaturallyEquivalent_refl t)
  obtain ⟨_, _, _, hu⟩ := exists_isPointwiseTensorOf_pair hT'
    (P := 𝟙 K ≫ underlyingPullback (actingTuple L id))
    (Q := SSet.const V ≫ (halfTwistedProd L _).ι) (b := N ≫ (halfTwistedProd L _).ι) (by
      rw [Category.id_comp, SSet.const_comp, hN]
      exact areNaturallyEquivalent_refl _)
  have hM := ha.isAction (lift (SSet.const O ≫ F) (SSet.const y : K ⟶ _)) (lift_fst _ _)
    (lift_snd _ _)
  have e : lift (SSet.const O ≫ F) (SSet.const y : K ⟶ _) ≫ a = SSet.const V :=
    (congrArg (lift _ · ≫ a) (SSet.comp_const (SSet.const O) y).symm).trans
      ((comp_lift_assoc _ _ _ _).symm.trans (SSet.const_comp O _))
  rw [e] at hM
  have h₁ := hM.tensor_base hS hI hC hL hA ht.isTensorOfSheaves
    ((carries_halfTwistedFst hC hA (relabelModule _ Fin.elim0)).precomp (SSet.const y)) hu
  have h₂ := ha.isAction (lift (t ≫ F) (SSet.const y)) (lift_fst _ _) (lift_snd _ _)
  have := (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} n))).quasicategory
  refine (congrArg (AreNaturallyEquivalent N) ?_).mp
    ((isEquivalence_crystalsToFibre hC (n + 1)).cancel_right (h₁.unique hC hL hA h₂))
  rw [comp_lift_assoc, SSet.comp_const]
  rfl

/-- **Values of tensor products with crystals on the tuples**, on homotopy categories. -/
theorem IsHeckeValue.nonempty_baseTensor_iso :
    let G := (hoFunctor.map (lift (fromSpreadSheaves X BG n ≫ fibreMap S hS.choose _)
      (SSet.const y) ≫ a)).toFunctor ⋙ tupleColours L (n + 1)
    Nonempty (toSheafColours (tuplesDeRham X (Labels.{u} n)) ⋙
      colourPullback (actingTuple L id) ⋙ tensorRight (G.obj (hoObj O)) ≅
        (hoFunctor.map (lift (underlyingPullback (spreadProj X BG (Labels.{u} n)))
          (SSet.const O) ≫ T)).toFunctor ⋙ G) := by
  intro G
  obtain ⟨T', hT'⟩ := FoundationalLemmas.exists_isTensorProduct
    (sheafTensor (rootedTuples L (n + 1)).deRham)
  obtain ⟨N, hN, hNT⟩ := ha.exists_areNaturallyEquivalent_tensor hS hI hL hA hT O y hT'
  have := (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} n))).quasicategory
  have := (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} n))).quasicategory
  obtain ⟨e⟩ := hNT.nonempty_iso_hoFunctor
  obtain ⟨i⟩ := nonempty_pullback_tensorRight_iso (actingTuple L id) hT'
    ((lift (fromSpreadSheaves X BG n ≫ fibreMap S hS.choose _) (SSet.const y) ≫ a).app _ O).1
  rw [← hN, hoFunctor.map_comp] at i
  rw [hoFunctor.map_comp (lift (underlyingPullback (spreadProj X BG (Labels.{u} n))) _ ≫ T)] at e
  exact ⟨i ≪≫ Functor.isoWhiskerRight e (tupleColours L (n + 1))⟩

end Values

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {BG : Prestack k} {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}

/-- **The action of Hecke colours is linear over crystals on the curve**: the tensor product of
a sheaf with a section of a crystal on the tuples acts as the tensor product of the value of the
sheaf with this section. -/
theorem exists_hoHeckeValue_tensor_iso (hG : HopfAlgebra.IsReductive k H)
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S) (hI : IsIdentityOnTuples S) {n : ℕ}
    {a : heckeColours k H X n ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} n))} (ha : IsHeckeValue hC a)
    {P : sheafColours (tuplesDeRham X (Labels.{u} n))} {v : 𝟙_ _ ⟶ P}
    {C C' : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} n)))}
    {A : sheafColours (spreadPrestack X BG (Labels.{u} n))}
    (c : (toSheafColours (spreadPrestack X BG (Labels.{u} n))).obj C ≅ A)
    (c' : (toSheafColours (spreadPrestack X BG (Labels.{u} n))).obj C' ≅
      A ⊗ (colourPullback (spreadProj X BG (Labels.{u} n))).obj P) {f : C ⟶ C'}
    (hf : (toSheafColours (spreadPrestack X BG (Labels.{u} n))).map f ≫ c'.hom =
      c.hom ≫ (ρ_ A).inv ≫ A ◁ (ε (colourPullback (spreadProj X BG (Labels.{u} n))) ≫
        (colourPullback (spreadProj X BG (Labels.{u} n))).map v)) (y : HoHalfTwisted L) :
    let V (C : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} n)))) :=
      (tupleColours L (n + 1)).obj (((hoHeckeValue hG a).obj ((hoSatake hG hS n).obj C)).obj y)
    ∃ (j : V C ≅ V C) (c'' : V C' ≅ V C ⊗ (colourPullback (actingTuple L id)).obj P),
      (tupleColours L (n + 1)).map (((hoHeckeValue hG a).map ((hoSatake hG hS n).map f)).app y) ≫
        c''.hom = j.hom ≫ (ρ_ (V C)).inv ≫ V C ◁ (ε (colourPullback (actingTuple L id)) ≫
          (colourPullback (actingTuple L id)).map v) := by
  obtain ⟨O, rfl⟩ : ∃ O : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌,
    hoObj O = C := HomotopyCategory.mk_surjective C
  obtain ⟨y, rfl⟩ : ∃ y₀ : (halfTwisted L : SSet.{u + 1}) _⦋0⦌, hoObj y₀ = y :=
    HomotopyCategory.mk_surjective y
  obtain ⟨T, hT⟩ := FoundationalLemmas.exists_isTensorProduct
    (sheafTensor (spreadPrestack X BG (Labels.{u} n)))
  obtain ⟨i⟩ := nonempty_pullback_tensorRight_iso (spreadProj X BG (Labels.{u} n)) hT O
  obtain ⟨i'⟩ := ha.nonempty_baseTensor_iso hS hI (leftFibrations_chains (X := X) hG).1
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ) hT O y
  have (Y : Prestack k) : (toSheafColours Y).IsEquivalence := isEquivalence_underlyingToColours _
  let F := fromSpreadSheaves X BG n ≫ fibreMap S hS.choose _
  have h₁ : F ≫ lift (𝟙 _) (SSet.const y) ≫ a = lift F (SSet.const y) ≫ a := by
    rw [comp_lift_assoc, SSet.comp_const, Category.comp_id]
  have h₂ : (hoFunctor.map (lift F (SSet.const y) ≫ a)).toFunctor =
      hoSatake hG hS n ⋙ (hoHeckeValue hG a).flip.obj (hoObj y) := by
    rw [← h₁, StableHomotopy.map₂_flip_obj]
    exact congrArg Cat.Hom.toFunctor (hoFunctor.map_comp F _)
  rw [h₂] at i'
  exact exists_map_eq_whiskerLeft i i' c c' hf

end SatakeTheory.MainEquivalence

end
