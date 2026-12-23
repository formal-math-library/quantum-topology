import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.BaseChange
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourSquare
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.PullbackColours
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.TriangulatedColours
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.EvaluationFibresAffine
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.EvaluationRoundTrip
import Canon.Lemmas.SatakeTheory.Tori.Characters.Couniversal
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SheafWeights
import Canon.Lemmas.SatakeTheory.Tori.Localisation.CouniversalTensor

/-!
# Functions on fibre products along an affine map

Let `b : U ⟶ V` be an affine map of prestacks and `T` the direct image of the unit along `b`.  The
direct image of an inverse image along the base change of `b` under any map is the tensor product
with the inverse image of `T`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.10.

## Main results

* `MainEquivalence.exists_couniversal_comp`: equivalences.
* `MainEquivalence.exists_couniversal_fibreProduct`: the tensor products.
-/

universe u

open CategoryTheory MonoidalCategory InfinityCat DerivedGeometry DerivedGeometry.Prestack
open LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {U V X Y : Prestack k}

/-- A couniversal arrow to an inverse image gives one for the inverse images under an
equivalence. -/
theorem exists_couniversal_comp {θ : Y ⟶ X} (hθ : IsPointwiseEquivalence θ) {q : X ⟶ V} {r : Y ⟶ V}
    (h : θ ≫ q = r) {M N : ColoursQCoh hm V}
    {β : (pullbackColourMap hm q).obj M ⟶ (pullbackColourMap hm q).obj N}
    (hβ : ∀ Z, Function.Bijective fun φ : Z ⟶ M => (pullbackColourMap hm q).map φ ≫ β) :
    ∃ β' : (pullbackColourMap hm r).obj M ⟶ (pullbackColourMap hm r).obj N,
      ∀ Z, Function.Bijective fun φ : Z ⟶ M => (pullbackColourMap hm r).map φ ≫ β' := by
  subst h
  have : (pullbackColourMap hm θ).IsEquivalence := Tori.isEquivalence_colourPullback hθ
  let e := pullbackColourMapComp hm θ q
  exact ⟨_, bijective_map_comp_iso ((bijective_map_comp_equivalence_iff (UC := 𝟭 _)
    (e ≪≫ (Functor.leftUnitor _).symm) β).2 hβ) (e.hom.app N)⟩

/-- **Direct images from a fibre product along an affine map** are tensor products. -/
theorem exists_couniversal_fibreProduct {b : U ⟶ V} (hb : IsAffineMorphism (Hom.points b))
    {T : ColoursQCoh hm V} {α : (pullbackColourMap hm b).obj T ⟶ 𝟙_ _}
    (hα : ∀ Z, Function.Bijective fun φ : Z ⟶ T => (pullbackColourMap hm b).map φ ≫ α) (g : X ⟶ V)
    (N : ColoursQCoh hm X) :
    ∃ β : (pullbackColourMap hm (fibreProduct.fst g b)).obj ((pullbackColourMap hm g).obj T ⊗ N) ⟶
        (pullbackColourMap hm (fibreProduct.fst g b)).obj N,
      ∀ Z, Function.Bijective fun φ : Z ⟶ (pullbackColourMap hm g).obj T ⊗ N =>
        (pullbackColourMap hm (fibreProduct.fst g b)).map φ ≫ β := by
  -- the path replacement of `b` is an affine left fibration with the same direct image
  let p := pathReplacement.proj b
  let j := pathReplacement.incl b
  have hp := pathReplacement.leftFibrations_points b
  have ha : IsAffineMorphism (Hom.points p) :=
    isAffineMorphism_points_of_dgPointsMap _ ((isAffineMorphism_pathReplacement_iff b).2 hb)
  have : (pullbackColourMap hm j).IsEquivalence :=
    Tori.isEquivalence_colourPullback (isPointwiseEquivalence_of_section
      (pathReplacement.incl_snd b) (pathFibreProduct.trivialFibrations_snd_id b.hom V.property))
  obtain ⟨η, hη⟩ : ∃ η : (pullbackColourMap hm p).obj T ⟶ 𝟙_ _,
      ∀ Z, Function.Bijective fun φ : Z ⟶ T => (pullbackColourMap hm p).map φ ≫ η := by
    let e := pullbackColourMapComp hm j p ≪≫
      eqToIso (congrArg (fun f => pullbackColourMap hm f) (pathReplacement.incl_proj b))
    let i := Functor.Monoidal.εIso (pullbackColourMap hm j)
    obtain ⟨η, h⟩ := (pullbackColourMap hm j).map_surjective (e.hom.app T ≫ α ≫ i.hom)
    refine ⟨η, (Tori.bijective_equivalence_comp_iff _ _ i.symm η).1 fun Z =>
      (congrArg Function.Bijective (funext fun φ => ?_)).mp
        ((e.app Z).symm.homFromEquiv.bijective.comp (hα Z))⟩
    have hn := e.hom.naturality_assoc φ α
    rw [h]
    simpa [Iso.homFromEquiv] using hn.symm
  -- base change
  let a := fibreProduct.toPathReplacement g b
  let q := fibreProduct.fst g b
  have sq := isPullback_points_toPathReplacement g b
  have hql : SSet.leftFibrations (Hom.points q) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) sq hp
  have := pointSlice.quasicategory_base V
  have hqa : IsAffineMorphism (Hom.points q) :=
    ha.of_isPullback_over hp V.property (by rw [Hom.points_proj g]; exact X.property) sq
  obtain ⟨_, adj, -⟩ := exists_affineProjection hm p hp ha
  obtain ⟨_, adj', hΓ⟩ := exists_affineProjection hm q hql hqa
  obtain ⟨e, -, -, hE⟩ :=
    exists_baseChangeSquare hm p hp ha g (fibreProduct.toPathReplacement_proj g b) sq
  have := hE adj adj' (𝟙_ _)
  have := (isUniversalArrowTo_op_iff adj η).1 ((isUniversalArrowTo_op_iff_bijective η).2 hη)
  have h : IsIso (adj'.homEquiv _ _ (e.hom.app T ≫ (pullbackColourMap hm a).map η)) :=
    RankOne.map_homEquiv_exchangeMap adj adj' e.hom η ▸ inferInstance
  have h' := (isUniversalArrowTo_op_iff_bijective _).1 ((isUniversalArrowTo_op_iff adj' _).2 h)
  -- the projection formula
  let A := (pullbackColourMap hm a).obj (𝟙_ _)
  have : IsIso (adj'.projectionMapRight A N) := by
    have := hΓ N A
    rw [adj'.projectionMapRight_eq]
    infer_instance
  exact ⟨_, bijective_map_comp_iso (bijective_whiskerRight_of_couniversal adj' h' N)
    (whiskerRightIso (Functor.Monoidal.εIso (pullbackColourMap hm a)).symm _ ≪≫ λ_ _).hom⟩

end MainEquivalence

end
