import Canon.Lemmas.CategoryTheory.Triangulated.GluedPairLineAdjoint
import Canon.Lemmas.CategoryTheory.Triangulated.PerfectCorepresentation
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjection
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.BoundedCohomology
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.ExtendSums
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.SmallFamily

/-!
# Universal arrows in derived categories of abelian subcategories

An arrow between bounded complexes that is universal among those with cohomology in a class comes
from one in the derived categories of abelian subcategories with the same extensions.  If the class
consists of compact objects and contains generators, this arrow is universal among all objects.

## Main results

* `SatakeTheory.bijective_comp_map_of_generators`
* `SatakeTheory.exists_universalArrow_of_generators`
-/

noncomputable section

universe u

open CategoryTheory Limits CategoryTheory.Triangulated DerivedCategory

namespace SatakeTheory

section

/-- A universal arrow in the images of two functors comes from one in their sources, where the
functors are bijective on the maps involved. -/
theorem exists_universalArrow_of_map {C D C' D' : Type*} [Category* C] [Category* D]
    [Category* C'] [Category* D'] {i : C ⥤ C'} {j : D ⥤ D'} {G : D ⥤ C} {T : D' ⥤ C'}
    (θ : j ⋙ T ≅ G ⋙ i) {P : ObjectProperty D} {M : C} {K : D} {K' : D'} (e : K' ≅ j.obj K)
    (η₀ : i.obj M ⟶ T.obj K') (hK : P K)
    (hη : ∀ N, P N → Function.Bijective fun φ : K' ⟶ j.obj N => η₀ ≫ T.map φ)
    (hj : ∀ N, P N → Function.Bijective (j.map : (K ⟶ N) → _))
    (hi : ∀ N, P N → Function.Bijective (i.map : (M ⟶ G.obj N) → _)) :
    ∃ η : M ⟶ G.obj K, ∀ N, P N → Function.Bijective fun φ : K ⟶ N => η ≫ G.map φ := by
  obtain ⟨η, hη'⟩ := (hi K hK).2 (η₀ ≫ T.map e.hom ≫ θ.hom.app K)
  refine ⟨η, fun N hN => (Function.Bijective.of_comp_iff' (hi N hN) _).1 ?_⟩
  have h : (i.map ∘ fun φ : K ⟶ N => η ≫ G.map φ) =
      (fun ψ => ψ ≫ θ.hom.app N) ∘ (fun φ => η₀ ≫ T.map φ) ∘ (fun φ => e.hom ≫ φ) ∘ j.map := by
    funext φ
    have := θ.hom.naturality φ
    simp only [Functor.comp_map] at this
    simp [hη', this]
  rw [h]
  exact ((θ.app N).homToEquiv.bijective).comp
    ((hη N hN).comp ((e.homFromEquiv.symm.bijective).comp (hj N hN)))

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] (P : D ⥤ C)
  [P.CommShift ℤ]

/-- A universal arrow to a shifted functor is one from the shifted object. -/
theorem exists_universalArrow_shift {S : ObjectProperty D} [S.IsStableUnderShift ℤ] (d : ℤ)
    {X : C} {L : D} (η : X ⟶ (P ⋙ shiftFunctor C d).obj L)
    (hη : ∀ N, S N → Function.Bijective fun φ : L ⟶ N => η ≫ (P ⋙ shiftFunctor C d).map φ) :
    ∃ η' : X ⟶ P.obj (L⟦d⟧), ∀ N, S N → Function.Bijective fun φ : L⟦d⟧ ⟶ N => η' ≫ P.map φ := by
  refine ⟨η ≫ (P.commShiftIso d).inv.app L, fun N hN => ?_⟩
  refine Functor.bijective_comp_map_of_iso (shiftNegShift N d) ?_
  refine (Function.Bijective.of_comp_iff _
    ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor D d)).map_bijective _ _)).1 ?_
  have h : (fun φ => (η ≫ (P.commShiftIso d).inv.app L) ≫ P.map φ) ∘ (shiftFunctor D d).map =
      (fun ψ => ψ ≫ (P.commShiftIso d).inv.app (N⟦-d⟧)) ∘
        fun φ : L ⟶ N⟦-d⟧ => η ≫ (P ⋙ shiftFunctor C d).map φ := by
    funext φ
    simp
  rw [h]
  exact (((P.commShiftIso d).symm.app (N⟦-d⟧)).homToEquiv.bijective).comp (hη _ (S.le_shift _ _ hN))

variable [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasCoproducts.{u} C] [Preadditive D] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [CategoryTheory.IsTriangulated D]
  [HasCoproducts.{u} D] [LocallySmall.{u} D] [P.IsTriangulated]
  [∀ J : Type u, PreservesColimitsOfShape (Discrete J) P]

/-- An arrow between compact objects that is universal at compact generators is universal. -/
theorem bijective_comp_map_of_generators {X : C} {L : D} (η : X ⟶ P.obj L)
    (hX : CompactThick.factorsFiniteSums.{u} C X) (hL : CompactThick.factorsFiniteSums.{u} D L)
    {ι : Type u} {S : ι → D} (hS : ∀ i, CompactThick.factorsFiniteSums.{u} D (S i))
    (hgen : ∀ Z : D, (∀ (i : ι) (n : ℤ) (f : (S i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z)
    (hη : ∀ i (n : ℤ), Function.Bijective fun φ : L ⟶ (S i)⟦n⟧ => η ≫ P.map φ) (N : D) :
    Function.Bijective fun φ : L ⟶ N => η ≫ P.map φ := by
  have (J : Type u) := P.prop_universalAt_sigma η hX hL J
  exact P.bijective_comp_map_of_universalAt η
    (CompactLocalizing.prop_of_compact_generators (P.universalAt η) S
      (fun i n => CompactLocalizing.finitelySupported_of_factorsFiniteSums
        ((CompactThick.factorsFiniteSums.{u} D).le_shift n _ (hS i))) hη hgen N)

end

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  {A' : Type*} [Category* A'] [Abelian A'] [HasDerivedCategory A']
  {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
  {B' : Type*} [Category* B'] [Abelian B'] [HasDerivedCategory B']
  {i : A ⥤ A'} [i.Additive] [PreservesFiniteLimits i] [PreservesFiniteColimits i]
  {j : B ⥤ B'} [j.Additive] [PreservesFiniteLimits j] [PreservesFiniteColimits j]
  (T : B ⥤ A) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  (hi : ∀ {M N}, TStructure.t.bounded M → TStructure.t.bounded N →
    Function.Bijective (i.mapDerivedCategory.map : (M ⟶ N) → _))
  (hj : ∀ {M N}, TStructure.t.bounded M → TStructure.t.bounded N →
    Function.Bijective (j.mapDerivedCategory.map : (M ⟶ N) → _))
  {Q : DerivedCategory B' ⥤ DerivedCategory A'}
  (θ : j.mapDerivedCategory ⋙ Q ≅ T.mapDerivedCategory ⋙ i.mapDerivedCategory)
  {S : ObjectProperty B'} [S.IsClosedUnderIsomorphisms] {d : ℤ} {M : DerivedCategory A}
  (hM : TStructure.t.bounded M) {K : DerivedCategory B}
  (hK : boundedHomologyIn (S.inverseImage j) K) {K' : DerivedCategory B'}
  (e : K' ≅ j.mapDerivedCategory.obj K)
  (η₀ : i.mapDerivedCategory.obj M ⟶ (Q ⋙ shiftFunctor _ d).obj K')
  (hη : ∀ N, boundedHomologyIn S N →
    Function.Bijective fun φ : K' ⟶ N => η₀ ≫ (Q ⋙ shiftFunctor _ d).map φ)

include hi hj θ hM hK e hη in
/-- A universal arrow among bounded complexes comes from one in abelian subcategories with the same
extensions. -/
theorem exists_universalArrow_of_exact :
    ∃ η : M ⟶ T.mapDerivedCategory.obj (K⟦d⟧), ∀ N, boundedHomologyIn (S.inverseImage j) N →
      Function.Bijective fun φ : K⟦d⟧ ⟶ N => η ≫ T.mapDerivedCategory.map φ := by
  obtain ⟨η, hη⟩ := exists_universalArrow_of_map (i := i.mapDerivedCategory)
    (j := j.mapDerivedCategory) (G := T.mapDerivedCategory ⋙ shiftFunctor _ d)
    (T := Q ⋙ shiftFunctor _ d) (Functor.isoWhiskerRight θ (shiftFunctor _ d) ≪≫
      Functor.isoWhiskerLeft T.mapDerivedCategory (i.mapDerivedCategory.commShiftIso d).symm)
    (P := boundedHomologyIn (S.inverseImage j)) e η₀ hK
    (fun N hN => hη _ (boundedHomologyIn_mapDerivedCategory _ (fun _ h => h) hN))
    (fun N hN => hj hK.1 hN.1)
    (fun N hN => hi hM
      (TStructure.t.bounded.le_shift _ _ (boundedHomologyIn_mapDerivedCategory
        T (S' := ⊤) (fun _ _ => trivial) hN).1))
  exact exists_universalArrow_shift T.mapDerivedCategory d η hη

include hi hj θ hM hK e hη in
/-- Where the class is one of compact objects that generate, this arrow is universal among all
objects. -/
theorem exists_universalArrow_of_generators [IsGrothendieckAbelian.{u} A]
    [IsGrothendieckAbelian.{u} B] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) T]
    [(S.inverseImage j).IsClosedUnderSubobjects]
    (hMc : CompactThick.factorsFiniteSums.{u} _ M)
    (hc : ∀ N, boundedHomologyIn (S.inverseImage j) N → CompactThick.factorsFiniteSums.{u} _ N)
    (hgen : HasGenerators.{_, u} (S.inverseImage j)) :
    ∃ η : M ⟶ T.mapDerivedCategory.obj (K⟦d⟧), ∀ N, Function.Bijective
      fun φ : K⟦d⟧ ⟶ N => η ≫ T.mapDerivedCategory.map φ := by
  obtain ⟨η, hη⟩ := exists_universalArrow_of_exact T hi hj θ hM hK e η₀ hη
  obtain ⟨ι, F, hF, hgen⟩ := hgen
  have (J : Type u) := preservesColimitsOfShape_mapDerivedCategory T J
  have hF' (i : ι) : boundedHomologyIn (S.inverseImage j) ((singleFunctor B 0).obj (F i)) :=
    boundedHomologyIn_single (S := S.inverseImage j) (hF i) 0
  exact ⟨η, bijective_comp_map_of_generators _ η hMc
    (hc _ ((boundedHomologyIn _).le_shift _ _ hK)) (fun i => hc _ (hF' i)) hgen
    fun i n => hη _ ((boundedHomologyIn _).le_shift _ _ (hF' i))⟩

end SatakeTheory

end
