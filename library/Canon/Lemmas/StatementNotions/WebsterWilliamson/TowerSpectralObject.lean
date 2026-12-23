import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationSteps
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.HomotopyCategory.SpectralObject
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.ComposableArrows

/-!
# Spectral objects of towers

A string of composable maps in the derived category of an abelian category comes from a string of
maps of complexes. The mapping cones of their composites form a spectral object. So the string
consists of the steps of a filtration if the first object is zero. The same holds in triangulated
subcategories, such as the derived category of the complexes that are bounded below.

## Main definitions

* `WebsterWilliamson.SpectralObject.lift`: a spectral object with values in a triangulated
  subcategory.
* `WebsterWilliamson.SpectralObject.HasFiltrations`: strings of maps are filtrations.

## Main results

* `WebsterWilliamson.SpectralObject.essSurj_mapComposableArrows`: strings of maps lift along full
  and essentially surjective functors.
* `WebsterWilliamson.SpectralObject.hasFiltrations_plus`
-/

open CategoryTheory Limits Triangulated Pretriangulated ComposableArrows

noncomputable section

namespace WebsterWilliamson.SpectralObject

/-- Strings of maps lift along full and essentially surjective functors. -/
theorem essSurj_mapComposableArrows {C D : Type*} [Category* C]
    [Category* D] (F : C ⥤ D) [F.Full] [F.EssSurj] (n : ℕ) : (F.mapComposableArrows n).EssSurj where
  mem_essImage Y := by
    induction n with
    | zero =>
      obtain ⟨Y, rfl⟩ := mk₀_surjective Y
      exact ⟨mk₀ _, ⟨isoMk₀ (F.objObjPreimageIso Y)⟩⟩
    | succ n hn =>
      obtain ⟨Y, Z, f, rfl⟩ := precomp_surjective Y
      obtain ⟨Y', ⟨e⟩⟩ := hn Y
      obtain ⟨f', hf'⟩ := F.map_surjective ((F.objObjPreimageIso Z).hom ≫ f ≫ (e.app 0).inv)
      refine ⟨Y'.precomp f', ⟨isoMkSucc (F.objObjPreimageIso Z) e ?_⟩⟩
      refine (congrArg (· ≫ e.hom.app 0) hf').trans ((Category.assoc _ _ _).trans
        (congrArg ((F.objObjPreimageIso Z).hom ≫ ·) ((Category.assoc _ _ _).trans ?_)))
      exact (congrArg (f ≫ ·) (e.inv_hom_id_app 0)).trans (Category.comp_id f)

section

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A spectral object whose values lie in a triangulated subcategory. -/
def lift {P : ObjectProperty C} [P.IsTriangulated] {ι : Type*} [Category* ι]
    (X : SpectralObject C ι) (hX : ∀ D, P (X.ω₁.obj D)) : SpectralObject P.FullSubcategory ι where
  ω₁ := P.lift X.ω₁ hX
  δ' := (P.fullyFaithfulι.whiskeringRight (ComposableArrows ι 2)).preimage
    (X.δ' ≫ Functor.whiskerLeft (functorArrows ι 0 1 2 ⋙ P.lift X.ω₁ hX)
      (P.ι.commShiftIso (1 : ℤ)).inv)
  distinguished' D := by
    refine isomorphic_distinguished _ (X.distinguished' D) _ (Triangle.isoMk _ _ (Iso.refl _)
      (Iso.refl _) (Iso.refl _) ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) ?_)
    have h := P.fullyFaithfulι.map_preimage
      (X := (P.lift X.ω₁ hX).obj ((functorArrows ι 1 2 2).obj D))
      (X.δ'.app D ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app
        ((P.lift X.ω₁ hX).obj ((functorArrows ι 0 1 2).obj D)))
    refine (congrArg (_ ≫ ·) ((shiftFunctor C (1 : ℤ)).map_id _)).trans
      ((Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm))
    refine (congrArg (· ≫ (P.ι.commShiftIso (1 : ℤ)).hom.app _) h).trans
      ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (X.δ'.app D ≫ ·) ((P.ι.commShiftIso (1 : ℤ)).inv_hom_id_app _)).trans
      (Category.comp_id _)

variable (C) in
/-- Every finite tower of maps that begins with a zero object consists of the steps of a
filtration. -/
def HasFiltrations : Prop :=
  ∀ (N : ℕ) (X : ComposableArrows C N), IsZero (X.obj ⊥) →
    ∃ W : SpectralObject C (Fin (N + 1)), Nonempty (steps W ≅ X)

/-- The towers in a triangulated subcategory consist of the steps of filtrations. -/
theorem HasFiltrations.fullSubcategory (h : HasFiltrations C) (P : ObjectProperty C)
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] : HasFiltrations P.FullSubcategory := by
  intro N X hX
  obtain ⟨W, ⟨e⟩⟩ := h N (X ⋙ P.ι) (P.ι.map_isZero hX)
  have hP (i : Fin (N + 1)) : P ((steps W).obj i) := P.prop_of_iso (e.app i).symm (X.obj i).property
  have hW (D : ComposableArrows (Fin (N + 1)) 1) : P (W.ω₁.obj D) := by
    obtain ⟨i, j, f, rfl⟩ := mk₁_surjective D
    exact P.ext_of_isTriangulatedClosed₃ _ (W.triangle_distinguished (homOfLE bot_le) f) (hP i)
      (hP j)
  exact ⟨lift W hW, ⟨NatIso.ofComponents (fun i ↦ P.isoMk (e.app i))
    fun f ↦ P.ι.map_injective (e.hom.naturality f)⟩⟩

end

open DerivedCategory CochainComplex

variable (A : Type*) [Category* A] [Abelian A] [HasDerivedCategory A]

/-- The towers in the derived category of an abelian category consist of the steps of
filtrations. -/
theorem hasFiltrations_derivedCategory : HasFiltrations (DerivedCategory A) := by
  intro N X hX
  obtain ⟨Y, ⟨e⟩⟩ := (Localization.essSurj_mapComposableArrows (Qh (C := A))
    (HomotopyCategory.subcategoryAcyclic A).trW N).mem_essImage X
  obtain ⟨Z, ⟨e'⟩⟩ := (essSurj_mapComposableArrows (HomotopyCategory.quotient A (.up ℤ))
    N).mem_essImage Y
  let G := HomotopyCategory.quotient A (.up ℤ) ⋙ Qh
  let a : Z ⋙ G ≅ X := Functor.isoWhiskerRight e' Qh ≪≫ e
  let W := ((HomotopyCategory.spectralObjectMappingCone A).precomp Z).mapTriangulatedFunctor Qh
  let φ (i : Fin (N + 1)) : Z.obj ⊥ ⟶ Z.obj i := Z.map (homOfLE bot_le)
  let b : Z ⋙ G ⟶ steps W :=
    { app i := G.map (mappingCone.inr (φ i))
      naturality i j f := (G.map_comp _ _).symm.trans ((congrArg G.map (mappingCone.triangleMap
        (φ i) (φ j) (Z.map (𝟙 _)) (Z.map f) (by rw [← Z.map_comp, ← Z.map_comp]; rfl)).comm₂.symm
          ).trans (G.map_comp _ _)) }
  have hb (i : Fin (N + 1)) : IsIso (b.app i) :=
    (Triangle.isZero₁_iff_isIso₂ _ (Qh.map_distinguished _
      (HomotopyCategory.mappingCone_triangleh_distinguished (φ i)))).1 (hX.of_iso (a.app ⊥))
  have := NatIso.isIso_of_isIso_app b
  exact ⟨W, ⟨(asIso b).symm ≪≫ a⟩⟩

/-- The towers in the derived category of the complexes that are bounded below consist of the steps
of filtrations. -/
theorem hasFiltrations_plus : HasFiltrations (DerivedCategory.Plus A) :=
  (hasFiltrations_derivedCategory A).fullSubcategory _

end WebsterWilliamson.SpectralObject
