import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedTriangulated
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedMapComparison
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Postnikov

/-!
# Localisations from short exact sequences of functors

Let `N ⟶ 𝟭 ⟶ G` be additive endofunctors of an abelian category with enough injectives, forming a
short exact sequence on injective objects. Their right derived functors form a distinguished
triangle, and a localisation if the composites of `N` and `G` vanish and can be derived.
-/

open CategoryTheory Limits DerivedCategory Pretriangulated

noncomputable section

namespace WebsterWilliamson

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] {F₁ F₂ F₃ : A ⥤ B} [F₁.Additive] [F₂.Additive]
  [F₃.Additive] (α : F₁ ⟶ F₂) (β : F₂ ⟶ F₃) (w : ∀ X, α.app X ≫ β.app X = 0)

omit [HasDerivedCategory A] in
/-- A short exact sequence of complexes gives a distinguished triangle, in the derived category. -/
theorem exists_triangle_Qh {K : CochainComplex A ℤ} (h : (complexSequence α β w K).ShortExact) :
    ∃ δ, Triangle.mk
      (Qh.map ((HomotopyCategory.quotient B _).map ((NatTrans.mapHomologicalComplex α _).app K)))
      (Qh.map ((HomotopyCategory.quotient B _).map ((NatTrans.mapHomologicalComplex β _).app K)))
      δ ∈ distTriang (DerivedCategory B) := by
  let e := quotientCompQhIso B
  let K₁ := (F₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let K₃ := (F₃.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  have h₃ (δ : Q.obj K₃ ⟶ (Q.obj K₁)⟦(1 : ℤ)⟧) : (e.hom.app K₃ ≫ δ ≫ (e.inv.app K₁)⟦(1 : ℤ)⟧' ) ≫
      (e.hom.app K₁)⟦(1 : ℤ)⟧' = e.hom.app K₃ ≫ δ := by
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, e.inv_hom_id_app,
      CategoryTheory.Functor.map_id, Category.comp_id]
  refine ⟨e.hom.app K₃ ≫ triangleOfSESδ h ≫ (e.inv.app K₁)⟦(1 : ℤ)⟧' , isomorphic_distinguished _
    (triangleOfSES_distinguished h) _ (Triangle.isoMk _ _ (e.app _) (e.app _) (e.app _) ?_ ?_ ?_)⟩
  · exact e.hom.naturality ((NatTrans.mapHomologicalComplex α _).app K)
  · exact e.hom.naturality ((NatTrans.mapHomologicalComplex β _).app K)
  · exact h₃ (triangleOfSESδ h)

omit [HasDerivedCategory A] in
/-- A short exact sequence of bounded below complexes gives a distinguished triangle. -/
theorem exists_triangle_plusQh {K : HomotopyCategory.Plus A}
    (h : (complexSequence α β w K.obj.as).ShortExact) :
    ∃ δ, Triangle.mk (Plus.Qh.map ((homotopyMap α).app K)) (Plus.Qh.map ((homotopyMap β).app K)) δ ∈
      distTriang (DerivedCategory.Plus B) := by
  obtain ⟨δ, hδ⟩ := exists_triangle_Qh α β w h
  let X₁ := Plus.Qh.obj (F₁.mapHomotopyCategoryPlus.obj K)
  let X₃ := Plus.Qh.obj (F₃.mapHomotopyCategoryPlus.obj K)
  obtain ⟨δ', hδ'⟩ := DerivedCategory.Plus.ι.map_surjective
    (X := X₃) (Y := X₁⟦(1 : ℤ)⟧) (δ ≫ (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app X₁)
  refine ⟨δ', (DerivedCategory.Plus.ι.map_distinguished_iff _).1 (isomorphic_distinguished _ hδ _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_))⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have h₃ {Z : DerivedCategory B} (δ : Z ⟶ (DerivedCategory.Plus.ι.obj X₁)⟦(1 : ℤ)⟧) :
        ((δ ≫ (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app X₁) ≫
          (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).hom.app X₁) ≫
            (𝟙 (DerivedCategory.Plus.ι.obj X₁))⟦(1 : ℤ)⟧' = 𝟙 Z ≫ δ := by simp
    exact (congrArg (fun x ↦ (x ≫ _) ≫ _) hδ').trans (h₃ δ)

/-- A sequence of additive functors that is short exact on injective objects gives a distinguished
triangle of right derived functors. -/
theorem exists_triangle_derivedMap [EnoughInjectives A]
    (h : ∀ X, Injective X → (ShortComplex.mk (α.app X) (β.app X) (w X)).ShortExact)
    (E : DerivedCategory.Plus A) :
    ∃ δ, Triangle.mk ((derivedMap α).app E) ((derivedMap β).app E) δ ∈
      distTriang (DerivedCategory.Plus B) := by
  let L := (Plus.modelFunctor A).objPreimage E
  let K := (InjectiveObject.ι A).mapHomotopyCategoryPlus.obj L
  let i : Plus.Qh.obj K ≅ E := (Plus.modelFunctor A).objObjPreimageIso E
  have hK (n : ℤ) : Injective (K.obj.as.X n) := (L.obj.as.X n).property
  obtain ⟨δ, hδ⟩ := exists_triangle_plusQh α β w (K := K)
    (HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ h _ (hK n))
  have e (F : A ⥤ B) [F.Additive] : ∃ e : Plus.Qh.obj (F.mapHomotopyCategoryPlus.obj K) ≅
      F.rightDerivedFunctorPlus.obj E,
        e.hom = F.rightDerivedFunctorPlusUnit.app K ≫ F.rightDerivedFunctorPlus.map i.hom := by
    have := F.isIso_rightDerivedUnit_of_injective hK
    exact ⟨asIso (F.rightDerivedFunctorPlusUnit.app K) ≪≫ F.rightDerivedFunctorPlus.mapIso i, rfl⟩
  have hτ {F G : A ⥤ B} [F.Additive] [G.Additive] (τ : F ⟶ G) :
      (F.rightDerivedFunctorPlusUnit.app K ≫ F.rightDerivedFunctorPlus.map i.hom) ≫
        (derivedMap τ).app E = Plus.Qh.map ((homotopyMap τ).app K) ≫
          G.rightDerivedFunctorPlusUnit.app K ≫ G.rightDerivedFunctorPlus.map i.hom := by
    rw [← Category.assoc _ _ (G.rightDerivedFunctorPlus.map i.hom), ← derivedMap_app_Qh τ K]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((derivedMap τ).naturality i.hom)).trans
      (Category.assoc _ _ _).symm)
  obtain ⟨e₁, he₁⟩ := e F₁
  obtain ⟨e₂, he₂⟩ := e F₂
  obtain ⟨e₃, he₃⟩ := e F₃
  have hα : e₁.hom ≫ (derivedMap α).app E = Plus.Qh.map ((homotopyMap α).app K) ≫ e₂.hom := by
    rw [he₁, he₂, hτ α]
  have hβ : e₂.hom ≫ (derivedMap β).app E = Plus.Qh.map ((homotopyMap β).app K) ≫ e₃.hom := by
    rw [he₂, he₃, hτ β]
  refine ⟨e₃.inv ≫ δ ≫ e₁.hom⟦(1 : ℤ)⟧' , isomorphic_distinguished _ hδ _
    (Triangle.isoMk _ _ e₁ e₂ e₃ hα.symm hβ.symm (e₃.hom_inv_id_assoc _).symm).symm⟩

end WebsterWilliamson

namespace CategoryTheory.Functor

open WebsterWilliamson

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] (F : A ⥤ B) [F.Additive]

/-- The unit of the right derived functor of an exact functor is an isomorphism. -/
theorem isIso_rightDerivedUnit_of_exact [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : HomotopyCategory.Plus A) : IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  let L := (Plus.modelFunctor A).objPreimage (Plus.Qh.obj K)
  let i : Plus.Qh.obj K ≅ (Plus.modelFunctor A).obj L :=
    ((Plus.modelFunctor A).objObjPreimageIso (Plus.Qh.obj K)).symm
  obtain ⟨s, hs⟩ := (Plus.Qh_map_bijective_model K L).2 i.hom
  let I := (InjectiveObject.ι A).mapHomotopyCategoryPlus.obj L
  have hI : IsIso (F.rightDerivedFunctorPlusUnit.app I) :=
    F.isIso_rightDerivedUnit_of_injective fun n ↦ (L.obj.as.X n).property
  have h₁ : IsIso (Plus.Qh.map s) := hs ▸ i.isIso_hom
  have h₂ : IsIso ((F.mapHomotopyCategoryPlus ⋙ Plus.Qh).map s) :=
    (NatIso.isIso_map_iff F.mapDerivedPlusFactors s).1
      (inferInstanceAs (IsIso (F.mapDerivedPlus.map (Plus.Qh.map s))))
  have h₃ : IsIso (F.rightDerivedFunctorPlusUnit.app K ≫
      F.rightDerivedFunctorPlus.map (Plus.Qh.map s)) := by
    have h₄ := F.rightDerivedFunctorPlusUnit.naturality s
    exact h₄ ▸ IsIso.comp_isIso' h₂ hI
  exact IsIso.of_isIso_comp_right _ (F.rightDerivedFunctorPlus.map (Plus.Qh.map s))

/-- The right derived functor vanishes on a complex whose terms are killed by the functor, if it can
be computed on this complex. -/
theorem isZero_rightDerivedFunctorPlus {K : HomotopyCategory.Plus A}
    (hK : IsIso (F.rightDerivedFunctorPlusUnit.app K))
    (h : ∀ n, IsZero (F.obj (K.obj.as.X n))) :
    IsZero (F.rightDerivedFunctorPlus.obj (Plus.Qh.obj K)) := by
  refine IsZero.of_iso (Plus.Qh.map_isZero ?_) (asIso (F.rightDerivedFunctorPlusUnit.app K)).symm
  rw [IsZero.iff_id_eq_zero]
  refine ObjectProperty.hom_ext _ ?_
  have hz : IsZero ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj.as) := by
    rw [IsZero.iff_id_eq_zero]
    exact HomologicalComplex.hom_ext _ _ fun n ↦ (h n).eq_of_src _ _
  exact ((HomotopyCategory.quotient B _).map_isZero hz).eq_of_src _ _

end CategoryTheory.Functor

namespace WebsterWilliamson

open StatementNotions.WebsterWilliamson

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] [EnoughInjectives A]

/-- A composite of right derived functors vanishes if the composite of the functors vanishes on
injective objects and the second derived functor can be computed on the values of the first one. -/
theorem isZero_rightDerived_comp {F G : A ⥤ A} [F.Additive] [G.Additive]
    (h₁ : ∀ K : HomotopyCategory.Plus A, (∀ n, Injective (K.obj.as.X n)) →
      IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapHomotopyCategoryPlus.obj K)))
    (h₂ : ∀ X, Injective X → IsZero (G.obj (F.obj X))) (E : DerivedCategory.Plus A) :
    IsZero (G.rightDerivedFunctorPlus.obj (F.rightDerivedFunctorPlus.obj E)) := by
  let L := (Plus.modelFunctor A).objPreimage E
  let K := (InjectiveObject.ι A).mapHomotopyCategoryPlus.obj L
  let i : Plus.Qh.obj K ≅ E := (Plus.modelFunctor A).objObjPreimageIso E
  have hK (n : ℤ) : Injective (K.obj.as.X n) := (L.obj.as.X n).property
  have := F.isIso_rightDerivedUnit_of_injective hK
  exact (G.isZero_rightDerivedFunctorPlus (h₁ K hK) fun n ↦ h₂ _ (hK n)).of_iso
    (G.rightDerivedFunctorPlus.mapIso
      (asIso (F.rightDerivedFunctorPlusUnit.app K) ≪≫ F.rightDerivedFunctorPlus.mapIso i)).symm

/-- Two additive functors with maps `N ⟶ 𝟭 ⟶ G` have derived functors that form a localisation if
the sequence is short exact on injective objects and both composites vanish there, and can be
derived. -/
theorem isLocalisation_derivedMap {N G : A ⥤ A} [N.Additive] [G.Additive] (ν : N ⟶ 𝟭 A)
    (ρ : 𝟭 A ⟶ G) (w : ∀ X, ν.app X ≫ ρ.app X = 0)
    (h : ∀ X, Injective X → (ShortComplex.mk (ν.app X) (ρ.app X) (w X)).ShortExact)
    (h₁ : ∀ K : HomotopyCategory.Plus A, (∀ n, Injective (K.obj.as.X n)) →
      IsIso (N.rightDerivedFunctorPlusUnit.app (G.mapHomotopyCategoryPlus.obj K)))
    (h₂ : ∀ K : HomotopyCategory.Plus A, (∀ n, Injective (K.obj.as.X n)) →
      IsIso (G.rightDerivedFunctorPlusUnit.app (N.mapHomotopyCategoryPlus.obj K)))
    (h₃ : ∀ X, Injective X → IsZero (N.obj (G.obj X)))
    (h₄ : ∀ X, Injective X → IsZero (G.obj (N.obj X))) :
    IsLocalisation (derivedMap ν ≫ (rightDerivedIdIso A).hom)
      ((rightDerivedIdIso A).inv ≫ derivedMap ρ) := by
  refine ⟨fun E ↦ ?_, isZero_rightDerived_comp h₁ h₃, isZero_rightDerived_comp h₂ h₄⟩
  obtain ⟨δ, hδ⟩ := exists_triangle_derivedMap ν ρ w h E
  exact ⟨δ, distTriang_of_iso ((rightDerivedIdIso A).app E).symm hδ⟩

end WebsterWilliamson
