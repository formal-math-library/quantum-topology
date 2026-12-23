import Canon.Lemmas.StatementNotions.WebsterWilliamson.InverseImageCoherence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.UnitCone

/-!
# Base change and inverse images

The composition of inverse images of sheaves is conjugate to the composition of direct images, also
for the derived functors.  So the base change morphism of a square is the adjunct of the inverse
image of the counit, along the canonical isomorphism between the inverse images of the two sides.

## Main definitions

* `StatementNotions.WebsterWilliamson.inverseImageTriangleIso`: the composition of inverse images, for
  a composite that is given up to equality.

## Main results

* `StatementNotions.WebsterWilliamson.baseChange_eq_homEquiv`: base change and counits.
-/

universe w u

open CategoryTheory Limits TopCat.Sheaf TopCat.Sheaf.Microlocal

noncomputable section

namespace StatementNotions.WebsterWilliamson

section Adjuncts

variable {C D D' E : Type*} [Category* C] [Category* D] [Category* D'] [Category* E]
  {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : D ⥤ E} {R₂ : E ⥤ D} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
  {L₁' : C ⥤ D'} {R₁' : D' ⥤ C} {L₂' : D' ⥤ E} {R₂' : E ⥤ D'} (adj₁' : L₁' ⊣ R₁')
  (adj₂' : L₂' ⊣ R₂') {H : C ⥤ E} (c : L₁ ⋙ L₂ ⟶ H) (c' : L₁' ⋙ L₂' ⟶ H)
  (δ : R₂ ⋙ R₁ ⟶ R₂' ⋙ R₁')

/-- Adjuncts along two adjunctions are natural. -/
theorem homEquiv_homEquiv_naturality {K K' : C} {M M' : E} (f : K' ⟶ K) (u : H.obj K ⟶ M)
    (g : M ⟶ M') :
    adj₁.homEquiv _ _ (adj₂.homEquiv _ _ (c.app K' ≫ H.map f ≫ u ≫ g)) =
      f ≫ adj₁.homEquiv _ _ (adj₂.homEquiv _ _ (c.app K ≫ u)) ≫ R₁.map (R₂.map g) := by
  have h : c.app K' ≫ H.map f ≫ u ≫ g = L₂.map (L₁.map f) ≫ (c.app K ≫ u) ≫ g := by
    have := c.naturality f
    dsimp at this
    rw [← reassoc_of% this, Category.assoc]
  rw [h, adj₂.homEquiv_naturality_left, adj₁.homEquiv_naturality_left,
    adj₂.homEquiv_naturality_right, adj₁.homEquiv_naturality_right]

/-- The adjunct of a counit along two adjunctions. -/
theorem homEquiv_homEquiv_map_counit (M : D) :
    adj₁.homEquiv _ _ (adj₂.homEquiv _ _ (L₂.map (adj₁.counit.app M))) =
      R₁.map (adj₂.unit.app M) := by
  have h : adj₂.homEquiv (L₁.obj (R₁.obj M)) (L₂.obj M) (L₂.map (adj₁.counit.app M)) =
      adj₁.counit.app M ≫ adj₂.unit.app M := by
    rw [adj₂.homEquiv_unit]
    exact adj₂.unit_naturality _
  refine (congrArg (adj₁.homEquiv _ _) h).trans ?_
  rw [adj₁.homEquiv_unit, Functor.map_comp]
  exact adj₁.right_triangle_components_assoc _ _

/-- Two pairs of adjunctions that are compatible on some objects are so on isomorphic ones. -/
theorem homEquiv_homEquiv_comp_of_iso {K K' : C} {M M' : E} (eK : K' ≅ K) (eM : M' ≅ M)
    (h : ∀ u : H.obj K' ⟶ M', adj₁.homEquiv _ _ (adj₂.homEquiv _ _ (c.app _ ≫ u)) ≫ δ.app _ =
      adj₁'.homEquiv _ _ (adj₂'.homEquiv _ _ (c'.app _ ≫ u))) (u : H.obj K ⟶ M) :
    adj₁.homEquiv _ _ (adj₂.homEquiv _ _ (c.app _ ≫ u)) ≫ δ.app _ =
      adj₁'.homEquiv _ _ (adj₂'.homEquiv _ _ (c'.app _ ≫ u)) := by
  have h₁ := h (H.map eK.hom ≫ u ≫ eM.inv)
  rw [homEquiv_homEquiv_naturality, homEquiv_homEquiv_naturality, Category.assoc, cancel_epi,
    Category.assoc] at h₁
  have h₂ := δ.naturality eM.inv
  dsimp at h₂
  rwa [h₂, ← Category.assoc, cancel_mono] at h₁

end Adjuncts

section Exact

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  {F : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C} [F.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (c : F ⋙ G ≅ H)

omit [HasDerivedCategory C] in
/-- An exact functor on derived categories on the class of a complex up to homotopy. -/
theorem mapDerivedCategoryFactorsh_hom_app' (L : CochainComplex A ℤ) :
    F.mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient _ _).obj L) =
      F.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso A).hom.app L) ≫
        F.mapDerivedCategoryFactors.hom.app L ≫
          (DerivedCategory.quotientCompQhIso B).inv.app _ := by
  refine (F.mapDerivedCategoryFactorsh_hom_app L).trans ?_
  congr 2
  exact (congrArg _ (DerivedCategory.Qh.map_id _)).trans (Category.comp_id _)

omit [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] [PreservesFiniteLimits H] [PreservesFiniteColimits H] in
/-- The composition of functors on complexes up to homotopy is the one on complexes. -/
theorem mapHomotopyCategoryPlusCompIso_hom_app_hom (K : HomotopyCategory.Plus A) :
    ((Functor.mapHomotopyCategoryPlusCompIso c).hom.app K).hom =
      (HomotopyCategory.quotient _ _).map
        ((Functor.mapHomologicalComplexCompIso c (ComplexShape.up ℤ)).hom.app K.obj.as) := by
  simp [Functor.mapHomotopyCategoryPlusCompIso]
  rfl

/-- The composition of derived functors on a complex up to homotopy. -/
theorem derivedPlusCompIso_hom_app_Qh (K : HomotopyCategory.Plus A) :
    (derivedPlusCompIso c).hom.app (DerivedCategory.Plus.Qh.obj K) ≫
        H.mapDerivedPlusFactors.hom.app K =
      G.mapDerivedPlus.map (F.mapDerivedPlusFactors.hom.app K) ≫
        G.mapDerivedPlusFactors.hom.app (F.mapHomotopyCategoryPlus.obj K) ≫
          DerivedCategory.Plus.Qh.map ((Functor.mapHomotopyCategoryPlusCompIso c).hom.app K) := by
  apply DerivedCategory.Plus.ι.map_injective
  rw [Functor.map_comp, ι_map_derivedPlusCompIso_hom_app]
  let L : CochainComplex A ℤ := K.obj.as
  have hF : DerivedCategory.Plus.ι.map (F.mapDerivedPlusFactors.hom.app K) = _ :=
    ((DerivedCategory.TStructure.t (C := B)).plus.fullyFaithfulι.map_preimage _).trans
      (mapDerivedCategoryFactorsh_hom_app' L)
  have hG : DerivedCategory.Plus.ι.map
      (G.mapDerivedPlusFactors.hom.app (F.mapHomotopyCategoryPlus.obj K)) = _ :=
    ((DerivedCategory.TStructure.t (C := C)).plus.fullyFaithfulι.map_preimage _).trans
      (mapDerivedCategoryFactorsh_hom_app' ((F.mapHomologicalComplex _).obj L))
  have hH : DerivedCategory.Plus.ι.map (H.mapDerivedPlusFactors.hom.app K) = _ :=
    ((DerivedCategory.TStructure.t (C := C)).plus.fullyFaithfulι.map_preimage _).trans
      (mapDerivedCategoryFactorsh_hom_app' L)
  have hc := mapHomotopyCategoryPlusCompIso_hom_app_hom c K
  have h₁ := (derivedCompIso c).hom.naturality ((DerivedCategory.quotientCompQhIso A).hom.app L)
  have h₂ := derivedCompIso_hom_app c L
  have h₃ := (DerivedCategory.quotientCompQhIso C).inv.naturality
    ((Functor.mapHomologicalComplexCompIso c (ComplexShape.up ℤ)).hom.app L)
  rw [hH]
  have h₄ : (derivedCompIso c).hom.app (DerivedCategory.Qh.obj K.obj) ≫
      H.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso A).hom.app L) = _ := h₁.symm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₄).trans ?_)
  have h₅ : DerivedCategory.Plus.ι.map (G.mapDerivedPlus.map (F.mapDerivedPlusFactors.hom.app K) ≫
        G.mapDerivedPlusFactors.hom.app (F.mapHomotopyCategoryPlus.obj K) ≫
          DerivedCategory.Plus.Qh.map ((Functor.mapHomotopyCategoryPlusCompIso c).hom.app K)) =
      G.mapDerivedCategory.map (DerivedCategory.Plus.ι.map (F.mapDerivedPlusFactors.hom.app K)) ≫
        DerivedCategory.Plus.ι.map
          (G.mapDerivedPlusFactors.hom.app (F.mapHomotopyCategoryPlus.obj K)) ≫
        DerivedCategory.Qh.map ((Functor.mapHomotopyCategoryPlusCompIso c).hom.app K).hom := rfl
  rw [h₅, hF, hG, hc]
  have aux {X₀ X₁ X₂ X₃ : DerivedCategory B} {Y₀ Y₁ Y₂ Y₃ Y₄ : DerivedCategory C} (a₁ : X₀ ⟶ X₁)
      (a₂ : X₁ ⟶ X₂) (i₁ : X₂ ⟶ X₃) (j₁ : X₃ ⟶ X₂) (b : G.mapDerivedCategory.obj X₂ ⟶ Y₀)
      (q : Y₀ ⟶ Y₁) (h : Y₁ ⟶ Y₂) (h' : Y₂ ⟶ Y₁) (i₃ : Y₁ ⟶ Y₃) (i₂ : Y₀ ⟶ Y₄) (q' : Y₄ ⟶ Y₃)
      (w₁ : i₁ ≫ j₁ = 𝟙 _) (w₂ : h ≫ h' = 𝟙 _) (w₃ : q ≫ i₃ = i₂ ≫ q') :
      (G.mapDerivedCategory.map a₁ ≫ G.mapDerivedCategory.map a₂ ≫ b ≫ q ≫ h) ≫ h' ≫ i₃ =
        G.mapDerivedCategory.map (a₁ ≫ a₂ ≫ i₁) ≫ (G.mapDerivedCategory.map j₁ ≫ b ≫ i₂) ≫ q' := by
    have w₄ : G.mapDerivedCategory.map i₁ ≫ G.mapDerivedCategory.map j₁ = 𝟙 _ := by
      rw [← Functor.map_comp, w₁, CategoryTheory.Functor.map_id]
    simp [reassoc_of% w₂, reassoc_of% w₄, w₃]
  rw [h₂]
  exact aux _ _ _ _ _ _ _ _ _ _ _ (Iso.inv_hom_id_app _ _) (Iso.inv_hom_id_app _ _) h₃

section Adjoint

omit [HasDerivedCategory A] [HasDerivedCategory B] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] in
/-- The adjunct up to homotopy of the class of a chain map. -/
theorem mapHomotopyPlus_homEquiv_hom {F' : B ⥤ A} [F'.Additive] (adjF : F ⊣ F')
    {K : HomotopyCategory.Plus A} {L : HomotopyCategory.Plus B}
    {a : F.mapHomotopyCategoryPlus.obj K ⟶ L}
    {a₀ : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj.as ⟶ L.obj.as}
    (h : a.hom = (HomotopyCategory.quotient _ _).map a₀) :
    (adjF.mapHomotopyPlus.homEquiv K L a).hom =
      (HomotopyCategory.quotient _ _).map (adjF.mapComplexes.homEquiv _ _ a₀) := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp]
  change _ ≫ (F'.mapHomotopyCategory _).map a.hom = _
  rw [h]
  rfl

variable [EnoughInjectives B] [EnoughInjectives C] {F' : B ⥤ A} {G' : C ⥤ B} [F'.Additive]
  [G'.Additive] (adjF : F ⊣ F') (adjG : G ⊣ G')

/-- The derived adjuncts of a morphism into a complex of injectives that comes from a morphism of
complexes up to homotopy. -/
theorem homEquiv_homEquiv_Qh {K : HomotopyCategory.Plus A} {I : HomotopyCategory.Plus C}
    (hI : ∀ n, Injective (I.obj.as.X n)) (v : H.mapHomotopyCategoryPlus.obj K ⟶ I) :
    adjF.derivedPlus.homEquiv _ _ (adjG.derivedPlus.homEquiv _ _
      ((derivedPlusCompIso c).hom.app (DerivedCategory.Plus.Qh.obj K) ≫
        H.mapDerivedPlusFactors.hom.app K ≫ DerivedCategory.Plus.Qh.map v)) =
      DerivedCategory.Plus.Qh.map (adjF.mapHomotopyPlus.homEquiv _ _ (adjG.mapHomotopyPlus.homEquiv
        _ _ ((Functor.mapHomotopyCategoryPlusCompIso c).hom.app K ≫ v))) ≫
        F'.rightDerivedFunctorPlusUnit.app (G'.mapHomotopyCategoryPlus.obj I) ≫
          F'.rightDerivedFunctorPlus.map (G'.rightDerivedFunctorPlusUnit.app I) := by
  have hI' (n : ℤ) : Injective ((G'.mapHomotopyCategoryPlus.obj I).obj.as.X n) :=
    adjG.map_injective _ (hI n)
  let w : G.mapHomotopyCategoryPlus.obj (F.mapHomotopyCategoryPlus.obj K) ⟶ I :=
    (Functor.mapHomotopyCategoryPlusCompIso c).hom.app K ≫ v
  let φ : F.mapDerivedPlus.obj (DerivedCategory.Plus.Qh.obj K) ⟶
      DerivedCategory.Plus.Qh.obj (F.mapHomotopyCategoryPlus.obj K) :=
    F.mapDerivedPlusFactors.hom.app K
  have h₁ := adjG.derivedPlus_homEquiv_symm hI (adjG.mapHomotopyPlus.homEquiv _ _ w)
  have h₂ := adjF.derivedPlus_homEquiv_symm hI'
    (adjF.mapHomotopyPlus.homEquiv _ _ (adjG.mapHomotopyPlus.homEquiv _ _ w))
  rw [Equiv.symm_apply_apply] at h₁ h₂
  have h₃ := congrArg (· ≫ DerivedCategory.Plus.Qh.map v) (derivedPlusCompIso_hom_app_Qh c K)
  have h₄ : (derivedPlusCompIso c).hom.app (DerivedCategory.Plus.Qh.obj K) ≫
      H.mapDerivedPlusFactors.hom.app K ≫ DerivedCategory.Plus.Qh.map v =
      G.mapDerivedPlus.map φ ≫ (adjG.derivedPlus.homEquiv _ _).symm (DerivedCategory.Plus.Qh.map
          (adjG.mapHomotopyPlus.homEquiv _ _ w) ≫ G'.rightDerivedFunctorPlusUnit.app I) := by
    rw [h₁, DerivedCategory.Plus.Qh.map_comp]
    simpa only [Category.assoc] using h₃
  have h₅ : φ ≫ DerivedCategory.Plus.Qh.map (adjG.mapHomotopyPlus.homEquiv _ _ w) = _ := h₂.symm
  rw [h₄, Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply, reassoc_of% h₅,
    Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Category.assoc]

end Adjoint

end Exact

section Sheaves

variable {R : Type u} [Ring R] {X Y Z : TopCat.{u}}

variable (R) in
/-- Inverse images compose, for a composite that is given up to equality. -/
def pullbackTriangleIso {f : X ⟶ Y} {g : Y ⟶ Z} {r : X ⟶ Z} (e : f ≫ g = r) :
    pullback (ModuleCat.{u} R) g ⋙ pullback (ModuleCat.{u} R) f ≅ pullback (ModuleCat.{u} R) r :=
  match r, e with
  | _, rfl => pullbackCompIso R f g

/-- The adjuncts of a morphism out of an inverse image along a composite. -/
theorem homEquiv_homEquiv_pullback {f : X ⟶ Y} {g : Y ⟶ Z} {r : X ⟶ Z} (e : f ≫ g = r)
    {F : TopCat.Sheaf (ModuleCat.{u} R) Z} {G : TopCat.Sheaf (ModuleCat.{u} R) X}
    (v : (pullback (ModuleCat.{u} R) r).obj F ⟶ G) :
    (pullbackPushforwardAdjunction (ModuleCat.{u} R) g).homEquiv _ _
      ((pullbackPushforwardAdjunction (ModuleCat.{u} R) f).homEquiv _ _
        ((pullbackTriangleIso R e).hom.app F ≫ v)) =
      (pullbackPushforwardAdjunction (ModuleCat.{u} R) r).homEquiv _ _ v ≫
        (eqToHom (congrArg (pushforward (ModuleCat.{u} R)) e.symm)).app G := by
  subst e
  let af := pullbackPushforwardAdjunction (ModuleCat.{u} R) f
  let ag := pullbackPushforwardAdjunction (ModuleCat.{u} R) g
  let ar := pullbackPushforwardAdjunction (ModuleCat.{u} R) (f ≫ g)
  have h : ag.homEquiv _ _ (af.homEquiv _ _ ((pullbackCompIso R f g).hom.app F ≫ v)) =
      (ag.comp af).homEquiv _ _ ((Adjunction.leftAdjointUniq (ag.comp af) ar).hom.app F ≫ v) := by
    rw [Adjunction.comp_homEquiv]
    rfl
  have h₁ := Adjunction.homEquiv_leftAdjointUniq_hom_app (ag.comp af) ar F
  refine h.trans ?_
  rw [Adjunction.homEquiv_naturality_right, h₁]
  exact (ar.homEquiv_unit _ _ _).symm.trans (Category.comp_id _).symm

variable {Z' Y' : TopCat.{u}} {q : Z ⟶ Y} {g : Y' ⟶ Y} {q' : Z' ⟶ Y'} {g' : Z' ⟶ Z} {r : Z' ⟶ Y}
  (e₁ : q' ≫ g = r) (e₂ : g' ≫ q = r)

/-- The adjuncts of a morphism along the two sides of a square. -/
theorem homEquiv_homEquiv_comp_square {F : TopCat.Sheaf (ModuleCat.{u} R) Y}
    {G : TopCat.Sheaf (ModuleCat.{u} R) Z'} (v : (pullback (ModuleCat.{u} R) r).obj F ⟶ G) :
    (pullbackPushforwardAdjunction (ModuleCat.{u} R) q).homEquiv _ _
      ((pullbackPushforwardAdjunction (ModuleCat.{u} R) g').homEquiv _ _
        ((pullbackTriangleIso R e₂).hom.app F ≫ v)) ≫
        (pushforwardSquareIso R (e₁.trans e₂.symm)).hom.app G =
    (pullbackPushforwardAdjunction (ModuleCat.{u} R) g).homEquiv _ _
      ((pullbackPushforwardAdjunction (ModuleCat.{u} R) q').homEquiv _ _
        ((pullbackTriangleIso R e₁).hom.app F ≫ v)) := by
  subst e₂
  rw [homEquiv_homEquiv_pullback, homEquiv_homEquiv_pullback]
  exact (Category.assoc _ _ _).trans (congrArg _ ((Category.id_comp _).trans (Category.id_comp _)))

/-- The adjuncts up to homotopy of a morphism of complexes along the two sides of a square. -/
theorem homEquiv_homEquiv_comp_squarePlus
    {K : HomotopyCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) Y)}
    {I : HomotopyCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) Z')}
    (v : (pullback (ModuleCat.{u} R) r).mapHomotopyCategoryPlus.obj K ⟶ I) :
    (pullbackPushforwardAdjunction (ModuleCat.{u} R) q).mapHomotopyPlus.homEquiv _ _
      ((pullbackPushforwardAdjunction (ModuleCat.{u} R) g').mapHomotopyPlus.homEquiv _ _
        ((Functor.mapHomotopyCategoryPlusCompIso (pullbackTriangleIso R e₂)).hom.app K ≫ v)) ≫
        (pushforwardSquarePlusIso R (e₁.trans e₂.symm)).hom.app I =
    (pullbackPushforwardAdjunction (ModuleCat.{u} R) g).mapHomotopyPlus.homEquiv _ _
      ((pullbackPushforwardAdjunction (ModuleCat.{u} R) q').mapHomotopyPlus.homEquiv _ _
        ((Functor.mapHomotopyCategoryPlusCompIso (pullbackTriangleIso R e₁)).hom.app K ≫ v)) := by
  obtain ⟨v₀, hv⟩ := (HomotopyCategory.quotient _ _).map_surjective v.hom
  have h {W : TopCat.{u}} {a : Z' ⟶ W} {b : W ⟶ Y} (e : a ≫ b = r) :=
    mapHomotopyPlus_homEquiv_hom (pullbackPushforwardAdjunction (ModuleCat.{u} R) b)
      (mapHomotopyPlus_homEquiv_hom (pullbackPushforwardAdjunction (ModuleCat.{u} R) a)
        (a := (Functor.mapHomotopyCategoryPlusCompIso (pullbackTriangleIso R e)).hom.app K ≫ v)
        (a₀ := (Functor.mapHomologicalComplexCompIso (pullbackTriangleIso R e) _).hom.app K.obj.as ≫
          v₀) ((congrArg₂ (· ≫ ·) (mapHomotopyCategoryPlusCompIso_hom_app_hom _ K) hv.symm).trans
            ((HomotopyCategory.quotient _ _).map_comp _ _).symm))
  ext
  have hp : ((pushforwardSquarePlusIso R (e₁.trans e₂.symm)).hom.app I).hom =
      (HomotopyCategory.quotient _ _).map ((NatTrans.mapHomologicalComplex
        (pushforwardSquareIso R (e₁.trans e₂.symm)).hom _).app I.obj.as) := by
    simp [pushforwardSquarePlusIso, Functor.mapHomotopyCategoryPlusCompIso]
    rfl
  refine (congrArg₂ (· ≫ ·) (h e₂) hp).trans (Eq.trans ?_ (h e₁).symm)
  refine ((HomotopyCategory.quotient _ _).map_comp _ _).symm.trans
    (congrArg (HomotopyCategory.quotient _ _).map (HomologicalComplex.hom_ext _ _ fun n ↦ ?_))
  exact homEquiv_homEquiv_comp_square e₁ e₂ (v₀.f n)

variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]

variable (R) in
/-- Inverse images on derived categories compose, for a composite that is given up to equality. -/
def inverseImageTriangleIso {f : X ⟶ Y} {g : Y ⟶ Z} {r : X ⟶ Z} (e : f ≫ g = r) :
    inverseImagePlus R g ⋙ inverseImagePlus R f ≅ inverseImagePlus R r :=
  derivedPlusCompIso (pullbackTriangleIso R e)

instance {f : X ⟶ Y} {g : Y ⟶ Z} {r : X ⟶ Z} (e : f ≫ g = r) :
    NatTrans.CommShift (inverseImageTriangleIso R e).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (derivedPlusCompIso (pullbackTriangleIso R e)).hom ℤ)

/-- The composition of inverse images is associative. -/
theorem inverseImageTriangleIso_assoc {W X Y Z : TopCat.{u}} {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z}
    {r : W ⟶ Y} {s : X ⟶ Z} {t : W ⟶ Z} (e₁ : f ≫ g = r) (e₂ : g ≫ h = s) (e₃ : r ≫ h = t)
    (e₄ : f ≫ s = t) (F : DPlus R Z) :
    (inverseImagePlus R f).map ((inverseImageTriangleIso R e₂).hom.app F) ≫
        (inverseImageTriangleIso R e₄).hom.app F =
      (inverseImageTriangleIso R e₁).hom.app ((inverseImagePlus R h).obj F) ≫
        (inverseImageTriangleIso R e₃).hom.app F := by
  subst e₁ e₂ e₃
  exact inverseImagePlusCompIso_assoc f g h F

/-- The derived adjuncts of a morphism into a complex of injectives along the two sides of a
square. -/
theorem homEquiv_homEquiv_comp_directImageSquareIso_Qh
    {K : HomotopyCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) Y)}
    {I : HomotopyCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) Z')}
    (hI : ∀ n, Injective (I.obj.as.X n))
    (u : (inverseImagePlus R r).obj (DerivedCategory.Plus.Qh.obj K) ⟶
      DerivedCategory.Plus.Qh.obj I) :
    (directImageAdjunction R q).homEquiv _ _ ((directImageAdjunction R g').homEquiv _ _
        ((inverseImageTriangleIso R e₂).hom.app _ ≫ u)) ≫
        (directImageSquareIso R (e₁.trans e₂.symm)).hom.app _ =
      (directImageAdjunction R g).homEquiv _ _ ((directImageAdjunction R q').homEquiv _ _
        ((inverseImageTriangleIso R e₁).hom.app _ ≫ u)) := by
  obtain ⟨v, rfl⟩ : ∃ v, u = (pullback (ModuleCat.{u} R) r).mapDerivedPlusFactors.hom.app K ≫
      DerivedCategory.Plus.Qh.map v := by
    obtain ⟨n, hn⟩ := (HomotopyCategory.plus_quotient_obj_iff _).1 I.property
    have hK := CochainComplex.isKInjective_of_injective I.obj.as n
    obtain ⟨v, hv⟩ := (DerivedCategory.Plus.Qh_map_bijective_of_isKInjective _ I hK).2
      ((pullback (ModuleCat.{u} R) r).mapDerivedPlusFactors.inv.app K ≫ u)
    exact ⟨v, by rw [hv, Iso.hom_inv_id_app_assoc]⟩
  have h₁ := homEquiv_homEquiv_Qh (pullbackTriangleIso R e₁)
    (pullbackPushforwardAdjunction (ModuleCat.{u} R) g)
    (pullbackPushforwardAdjunction (ModuleCat.{u} R) q') hI v
  have h₂ := homEquiv_homEquiv_Qh (pullbackTriangleIso R e₂)
    (pullbackPushforwardAdjunction (ModuleCat.{u} R) q)
    (pullbackPushforwardAdjunction (ModuleCat.{u} R) g') hI v
  have h₃ := directImageCompUnit_app_directImageSquareIso R (e₁.trans e₂.symm) hI
  have h₄ := congrArg DerivedCategory.Plus.Qh.map (homEquiv_homEquiv_comp_squarePlus e₁ e₂ v)
  refine (congrArg (· ≫ _) h₂).trans (Eq.trans ?_ h₁.symm)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (DerivedCategory.Plus.Qh.map_comp _ _).symm.trans h₄

/-- The composition of inverse images is conjugate to that of direct images: the derived adjuncts of
a morphism along the two sides of a square agree. -/
theorem homEquiv_homEquiv_comp_directImageSquareIso {K : DPlus R Y} {M : DPlus R Z'}
    (u : (inverseImagePlus R r).obj K ⟶ M) :
    (directImageAdjunction R q).homEquiv _ _ ((directImageAdjunction R g').homEquiv _ _
        ((inverseImageTriangleIso R e₂).hom.app _ ≫ u)) ≫
        (directImageSquareIso R (e₁.trans e₂.symm)).hom.app _ =
      (directImageAdjunction R g).homEquiv _ _ ((directImageAdjunction R q').homEquiv _ _
        ((inverseImageTriangleIso R e₁).hom.app _ ≫ u)) := by
  obtain ⟨K₀, ⟨eK⟩⟩ : ∃ K₀, Nonempty (DerivedCategory.Plus.Qh.obj K₀ ≅ K) :=
    ⟨_, ⟨DerivedCategory.Plus.Qh.objObjPreimageIso K⟩⟩
  obtain ⟨I, hI, ⟨eM⟩⟩ := exists_injective_model M
  exact homEquiv_homEquiv_comp_of_iso _ _ _ _ _ _ _ eK eM
    (homEquiv_homEquiv_comp_directImageSquareIso_Qh e₁ e₂ hI) u

/-- **Base change and counits.** The adjunct of the base change morphism is the inverse image of the
counit. -/
theorem baseChange_eq_homEquiv (G : DPlus R Z) :
    (baseChange R (e₁.trans e₂.symm)).app G = (directImageAdjunction R q').homEquiv _ _
      ((inverseImageTriangleIso R e₁).hom.app _ ≫ (inverseImageTriangleIso R e₂).inv.app _ ≫
        (inverseImagePlus R g').map ((directImageAdjunction R q).counit.app G)) := by
  apply ((directImageAdjunction R g).homEquiv _ _).injective
  have h := homEquiv_homEquiv_comp_directImageSquareIso e₁ e₂
    ((inverseImageTriangleIso R e₂).inv.app _ ≫
      (inverseImagePlus R g').map ((directImageAdjunction R q).counit.app G))
  refine Eq.trans ?_ h
  refine (((directImageAdjunction R g).homEquiv _ _).apply_symm_apply _).trans ?_
  rw [Iso.hom_inv_id_app_assoc]
  refine Eq.trans ?_ (congrArg (· ≫ _) (homEquiv_homEquiv_map_counit (directImageAdjunction R q)
    (directImageAdjunction R g') G)).symm
  exact congrArg (_ ≫ ·) (Category.id_comp _)

end Sheaves

end StatementNotions.WebsterWilliamson
