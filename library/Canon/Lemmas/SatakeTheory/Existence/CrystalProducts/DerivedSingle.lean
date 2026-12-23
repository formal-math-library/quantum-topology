import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.ExactFamily
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.SingleProducts

/-!
# Total complexes with one object in one degree

The total complex of a complex and an object placed in one degree is the complex of the products
of its terms with the object, shifted.  So the derived product with an object that is exact in the
other variable is given by the product with the object, naturally in both.

## Main definitions

* `SatakeTheory.singleRightIso`, `SatakeTheory.singleLeftIso`: complexes.
* `SatakeTheory.derivedSingleRightIso`, `SatakeTheory.derivedSingleLeftIso`: derived categories.
-/

universe w w' w''

open CategoryTheory Limits HomologicalComplex
open ComplexShape (up)
open DerivedCategory (singleFunctor singleFunctors singleFunctorIsoCompQ)
open LanglandsSatake (derivedBifunctor)

noncomputable section

namespace SatakeTheory

section

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D] [Preadditive C₁]
  [Preadditive C₂] [Preadditive D] (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ K : HomologicalComplex₂ D (up ℤ) (up ℤ), K.HasTotal (up ℤ)]

/-- The differential of a total complex at a summand with zero second differential. -/
theorem ιMapBifunctor_d_left (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ) {p p' q r r' : ℤ}
    (h : p + q = r) (hp : p + 1 = p') (h' : p' + q = r') (hL : L.d q (q + 1) = 0) :
    ιMapBifunctor K L F (up ℤ) p q r h ≫ (mapBifunctor K L F (up ℤ)).d r r' =
      (F.map (K.d p p')).app (L.X q) ≫ ιMapBifunctor K L F (up ℤ) p' q r' h' := by
  rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq _ _ _ _ (show (up ℤ).Rel p p' from hp) _ _ h',
    mapBifunctor.d₂_eq' _ _ _ _ _ (show (up ℤ).Rel q (q + 1) from rfl), hL]
  simp

/-- The differential of a total complex at a summand with zero first differential. -/
theorem ιMapBifunctor_d_right (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ) {p q q' r r' : ℤ}
    (h : p + q = r) (hq : q + 1 = q') (h' : p + q' = r') (hK : K.d p (p + 1) = 0) :
    ιMapBifunctor K L F (up ℤ) p q r h ≫ (mapBifunctor K L F (up ℤ)).d r r' =
      p.negOnePow • ((F.obj (K.X p)).map (L.d q q') ≫ ιMapBifunctor K L F (up ℤ) p q' r' h') := by
  rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq' _ _ _ _ (show (up ℤ).Rel p (p + 1) from rfl),
    mapBifunctor.d₂_eq _ _ _ _ _ (show (up ℤ).Rel q q' from hq) _ h', hK]
  simp

variable (d : ℤ)

section Right

variable [HasZeroObject C₂] (K : CochainComplex C₁ ℤ) (N : C₂)

/-- The inclusion of the terms of the total complex of a complex and an object in one degree. -/
def singleRightι (r : ℤ) : (F.obj (K.X (r + d))).obj N ⟶
    (mapBifunctor K ((single C₂ (up ℤ) (-d)).obj N) F (up ℤ)).X r :=
  (-d * r).negOnePow • ((F.obj (K.X (r + d))).map (singleObjXSelf (up ℤ) (-d) N).inv ≫
    ιMapBifunctor K _ F (up ℤ) (r + d) (-d) r (add_neg_cancel_right r d))

theorem singleRightι_d (r : ℤ) : singleRightι F d K N r ≫
      (mapBifunctor K ((single C₂ (up ℤ) (-d)).obj N) F (up ℤ)).d r (r + 1) =
    (d.negOnePow • (F.map (K.d (r + d) (r + 1 + d))).app N) ≫ singleRightι F d K N (r + 1) := by
  rw [singleRightι, singleRightι, Linear.units_smul_comp, Category.assoc,
    ιMapBifunctor_d_left F K _ _ (p' := r + 1 + d) (by omega) (add_neg_cancel_right _ d) (by simp),
    Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, ← Int.negOnePow_add,
    show d + -d * (r + 1) = -d * r by ring, NatTrans.naturality_assoc]

theorem singleRightι_naturality {K K' : CochainComplex C₁ ℤ} {N N' : C₂} (φ : K ⟶ K') (g : N ⟶ N')
    (r : ℤ) : ((F.obj _).map g ≫ (F.map (φ.f (r + d))).app N') ≫ singleRightι F d K' N' r =
      singleRightι F d K N r ≫ (mapBifunctorMap φ ((single C₂ (up ℤ) _).map g) F (up ℤ)).f r := by
  rw [singleRightι, singleRightι, Linear.units_smul_comp, Linear.comp_units_smul]
  simp [ι_mapBifunctorMap, single_map_f_self]

theorem isIso_singleRightι (r : ℤ) : IsIso (singleRightι F d K N r) := by
  have := isIso_ιMapBifunctor F (K := K) (L := (single C₂ (up ℤ) (-d)).obj N)
    (add_neg_cancel_right r d) fun p q h hp => (F.obj _).map_isZero
      (isZero_single_obj_X (up ℤ) (-d) N q (by omega))
  let g := (F.obj (K.X (r + d))).map (singleObjXSelf (up ℤ) (-d) N).inv ≫
    ιMapBifunctor K _ F (up ℤ) (r + d) (-d) r (add_neg_cancel_right r d)
  have : IsIso g := IsIso.comp_isIso' inferInstance this
  exact ⟨(-d * r).negOnePow⁻¹ • inv g, by
    change ((-d * r).negOnePow • g) ≫ _ = _
    rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, mul_inv_cancel, one_smul,
      IsIso.hom_inv_id], by
    change _ ≫ ((-d * r).negOnePow • g) = _
    rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, inv_mul_cancel, one_smul,
      IsIso.inv_hom_id]⟩

/-- The total complex of a complex and an object in one degree. -/
def singleRightHom [(F.flip.obj N).Additive] :
    (((F.flip.obj N).mapHomologicalComplex (up ℤ)).obj K)⟦d⟧ ⟶
      mapBifunctor K ((single C₂ (up ℤ) (-d)).obj N) F (up ℤ) where
  f r := singleRightι F d K N r
  comm' r r' hr := by
    obtain rfl : r + 1 = r' := hr
    exact singleRightι_d F d K N r

/-- **Total complexes with an object in one degree on the right.** -/
def singleRightIso [∀ N, (F.flip.obj N).Additive] : complexFamily F.flip ⋙ shiftFunctor _ d ≅
    CategoryTheory.Prod.swap _ _ ⋙ (𝟭 _).prod (single C₂ (up ℤ) (-d)) ⋙ totalPairs F :=
  have (K : CochainComplex C₁ ℤ) (N : C₂) : IsIso (singleRightHom F d K N) :=
    have (r : ℤ) : IsIso ((singleRightHom F d K N).f r) := isIso_singleRightι F d K N r
    Hom.isIso_of_components _
  let e (X : C₂ × CochainComplex C₁ ℤ) := asIso (singleRightHom F d X.2 X.1)
  NatIso.ofComponents e fun φ =>
    HomologicalComplex.hom_ext _ _ fun r => singleRightι_naturality F d φ.2 φ.1 r

end Right

section Left

variable [HasZeroObject C₁] (M : C₁) (L : CochainComplex C₂ ℤ)

/-- The inclusion of the terms of the total complex of an object in one degree and a complex. -/
def singleLeftι (r : ℤ) : (F.obj M).obj (L.X (r + d)) ⟶
    (mapBifunctor ((single C₁ (up ℤ) (-d)).obj M) L F (up ℤ)).X r :=
  (F.map (singleObjXSelf (up ℤ) (-d) M).inv).app _ ≫
    ιMapBifunctor _ L F (up ℤ) (-d) (r + d) r (show -d + (r + d) = r by omega)

theorem singleLeftι_d (r : ℤ) : singleLeftι F d M L r ≫
      (mapBifunctor ((single C₁ (up ℤ) (-d)).obj M) L F (up ℤ)).d r (r + 1) =
    (d.negOnePow • (F.obj M).map (L.d (r + d) (r + 1 + d))) ≫ singleLeftι F d M L (r + 1) := by
  rw [singleLeftι, singleLeftι, Category.assoc, ιMapBifunctor_d_right F _ L _
    (q' := r + 1 + d) (by omega) (by omega) (by simp), Linear.units_smul_comp,
    Linear.comp_units_smul, Int.negOnePow_neg, NatTrans.naturality_assoc]

theorem singleLeftι_naturality {M M' : C₁} {L L' : CochainComplex C₂ ℤ} (f : M ⟶ M') (φ : L ⟶ L')
    (r : ℤ) : ((F.map f).app _ ≫ (F.obj M').map (φ.f (r + d))) ≫ singleLeftι F d M' L' r =
      singleLeftι F d M L r ≫ (mapBifunctorMap ((single C₁ (up ℤ) _).map f) φ F (up ℤ)).f r := by
  rw [singleLeftι, singleLeftι]
  simp [ι_mapBifunctorMap, single_map_f_self]

theorem isIso_singleLeftι [HasZeroObject D] (r : ℤ) : IsIso (singleLeftι F d M L r) := by
  have h : -d + (r + d) = r := by omega
  have := isIso_ιMapBifunctor F (K := (single C₁ (up ℤ) (-d)).obj M) (L := L) h fun p q _ hp =>
    (F.map_isZero (isZero_single_obj_X (up ℤ) (-d) M p hp)).obj _
  exact IsIso.comp_isIso' inferInstance this

/-- The total complex of an object in one degree and a complex. -/
def singleLeftHom : (((F.obj M).mapHomologicalComplex (up ℤ)).obj L)⟦d⟧ ⟶
    mapBifunctor ((single C₁ (up ℤ) (-d)).obj M) L F (up ℤ) where
  f r := singleLeftι F d M L r
  comm' r r' hr := by
    obtain rfl : r + 1 = r' := hr
    exact singleLeftι_d F d M L r

/-- **Total complexes with an object in one degree on the left.** -/
def singleLeftIso [HasZeroObject D] : complexFamily F ⋙ shiftFunctor _ d ≅
    (single C₁ (up ℤ) (-d)).prod (𝟭 _) ⋙ totalPairs F :=
  have (M : C₁) (L : CochainComplex C₂ ℤ) : IsIso (singleLeftHom F d M L) :=
    have (r : ℤ) : IsIso ((singleLeftHom F d M L).f r) := isIso_singleLeftι F d M L r
    Hom.isIso_of_components _
  let e (X : C₁ × CochainComplex C₂ ℤ) := asIso (singleLeftHom F d X.1 X.2)
  NatIso.ofComponents e fun φ =>
    HomologicalComplex.hom_ext _ _ fun r => singleLeftι_naturality F d φ.1 φ.2 r

end Left

end

section Derived

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D] [Abelian C₁] [Abelian C₂]
  [Abelian D] [HasDerivedCategory.{w} C₁] [HasDerivedCategory.{w'} C₂] [HasDerivedCategory.{w''} D]

/-- Shifts of objects are complexes with one object in one degree. -/
def shiftedSingleIso (d : ℤ) : singleFunctor C₁ 0 ⋙ shiftFunctor _ d ≅
    single C₁ (up ℤ) (-d) ⋙ DerivedCategory.Q :=
  (singleFunctors C₁).shiftIso d (-d) 0 (add_neg_cancel d) ≪≫ singleFunctorIsoCompQ C₁ (-d)

variable (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ K : HomologicalComplex₂ D (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  (hF : ((quasiIso C₁ (up ℤ)).prod (quasiIso C₂ (up ℤ))).IsInvertedBy
    (totalPairs F ⋙ DerivedCategory.Q)) (d : ℤ)

/-- **The derived product with a shift of an object on the right.** -/
def derivedSingleRightIso [∀ N, (F.flip.obj N).Additive]
    [∀ N, PreservesFiniteLimits (F.flip.obj N)] [∀ N, PreservesFiniteColimits (F.flip.obj N)] :
    CategoryTheory.Prod.swap _ _ ⋙ (𝟭 _).prod (singleFunctor C₂ 0 ⋙ shiftFunctor _ d) ⋙
      derivedPairs F hF ≅ Functor.uncurry.obj (derivedBifunctor F.flip) ⋙ shiftFunctor _ d :=
  (Localization.fullyFaithfulWhiskeringLeft ((𝟭 C₂).prod DerivedCategory.Q)
    ((MorphismProperty.isomorphisms C₂).prod (quasiIso C₁ (up ℤ))) _).preimageIso
      (Functor.isoWhiskerLeft (CategoryTheory.Prod.swap _ _) (Functor.isoWhiskerRight
          (NatIso.prod (Iso.refl DerivedCategory.Q) (shiftedSingleIso d)) (derivedPairs F hF) ≪≫
        Functor.isoWhiskerLeft ((𝟭 _).prod (single C₂ (up ℤ) (-d))) (derivedPairsFactors F hF)) ≪≫
        Functor.isoWhiskerRight (singleRightIso F d).symm DerivedCategory.Q ≪≫
        Functor.isoWhiskerLeft (complexFamily F.flip) (DerivedCategory.Q.commShiftIso d) ≪≫
        Functor.isoWhiskerRight (complexFamilyFactors F.flip).symm (shiftFunctor _ d))

/-- **The derived product with a shift of an object on the left.** -/
def derivedSingleLeftIso [∀ M, PreservesFiniteLimits (F.obj M)]
    [∀ M, PreservesFiniteColimits (F.obj M)] :
    (singleFunctor C₁ 0 ⋙ shiftFunctor _ d).prod (𝟭 _) ⋙ derivedPairs F hF ≅
      Functor.uncurry.obj (derivedBifunctor F) ⋙ shiftFunctor _ d :=
  (Localization.fullyFaithfulWhiskeringLeft ((𝟭 C₁).prod DerivedCategory.Q)
    ((MorphismProperty.isomorphisms C₁).prod (quasiIso C₂ (up ℤ))) _).preimageIso
      (Functor.isoWhiskerRight (NatIso.prod (shiftedSingleIso d) (Iso.refl DerivedCategory.Q))
          (derivedPairs F hF) ≪≫
        Functor.isoWhiskerLeft ((single C₁ (up ℤ) (-d)).prod (𝟭 _)) (derivedPairsFactors F hF) ≪≫
        Functor.isoWhiskerRight (singleLeftIso F d).symm DerivedCategory.Q ≪≫
        Functor.isoWhiskerLeft (complexFamily F) (DerivedCategory.Q.commShiftIso d) ≪≫
        Functor.isoWhiskerRight (complexFamilyFactors F).symm (shiftFunctor _ d))

end Derived

end SatakeTheory

end
