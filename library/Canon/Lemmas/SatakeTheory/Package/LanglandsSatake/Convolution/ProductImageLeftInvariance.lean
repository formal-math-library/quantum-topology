import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.ProductImageInvariance

/-!
# The image of a product of lifts is invariant under jets on the left

Composition of graphs commutes with jets translating the first graph on the left, and the lift of an
equivariant module is invariant under these; so every cohomology module of the direct image along
composition of `L X ⊠ L Y` is, when `X` is equivariant.

## Main results

* `LanglandsSatake.isIso_lift_leftTranslation`
* `LanglandsSatake.isInvariantAlong_leftTranslation_productImage`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Cartesian

variable {D : Type*} [Category D] [HasFiniteProducts D] {A B J : D}

/-- An action on the first factor of a product is invertible with the acting object. -/
theorem isIso_lift_lift_prod_map_fst (α : A ⨯ J ⟶ A) [IsIso (prod.lift α prod.snd)] :
    IsIso (prod.lift (prod.lift (prod.map prod.fst (𝟙 J) ≫ α) (prod.fst ≫ prod.snd))
      (prod.snd : (A ⨯ B) ⨯ J ⟶ J)) := by
  let e : (A ⨯ B) ⨯ J ≅ (A ⨯ J) ⨯ B :=
    { hom := prod.lift (prod.lift (prod.fst ≫ prod.fst) prod.snd) (prod.fst ≫ prod.snd)
      inv := prod.lift (prod.lift (prod.fst ≫ prod.fst) prod.snd) (prod.fst ≫ prod.snd)
      hom_inv_id := by
        ext <;> simp [prod.lift_fst, prod.lift_snd, prod.lift_fst_assoc]
      inv_hom_id := by
        ext <;> simp [prod.lift_fst, prod.lift_snd, prod.lift_fst_assoc] }
  have hr : prod.lift (prod.lift (prod.map prod.fst (𝟙 J) ≫ α) (prod.fst ≫ prod.snd))
      (prod.snd : (A ⨯ B) ⨯ J ⟶ J) =
        e.hom ≫ prod.map (prod.lift α prod.snd) (𝟙 B) ≫ e.inv := by
    have h : prod.map (prod.fst : A ⨯ B ⟶ A) (𝟙 J) =
        prod.lift (prod.fst ≫ prod.fst) prod.snd := by
      ext <;> simp [prod.lift_fst, prod.lift_snd]
    ext <;> simp [e, h, prod.lift_fst, prod.lift_snd, prod.lift_fst_assoc]
  rw [hr]
  exact (e ≪≫ Limits.prod.mapIso (asIso (prod.lift α prod.snd)) (Iso.refl B) ≪≫ e.symm).isIso_hom

/-- An associative composition commutes with the action of `g` on the first factor. -/
theorem map_lift_comp_of_assoc {E C : D} (g : J ⟶ E) (α : E ⨯ A ⟶ A) (β : E ⨯ C ⟶ C)
    (μ : A ⨯ B ⟶ C)
    (h : prod.map α (𝟙 B) ≫ μ = (Limits.prod.associator _ _ _).hom ≫ prod.map (𝟙 E) μ ≫ β) :
    prod.map μ (𝟙 J) ≫ prod.lift (prod.snd ≫ g) prod.fst ≫ β =
      prod.lift (prod.map prod.fst (𝟙 J) ≫ prod.lift (prod.snd ≫ g) prod.fst ≫ α)
        (prod.fst ≫ prod.snd) ≫ μ := by
  rw [prod.comp_lift_assoc, prod.map_snd_assoc, prod.map_fst, Category.id_comp,
    prod.comp_lift_assoc, prod.map_snd_assoc, prod.map_fst, Category.id_comp,
    show prod.lift (prod.lift (prod.snd ≫ g) (prod.fst ≫ prod.fst) ≫ α) (prod.fst ≫ prod.snd) =
        prod.lift (prod.lift (prod.snd ≫ g) (prod.fst ≫ prod.fst)) (prod.fst ≫ prod.snd) ≫
          prod.map α (𝟙 _) by
      rw [prod.lift_map, Category.comp_id],
    Category.assoc, h, ← Category.assoc (prod.lift _ _), ← Category.assoc]
  refine congrArg (· ≫ β) ?_
  apply Limits.prod.hom_ext <;>
    simp [prod.lift_fst, prod.lift_snd, prod.lift_fst_assoc, prod.comp_lift]
  exact congrArg (· ≫ _) (by apply Limits.prod.hom_ext <;> simp [prod.lift_fst, prod.lift_snd])

end Cartesian

variable {k : Type u} [Field k] [CharZero k]

section Product

variable {X Y J : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] [Smooth J.hom]

/-- An action on the first factor which pulls `M` back as the projection does pulls `M ⊠ N` back
as the projection does. -/
theorem nonempty_transferPullback_lift_externalProduct_iso (α : X ⨯ J ⟶ X)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (e : haveI := smooth_prod_hom ‹Smooth X.hom› ‹Smooth J.hom›
      transferPullback (prod.fst : X ⨯ J ⟶ X) M ≅ transferPullback α M) :
    haveI := smooth_prod_hom ‹Smooth X.hom› ‹Smooth Y.hom›
    haveI := smooth_prod_hom this ‹Smooth J.hom›
    Nonempty (transferPullback (prod.lift (prod.map prod.fst (𝟙 J) ≫ α) (prod.fst ≫ prod.snd))
        (((externalProduct X Y).obj M).obj N) ≅
      transferPullback (prod.fst : (X ⨯ Y) ⨯ J ⟶ _) (((externalProduct X Y).obj M).obj N)) := by
  have := smooth_prod_hom ‹Smooth X.hom› ‹Smooth Y.hom›
  have := smooth_prod_hom this ‹Smooth J.hom›
  have := smooth_prod_hom ‹Smooth X.hom› ‹Smooth J.hom›
  let ψ : (X ⨯ Y) ⨯ J ⟶ X ⨯ J := prod.map prod.fst (𝟙 J)
  let r : (X ⨯ Y) ⨯ J ⟶ X ⨯ Y := prod.lift (ψ ≫ α) (prod.fst ≫ prod.snd)
  have h₁ : r ≫ prod.fst = ψ ≫ α := prod.lift_fst _ _
  have h₂ : r ≫ prod.snd = prod.fst ≫ prod.snd := prod.lift_snd _ _
  have h₃ : prod.fst ≫ prod.fst = ψ ≫ (prod.fst : X ⨯ J ⟶ X) := (prod.map_fst _ _).symm
  have c₁ : transferPullback ψ (transferPullback α M) ≅ transferPullback (ψ ≫ α) M :=
    (transferPullbackCompIso ψ α).app M
  have c₂ : transferPullback ψ (transferPullback (prod.fst : X ⨯ J ⟶ X) M) ≅
      transferPullback (ψ ≫ prod.fst) M :=
    (transferPullbackCompIso ψ prod.fst).app M
  have eψ : transferPullback ψ (transferPullback α M) ≅
      transferPullback ψ (transferPullback (prod.fst : X ⨯ J ⟶ X) M) :=
    (transferBimodule ψ).sheafTensorOnSheaves.mapIso e.symm
  exact nonempty_transferPullback_externalProduct_iso_of_components r prod.fst
    ⟨(transferPullbackCongr h₁).app M ≪≫ c₁.symm ≪≫ eψ ≪≫ c₂ ≪≫
      (transferPullbackCongr h₃.symm).app M⟩
    ⟨(transferPullbackCongr h₂).app N⟩

end Product

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) {a b c : ℕ}

omit [CharZero k] in
/-- The translation of graphs by jets on the left is invertible with the jet. -/
theorem isIso_lift_leftTranslation :
    IsIso (prod.lift (prod.lift (prod.snd ≫ jetGraph ρ b) prod.fst ≫ graphComp ρ a b b)
      (prod.snd : graphAmbient ρ a b ⨯ affineJetScheme k H (2 * b) ⟶ _)) := by
  choose D hD using id (fun j => ρ.jetMatrix_rightInverse j b)
  have hD' : ∀ j, D j * ρ.jetMatrix j b = 1 := fun j => mul_eq_one_comm.1 (hD j)
  have hDi : ∀ j, ∃ E, D j * E = 1 := fun j => ⟨_, hD' j⟩
  exact ⟨_, lift_translation_cancel ρ (fun j => ρ.jetMatrix_rightInverse j b) hDi hD,
    lift_translation_cancel ρ hDi (fun j => ρ.jetMatrix_rightInverse j b) hD'⟩

omit [CharZero k] in
/-- Composition commutes with translations of the first graph by jets on the left. -/
theorem graphComp_leftTranslation :
    prod.map (graphComp ρ a b c) (𝟙 (affineJetScheme k H (2 * c))) ≫
        prod.lift (prod.snd ≫ jetGraph ρ c) prod.fst ≫ graphComp ρ a c c =
      prod.lift (prod.map prod.fst (𝟙 (affineJetScheme k H (2 * c))) ≫
          prod.lift (prod.snd ≫ jetGraph ρ c) prod.fst ≫ graphComp ρ b c c)
        (prod.fst ≫ prod.snd) ≫ graphComp ρ a b c :=
  map_lift_comp_of_assoc _ _ _ _ (graphComp_assoc ρ a b c c)

variable [IsAlgClosed k] [Algebra.Smooth k H] [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))]
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
  (hA : haveI := ρ.smooth_latticeAmbient c k; IsHolonomicDModule A)
  (hB : haveI := ρ.smooth_latticeAmbient b k; IsHolonomicDModule B)

include hA hB in
/-- **The image of a product of lifts is invariant under jets on the left** when the first module
is equivariant. -/
theorem isInvariantAlong_leftTranslation_productImage
    [hs : Smooth (graphAmbient ρ b c ⨯ graphAmbient ρ a b).hom]
    [hs' : Smooth (graphAmbient ρ a c).hom] {d : ℕ}
    (hd : SmoothOfRelativeDimension d (affineJetScheme k H (2 * c)).hom) (hbc : b ≤ c)
    (h : IsInvariantAlong (ρ.ambientAction c) (ρ.ambientProjection c (JetAlgebra k H (2 * c))) A)
    (n : ℤ) :
    IsInvariantAlong (prod.lift (prod.snd ≫ jetGraph ρ c) prod.fst ≫ graphComp ρ a c c)
      (prod.fst : graphAmbient ρ a c ⨯ affineJetScheme k H (2 * c) ⟶ _)
      ((DerivedCategory.homologyFunctor _ n).obj ((directImage (graphComp ρ a b c)).obj
        ((DerivedCategory.singleFunctor _ 0).obj (liftProduct ρ a b c A B)))) := by
  have := JetAlgebra.smooth k H (2 * c)
  have hJ : smoothSeparated k (affineJetScheme k H (2 * c)) :=
    smoothSeparated_baseOver (k := k) (JetAlgebra k H (2 * c))
  have hG := smoothSeparated_graphAmbient ρ b c
  have hS := smoothSeparated_prod hG (smoothSeparated_graphAmbient ρ a b)
  have := smooth_graphAmbient ρ b c
  have := smooth_graphAmbient ρ a b
  have := hJ.1
  have := smooth_prod_hom hS.1 hJ.1
  obtain ⟨hpY, haY⟩ := smoothOfRelativeDimension_translation ρ (a := a)
    (fun j => ρ.jetMatrix_rightInverse j c) (C := fun j => ρ.jetMatrix j c) hd
  have := isIso_lift_leftTranslation ρ (a := a) (b := c)
  have := isIso_lift_leftTranslation ρ (a := b) (b := c)
  have := isIso_lift_lift_prod_map_fst (B := graphAmbient ρ a b)
    (prod.lift (prod.snd ≫ jetGraph ρ c) prod.fst ≫ graphComp ρ b c c)
  obtain ⟨eA⟩ := nonempty_transferPullback_graphLift_iso ρ hd hbc hG
    (smoothSeparated_latticeAmbient ρ c) hJ
    (smoothSeparated_familySource ρ (JetAlgebra k H (2 * c)) c) hA h
  obtain ⟨eP⟩ := nonempty_transferPullback_lift_externalProduct_iso
    (prod.lift (prod.snd ≫ jetGraph ρ c) prod.fst ≫ graphComp ρ b c c)
    (N := (graphLift ρ a b).obj B) eA
  exact isInvariantAlong_homology_directImage_single hS (smoothSeparated_graphAmbient ρ a c)
    (smoothSeparated_prod hS hJ) (smoothSeparated_prod (smoothSeparated_graphAmbient ρ a c) hJ)
    (graphComp ρ a b c) (prod.map (graphComp ρ a b c) (𝟙 _))
    (prod.lift (prod.snd ≫ jetGraph ρ c) prod.fst ≫ graphComp ρ a c c) prod.fst
    (prod.lift (prod.map prod.fst (𝟙 _) ≫
      prod.lift (prod.snd ≫ jetGraph ρ c) prod.fst ≫ graphComp ρ b c c) (prod.fst ≫ prod.snd))
    prod.fst haY hpY
    (isPullback_prod_map_of_isIso_lift (graphComp ρ a b c) _ _ (graphComp_leftTranslation ρ))
    (isPullback_prod_map_left (graphComp ρ a b c) _)
    (isHolonomicDModule_liftProduct ρ hA hB) eP n

end SatakePackage.LanglandsSatake

end
