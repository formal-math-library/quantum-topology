import Canon.Lemmas.LanglandsSatake.ExteriorProduct.ProductFlat
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.PullbackSquares
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.GraphCohomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.Isomorphisms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ModifiedCrystals
import Mathlib.CategoryTheory.SingleObj

/-!
# Cohomology along an affine space of direct images with action

The cohomology of a direct image along a proper scheme is that of the restriction of the crystal to
the graph of a map of affine spaces, if the crystal has no cohomology off this graph.  Actions on
the crystal are kept.

## Main results

* `SatakeTheory.Transforms.IsPushed.exists_cohomology_iso`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory DerivedGeometry
  DerivedGeometry.ClassicalPrestack
open scoped AlgebraicGeometry
open AlgebraicGeometry (Spec Scheme IsProper Smooth IsImmersion IsSeparated QuasiCompact
  LocallyOfFiniteType)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]

section Point

variable (k) in
/-- The point. -/
abbrev fieldPoint : Over (Spec (.of k)) := Over.mk (𝟙 _)

instance isEquivalence_pull_toFinal_point :
    (Crystals.pull (schemePoints (fieldPoint k)).toFinal).IsEquivalence := by
  have := isIso_pointsProjection_base (k := k)
  have : IsIso (pointsMap (schemePoints (fieldPoint k)).toFinal) := this
  exact Crystals.isEquivalence_pull _

variable {U V : Over (Spec (.of k))}

/-- Inverse images along composites of maps of schemes. -/
theorem pull_schemeMap_comp {W : Over (Spec (.of k))} (f : U ⟶ V) (g : V ⟶ W) :
    Crystals.pull (schemeMap g) ⋙ Crystals.pull (schemeMap f) =
      Crystals.pull (schemeMap (f ≫ g)) :=
  (Crystals.pull_comp _ _).symm.trans (congrArg Crystals.pull (schemeMap_comp f g).symm)

/-- Inverse images along an isomorphism and its inverse. -/
theorem nonempty_pull_hom_comp_inv_iso (e : U ≅ V) :
    Nonempty (Crystals.pull (schemeMap e.hom) ⋙ Crystals.pull (schemeMap e.inv) ≅ 𝟭 _) := by
  obtain ⟨i, -⟩ := Crystals.exists_pull_id (f := schemeMap e.inv) (g := schemeMap e.hom) (by
    rw [schemeMap_comp, e.inv_hom_id, schemeMap_id])
  exact ⟨i⟩

/-- The cohomology of a scheme, as a direct image to the point, along an isomorphism. -/
theorem nonempty_adjunction_point {R : Crystals (schemePoints V) ⥤ Crystals (base k)}
    (adj : Crystals.pull (schemePoints V).toFinal ⊣ R) (e : U ≅ V) (w : U ⟶ fieldPoint k) :
    Nonempty (Crystals.pull (schemeMap w) ⊣ (Crystals.pull (schemeMap e.inv) ⋙ R) ⋙
      Crystals.pull (schemePoints (fieldPoint k)).toFinal) := by
  let κ := Crystals.pull (schemePoints (fieldPoint k)).toFinal
  obtain ⟨i⟩ := nonempty_pull_hom_comp_inv_iso e
  obtain ⟨i'⟩ := nonempty_pull_hom_comp_inv_iso e.symm
  obtain ⟨c, -⟩ := Crystals.exists_pull_square (f := schemeMap e.hom) (f' := schemeMap w)
    (g := (schemePoints V).toFinal) (g' := (schemePoints (fieldPoint k)).toFinal)
    (eq_of_pointsMap_eq ((pointsMap_pointsProjection (schemeMap e.hom)).trans
      (pointsMap_pointsProjection (schemeMap w)).symm))
  let a : Crystals.pull (schemeMap e.hom) ⊣ Crystals.pull (schemeMap e.inv) :=
    (CategoryTheory.Equivalence.mk _ _ i.symm i').toAdjunction
  exact ⟨(κ.asEquivalence.symm.toAdjunction.comp (adj.comp a)).ofNatIsoLeft
    (Functor.isoWhiskerLeft κ.inv c ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight κ.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _)⟩

/-- Crystals that vanish on an open part, after inverse images. -/
theorem isZero_openPull_preimage (f : U ⟶ V) {O : V.left.Opens} {M : Crystals (schemePoints V)}
    (h : IsZero ((openPull O).obj M)) :
    IsZero ((openPull (f.left ⁻¹ᵁ O)).obj ((Crystals.pull (schemeMap f)).obj M)) := by
  let r : openPart (f.left ⁻¹ᵁ O) ⟶ openPart O := Over.homMk (f.left ∣_ O)
    ((AlgebraicGeometry.morphismRestrict_ι_assoc f.left O V.hom).trans
      (congrArg ((f.left ⁻¹ᵁ O).ι ≫ ·) (Over.w f)))
  have h' : r ≫ openPartι O = openPartι (f.left ⁻¹ᵁ O) ≫ f :=
    Over.OverMorphism.ext (AlgebraicGeometry.morphismRestrict_ι _ _)
  have h'' : openPull O ⋙ Crystals.pull (schemeMap r) =
      Crystals.pull (schemeMap f) ⋙ openPull (f.left ⁻¹ᵁ O) := by
    rw [pull_schemeMap_comp, h', pull_schemeMap_comp]
  exact ((Crystals.pull (schemeMap r)).map_isZero h).of_iso
    (eqToIso (Functor.congr_obj h'' M).symm)

/-- The product of a scheme with the point. -/
def tensorPoint (i : V ≅ U) : V ⊗ fieldPoint k ≅ U where
  hom := fst _ _ ≫ i.hom
  inv := lift i.inv (Over.mkIdTerminal.from _)
  hom_inv_id := CartesianMonoidalCategory.hom_ext _ _ (by simp) (Over.mkIdTerminal.hom_ext _ _)
  inv_hom_id := by simp

/-- The product of two schemes with the point. -/
def tensorPointProd (i : V ≅ U) (Z : Over (Spec (.of k))) : V ⊗ fieldPoint k ⊗ Z ≅ U ⨯ Z where
  hom := prod.lift (fst _ _ ≫ i.hom) (snd _ _ ≫ snd _ _)
  inv := lift (prod.fst ≫ i.inv) (lift (Over.mkIdTerminal.from _) prod.snd)
  hom_inv_id := CartesianMonoidalCategory.hom_ext _ _ (by simp [prod.lift_fst_assoc])
    (CartesianMonoidalCategory.hom_ext _ _ (Over.mkIdTerminal.hom_ext _ _)
      (by simp [prod.lift_snd]))
  inv_hom_id := by ext1 <;> simp

omit [CharZero k] in
/-- Products with the point are natural. -/
theorem tensorPointProd_naturality (i : V ≅ U) {Y Z : Over (Spec (.of k))} (f : Y ⟶ Z) :
    (tensorPointProd i Y).hom ≫ prod.map (𝟙 U) f =
      V ◁ fieldPoint k ◁ f ≫ (tensorPointProd i Z).hom := by
  ext1 <;> simp [tensorPointProd, prod.lift_fst, prod.lift_snd]

omit [CharZero k] in
/-- Products with proper schemes are proper. -/
theorem isProper_prod_fst_left {Γ : Over (Spec (.of k))} [IsProper Γ.hom] :
    IsProper (prod.fst : U ⨯ Γ ⟶ U).left :=
  MorphismProperty.of_isPullback (LanglandsSatake.isPullback_prod_left U Γ).flip ‹_›

omit [CharZero k] in
/-- Affine spaces are separated of finite type. -/
theorem finiteType_hom_of_iso {n : ℕ} (i : affineSpace k n ≅ U) :
    LocallyOfFiniteType U.hom ∧ QuasiCompact U.hom ∧ IsSeparated U.hom := by
  have : LocallyOfFiniteType (affineSpace k n).hom :=
    (AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k)))).2
        (RingHom.finiteType_algebraMap.2 inferInstance)
  have : QuasiCompact (affineSpace k n).hom := inferInstanceAs (QuasiCompact (Spec.map _))
  have : IsSeparated (affineSpace k n).hom := inferInstanceAs (IsSeparated (Spec.map _))
  have hi : U.hom = i.inv.left ≫ (affineSpace k n).hom := (Over.w i.inv).symm
  have : IsIso i.inv.left := inferInstanceAs (IsIso ((Over.forget _).map i.inv))
  exact ⟨hi ▸ inferInstance, hi ▸ inferInstance, hi ▸ inferInstance⟩

/-- Direct images along the projections from products with proper schemes. -/
theorem hasDirectImages_prod_fst {n : ℕ} (i : affineSpace k n ≅ U) {Γ : Over (Spec (.of k))}
    [IsProper Γ.hom] : HasDirectImages (schemeMap (prod.fst : U ⨯ Γ ⟶ U)) := by
  obtain ⟨_, _, _⟩ := finiteType_hom_of_iso i
  have := isProper_prod_fst_left (U := U) (Γ := Γ)
  exact hasDirectImages_schemeMap _

/-- Crystals without cohomology along an affine space, on the product with the point. -/
theorem IsAcyclic.pull_tensorPointProd {n : ℕ} (i : affineSpace k n ≅ U) {Z : Over (Spec (.of k))}
    {M : Crystals (schemePoints (U ⨯ Z))} (h : IsAcyclic (schemeMap prod.snd) M) :
    IsAcyclic (schemeMap (snd (affineSpace k n) (fieldPoint k ⊗ Z)))
      ((Crystals.pull (schemeMap (tensorPointProd i Z).hom)).obj M) := by
  have : IsIso (snd (fieldPoint k) Z) := ⟨lift (Over.mkIdTerminal.from _) (𝟙 _),
    CartesianMonoidalCategory.hom_ext _ _ (Over.mkIdTerminal.hom_ext _ _) (by simp), by simp⟩
  have h₁ := LanglandsSatake.isPullback_prod_left U Z
  have h₂ : IsPullback (prod.fst ≫ i.inv : U ⨯ Z ⟶ _).left (prod.snd : U ⨯ Z ⟶ Z).left
      (affineSpace k n).hom Z.hom :=
    .of_iso h₁ (.refl _) ((Over.forget _).mapIso i.symm) (.refl _) (.refl _)
      (Category.id_comp _).symm (by simp) ((Category.comp_id _).trans (Over.w i.inv).symm) (by simp)
  exact h.baseChange (isProduct_schemeMap h₂) (isCartesian_schemeMap
    (IsPullback.of_horiz_isIso (fst := (tensorPointProd i Z).hom)
      (snd := snd _ _) (g := snd (fieldPoint k) Z)
      ⟨by simp [tensorPointProd, prod.lift_snd]⟩))

end Point

variable [IsAlgClosed k] {A : Type u} [CommRing A] [Algebra k A] {U U' Γ : Over (Spec (.of k))}
  {n m : ℕ} (i : affineSpace k n ≅ U) (i' : affineSpace k m ≅ U') [IsProper Γ.hom] [Smooth Γ.hom]
  (a : U' ⟶ Γ) [IsImmersion a.left] (q : U' ⟶ U) {M : Crystals (schemePoints (U ⨯ Γ))}
  {π : A →ₐ[k] End M} {W : Crystals (schemePoints U)} {β : A →ₐ[k] End W}

include i i'

/-- **Cohomology of direct images with action**, of crystals that are supported on a graph. -/
theorem IsPushed.exists_cohomology_iso (hW : IsPushed (schemeMap prod.fst) π β)
    {O : (U ⨯ Γ).left.Opens} (hO : IsZero ((openPull O).obj M)) {ι : Type*} [Finite ι]
    {B : ι → Over (Spec (.of k))} [∀ i, LocallyOfFiniteType (B i).hom]
    [∀ i, QuasiCompact (B i).hom] (b : ∀ i, B i ⟶ Γ)
    (hB : ∀ i, IsAcyclic (schemeMap (prod.snd : U ⨯ B i ⟶ _))
      ((Crystals.pull (schemeMap (prod.map (𝟙 U) (b i)))).obj M))
    (hk : ∀ z : fieldPoint k ⟶ U ⨯ Γ, ¬ Set.range z.left ⊆ O → (∃ y, y ≫ prod.lift q a = z) ∨
      (∃ i, ∃ y, y ≫ b i = z ≫ prod.snd) ∧ ¬ ∃ y, y ≫ a = z ≫ prod.snd)
    {R : Crystals (schemePoints U) ⥤ Crystals (base k)}
    (adj : Crystals.pull (schemePoints U).toFinal ⊣ R)
    {R' : Crystals (schemePoints U') ⥤ Crystals (base k)}
    (adj' : Crystals.pull (schemePoints U').toFinal ⊣ R') :
    ∃ j : R.obj W ≅
        (R'.obj ((Crystals.pull (schemeMap (prod.lift q a))).obj M))⟦(2 * m - 2 * n : ℤ)⟧,
      ∀ x, R.map (β x) ≫ j.hom = j.hom ≫ (R'.map ((Crystals.pull _).map (π x)))⟦_⟧' := by
  have : Smooth (fieldPoint k).hom := inferInstanceAs (Smooth (𝟙 _))
  have : QuasiCompact (fieldPoint k).hom := inferInstanceAs (QuasiCompact (𝟙 _))
  have : IsSeparated (fieldPoint k).hom := inferInstanceAs (IsSeparated (𝟙 _))
  have : IsIso i'.hom.left := inferInstanceAs (IsIso ((Over.forget _).map i'.hom))
  have : IsImmersion (i'.hom ≫ a).left := inferInstanceAs (IsImmersion (i'.hom.left ≫ a.left))
  let P := tensorPointProd i Γ
  let e := tensorPoint i
  let e' := tensorPoint i'
  obtain ⟨η, hη, hη'⟩ := hW.baseChange (hasDirectImages_prod_fst i) (isCartesian_schemeMap
    (IsPullback.of_horiz_isIso (fst := P.hom) (snd := _ ◁ fst (fieldPoint k) Γ) (g := e.hom)
      ⟨by simp [P, e, tensorPointProd, tensorPoint, prod.lift_fst]⟩))
  let Fβ : SingleObj A ⥤ Crystals (schemePoints U) := SingleObj.functor (β : A →* End W)
  let Fπ : SingleObj A ⥤ Crystals (schemePoints (U ⨯ Γ)) := SingleObj.functor (π : A →* End M)
  let κ := Crystals.pull (schemePoints (fieldPoint k)).toFinal
  obtain ⟨d⟩ := nonempty_adjunction_point adj e (snd _ _)
  obtain ⟨d'⟩ := nonempty_adjunction_point adj' e' (snd _ _)
  let c := lift (fst _ _ ≫ i'.hom ≫ q ≫ i.inv) (lift (snd _ (fieldPoint k)) (fst _ _ ≫ i'.hom ≫ a))
  have hc : e'.inv ≫ c ≫ P.hom = prod.lift q a := by
    ext1 <;> simp [c, P, e', tensorPointProd, tensorPoint, prod.lift_fst, prod.lift_snd]
  have hP : P.hom ≫ prod.snd = snd _ _ ≫ snd _ _ := prod.lift_snd _ _
  obtain ⟨E⟩ := nonempty_cohomology_iso (S := fieldPoint k) (i'.hom ≫ a) (i'.hom ≫ q ≫ i.inv)
    (M := Fπ ⋙ Crystals.pull (schemeMap P.hom)) (V := Fβ ⋙ Crystals.pull (schemeMap e.hom))
    (SingleObj.natTrans η hη') (fun _ => hη) (O := P.hom.left ⁻¹ᵁ O)
    (fun _ => isZero_openPull_preimage _ hO) b (fun j _ => by
      have h : Crystals.pull (schemeMap (prod.map (𝟙 U) (b j))) ⋙
          Crystals.pull (schemeMap (tensorPointProd i (B j)).hom) =
            Crystals.pull (schemeMap P.hom) ⋙
              Crystals.pull (schemeMap (affineSpace k n ◁ fieldPoint k ◁ b j)) := by
        rw [pull_schemeMap_comp, tensorPointProd_naturality, pull_schemeMap_comp]
      exact Functor.congr_obj h M ▸ (hB j).pull_tensorPointProd i) (c := c) rfl (fun z hz => by
      obtain ⟨y, hy⟩ | ⟨⟨j, y, hy⟩, h⟩ := hk (z ≫ P.hom) fun h => hz (by
        rintro _ ⟨x, rfl⟩
        exact h ⟨x, rfl⟩)
      · exact .inl ⟨y ≫ e'.inv, (cancel_mono P.hom).1 (by simp [hc, hy])⟩
      · rw [Category.assoc, hP] at hy h
        exact .inr ⟨⟨j, y, hy⟩, fun ⟨y, hy⟩ => h ⟨y ≫ i'.hom, (Category.assoc _ _ _).trans hy⟩⟩)
          d d'
  let i₀ : 𝟭 _ ≅ Crystals.pull (schemeMap e.hom) ⋙ Crystals.pull (schemeMap e.inv) :=
    (nonempty_pull_hom_comp_inv_iso e).some.symm
  let E₁ : Fβ ⋙ R ⋙ κ ≅ _ := Functor.isoWhiskerLeft Fβ (Functor.isoWhiskerRight i₀ (R ⋙ κ))
  have h : Crystals.pull (schemeMap P.hom) ⋙ Crystals.pull (schemeMap c) ⋙
      Crystals.pull (schemeMap e'.inv) = Crystals.pull (schemeMap (prod.lift q a)) := by
    rw [pull_schemeMap_comp, pull_schemeMap_comp, Category.assoc, hc]
  let E₂ : _ ≅ Fπ ⋙ (Crystals.pull (schemeMap (prod.lift q a)) ⋙ R') ⋙
      shiftFunctor _ (2 * m - 2 * n : ℤ) ⋙ κ :=
    Functor.isoWhiskerLeft Fπ (Functor.isoWhiskerRight (eqToIso h)
      (R' ⋙ κ ⋙ shiftFunctor _ (2 * m - 2 * n : ℤ)) ≪≫
        Functor.isoWhiskerLeft (Crystals.pull (schemeMap (prod.lift q a)) ⋙ R')
          (κ.commShiftIso (2 * m - 2 * n : ℤ)).symm)
  let E' : κ.obj (R.obj W) ≅
      κ.obj ((R'.obj ((Crystals.pull (schemeMap (prod.lift q a))).obj M))⟦_⟧) :=
    (E₁ ≪≫ E ≪≫ E₂).app (SingleObj.star A)
  have hE (x : A) : κ.map (R.map (β x)) ≫ E'.hom =
      E'.hom ≫ κ.map ((R'.map ((Crystals.pull _).map (π x)))⟦_⟧' ) :=
    (E₁ ≪≫ E ≪≫ E₂).hom.naturality x
  refine ⟨κ.preimageIso E', fun x => κ.map_injective ?_⟩
  rw [κ.map_comp, κ.map_comp, κ.preimageIso_hom, κ.map_preimage, hE]

end SatakeTheory.Transforms

end
