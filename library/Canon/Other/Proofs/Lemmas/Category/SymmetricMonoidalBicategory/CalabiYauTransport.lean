import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.CalabiYau
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.SerreInverse
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.SerreLift
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.SerreTrivial

/-!
# Calabi–Yau structures on units and along equivalences

The unit carries a Calabi–Yau structure, and an equivalence carries a Calabi–Yau structure of its
source to exactly one compatible structure on its target. A map compatible with trivialisations
is itself an equivalence, and every 1-morphism of Calabi–Yau objects has an inverse among them.
-/

namespace Canon

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData ClassCategory MonoidalCategory

universe w v u

section Monoidal

open scoped MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {x x' y y' : C} {f : x ⟶ y}
  {g : x' ⟶ y'} {e : x ⊗ x' ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ x' ⊗ x} {e' : y ⊗ y' ⟶ 𝟙_ C}
  {c' : 𝟙_ C ⟶ y' ⊗ y}

/-- A map under which two dual pairs correspond, with some map of the duals, is invertible. -/
theorem isIso_of_dualPairs
    (he : (f ⊗ₘ g) ≫ e' = e) (hc : c ≫ (g ⊗ₘ f) = c')
    (z : (ρ_ x).inv ≫ x ◁ c ≫ (α_ x x' x).inv ≫ e ▷ x ≫ (λ_ x).hom = 𝟙 x)
    (z' : (ρ_ y).inv ≫ y ◁ c' ≫ (α_ y y' y).inv ≫ e' ▷ y ≫ (λ_ y).hom = 𝟙 y) : IsIso f := by
  refine ⟨(ρ_ y).inv ≫ y ◁ (c ≫ g ▷ x) ≫ (α_ y y' x).inv ≫ e' ▷ x ≫ (λ_ x).hom, ?_, ?_⟩
  · calc f ≫ (ρ_ y).inv ≫ y ◁ (c ≫ g ▷ x) ≫ (α_ y y' x).inv ≫ e' ▷ x ≫ (λ_ x).hom
        = (ρ_ x).inv ≫ (f ▷ 𝟙_ C ≫ y ◁ c) ≫ y ◁ g ▷ x ≫ (α_ y y' x).inv ≫ e' ▷ x ≫
            (λ_ x).hom := by monoidal
      _ = (ρ_ x).inv ≫ x ◁ c ≫ (α_ x x' x).inv ≫ ((f ⊗ₘ g) ≫ e') ▷ x ≫ (λ_ x).hom := by
            rw [← MonoidalCategory.whisker_exchange, MonoidalCategory.tensorHom_def]; monoidal
      _ = _ := by rw [he, z]
  · calc ((ρ_ y).inv ≫ y ◁ (c ≫ g ▷ x) ≫ (α_ y y' x).inv ≫ e' ▷ x ≫ (λ_ x).hom) ≫ f
        = (ρ_ y).inv ≫ y ◁ (c ≫ g ▷ x) ≫ (α_ y y' x).inv ≫ (e' ▷ x ≫ 𝟙_ C ◁ f) ≫
            (λ_ y).hom := by monoidal
      _ = (ρ_ y).inv ≫ y ◁ (c ≫ (g ⊗ₘ f)) ≫ (α_ y y' y).inv ≫ e' ▷ y ≫ (λ_ y).hom := by
            rw [← MonoidalCategory.whisker_exchange, MonoidalCategory.tensorHom_def]; monoidal
      _ = _ := by rw [hc, z']

end Monoidal

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- A fully dualizable object stays fully dualizable along an equivalence. -/
theorem IsFullyDualizableObject.of_equivalence {X Y : B} {f : X ⟶ Y}
    (h : IsFullyDualizableObject X) (hf : IsInternalEquivalence f) :
    IsFullyDualizableObject Y := by
  obtain ⟨d, hR, hL⟩ := h.exists_adjoint_ev
  obtain ⟨g, ⟨u⟩, ⟨c⟩⟩ := hf
  let x : ClassCategory B := ⟨X⟩
  let y : ClassCategory B := ⟨Y⟩
  let i : y ≅ x := ⟨cls g, cls f, cls_eq c, cls_eq u.symm⟩
  let p : ExactPairing (⟨d.dual⟩ : ClassCategory B) y :=
    @exactPairingCongrRight _ _ _ _ _ _ d.exactPairing i
  let j := (WeakInverse.mk u c).symm.tensorRight d.dual
  let e : tensorObj Y d.dual ≌ tensorObj X d.dual :=
    Bicategory.Equivalence.mkOfAdjointifyCounit j.unit j.counit
  refine (DualData.ofExactPairing (e.hom ≫ d.ev) p rfl).isFullyDualizableObject_of_adjoints ?_ ?_
  · have := hR
    let L := Adjunction.ofIsRightAdjoint d.ev
    exact IsRightAdjoint.mk (L.comp (Equivalence.invAdjunction e))
  · have := hL
    let R := Adjunction.ofIsLeftAdjoint d.ev
    exact IsLeftAdjoint.mk ((Equivalence.homAdjunction e).comp R)

/-- The unit has a Calabi–Yau structure. -/
theorem CalabiYauObject.exists_unit :
    ∃ U : CalabiYauObject B, U.obj = SymmetricMonoidalBicategoryData.unit := by
  let e := (SymmetricMonoidalBicategoryData.leftUnitor (unit : B))
  let d : DualData (unit : B) := DualData.ofExactPairing e.hom
    (exactPairingUnit (C := ClassCategory B)) (by
      change (ρ_ (𝟙_ (ClassCategory B))).hom = (MonoidalCategoryStruct.leftUnitor _).hom
      exact MonoidalCategory.unitors_equal.symm)
  have hc : cls d.coev = (MonoidalCategoryStruct.leftUnitor (𝟙_ (ClassCategory B))).inv :=
    (Quotient.out_eq (exactPairingUnit (C := ClassCategory B)).coevaluation').trans
      MonoidalCategory.unitors_inv_equal.symm
  obtain ⟨i⟩ : Nonempty (d.coev ≫ braiding d.dual unit ≅ e.inv) := nonempty_iso (by
    change cls d.coev ≫ (β_ (𝟙_ (ClassCategory B)) (𝟙_ _)).hom =
      (MonoidalCategoryStruct.leftUnitor (𝟙_ _)).inv
    rw [hc]; simp [← MonoidalCategory.unitors_equal]; exact Category.comp_id _)
  let adj := BicatAdjunction.ofIsoRight (Equivalence.homAdjunction e) i.symm
  let adj' := BicatAdjunction.ofIsoLeft (Equivalence.invAdjunction e) i.symm
  have h := d.isFullyDualizableObject adj adj'
  obtain ⟨t⟩ := d.nonempty_serreAutomorphism_iso adj
  obtain ⟨j⟩ := SerreData.nonempty_serreAutomorphism_iso (d := ⟨d, _, adj⟩) h.serreData
  exact ⟨⟨unit, h, j ≪≫ t⟩, rfl⟩

/-- An equivalence carries a Calabi–Yau structure to its target, with itself as a 1-morphism of
Calabi–Yau objects. -/
theorem CalabiYauObject.exists_transport (X : CalabiYauObject B) {Y : B} {f : X.obj ⟶ Y}
    (hf : IsInternalEquivalence f) :
    ∃ (h : IsFullyDualizableObject Y) (t : serreAutomorphism h.serreData ≅ 𝟙 Y),
      CalabiYauObject.IsCompatible X ⟨Y, h, t⟩ f := by
  have h := X.isFullyDualizable.of_equivalence hf
  obtain ⟨l⟩ := X.isFullyDualizable.serreData.exists_lift h.serreData hf
  obtain ⟨g, ⟨u⟩, ⟨c⟩⟩ := id hf
  have := HomFunctor.isEquivalence_precomp (WeakInverse.mk u c) Y
  let s := (serreSquare l).symm
  let p : f ≫ serreAutomorphism h.serreData ≅ f ≫ 𝟙 Y :=
    s ≪≫ whiskerRightIso X.trivialisation f ≪≫ (BicatSquare.id f).symm
  refine ⟨h, (precomp Y f).preimageIso p, l, ?_⟩
  change f ◁ ((precomp Y f).preimage p.hom) ≫ (BicatSquare.id f).hom = _
  rw [show f ◁ ((precomp Y f).preimage p.hom) = p.hom from (precomp Y f).map_preimage p.hom]
  simp [p, s]

/-- There is only one trivialisation of the target that an equivalence respects. -/
theorem CalabiYauObject.trivialisation_unique (X : CalabiYauObject B) {Y : B} {f : X.obj ⟶ Y}
    (hf : IsInternalEquivalence f) {h : IsFullyDualizableObject Y}
    {t t' : serreAutomorphism h.serreData ≅ 𝟙 Y} (ht : CalabiYauObject.IsCompatible X ⟨Y, h, t⟩ f)
    (ht' : CalabiYauObject.IsCompatible X ⟨Y, h, t'⟩ f) : t = t' := by
  obtain ⟨l, hl⟩ := ht
  obtain ⟨l', hl'⟩ := ht'
  rw [SerreData.serreSquare_eq hf l' l] at hl'
  obtain ⟨g, ⟨u⟩, ⟨c⟩⟩ := id hf
  have := HomFunctor.isEquivalence_precomp (WeakInverse.mk u c) Y
  exact Iso.ext ((precomp Y f).map_injective
    ((cancel_mono (BicatSquare.id f).hom).1 (Eq.trans hl (Eq.symm hl'))))

/-- A map with a lift to the duals between objects with trivial Serre automorphisms is an
equivalence. -/
theorem CalabiYauObject.isInternalEquivalence_of_lift (X Y : CalabiYauObject B)
    {f : X.obj ⟶ Y.obj}
    (l : SerreData.EvalLift f X.isFullyDualizable.serreData Y.isFullyDualizable.serreData) :
    IsInternalEquivalence f := by
  let d := X.isFullyDualizable.serreData
  let d' := Y.isFullyDualizable.serreData
  obtain ⟨i⟩ := d.nonempty_evRight_iso X.trivialisation
  obtain ⟨i'⟩ := d'.nonempty_evRight_iso Y.trivialisation
  let x : ClassCategory B := ⟨X.obj⟩
  let x' : ClassCategory B := ⟨d.dual⟩
  let y : ClassCategory B := ⟨Y.obj⟩
  let y' : ClassCategory B := ⟨d'.dual⟩
  let F : x ⟶ y := cls f
  let G : x' ⟶ y' := cls l.dualMap
  have he : (F ⊗ₘ G) ≫ cls d'.ev = cls d.ev :=
    Eq.trans (cls_eq l.evSquare) (Category.comp_id (cls d.ev))
  have hr : (cls d.coev ≫ (β_ x' x).hom) ≫ (F ⊗ₘ G) = cls d'.coev ≫ (β_ y' y).hom :=
    ((congrArg (· ≫ (F ⊗ₘ G)) (cls_eq i).symm).trans
      ((cls_eq l.evRightSquare).symm.trans (Category.id_comp (cls d'.evRight)))).trans (cls_eq i')
  have hc : cls d.coev ≫ (G ⊗ₘ F) = cls d'.coev := by
    rw [← cancel_mono (β_ y' y).hom, ← hr, Category.assoc, Category.assoc,
      BraidedCategory.braiding_naturality]
  have := isIso_of_dualPairs he hc (cls_eq d.zigzag.some) (cls_eq d'.zigzag.some)
  obtain ⟨g, hg⟩ := Quotient.exists_rep (inv F)
  refine ⟨g, nonempty_iso ?_, nonempty_iso ?_⟩
  · change 𝟙 x = F ≫ Quotient.mk _ g
    rw [hg, IsIso.hom_inv_id]
  · change (Quotient.mk _ g : y ⟶ x) ≫ F = 𝟙 y
    rw [hg, IsIso.inv_hom_id]

/-- A map isomorphic to a compatible one is compatible. -/
theorem CalabiYauObject.IsCompatible.of_iso {X Y : CalabiYauObject B} {f f₁ : X.obj ⟶ Y.obj}
    (h : CalabiYauObject.IsCompatible X Y f) (η : f ≅ f₁) :
    CalabiYauObject.IsCompatible X Y f₁ := by
  obtain ⟨l, hl⟩ := h
  let q := tensorIso η (Iso.refl l.dualMap)
  let l₁ : SerreData.EvalLift f₁ X.isFullyDualizable.serreData Y.isFullyDualizable.serreData :=
    { dualMap := l.dualMap
      evSquare := BicatSquare.changeSides q (Iso.refl _) l.evSquare
      evRightSquare := BicatSquare.changeSides (Iso.refl _) q l.evRightSquare
      isMate := by
        have h' := mateEquiv_whisker X.isFullyDualizable.serreData.adj
          Y.isFullyDualizable.serreData.adj q.inv l.evSquare.hom (𝟙 (𝟙 _))
        simp only [Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight, Category.comp_id,
          ← l.isMate] at h'
        simp only [BicatSquare.changeSides, Iso.trans_hom, Bicategory.whiskerRightIso_hom,
          Bicategory.whiskerLeftIso_hom, Iso.trans_inv, Bicategory.whiskerRightIso_inv,
          Bicategory.whiskerLeftIso_inv, Iso.refl_hom, Iso.refl_symm, Iso.refl_inv, Iso.symm_hom,
          Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight, Category.comp_id]
        exact h'.symm }
  refine ⟨l₁, ?_⟩
  rw [BicatSquare.serreSquare_natural η (Iso.refl l.dualMap) (l₁ := l₁) rfl,
    show BicatSquare.id f₁ = BicatSquare.changeSides η η (BicatSquare.id f) from
      BicatSquare.eq_changeSides (by dsimp; bicategory)]
  exact hl.changeSides η η

/-- Every 1-morphism of Calabi–Yau objects has an inverse 1-morphism. -/
theorem CalabiYauObject.isInternalEquivalence {X Y : CalabiYauObject B} (f : X ⟶ Y) :
    IsInternalEquivalence f := by
  obtain ⟨g, ⟨u⟩, ⟨c⟩⟩ := f.isEquivalence
  have hg : IsInternalEquivalence g := ⟨f.map, ⟨c.symm⟩, ⟨u.symm⟩⟩
  obtain ⟨h, t, ht⟩ := Y.exists_transport hg
  have hid := (f.isCompatible.comp (Z := ⟨X.obj, h, t⟩) ht).of_iso u.symm
  have e : t = X.trivialisation := X.trivialisation_unique
    ⟨𝟙 X.obj, ⟨(Bicategory.leftUnitor _).symm⟩, ⟨Bicategory.leftUnitor _⟩⟩ hid
    (CalabiYauObject.isCompatible_id X)
  subst e
  exact ⟨⟨g, hg, ht⟩, ⟨Hom.mkIso u⟩, ⟨Hom.mkIso c⟩⟩

end Canon
