import Canon.Lemmas.MainEquivalence.Isogeny.MappedSquares
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PulledGlobalValues
import Canon.Lemmas.MainEquivalence.Isogeny.TransportMaps

/-!
# Comparisons with objects with a lift of their image

In a category cofibred in groupoids over operations and algebras, maps over a map of operations
factor through the chosen images.  So a square of prestacks in groupoids over such categories, with
maps between the objects over a map of operations, is compared with the objects of the second
category with a lift of their image to the first.

## Main definitions

* `MainEquivalence.pairLiftSquare`: maps of squares and of fibre products.
* `MainEquivalence.PointArrows.ImageArrows`: maps over a map of operations, with
  `MainEquivalence.PointArrows.ImageArrows.toTransport`: their factors.
* `MainEquivalence.PointArrows.toImageLiftsSquare`: the comparison.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.HeckeKernel SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

/-- **Maps of squares** give maps of the morphisms to the fibre products. -/
def pairLiftSquare {k : Type u} [CommRing k] {Z W V Q Z' W' V' Q' : ClassicalPrestack k}
    {a : Z.toBasedCategory ⥤ᵇ W.toBasedCategory} {q : Z.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    {b : W.toBasedCategory ⥤ᵇ V.toBasedCategory} {h : Q.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {θ : a.comp b ⟶ q.comp h} {a' : Z'.toBasedCategory ⥤ᵇ W'.toBasedCategory}
    {q' : Z'.toBasedCategory ⥤ᵇ Q'.toBasedCategory} {b' : W'.toBasedCategory ⥤ᵇ V'.toBasedCategory}
    {h' : Q'.toBasedCategory ⥤ᵇ V'.toBasedCategory} {θ' : a'.comp b' ⟶ q'.comp h'}
    {eZ : Z.toBasedCategory ⥤ᵇ Z'.toBasedCategory} {eW : W.toBasedCategory ⥤ᵇ W'.toBasedCategory}
    {eV : V.toBasedCategory ⥤ᵇ V'.toBasedCategory} {eQ : Q.toBasedCategory ⥤ᵇ Q'.toBasedCategory}
    {β : b.comp eV ⟶ eW.comp b'} {η : h.comp eV ⟶ eQ.comp h'} (α : a.comp eW ⟶ eZ.comp a')
    (κ : q.comp eQ ⟶ eZ.comp q') (hc : ∀ z, β.toNatTrans.app (a.obj z) ≫
        b'.map (α.toNatTrans.app z) ≫ θ'.toNatTrans.app (eZ.obj z) =
      eV.map (θ.toNatTrans.app z) ≫ η.toNatTrans.app (q.obj z) ≫ h'.map (κ.toNatTrans.app z)) :
    (pairLift a q θ).comp (mapFiberProduct β η) ⟶ eZ.comp (pairLift a' q' θ') :=
  pairLiftMap eZ (A' := a.comp eW) (B' := q.comp eQ)
    (θ' := BasedCategory.whiskerLeft (pairLift a q θ) (mapFiberProductHom β η)) α κ fun z => by
      let s : eV.obj (b.obj (a.obj z)) ⟶ b'.obj (eW.obj (a.obj z)) := β.toNatTrans.app (a.obj z)
      have : IsIso s := isIso_transformation_app β (a.obj z)
      exact (cancel_epi s).1 ((hc z).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (comp_mapFiberProductHom β η ((pairLift a q θ).obj z)).symm).trans
          (Category.assoc _ _ _))))

namespace PointArrows

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{0} B]
  {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C'] {p : C ⥤ B × CommAlgCat.{u} k}
  {p' : C' ⥤ B × CommAlgCat.{u} k}
  {hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {hlift' : ∀ (a : C') {d : B × CommAlgCat.{u} k} (f : p'.obj a ⟶ d),
    ∃ (b : C') (φ : a ⟶ b), p'.IsHomLift f φ}
  {hfac' : ∀ {a b c : C'} (φ : a ⟶ b) (g : a ⟶ c) (w : p'.obj b ⟶ p'.obj c),
    p'.map φ ≫ w = p'.map g → ∃! χ : b ⟶ c, p'.map χ = w ∧ φ ≫ χ = g}
  {ρ σ : B} {o : ρ ⟶ σ} {Z : ClassicalPrestack k}

/-- The map of algebras of a map out of an image. -/
theorem snd_map_of_transportHom_comp {a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ}
    {b : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber σ} {t : transportObj p hlift o a ⟶ b}
    {n : a.1 ⟶ b.1} (h : transportHom p hlift o a ≫ t.1 = n) :
    (p.map t.1).2 = eqToHom (transportObj_snd p hlift o a).symm ≫ (p.map n).2 := by
  rw [← h, p.map_comp, map_transportHom]
  simp

variable (o) in
/-- **Maps over a map of operations**, from objects over its source to objects over its target. -/
structure ImageArrows (S : Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac ρ).toBasedCategory)
    (T : Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac σ).toBasedCategory) where
  /-- The maps. -/
  hom (z : Z.obj) : (S.obj z).1 ⟶ (T.obj z).1
  naturality {z z' : Z.obj} (f : z ⟶ z') : (S.map f).1 ≫ hom z' = hom z ≫ (T.map f).1
  isHomLift (z : Z.obj) : p.IsHomLift (Prod.mkHom o (𝟙 (Z.p.obj z))) (hom z)

namespace ImageArrows

variable {S : Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac ρ).toBasedCategory}
  {T : Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac σ).toBasedCategory}
  (m : ImageArrows o S T)

theorem exists_app (z : Z.obj) : ∃ t : transportObj p hlift o (S.obj z) ⟶ T.obj z,
    transportHom p hlift o (S.obj z) ≫ t.1 = m.hom z := by
  have := m.isHomLift z
  refine exists_transportHom_comp_eq hlift hfac (m.hom z) ?_
  simpa using congrArg Prod.fst (IsHomLift.fac' p (Prod.mkHom o (𝟙 (Z.p.obj z))) (m.hom z))

/-- **They factor through the images.** -/
def toTransport : S.comp (operationTransport p hlift hfac o) ⟶ T where
  app z := (m.exists_app z).choose
  naturality z z' f := operationTransport_map_comp_eq (m.exists_app z).choose_spec
    (m.exists_app z').choose_spec (m.naturality f)
  isHomLift' z := by
    have := m.isHomLift z
    refine IsHomLift.of_fac' _ _ _ (BasedFunctor.w_obj (S.comp _) z) (T.w_obj z)
      ((snd_map_of_transportHom_comp (m.exists_app z).choose_spec).trans ((congrArg (_ ≫ ·)
        (congrArg Prod.snd (IsHomLift.fac' p (Prod.mkHom o (𝟙 (Z.p.obj z))) (m.hom z)))).trans ?_))
    simp
    rfl

/-- The map is the one to the image, and then the factor. -/
theorem transportHom_comp_toTransport (z : Z.obj) :
    transportHom p hlift o (S.obj z) ≫ (m.toTransport.toNatTrans.app z).1 = m.hom z :=
  (m.exists_app z).choose_spec

/-- The map, and then the inverse of the factor, is the one to the image. -/
theorem hom_comp_toTransport (z : Z.obj) :
    m.hom z ≫ ((invTransformation m.toTransport).toNatTrans.app z).1 =
      transportHom p hlift o (S.obj z) := by
  have h := congrArg Subtype.val (@IsIso.hom_inv_id _ _ _ _ _
    (isIso_transformation_app m.toTransport z))
  exact (congrArg (· ≫ _) (m.transportHom_comp_toTransport z).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.comp_id _)))

end ImageArrows

variable {W V Q : ClassicalPrestack k} {a : Z.toBasedCategory ⥤ᵇ W.toBasedCategory}
  {q : Z.toBasedCategory ⥤ᵇ Q.toBasedCategory} {b : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
  {h : Q.toBasedCategory ⥤ᵇ V.toBasedCategory} {θ : a.comp b ⟶ q.comp h} {R : C ⥤ C'}
  {hR : R ⋙ p' = p} {eZ : Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac ρ).toBasedCategory}
  {eQ : Q.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac σ).toBasedCategory}
  {eW : W.toBasedCategory ⥤ᵇ (operationFibre p' hlift' hfac' ρ).toBasedCategory}
  {eV : V.toBasedCategory ⥤ᵇ (operationFibre p' hlift' hfac' σ).toBasedCategory}
  (m : ImageArrows o eZ (q.comp eQ)) (n : ImageArrows o eW (b.comp eV))
  (α : a.comp eW ⟶ eZ.comp (fibreFunctor R (𝟭 _) hR hlift hfac hlift' hfac' ρ))
  (η : h.comp eV ⟶ eQ.comp (fibreFunctor R (𝟭 _) hR hlift hfac hlift' hfac' σ))
  (hc : ∀ z, (α.toNatTrans.app z).1 ≫ R.map (m.hom z) =
    n.hom (a.obj z) ≫ (eV.map (θ.toNatTrans.app z)).1 ≫ (η.toNatTrans.app (q.obj z)).1)

include hc in
theorem map_comp_transportAlong (z : Z.obj) :
    (operationTransport p' hlift' hfac' o).map (α.toNatTrans.app z) ≫
        (transportAlong hlift hfac hlift' hfac' R hR o).inv.app (eZ.obj z) =
      n.toTransport.toNatTrans.app (a.obj z) ≫ eV.map (θ.toNatTrans.app z) ≫
        η.toNatTrans.app (q.obj z) ≫ (fibreFunctor R (𝟭 _) hR hlift hfac hlift' hfac' σ).map
          ((invTransformation m.toTransport).toNatTrans.app z) := by
  refine transportObj_hom_ext hlift' hfac' ((transportHom_comp_map_comp
    (transportHom_comp_transportAlong hlift hfac hlift' hfac' R hR o (eZ.obj z))).trans ?_)
  refine (congrArg (_ ≫ R.map ·) (m.hom_comp_toTransport z).symm).trans
    ((congrArg (_ ≫ ·) (R.map_comp _ _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hc z)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)))))
  exact (congrArg (· ≫ _) (n.transportHom_comp_toTransport (a.obj z))).symm.trans
    (Category.assoc _ _ _)

/-- **A square is compared** with the objects with a lift of their image. -/
def toImageLiftsSquare :
    (pairLift a q θ).comp (mapFiberProduct (invTransformation n.toTransport) η) ⟶
      eZ.comp (toImageLifts hlift hfac hlift' hfac' R hR o) :=
  pairLiftSquare α (invTransformation m.toTransport) fun z =>
    (congrArg (_ ≫ ·) (map_comp_transportAlong m n α η hc z)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (@IsIso.inv_hom_id _ _ _ _ _
        (isIso_transformation_app n.toTransport (a.obj z)))).trans (Category.id_comp _)))

end PointArrows

end MainEquivalence

end
