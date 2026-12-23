import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.PointEquivalences

/-!
# Maps of fibre products of prestacks in groupoids

Morphisms of three prestacks in groupoids that commute with the maps to the third, up to
transformations, give a morphism of fibre products.  It is an equivalence when the three are.

## Main definitions and results

* `MainEquivalence.mapFiberProduct`: the morphism.
* `MainEquivalence.isPointEquivalence_mapFiberProduct`
-/

universe u

open CategoryTheory DerivedGeometry SatakeTheory SatakeTheory.HeckeKernel SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (FiberProductPoint fiberProduct fiberProductFst
  fiberProductSnd)
open LanglandsTheory.BunPicard (ReachesPoints isIso_of_isHomLift_id)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [CommRing k] {X Y Z X' Y' Z' : ClassicalPrestack k}
  {p : X.toBasedCategory ⥤ᵇ Z.toBasedCategory} {q : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {p' : X'.toBasedCategory ⥤ᵇ Z'.toBasedCategory} {q' : Y'.toBasedCategory ⥤ᵇ Z'.toBasedCategory}
  {a : X.toBasedCategory ⥤ᵇ X'.toBasedCategory} {b : Y.toBasedCategory ⥤ᵇ Y'.toBasedCategory}
  {c : Z.toBasedCategory ⥤ᵇ Z'.toBasedCategory} (α : p.comp c ⟶ a.comp p')
  (β : q.comp c ⟶ b.comp q')

/-- A face of a cube commutes when the others do. -/
theorem comp_eq_of_cube {C : Type*} [Category* C] {A B D E F G H I : C} {x : A ⟶ B} {y : B ⟶ D}
    {z : D ⟶ G} {w : A ⟶ I} {v : I ⟶ D} {a : A ⟶ E} {b : B ⟶ F} {s : E ⟶ F} {θ : F ⟶ G}
    {c : I ⟶ H} {t : H ⟶ G} {θ' : E ⟶ H} (_ : IsIso z) (h₁ : x ≫ b = a ≫ s)
    (h₂ : v ≫ z = c ≫ t) (h₃ : s ≫ θ = θ' ≫ t) (h₄ : a ≫ θ' = w ≫ c) (h₅ : b ≫ θ = y ≫ z) :
    x ≫ y = w ≫ v := by
  rw [← cancel_mono z, Category.assoc, ← h₅, ← Category.assoc, h₁, Category.assoc, h₃,
    ← Category.assoc, h₄, Category.assoc, ← h₂, Category.assoc]

/-- The isomorphisms of a fibre product, on its image. -/
def mapFiberProductHom : ((fiberProductFst p q).comp a).comp p' ⟶
    ((fiberProductSnd p q).comp b).comp q' :=
  BasedCategory.whiskerLeft (fiberProductFst p q) (invTransformation α) ≫
    (show (fiberProductFst p q).comp (p.comp c) ⟶ (fiberProductSnd p q).comp (q.comp c) from
      { app P := c.map (FiberProductPoint.iso P).hom
        naturality _ _ m := (c.map_comp _ _).symm.trans ((congrArg c.map
          (FiberProductPoint.Hom.w m)).trans (c.map_comp _ _))
        isHomLift' P := (c.isHomLift_iff _ _).2 (FiberProductPoint.isHomLift P) }) ≫
    BasedCategory.whiskerLeft (fiberProductSnd p q) β

/-- **The morphism of fibre products** given by morphisms of the three prestacks. -/
def mapFiberProduct : (fiberProduct p q).toBasedCategory ⥤ᵇ (fiberProduct p' q').toBasedCategory :=
  pairLift ((fiberProductFst p q).comp a) ((fiberProductSnd p q).comp b) (mapFiberProductHom α β)

/-- The isomorphism of the image of a point. -/
theorem comp_mapFiberProductHom (P : (fiberProduct p q).obj) :
    α.toNatTrans.app (FiberProductPoint.fst P) ≫ (mapFiberProductHom α β).toNatTrans.app P =
      c.map (FiberProductPoint.iso P).hom ≫ β.toNatTrans.app (FiberProductPoint.snd P) := by
  have := isIso_transformation_app α (FiberProductPoint.fst P)
  exact IsIso.hom_inv_id_assoc _ _

variable {α β}

/-- **It is an equivalence** when the three morphisms are. -/
theorem isPointEquivalence_mapFiberProduct (ha : IsPointEquivalence a) (hb : IsPointEquivalence b)
    (hc : IsPointEquivalence c) : IsPointEquivalence (mapFiberProduct α β) where
  bijective_map P Q := by
    refine ⟨fun m n e => FiberProductPoint.Hom.ext ((ha.1 _ _).1
      (congrArg FiberProductPoint.Hom.fst e)) ((hb.1 _ _).1
        (congrArg FiberProductPoint.Hom.snd e)), fun m => ?_⟩
    let P₁ := FiberProductPoint.fst P
    let P₂ := FiberProductPoint.snd P
    let Q₁ := FiberProductPoint.fst Q
    let Q₂ := FiberProductPoint.snd Q
    obtain ⟨μ, hμ⟩ := (ha.1 P₁ Q₁).2 (FiberProductPoint.Hom.fst m)
    obtain ⟨ν, hν⟩ := (hb.1 P₂ Q₂).2 (FiberProductPoint.Hom.snd m)
    refine ⟨⟨μ, ν, (hc.1 _ _).1 ?_⟩, FiberProductPoint.Hom.ext hμ hν⟩
    have h₁ : c.map (p.map μ) ≫ α.toNatTrans.app Q₁ = α.toNatTrans.app P₁ ≫ p'.map (a.map μ) :=
      α.toNatTrans.naturality μ
    have h₂ : c.map (q.map ν) ≫ β.toNatTrans.app Q₂ = β.toNatTrans.app P₂ ≫ q'.map (b.map ν) :=
      β.toNatTrans.naturality ν
    have h₃ : p'.map (FiberProductPoint.Hom.fst m) ≫ (mapFiberProductHom α β).toNatTrans.app Q =
        (mapFiberProductHom α β).toNatTrans.app P ≫ q'.map (FiberProductPoint.Hom.snd m) :=
      FiberProductPoint.Hom.w m
    have h₄ := comp_mapFiberProductHom α β P
    have h₅ := comp_mapFiberProductHom α β Q
    rw [← hμ, ← hν] at h₃
    exact (c.map_comp _ _).trans ((comp_eq_of_cube (isIso_transformation_app β Q₂) h₁ h₂ h₃ h₄
      h₅).trans (c.map_comp _ _).symm)
  reachesPoints w := by
    let w₁ := FiberProductPoint.fst w
    let w₂ := FiberProductPoint.snd w
    obtain ⟨x, φ, hφ⟩ := ha.2 w₁
    have hd := IsHomLift.domain_eq X'.p (𝟙 (X'.p.obj w₁)) φ
    have hc' := IsHomLift.codomain_eq X'.p (𝟙 (X'.p.obj w₁)) φ
    have hf := IsHomLift.fac' X'.p (𝟙 (X'.p.obj w₁)) φ
    obtain ⟨y, ψ, hψ⟩ := hb.2 w₂
    rw [show Y'.p.obj w₂ = X'.p.obj w₁ from FiberProductPoint.base_eq w] at hψ
    have hx : X.p.obj x = X'.p.obj w₁ := (a.w_obj x).symm.trans hd
    have hy : Y.p.obj y = X'.p.obj w₁ :=
      (b.w_obj y).symm.trans (IsHomLift.domain_eq Y'.p (𝟙 (X'.p.obj w₁)) ψ)
    let αx : c.obj (p.obj x) ⟶ p'.obj (a.obj x) := α.toNatTrans.app x
    let βy : c.obj (q.obj y) ⟶ q'.obj (b.obj y) := β.toNatTrans.app y
    have h₁ : Z'.p.IsHomLift (𝟙 (X'.p.obj w₁)) αx := hx ▸ α.isHomLift' x
    have h₂ : Z'.p.IsHomLift (𝟙 (X'.p.obj w₁)) βy := hy ▸ β.isHomLift' y
    have h₃ : Z'.p.IsHomLift (𝟙 (X'.p.obj w₁)) (p'.map φ) := (p'.isHomLift_iff _ φ).2 hφ
    have h₄ : Z'.p.IsHomLift (𝟙 (X'.p.obj w₁)) (q'.map ψ) := (q'.isHomLift_iff _ ψ).2 hψ
    have h₅ : Z'.p.IsHomLift (𝟙 (X'.p.obj w₁)) (FiberProductPoint.iso w).hom :=
      FiberProductPoint.isHomLift w
    have i₁ := isIso_of_isHomLift_id Z' βy (R := X'.p.obj w₁)
    have i₂ := isIso_of_isHomLift_id Z' (q'.map ψ) (R := X'.p.obj w₁)
    obtain ⟨i, hi⟩ := (hc.1 (p.obj x) (q.obj y)).2
      (αx ≫ p'.map φ ≫ (FiberProductPoint.iso w).hom ≫ inv (q'.map ψ) ≫ inv βy)
    have h₆ : Z.p.IsHomLift (𝟙 (X'.p.obj w₁)) i := by
      refine (c.isHomLift_iff _ i).1 (hi ▸ ?_)
      infer_instance
    let P : (fiberProduct p q).obj :=
      ⟨x, y, @asIso _ _ _ _ i (isIso_of_isHomLift_id Z i (R := X'.p.obj w₁)), hx.symm ▸ h₆⟩
    have i₃ := isIso_of_isHomLift_id Z' αx (R := X'.p.obj w₁)
    have h : αx ≫ (mapFiberProductHom α β).toNatTrans.app P = c.map i ≫ βy :=
      comp_mapFiberProductHom α β P
    rw [hi] at h
    refine ⟨P, ⟨φ, ψ, (cancel_epi αx).1 ?_⟩, IsHomLift.of_fac' (fiberProduct p' q').p _ _ hd hc' hf⟩
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q'.map ψ) h)).symm
    simp only [Category.assoc, Category.id_comp, IsIso.inv_hom_id]
    exact congrArg (αx ≫ p'.map φ ≫ ·) (Category.comp_id _).symm

end MainEquivalence

end
