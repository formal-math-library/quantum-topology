/-
Cells acting at a point lie over cells acting at its image.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.AssocOver
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.Evaluation.Trans

/-!
# Cells at a point and under an object

A strong transformation `G ⟶ H ≫ F` makes the images of 2-morphisms under `G` lie over their
images under `H`. For a module 2-functor this applies to acting at a point; acting with an object
keeps cells over cells.

* `FarTopology.Fusion.overCell_trans_map₂`,
  `FarTopology.Fusion.overCell_trans_unit`,
  `FarTopology.Fusion.overCell_trans_comp₃`: along a transformation.
* `FarTopology.Fusion.overCell_mapIso3`, `FarTopology.Fusion.overCell_pointUnit`: at a point.
* `FarTopology.Fusion.overCell_actByMapSquare`, `FarTopology.Fusion.overCell_actByUnit`: under an
  object.
-/

universe w₀ v₀ u₀ w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Transformation

open CategoryTheory.Pseudofunctor

variable {K : Type u₀} [Bicategory.{w₀, v₀} K] {A : Type u₁} [Bicategory.{w₁, v₁} A]
  {D : Type u₂} [Bicategory.{w₂, v₂} D] {F : A ⥤ᵖ D} {G : K ⥤ᵖ D} {H : K ⥤ᵖ A}
  (θ : G ⟶ H.comp F) {x y z t : K}

/-- The square of a transformation at a 1-morphism. -/
abbrev transOver (f : x ⟶ y) :
    G.map f ≫ θ.app y ≅ θ.app x ≫ F.map (H.map f) :=
  θ.naturality f

/-- Images of a 2-morphism lie over one another along a transformation. -/
theorem overCell_trans_map₂ {f g : x ⟶ y} (η : f ⟶ g) :
    F.OverCell (transOver θ f) (transOver θ g) (G.map₂ η) (H.map₂ η) :=
  θ.naturality_naturality η

/-- The composition comparisons lie over one another. -/
theorem overCell_trans_mapComp (f : x ⟶ y) (g : y ⟶ z) :
    F.OverCell (transOver θ (f ≫ g)) (F.compOver (transOver θ f) (transOver θ g))
      (G.mapComp f g).hom (H.mapComp f g).hom := by
  refine LegsComm.of_eq ((LegsComm.inv (G.mapComp f g).symm ((H.comp F).mapComp f g).symm
    (θ.naturality_sqVPaste f g)).comp (OverCell.compOver_legsComm (F := F) (transOver θ f)
      (transOver θ g))) ?_ ?_
  · exact Category.comp_id _
  · change (F.map₂ (H.mapComp f g).hom ≫ (F.mapComp (H.map f) (H.map g)).hom) ≫
      (F.mapComp (H.map f) (H.map g)).inv = F.map₂ (H.mapComp f g).hom
    simp

/-- The unit comparisons lie over one another. -/
theorem overCell_trans_mapId (x : K) :
    F.OverCell (transOver θ (𝟙 x)) (F.idOver (θ.app x)) (G.mapId x).hom (H.mapId x).hom := by
  have h : LegsComm (transOver θ (𝟙 x)) (unitSquare (θ.app x)) (G.mapId x).hom
      (F.map₂ (H.mapId x).hom ≫ (F.mapId (H.obj x)).hom) := by
    unfold LegsComm
    simp only [unitSquare, Iso.trans_hom, Iso.symm_hom]
    exact (θ.naturality_id x).symm
  refine LegsComm.of_eq (h.comp (OverCell.idOver_legsComm (F := F) (θ.app x))) ?_ ?_
  · exact Category.comp_id _
  · change (F.map₂ (H.mapId x).hom ≫ (F.mapId (H.obj x)).hom) ≫ (F.mapId (H.obj x)).inv = _
    simp

/-- Images of units lie over one another. -/
theorem overCell_trans_unit {f : x ⟶ y} {g : y ⟶ x} (η : 𝟙 x ≅ f ≫ g) :
    F.OverCell (F.idOver (θ.app x)) (F.compOver (transOver θ f) (transOver θ g))
      (G.mapUnitIso η).hom (H.mapUnitIso η).hom :=
  (overCell_trans_mapId θ x).inv.comp
    ((overCell_trans_map₂ θ η.hom).comp (overCell_trans_mapComp θ f g))

/-- The comparisons of composites of three lie over one another. -/
theorem overCell_trans_comp₃ (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ t) :
    F.OverCell (transOver θ (f ≫ g ≫ h))
      (F.compOver (transOver θ f) (F.compOver (transOver θ g) (transOver θ h)))
      (G.mapComp₃ f g h).hom (H.mapComp₃ f g h).hom :=
  (overCell_trans_mapComp θ f (g ≫ h)).comp
    (OverCell.whiskerLeft (F := F) (transOver θ f) (overCell_trans_mapComp θ g h))

end Transformation

open HigherFusion HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} (F : ModuleTwoFunctor A B)

section Point

variable {a b c d b' c' : C} (m : M)

/-- A 2-morphism of the acting bicategory at a point lies over itself at the image. -/
theorem overCell_mapIso3 {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {f' : a ⟶ b'} {g' : b' ⟶ c'}
    {h' : c' ⟶ d} (e : f ≫ g ≫ h ≅ f' ≫ g' ≫ h') :
    F.toPseudofunctor.OverCell
      (F.toPseudofunctor.compOver (passNat F f m)
        (F.toPseudofunctor.compOver (passNat F g m) (passNat F h m)))
      (F.toPseudofunctor.compOver (passNat F f' m)
        (F.toPseudofunctor.compOver (passNat F g' m) (passNat F h' m)))
      (mapIso3 (B.freePseudofunctor (F.obj m)) e).hom (mapIso3 (A.freePseudofunctor m) e).hom :=
  (overCell_trans_comp₃ (F := F.toPseudofunctor) (H := A.freePseudofunctor m)
      (G := B.freePseudofunctor (F.obj m)) (F.evalTrans m) f g h).inv.comp
    ((overCell_trans_map₂ (F := F.toPseudofunctor) (H := A.freePseudofunctor m)
      (G := B.freePseudofunctor (F.obj m)) (F.evalTrans m) e.hom).comp
    (overCell_trans_comp₃ (F := F.toPseudofunctor) (H := A.freePseudofunctor m)
      (G := B.freePseudofunctor (F.obj m)) (F.evalTrans m) f' g' h'))

/-- A unit of the acting bicategory at a point lies over itself at the image. -/
theorem overCell_pointUnit {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ≅ f ≫ g) :
    F.toPseudofunctor.OverCell (F.toPseudofunctor.idOver (F.χApp a m))
      (F.toPseudofunctor.compOver (passNat F f m) (passNat F g m))
      ((B.freePseudofunctor (F.obj m)).mapUnitIso η).hom
      ((A.freePseudofunctor m).mapUnitIso η).hom :=
  overCell_trans_unit (F := F.toPseudofunctor) (H := A.freePseudofunctor m)
    (G := B.freePseudofunctor (F.obj m)) (F.evalTrans m) η

end Point

section Object

variable (c : C) {z₀ z₁ z₂ z₃ : N} {X₀ X₁ X₂ X₃ : M} {e₀ : z₀ ⟶ F.obj X₀} {e₁ : z₁ ⟶ F.obj X₁}
  {e₂ : z₂ ⟶ F.obj X₂} {u₁ : z₀ ⟶ z₁} {u₂ : z₁ ⟶ z₂} {p₁ : X₀ ⟶ X₁} {p₂ : X₁ ⟶ X₂}
  (n₁ : u₁ ≫ e₁ ≅ e₀ ≫ F.map p₁) (n₂ : u₂ ≫ e₂ ≅ e₁ ≫ F.map p₂)

/-- The composition comparisons of acting with an object lie over one another. -/
theorem overCell_actByComp :
    F.toPseudofunctor.OverCell (actSquare F (𝟙 c) (F.toPseudofunctor.compOver n₁ n₂))
      (F.toPseudofunctor.compOver (actSquare F (𝟙 c) n₁) (actSquare F (𝟙 c) n₂))
      ((B.actBy c).mapComp u₁ u₂).hom ((A.actBy c).mapComp p₁ p₂).hom := by
  have h := ((overCell_actComp F (𝟙 c) (𝟙 c) n₁ n₂).comp
    (overCell_actHomIso F (λ_ (𝟙 c)) (t := Iso.refl (u₁ ≫ u₂)) (s := Iso.refl (p₁ ≫ p₂))
      (Pseudofunctor.OverCell.refl _)))
  refine LegsComm.of_eq (Pseudofunctor.OverCell.inv (F := F.toPseudofunctor)
    (t := B.mergeRight c u₁ u₂) (s := A.mergeRight c p₁ p₂) h) ?_ ?_
  · exact (actLeft_mapComp_hom B c u₁ u₂).symm
  · exact congrArg F.map₂ (actLeft_mapComp_hom A c p₁ p₂).symm

/-- The unit comparisons of acting with an object lie over one another. -/
theorem overCell_actById (e : z₀ ⟶ F.obj X₀) :
    F.toPseudofunctor.OverCell (actSquare F (𝟙 c) (F.toPseudofunctor.idOver e))
      (F.toPseudofunctor.idOver (actEnd F c e)) ((B.actBy c).mapId z₀).hom
      ((A.actBy c).mapId X₀).hom := by
  refine LegsComm.of_eq (overCell_actId F c e) ?_ (congrArg F.map₂ ?_)
  · change _ = B.act.map₂ (𝟙 _) ≫ (B.actIdIso c z₀).hom
    erw [B.act.map₂_id, Category.id_comp]
  · change _ = A.act.map₂ (𝟙 _) ≫ (A.actIdIso c X₀).hom
    erw [A.act.map₂_id, Category.id_comp]

variable {n₁ n₂}

/-- A 2-morphism under an object keeps lying over one under it. -/
theorem overCell_actByMap₂ {u₁' : z₀ ⟶ z₁} {p₁' : X₀ ⟶ X₁}
    {n₁' : u₁' ≫ e₁ ≅ e₀ ≫ F.map p₁'} {t : u₁ ⟶ u₁'} {s : p₁ ⟶ p₁'}
    (h : F.toPseudofunctor.OverCell n₁ n₁' t s) :
    F.toPseudofunctor.OverCell (actSquare F (𝟙 c) n₁) (actSquare F (𝟙 c) n₁')
      ((B.actBy c).map₂ t) ((A.actBy c).map₂ s) :=
  overCell_actMap₂ F (𝟙 (𝟙 c)) h

/-- An image under an object of a unit lies over one. -/
theorem overCell_actByMapUnit {u₂' : z₁ ⟶ z₀} {p₂' : X₁ ⟶ X₀}
    {n₂' : u₂' ≫ e₀ ≅ e₁ ≫ F.map p₂'} {η : 𝟙 z₀ ≅ u₁ ≫ u₂'} {η' : 𝟙 X₀ ≅ p₁ ≫ p₂'}
    (h : F.toPseudofunctor.OverCell (F.toPseudofunctor.idOver e₀)
      (F.toPseudofunctor.compOver n₁ n₂') η.hom η'.hom) :
    F.toPseudofunctor.OverCell (F.toPseudofunctor.idOver (actEnd F c e₀))
      (F.toPseudofunctor.compOver (actSquare F (𝟙 c) n₁) (actSquare F (𝟙 c) n₂'))
      ((B.actBy c).mapUnitIso η).hom ((A.actBy c).mapUnitIso η').hom :=
  (overCell_actById F c e₀).inv.comp
    ((overCell_actByMap₂ F c h).comp (overCell_actByComp F c n₁ n₂'))

/-- An image under an object of a square lies over one. -/
theorem overCell_actByMapSquare {e₃ : z₃ ⟶ F.obj X₃} {u₃ : z₀ ⟶ z₃} {u₄ : z₃ ⟶ z₂}
    {p₃ : X₀ ⟶ X₃} {p₄ : X₃ ⟶ X₂} {n₃ : u₃ ≫ e₃ ≅ e₀ ≫ F.map p₃}
    {n₄ : u₄ ≫ e₂ ≅ e₃ ≫ F.map p₄} {σ : u₁ ≫ u₂ ≅ u₃ ≫ u₄} {N₀ : p₁ ≫ p₂ ≅ p₃ ≫ p₄}
    (h : F.toPseudofunctor.OverCell (F.toPseudofunctor.compOver n₁ n₂)
      (F.toPseudofunctor.compOver n₃ n₄) σ.hom N₀.hom) :
    F.toPseudofunctor.OverCell
      (F.toPseudofunctor.compOver (actSquare F (𝟙 c) n₁) (actSquare F (𝟙 c) n₂))
      (F.toPseudofunctor.compOver (actSquare F (𝟙 c) n₃) (actSquare F (𝟙 c) n₄))
      ((B.actBy c).mapSquare σ).hom ((A.actBy c).mapSquare N₀).hom :=
  (overCell_actByComp F c n₁ n₂).inv.comp
    ((overCell_actByMap₂ F c h).comp (overCell_actByComp F c n₃ n₄))

end Object

end FarTopology.Fusion

end
