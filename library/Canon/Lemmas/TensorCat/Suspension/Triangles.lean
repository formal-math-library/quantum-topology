/-
The triangles of reassociations and unitors for products of module categories.
-/
import Canon.Lemmas.TensorCat.Suspension.UnitBox

/-!
# The triangles

At `(1 ⊠ x) ⊠ y`, `(x ⊠ 1) ⊠ y` and `(x ⊠ y) ⊠ 1` the two paths of each triangle of reassociations
and unitors end at `x ⊠ y`.  These objects are dense, so the triangles commute up to isomorphisms
carried there.

## Main definitions

* `TensorCat.Suspension.Products.leftTriangle`, `TensorCat.Suspension.Products.middleTriangle`,
  `TensorCat.Suspension.Products.rightTriangle`: the three cells.
* `TensorCat.Suspension.Products.carried_leftTriangle` and the corresponding two lemmas: these
  cells are identities at the pure objects.
-/

universe w v u v₁ u₁

open CategoryTheory MonoidalCategory MonoidalRightAction Bicategory

open scoped MonoidalRightAction

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace TensorCat.Suspension

open SemisimpleModuleCat

section Generic

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

namespace Multi

variable {Sh₀ Sh₁ Sh₂ : ActionShape.{w, v, u} k A} {T : SemisimpleModuleCat.{v, u} k A}

variable (Sh₁ Sh₂) in
/-- A first argument inserted before reassociating. -/
def insertAssocLeft (e : Sh₀.I) (Θ : Multi (Sh₀.prod (Sh₁.prod Sh₂)) T) :
    Θ.reindex (((ShapeMap.insertLeft e).prodMap (ShapeMap.id Sh₂)).comp
        (ShapeMap.reassoc Sh₀ Sh₁ Sh₂)) ≅ Θ.reindex (ShapeMap.insertLeft e) :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s i c => by
    rcases s with s | t <;>
    · change 𝟙 _ ≫ Θ.functor.map _ ≫ _ = (Θ.functor.map _ ≫ _) ≫ 𝟙 _ ⊵ᵣ c
      rw [id_actionHomLeft, Category.id_comp]
      refine Eq.trans ?_ (Category.comp_id _).symm
      refine congrArg (· ≫ _) (congrArg Θ.functor.map ?_)
      dsimp
      simp only [Prod.ext_iff]
      repeat erw [Category.id_comp]
      exact ⟨rfl, rfl⟩

variable (Sh₁ Sh₂) in
/-- A middle argument inserted before reassociating. -/
def insertAssocMiddle (e : Sh₀.I) (Θ : Multi (Sh₁.prod (Sh₀.prod Sh₂)) T) :
    Θ.reindex (((ShapeMap.insertRight e).prodMap (ShapeMap.id Sh₂)).comp
        (ShapeMap.reassoc Sh₁ Sh₀ Sh₂)) ≅
      Θ.reindex ((ShapeMap.id Sh₁).prodMap (ShapeMap.insertLeft e)) :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s i c => by
    rcases s with s | t <;>
    · change 𝟙 _ ≫ Θ.functor.map _ ≫ _ = (Θ.functor.map _ ≫ _) ≫ 𝟙 _ ⊵ᵣ c
      rw [id_actionHomLeft, Category.id_comp]
      refine Eq.trans ?_ (Category.comp_id _).symm
      refine congrArg (· ≫ _) (congrArg Θ.functor.map ?_)
      dsimp
      simp only [Prod.ext_iff]
      repeat erw [Category.id_comp]
      exact ⟨rfl, rfl⟩

variable (Sh₁ Sh₂) in
/-- A last argument inserted before reassociating. -/
def insertAssocRight (e : Sh₀.I) (Θ : Multi (Sh₁.prod (Sh₂.prod Sh₀)) T) :
    Θ.reindex ((ShapeMap.insertRight e).comp (ShapeMap.reassoc Sh₁ Sh₂ Sh₀)) ≅
      Θ.reindex ((ShapeMap.id Sh₁).prodMap (ShapeMap.insertRight e)) :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s i c => by
    rcases s with s | t <;>
    · change 𝟙 _ ≫ Θ.functor.map _ ≫ _ = (Θ.functor.map _ ≫ _) ≫ 𝟙 _ ⊵ᵣ c
      rw [id_actionHomLeft, Category.id_comp]
      refine Eq.trans ?_ (Category.comp_id _).symm
      refine congrArg (· ≫ _) (congrArg Θ.functor.map ?_)
      dsimp
      simp only [Prod.ext_iff]
      repeat erw [Category.id_comp]
      exact ⟨rfl, rfl⟩

theorem insertAssocLeft_app (e : Sh₀.I) (Θ : Multi (Sh₀.prod (Sh₁.prod Sh₂)) T)
    (i : (Sh₁.prod Sh₂).I) : (insertAssocLeft Sh₁ Sh₂ e Θ).hom.nat.app i = 𝟙 _ := rfl

theorem insertAssocMiddle_app (e : Sh₀.I) (Θ : Multi (Sh₁.prod (Sh₀.prod Sh₂)) T)
    (i : (Sh₁.prod Sh₂).I) : (insertAssocMiddle Sh₁ Sh₂ e Θ).hom.nat.app i = 𝟙 _ := rfl

theorem insertAssocRight_app (e : Sh₀.I) (Θ : Multi (Sh₁.prod (Sh₂.prod Sh₀)) T)
    (i : (Sh₁.prod Sh₂).I) : (insertAssocRight Sh₁ Sh₂ e Θ).hom.nat.app i = 𝟙 _ := rfl

end Multi

end Generic

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A]

namespace Products

variable (P : Products.{w, v, u} k A)

theorem boxesReindex_symm_app {Sh₁ Sh₁' Sh₂ Sh₂' : ActionShape.{w, v, u} k A}
    {X Y : SemisimpleModuleCat.{v, u} k A} (r₁ : ShapeMap Sh₁ Sh₁') (r₂ : ShapeMap Sh₂ Sh₂')
    (Φ : Multi Sh₁' X) (Ψ : Multi Sh₂' Y) (i : (Sh₁.prod Sh₂).I) :
    (P.boxesReindex r₁ r₂ Φ Ψ).symm.hom.nat.app i = 𝟙 _ := rfl

variable [IsFiniteAbelian k A] [IsSemisimple A] (X Y : SemisimpleModuleCat.{v, u} k A)

/-- All `(1 ⊠ x) ⊠ y`. -/
abbrev probeLeft₂ : Multi ((ActionShape.leaf X).prod (ActionShape.leaf Y))
    (P.obj (P.obj (regular k A) X) Y) :=
  P.boxes (P.oneLeftBox (Multi.leafProbe X)) (Multi.leafProbe Y)

/-- All `(x ⊠ 1) ⊠ y`. -/
abbrev probeMiddle₂ : Multi ((ActionShape.leaf X).prod (ActionShape.leaf Y))
    (P.obj (P.obj X (regular k A)) Y) :=
  P.boxes (P.oneRightBox (Multi.leafProbe X)) (Multi.leafProbe Y)

/-- All `(x ⊠ y) ⊠ 1`. -/
abbrev probeRight₂ : Multi ((ActionShape.leaf X).prod (ActionShape.leaf Y))
    (P.obj (P.obj X Y) (regular k A)) :=
  P.oneRightBox (P.boxes (Multi.leafProbe X) (Multi.leafProbe Y))

theorem isDense_probeLeft₂ : (P.probeLeft₂ X Y).IsDense :=
  P.isDense_boxes (P.isDense_oneLeftBox Multi.isDense_leafProbe) Multi.isDense_leafProbe

theorem isDense_probeMiddle₂ : (P.probeMiddle₂ X Y).IsDense :=
  P.isDense_boxes (P.isDense_oneRightBox Multi.isDense_leafProbe) Multi.isDense_leafProbe

theorem isDense_probeRight₂ : (P.probeRight₂ X Y).IsDense :=
  P.isDense_oneRightBox (P.isDense_probe₂ X Y)

/-- The path through the reassociation of the left triangle. -/
def leftTrianglePath : Multi.pushObj (P.assocHom (regular k A) X Y ≫ P.leftHom (P.obj X Y))
    (P.probeLeft₂ X Y) ≅ P.boxes (Multi.leafProbe X) (Multi.leafProbe Y) :=
  Multi.pushComp _ _ _ ≪≫
    Multi.pushIso _ (Multi.pushIso _ (P.boxesCongr (Iso.refl _) (Multi.reindexId _).symm ≪≫
        P.boxesReindex _ _ _ _) ≪≫ Multi.pushReindex _ _ _ ≪≫
      Multi.reindexIso _ (P.assocBox (Multi.leafProbe (regular k A)) (Multi.leafProbe X)
        (Multi.leafProbe Y)) ≪≫ Multi.reindexComp _ _ _ ≪≫
      Multi.insertAssocLeft (Sh₀ := ActionShape.leaf (regular k A)) (ActionShape.leaf X)
        (ActionShape.leaf Y) (𝟙_ A) _) ≪≫
    P.leftBox _

/-- The path through the reassociation of the middle triangle. -/
def middleTrianglePath :
    Multi.pushObj (P.assocHom X (regular k A) Y ≫ P.tensorHom (𝟙 X) (P.leftHom Y))
      (P.probeMiddle₂ X Y) ≅ P.boxes (Multi.leafProbe X) (Multi.leafProbe Y) :=
  Multi.pushComp _ _ _ ≪≫
    Multi.pushIso _ (Multi.pushIso _ (P.boxesCongr (Iso.refl _) (Multi.reindexId _).symm ≪≫
        P.boxesReindex _ _ _ _) ≪≫ Multi.pushReindex _ _ _ ≪≫
      Multi.reindexIso _ (P.assocBox (Multi.leafProbe X) (Multi.leafProbe (regular k A))
        (Multi.leafProbe Y)) ≪≫ Multi.reindexComp _ _ _ ≪≫
      Multi.insertAssocMiddle (Sh₀ := ActionShape.leaf (regular k A)) (ActionShape.leaf X)
        (ActionShape.leaf Y) (𝟙_ A) _ ≪≫
      (P.boxesReindex _ _ _ _).symm ≪≫
      P.boxesCongr (Multi.reindexId (Multi.leafProbe X)) (Iso.refl _)) ≪≫
    P.tensorBox (𝟙 X) (P.leftHom Y) (Multi.pushId (Multi.leafProbe X)) (P.leftProbeIso Y)

/-- The path through the reassociation of the right triangle. -/
def rightTrianglePath :
    Multi.pushObj (P.assocHom X Y (regular k A) ≫ P.tensorHom (𝟙 X) (P.rightHom Y))
      (P.probeRight₂ X Y) ≅ P.boxes (Multi.leafProbe X) (Multi.leafProbe Y) :=
  Multi.pushComp _ _ _ ≪≫
    Multi.pushIso _ (Multi.pushReindex _ _ _ ≪≫
      Multi.reindexIso _ (P.assocBox (Multi.leafProbe X) (Multi.leafProbe Y)
        (Multi.leafProbe (regular k A))) ≪≫ Multi.reindexComp _ _ _ ≪≫
      Multi.insertAssocRight (Sh₀ := ActionShape.leaf (regular k A)) (ActionShape.leaf X)
        (ActionShape.leaf Y) (𝟙_ A) _ ≪≫
      (P.boxesReindex _ _ _ _).symm ≪≫
      P.boxesCongr (Multi.reindexId (Multi.leafProbe X)) (Iso.refl _)) ≪≫
    P.tensorBox (𝟙 X) (P.rightHom Y) (Multi.pushId (Multi.leafProbe X)) (P.rightProbeIso Y)

/-- The left triangle. -/
def leftTriangle :
    P.assocHom (regular k A) X Y ≫ P.leftHom (P.obj X Y) ≅ P.tensorHom (P.leftHom X) (𝟙 Y) :=
  (P.isDense_probeLeft₂ X Y).liftIso (P.leftTrianglePath X Y ≪≫
    (P.tensorBox (P.leftHom X) (𝟙 Y) (P.leftProbeIso X)
      (Multi.pushId (Multi.leafProbe Y))).symm)

/-- The middle triangle. -/
def middleTriangle :
    P.assocHom X (regular k A) Y ≫ P.tensorHom (𝟙 X) (P.leftHom Y) ≅
      P.tensorHom (P.rightHom X) (𝟙 Y) :=
  (P.isDense_probeMiddle₂ X Y).liftIso (P.middleTrianglePath X Y ≪≫
    (P.tensorBox (P.rightHom X) (𝟙 Y) (P.rightProbeIso X)
      (Multi.pushId (Multi.leafProbe Y))).symm)

/-- The right triangle. -/
def rightTriangle :
    P.assocHom X Y (regular k A) ≫ P.tensorHom (𝟙 X) (P.rightHom Y) ≅ P.rightHom (P.obj X Y) :=
  (P.isDense_probeRight₂ X Y).liftIso (P.rightTrianglePath X Y ≪≫
    (P.rightBox (P.boxes (Multi.leafProbe X) (Multi.leafProbe Y))).symm)

variable {X Y} (x : X.carrier) (y : Y.carrier)

set_option maxHeartbeats 1000000 in
theorem leftTrianglePath_app :
    (P.leftTrianglePath X Y).hom.nat.app (x, y) =
      (P.leftHom (P.obj X Y)).functor.map
          (P.boxAssoc (X := regular k A) (𝟙_ A) x y).hom ≫ (P.boxLeftOne (P.pure x y)).hom := by
  have h₁ : (P.boxesCongr (Iso.refl (P.oneLeftBox (Multi.leafProbe X)))
      (Multi.reindexId (Multi.leafProbe Y)).symm).hom.nat.app (x, y) = 𝟙 _ :=
    (P.boxesCongr_app (Iso.refl (P.oneLeftBox (Multi.leafProbe X)))
      (Multi.reindexId (Multi.leafProbe Y)).symm x y).trans (P.pureHom_id _ _)
  have h₂ : (P.assocBox (Multi.leafProbe (regular k A)) (Multi.leafProbe X)
      (Multi.leafProbe Y)).hom.nat.app (((𝟙_ A), x), y) =
        (P.boxAssoc (X := regular k A) (𝟙_ A) x y).hom :=
    P.assocBox_app (Multi.leafProbe (regular k A)) (Multi.leafProbe X) (Multi.leafProbe Y)
      (𝟙_ A) x y
  have h₃ : (P.leftBox (P.boxes (Multi.leafProbe X) (Multi.leafProbe Y))).hom.nat.app (x, y) =
      (P.boxLeftOne (P.pure x y)).hom :=
    P.leftBox_app (P.boxes (Multi.leafProbe X) (Multi.leafProbe Y)) (x, y)
  rw [leftTrianglePath]
  simp only [Multi.trans_app, Multi.pushComp_app, Multi.pushIso_app, Multi.pushReindex_app,
    Multi.reindexIso_app, Multi.reindexComp_app, boxesReindex_app, Multi.insertAssocLeft_app]
  erw [h₁, h₂, h₃]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  repeat erw [CategoryTheory.Functor.map_id]
  repeat erw [Category.id_comp]

set_option maxHeartbeats 1000000 in
/-- The components of the left triangle are carried. -/
theorem carried_leftTriangle :
    Carried (P.pure (P.pure (X := regular k A) (𝟙_ A) x) y) (P.leftTriangle X Y).hom := by
  have h : (P.leftTriangle X Y).hom.1.app (P.pure (P.pure (X := regular k A) (𝟙_ A) x) y) =
      (P.leftTrianglePath X Y).hom.nat.app (x, y) ≫
        (P.tensorBox (P.leftHom X) (𝟙 Y) (P.leftProbeIso X)
          (Multi.pushId (Multi.leafProbe Y))).inv.nat.app (x, y) :=
    (P.isDense_probeLeft₂ X Y).lift_app _ (x, y)
  have h' : (P.tensorBox (P.leftHom X) (𝟙 Y) (P.leftProbeIso X)
      (Multi.pushId (Multi.leafProbe Y))).hom.nat.app (x, y) =
        (P.boxMap (P.leftHom X) (𝟙 Y) (P.pure (X := regular k A) (𝟙_ A) x) y).hom ≫
          P.pureHom (P.boxLeftOne x).hom (𝟙 y) := by
    refine (P.tensorBox_app (P.leftHom X) (𝟙 Y) (P.leftProbeIso X)
      (Multi.pushId (Multi.leafProbe Y)) x y).trans ?_
    rw [leftProbeIso_app, Multi.pushId_app]
    rfl
  change (P.leftTriangle X Y).hom.1.app _ ≫
      (P.boxMap (P.leftHom X) (𝟙 Y) (P.pure (X := regular k A) (𝟙_ A) x) y).hom ≫
          P.pureHom (P.boxLeftOne x).hom (𝟙 y) =
    (P.leftHom (P.obj X Y)).functor.map
        (P.boxAssoc (X := regular k A) (𝟙_ A) x y).hom ≫ (P.boxLeftOne (P.pure x y)).hom
  rw [h, ← h', ← leftTrianglePath_app]
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Multi.inv_hom_app _ _)).trans (Category.comp_id _))

set_option maxHeartbeats 1000000 in
theorem middleTrianglePath_app :
    (P.middleTrianglePath X Y).hom.nat.app (x, y) =
      (P.tensorHom (𝟙 X) (P.leftHom Y)).functor.map
          (P.boxAssoc (Y := regular k A) x (𝟙_ A) y).hom ≫
        (P.boxMap (𝟙 X) (P.leftHom Y) x (P.pure (X := regular k A) (𝟙_ A) y)).hom ≫
          P.pureHom (𝟙 x) (P.boxLeftOne y).hom := by
  have h₁ : (P.boxesCongr (Iso.refl (P.oneRightBox (Multi.leafProbe X)))
      (Multi.reindexId (Multi.leafProbe Y)).symm).hom.nat.app (x, y) = 𝟙 _ :=
    (P.boxesCongr_app (Iso.refl (P.oneRightBox (Multi.leafProbe X)))
      (Multi.reindexId (Multi.leafProbe Y)).symm x y).trans (P.pureHom_id _ _)
  have h₂ : (P.assocBox (Multi.leafProbe X) (Multi.leafProbe (regular k A))
      (Multi.leafProbe Y)).hom.nat.app ((x, (𝟙_ A)), y) =
        (P.boxAssoc (Y := regular k A) x (𝟙_ A) y).hom :=
    P.assocBox_app (Multi.leafProbe X) (Multi.leafProbe (regular k A)) (Multi.leafProbe Y)
      x (𝟙_ A) y
  have h₃ : (P.boxesCongr (Multi.reindexId (Multi.leafProbe X))
      (Iso.refl (P.oneLeftBox (Multi.leafProbe Y)))).hom.nat.app (x, y) = 𝟙 _ :=
    (P.boxesCongr_app (Multi.reindexId (Multi.leafProbe X))
      (Iso.refl (P.oneLeftBox (Multi.leafProbe Y))) x y).trans (P.pureHom_id _ _)
  have h₄ : (P.tensorBox (𝟙 X) (P.leftHom Y) (Multi.pushId (Multi.leafProbe X))
      (P.leftProbeIso Y)).hom.nat.app (x, y) =
        (P.boxMap (𝟙 X) (P.leftHom Y) x (P.pure (X := regular k A) (𝟙_ A) y)).hom ≫
          P.pureHom (𝟙 x) (P.boxLeftOne y).hom := by
    refine (P.tensorBox_app (𝟙 X) (P.leftHom Y) (Multi.pushId (Multi.leafProbe X))
      (P.leftProbeIso Y) x y).trans ?_
    rw [leftProbeIso_app, Multi.pushId_app]
    rfl
  rw [middleTrianglePath]
  simp only [Multi.trans_app, Multi.pushComp_app, Multi.pushIso_app, Multi.pushReindex_app,
    Multi.reindexIso_app, Multi.reindexComp_app, boxesReindex_app, boxesReindex_symm_app,
    Multi.insertAssocMiddle_app]
  erw [h₁, h₂, h₃, h₄]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  repeat erw [CategoryTheory.Functor.map_id]
  repeat erw [Category.id_comp]

set_option maxHeartbeats 1000000 in
/-- The components of the middle triangle are carried. -/
theorem carried_middleTriangle :
    Carried (P.pure (P.pure (Y := regular k A) x (𝟙_ A)) y) (P.middleTriangle X Y).hom := by
  have h : (P.middleTriangle X Y).hom.1.app (P.pure (P.pure (Y := regular k A) x (𝟙_ A)) y) =
      (P.middleTrianglePath X Y).hom.nat.app (x, y) ≫
        (P.tensorBox (P.rightHom X) (𝟙 Y) (P.rightProbeIso X)
          (Multi.pushId (Multi.leafProbe Y))).inv.nat.app (x, y) :=
    (P.isDense_probeMiddle₂ X Y).lift_app _ (x, y)
  have h' : (P.tensorBox (P.rightHom X) (𝟙 Y) (P.rightProbeIso X)
      (Multi.pushId (Multi.leafProbe Y))).hom.nat.app (x, y) =
        (P.boxMap (P.rightHom X) (𝟙 Y) (P.pure (Y := regular k A) x (𝟙_ A)) y).hom ≫
          P.pureHom (P.boxRightOne x).hom (𝟙 y) := by
    refine (P.tensorBox_app (P.rightHom X) (𝟙 Y) (P.rightProbeIso X)
      (Multi.pushId (Multi.leafProbe Y)) x y).trans ?_
    rw [rightProbeIso_app, Multi.pushId_app]
    rfl
  change (P.middleTriangle X Y).hom.1.app _ ≫
      (P.boxMap (P.rightHom X) (𝟙 Y) (P.pure (Y := regular k A) x (𝟙_ A)) y).hom ≫
          P.pureHom (P.boxRightOne x).hom (𝟙 y) =
    (P.tensorHom (𝟙 X) (P.leftHom Y)).functor.map
          (P.boxAssoc (Y := regular k A) x (𝟙_ A) y).hom ≫
        (P.boxMap (𝟙 X) (P.leftHom Y) x (P.pure (X := regular k A) (𝟙_ A) y)).hom ≫
          P.pureHom (𝟙 x) (P.boxLeftOne y).hom
  rw [h, ← h', ← middleTrianglePath_app]
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Multi.inv_hom_app _ _)).trans (Category.comp_id _))

set_option maxHeartbeats 1000000 in
theorem rightTrianglePath_app :
    (P.rightTrianglePath X Y).hom.nat.app (x, y) =
      (P.tensorHom (𝟙 X) (P.rightHom Y)).functor.map
          (P.boxAssoc (Z := regular k A) x y (𝟙_ A)).hom ≫
        (P.boxMap (𝟙 X) (P.rightHom Y) x (P.pure (Y := regular k A) y (𝟙_ A))).hom ≫
          P.pureHom (𝟙 x) (P.boxRightOne y).hom := by
  have h₂ : (P.assocBox (Multi.leafProbe X) (Multi.leafProbe Y)
      (Multi.leafProbe (regular k A))).hom.nat.app ((x, y), (𝟙_ A)) =
        (P.boxAssoc (Z := regular k A) x y (𝟙_ A)).hom :=
    P.assocBox_app (Multi.leafProbe X) (Multi.leafProbe Y) (Multi.leafProbe (regular k A))
      x y (𝟙_ A)
  have h₃ : (P.boxesCongr (Multi.reindexId (Multi.leafProbe X))
      (Iso.refl (P.oneRightBox (Multi.leafProbe Y)))).hom.nat.app (x, y) = 𝟙 _ :=
    (P.boxesCongr_app (Multi.reindexId (Multi.leafProbe X))
      (Iso.refl (P.oneRightBox (Multi.leafProbe Y))) x y).trans (P.pureHom_id _ _)
  have h₄ : (P.tensorBox (𝟙 X) (P.rightHom Y) (Multi.pushId (Multi.leafProbe X))
      (P.rightProbeIso Y)).hom.nat.app (x, y) =
        (P.boxMap (𝟙 X) (P.rightHom Y) x (P.pure (Y := regular k A) y (𝟙_ A))).hom ≫
          P.pureHom (𝟙 x) (P.boxRightOne y).hom := by
    refine (P.tensorBox_app (𝟙 X) (P.rightHom Y) (Multi.pushId (Multi.leafProbe X))
      (P.rightProbeIso Y) x y).trans ?_
    rw [rightProbeIso_app, Multi.pushId_app]
    rfl
  rw [rightTrianglePath]
  simp only [Multi.trans_app, Multi.pushComp_app, Multi.pushIso_app, Multi.pushReindex_app,
    Multi.reindexIso_app, Multi.reindexComp_app, boxesReindex_symm_app,
    Multi.insertAssocRight_app]
  erw [h₂, h₃, h₄]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]

set_option maxHeartbeats 1000000 in
/-- The components of the right triangle are carried. -/
theorem carried_rightTriangle :
    Carried (P.pure (Y := regular k A) (P.pure x y) (𝟙_ A)) (P.rightTriangle X Y).hom := by
  have h : (P.rightTriangle X Y).hom.1.app (P.pure (Y := regular k A) (P.pure x y) (𝟙_ A)) =
      (P.rightTrianglePath X Y).hom.nat.app (x, y) ≫
        (P.rightBox (P.boxes (Multi.leafProbe X) (Multi.leafProbe Y))).inv.nat.app (x, y) :=
    (P.isDense_probeRight₂ X Y).lift_app _ (x, y)
  have h' : (P.rightBox (P.boxes (Multi.leafProbe X) (Multi.leafProbe Y))).hom.nat.app (x, y) =
      (P.boxRightOne (P.pure x y)).hom :=
    P.rightBox_app (P.boxes (Multi.leafProbe X) (Multi.leafProbe Y)) (x, y)
  change (P.rightTriangle X Y).hom.1.app _ ≫ (P.boxRightOne (P.pure x y)).hom =
    (P.tensorHom (𝟙 X) (P.rightHom Y)).functor.map
          (P.boxAssoc (Z := regular k A) x y (𝟙_ A)).hom ≫
        (P.boxMap (𝟙 X) (P.rightHom Y) x (P.pure (Y := regular k A) y (𝟙_ A))).hom ≫
          P.pureHom (𝟙 x) (P.boxRightOne y).hom
  rw [h, ← h', ← rightTrianglePath_app]
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Multi.inv_hom_app _ _)).trans (Category.comp_id _))

end Products

end TensorCat.Suspension

end
