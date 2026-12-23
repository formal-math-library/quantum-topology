/-
The pentagonator of the chosen products of module categories.
-/
import Canon.Lemmas.TensorCat.Suspension.Associator

/-!
# The pentagonator

The two composites of reassociations on `((x ⊠ y) ⊠ z) ⊠ t` end at `x ⊠ (y ⊠ (z ⊠ t))`, pulled
back along two maps of shapes that differ by identities.  This gives the pentagonator, and every
equation between its pastings holds because both sides are carried.

## Main definitions

* `TensorCat.Suspension.Products.pentagonCell`: the components of the pentagonator.
* `TensorCat.Suspension.Products.pentagonator`: the pentagonator, which satisfies the associahedron
  axiom.
-/

universe w v u v₁ u₁

open CategoryTheory MonoidalCategory MonoidalRightAction Bicategory

open scoped MonoidalRightAction

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace TensorCat.Suspension

open SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

variable {Sh Sh' Sh'' Sh₁ Sh₂ Sh₃ Sh₄ : ActionShape.{w, v, u} k A}
  {T : SemisimpleModuleCat.{v, u} k A}

namespace Multi

theorem pushId_app (Φ : Multi Sh T) (i : Sh.I) : (pushId Φ).hom.nat.app i = 𝟙 _ := rfl

theorem reindexComp_app (r : ShapeMap Sh Sh') (r' : ShapeMap Sh' Sh'') (Φ : Multi Sh'' T)
    (i : Sh.I) : (reindexComp r r' Φ).hom.nat.app i = 𝟙 _ := rfl

theorem reindexId_symm_app (Φ : Multi Sh T) (i : Sh.I) :
    (reindexId Φ).symm.hom.nat.app i = 𝟙 _ := rfl

variable (Sh₁ Sh₂ Sh₃ Sh₄) in
/-- The two ways of reassociating four blocks pull back to the same. -/
def reindexPentagon (Θ : Multi (Sh₁.prod (Sh₂.prod (Sh₃.prod Sh₄))) T) :
    Θ.reindex (((ShapeMap.reassoc Sh₁ Sh₂ Sh₃).prodMap (ShapeMap.id Sh₄)).comp
        ((ShapeMap.reassoc Sh₁ (Sh₂.prod Sh₃) Sh₄).comp
          ((ShapeMap.id Sh₁).prodMap (ShapeMap.reassoc Sh₂ Sh₃ Sh₄)))) ≅
      Θ.reindex ((ShapeMap.reassoc (Sh₁.prod Sh₂) Sh₃ Sh₄).comp
        (ShapeMap.reassoc Sh₁ Sh₂ (Sh₃.prod Sh₄))) :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s i c => by
    rcases s with ((s | t) | u) | x <;>
    · change 𝟙 _ ≫ Θ.functor.map _ ≫ _ = (Θ.functor.map _ ≫ _) ≫ 𝟙 _ ⊵ᵣ c
      rw [id_actionHomLeft, Category.id_comp]
      refine Eq.trans ?_ (Category.comp_id _).symm
      refine congrArg (· ≫ _) (congrArg Θ.functor.map ?_)
      dsimp
      simp only [Prod.ext_iff]
      repeat erw [Category.id_comp]
      exact ⟨rfl, rfl⟩

end Multi

namespace Products

variable [BraidedCategory A] (P : Products.{w, v, u} k A)
  (W X Y Z : SemisimpleModuleCat.{v, u} k A)

/-- All `((w ⊠ x) ⊠ y) ⊠ z`. -/
abbrev probe₄ :
    Multi ((((ActionShape.leaf W).prod (ActionShape.leaf X)).prod (ActionShape.leaf Y)).prod
      (ActionShape.leaf Z)) (P.obj (P.obj (P.obj W X) Y) Z) :=
  P.boxes (P.probe₃ W X Y) (Multi.leafProbe Z)

theorem isDense_probe₄ : (P.probe₄ W X Y Z).IsDense :=
  P.isDense_boxes (P.isDense_probe₃ W X Y) Multi.isDense_leafProbe

/-- All `w ⊠ (x ⊠ (y ⊠ z))`. -/
abbrev probe₄' :
    Multi ((ActionShape.leaf W).prod ((ActionShape.leaf X).prod ((ActionShape.leaf Y).prod
      (ActionShape.leaf Z)))) (P.obj W (P.obj X (P.obj Y Z))) :=
  P.boxes (Multi.leafProbe W) (P.probe₃' X Y Z)

/-- The path of three reassociations on all `((w ⊠ x) ⊠ y) ⊠ z`. -/
def pentagonLeft :
    Multi.pushObj (P.tensorHom (P.assocHom W X Y) (𝟙 Z) ≫ P.assocHom W (P.obj X Y) Z ≫
        P.tensorHom (𝟙 W) (P.assocHom X Y Z)) (P.probe₄ W X Y Z) ≅
      (P.probe₄' W X Y Z).reindex (((ShapeMap.reassoc _ _ _).prodMap (ShapeMap.id _)).comp
        ((ShapeMap.reassoc _ _ _).comp ((ShapeMap.id _).prodMap (ShapeMap.reassoc _ _ _)))) :=
  Multi.pushComp _ _ _ ≪≫
    Multi.pushIso _ (P.tensorBox (P.assocHom W X Y) (𝟙 Z)
        (P.assocBox (Multi.leafProbe W) (Multi.leafProbe X) (Multi.leafProbe Y))
        (Multi.pushId (Multi.leafProbe Z) ≪≫ (Multi.reindexId _).symm) ≪≫
      P.boxesReindex _ _ _ _) ≪≫
    Multi.pushReindex _ _ _ ≪≫
    Multi.reindexIso _ (Multi.pushComp _ _ _ ≪≫
      Multi.pushIso _ (P.assocBox (Multi.leafProbe W)
        (P.boxes (Multi.leafProbe X) (Multi.leafProbe Y)) (Multi.leafProbe Z)) ≪≫
      Multi.pushReindex _ _ _ ≪≫
      Multi.reindexIso _ (P.tensorBox (𝟙 W) (P.assocHom X Y Z)
          (Multi.pushId (Multi.leafProbe W) ≪≫ (Multi.reindexId _).symm)
          (P.assocBox (Multi.leafProbe X) (Multi.leafProbe Y) (Multi.leafProbe Z)) ≪≫
        P.boxesReindex _ _ _ _) ≪≫
      Multi.reindexComp _ _ _) ≪≫
    Multi.reindexComp _ _ _

/-- The path of two reassociations on all `((w ⊠ x) ⊠ y) ⊠ z`. -/
def pentagonRight :
    Multi.pushObj (P.assocHom (P.obj W X) Y Z ≫ P.assocHom W X (P.obj Y Z)) (P.probe₄ W X Y Z) ≅
      (P.probe₄' W X Y Z).reindex ((ShapeMap.reassoc _ _ _).comp (ShapeMap.reassoc _ _ _)) :=
  Multi.pushComp _ _ _ ≪≫
    Multi.pushIso _ (P.assocBox (P.boxes (Multi.leafProbe W) (Multi.leafProbe X))
      (Multi.leafProbe Y) (Multi.leafProbe Z)) ≪≫
    Multi.pushReindex _ _ _ ≪≫
    Multi.reindexIso _ (P.assocBox (Multi.leafProbe W) (Multi.leafProbe X)
      (P.boxes (Multi.leafProbe Y) (Multi.leafProbe Z))) ≪≫
    Multi.reindexComp _ _ _

/-- The component of the pentagonator. -/
def pentagonCell :
    P.tensorHom (P.assocHom W X Y) (𝟙 Z) ≫ P.assocHom W (P.obj X Y) Z ≫
        P.tensorHom (𝟙 W) (P.assocHom X Y Z) ≅
      P.assocHom (P.obj W X) Y Z ≫ P.assocHom W X (P.obj Y Z) :=
  (P.isDense_probe₄ W X Y Z).liftIso
    (P.pentagonLeft W X Y Z ≪≫ Multi.reindexPentagon _ _ _ _ _ ≪≫ (P.pentagonRight W X Y Z).symm)

variable {W X Y Z} (a : W.carrier) (x : X.carrier) (y : Y.carrier) (z : Z.carrier)

set_option maxHeartbeats 1000000 in
theorem pentagonLeft_app :
    (P.pentagonLeft W X Y Z).hom.nat.app (((a, x), y), z) =
      (P.assocHom W (P.obj X Y) Z ≫ P.tensorHom (𝟙 W) (P.assocHom X Y Z)).functor.map
          ((P.boxMap (P.assocHom W X Y) (𝟙 Z) (P.pure (P.pure a x) y) z).hom ≫
            P.pureHom (P.boxAssoc a x y).hom (𝟙 z)) ≫
        (P.tensorHom (𝟙 W) (P.assocHom X Y Z)).functor.map (P.boxAssoc a (P.pure x y) z).hom ≫
          (P.boxMap (𝟙 W) (P.assocHom X Y Z) a (P.pure (P.pure x y) z)).hom ≫
            P.pureHom (𝟙 a) (P.boxAssoc x y z).hom := by
  have h₁ := P.tensorBox_app (P.assocHom W X Y) (𝟙 Z)
    (P.assocBox (Multi.leafProbe W) (Multi.leafProbe X) (Multi.leafProbe Y))
    (Multi.pushId (Multi.leafProbe Z) ≪≫ (Multi.reindexId _).symm) ((a, x), y) z
  rw [Multi.trans_app, Multi.pushId_app, Multi.reindexId_symm_app, P.assocBox_app] at h₁
  have h₂ : (P.assocBox (Multi.leafProbe W) (P.boxes (Multi.leafProbe X) (Multi.leafProbe Y))
      (Multi.leafProbe Z)).hom.nat.app ((a, (x, y)), z) = (P.boxAssoc a (P.pure x y) z).hom :=
    P.assocBox_app (Multi.leafProbe W) (P.boxes (Multi.leafProbe X) (Multi.leafProbe Y))
      (Multi.leafProbe Z) a (x, y) z
  have h₃ := P.tensorBox_app (𝟙 W) (P.assocHom X Y Z)
    (Multi.pushId (Multi.leafProbe W) ≪≫ (Multi.reindexId _).symm)
    (P.assocBox (Multi.leafProbe X) (Multi.leafProbe Y) (Multi.leafProbe Z)) a ((x, y), z)
  rw [Multi.trans_app, Multi.pushId_app, Multi.reindexId_symm_app, P.assocBox_app] at h₃
  rw [pentagonLeft]
  simp only [Multi.trans_app, Multi.pushComp_app, Multi.pushIso_app, Multi.pushReindex_app,
    Multi.reindexIso_app, Multi.reindexComp_app, boxesReindex_app]
  erw [h₁, h₂, h₃]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  rfl

set_option maxHeartbeats 1000000 in
theorem pentagonRight_app :
    (P.pentagonRight W X Y Z).hom.nat.app (((a, x), y), z) =
      (P.assocHom W X (P.obj Y Z)).functor.map (P.boxAssoc (P.pure a x) y z).hom ≫
        (P.boxAssoc a x (P.pure y z)).hom := by
  have h₁ : (P.assocBox (P.boxes (Multi.leafProbe W) (Multi.leafProbe X)) (Multi.leafProbe Y)
      (Multi.leafProbe Z)).hom.nat.app (((a, x), y), z) = (P.boxAssoc (P.pure a x) y z).hom :=
    P.assocBox_app (P.boxes (Multi.leafProbe W) (Multi.leafProbe X)) (Multi.leafProbe Y)
      (Multi.leafProbe Z) (a, x) y z
  have h₂ : (P.assocBox (Multi.leafProbe W) (Multi.leafProbe X) (P.boxes (Multi.leafProbe Y)
      (Multi.leafProbe Z))).hom.nat.app ((a, x), (y, z)) = (P.boxAssoc a x (P.pure y z)).hom :=
    P.assocBox_app (Multi.leafProbe W) (Multi.leafProbe X)
      (P.boxes (Multi.leafProbe Y) (Multi.leafProbe Z)) a x (y, z)
  rw [pentagonRight]
  simp only [Multi.trans_app, Multi.pushComp_app, Multi.pushIso_app, Multi.pushReindex_app,
    Multi.reindexIso_app, Multi.reindexComp_app]
  erw [h₁, h₂]
  exact (Category.id_comp _).trans
    (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _)))

set_option maxHeartbeats 1000000 in
/-- The components of the pentagonator are carried. -/
theorem carried_pentagonCell :
    Carried (P.pure (P.pure (P.pure a x) y) z) (P.pentagonCell W X Y Z).hom := by
  have h : (P.pentagonCell W X Y Z).hom.1.app (P.pure (P.pure (P.pure a x) y) z) =
      (P.pentagonLeft W X Y Z).hom.nat.app (((a, x), y), z) ≫ 𝟙 _ ≫
        (P.pentagonRight W X Y Z).inv.nat.app (((a, x), y), z) :=
    (P.isDense_probe₄ W X Y Z).lift_app _ (((a, x), y), z)
  change (P.pentagonCell W X Y Z).hom.1.app _ ≫
      (P.assocHom W X (P.obj Y Z)).functor.map (P.boxAssoc (P.pure a x) y z).hom ≫
        (P.boxAssoc a x (P.pure y z)).hom =
    (P.assocHom W (P.obj X Y) Z ≫ P.tensorHom (𝟙 W) (P.assocHom X Y Z)).functor.map
        ((P.boxMap (P.assocHom W X Y) (𝟙 Z) (P.pure (P.pure a x) y) z).hom ≫
          P.pureHom (P.boxAssoc a x y).hom (𝟙 z)) ≫
      (P.tensorHom (𝟙 W) (P.assocHom X Y Z)).functor.map (P.boxAssoc a (P.pure x y) z).hom ≫
        (P.boxMap (𝟙 W) (P.assocHom X Y Z) a (P.pure (P.pure x y) z)).hom ≫
          P.pureHom (𝟙 a) (P.boxAssoc x y z).hom
  rw [h, ← pentagonLeft_app, ← pentagonRight_app]
  exact (Category.assoc _ _ _).trans
    ((congrArg ((P.pentagonLeft W X Y Z).hom.nat.app (((a, x), y), z) ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Multi.inv_hom_app (P.pentagonRight W X Y Z) _)).trans (Category.comp_id _)))).trans
      (Category.comp_id _))

section Normal

variable {U U' V V' : SemisimpleModuleCat.{v, u} k A}

theorem assocData_tensorObj : P.assocData.tensorObj U V = P.obj U V := rfl

theorem assocData_tensorHom (f : U ⟶ U') (g : V ⟶ V') :
    P.assocData.tensorHom f g = P.tensorHom f g := rfl

theorem assocData_assocApp : P.assocData.assocApp W X Y = P.assocHom W X Y := rfl

theorem assocData_assocNat {X' Y' W' : SemisimpleModuleCat.{v, u} k A} (f : W ⟶ W') (g : X ⟶ X')
    (h : Y ⟶ Y') : P.assocData.assocNat f g h = P.assocNatIso f g h := rfl

omit [BraidedCategory A] in
theorem carried_idNat (u : U.carrier) {u' : U'.carrier} (f : U ⟶ U') [Maps f u u'] :
    Carried u (idNat f).hom :=
  (carried_rightUnitor u f).comp (carried_leftUnitor_inv u f)

omit [BraidedCategory A] in
theorem carried_pasteNat {a b c a' b' c' : SemisimpleModuleCat.{v, u} k A} {f : a ⟶ a'}
    {g : b ⟶ b'} {h : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'}
    {o : a.carrier} {p : b.carrier} {q : c.carrier} {o' : a'.carrier} {p' : b'.carrier}
    {q' : c'.carrier} [Maps f o o'] [Maps g p p'] [Maps h q q'] [Maps x₁ o p] [Maps x₁' o' p']
    [Maps x₂ p q] [Maps x₂' p' q'] {n₁ : f ≫ x₁' ≅ x₁ ≫ g} {n₂ : g ≫ x₂' ≅ x₂ ≫ h}
    (h₁ : Carried o n₁.hom) (h₂ : Carried p n₂.hom) : Carried o (pasteNat n₁ n₂).hom :=
  (carried_associator_inv o f x₁' x₂').comp ((h₁.whiskerRight x₂').comp
    ((carried_associator o x₁ g x₂').comp
      ((h₂.whiskerLeft).comp (carried_associator_inv o x₁ x₂ h))))

theorem carried_tensorHomIso {f f' : U ⟶ U'} {g g' : V ⟶ V'} {e₁ : f ≅ f'} {e₂ : g ≅ g'}
    {u : U.carrier} {w : V.carrier} {u' : U'.carrier} {w' : V'.carrier} [Maps f u u']
    [Maps f' u u'] [Maps g w w'] [Maps g' w w'] (h₁ : Carried u e₁.hom) (h₂ : Carried w e₂.hom) :
    Carried (F := P.tensorHom f g) (G := P.tensorHom f' g') (P.pure u w)
      (P.assocData.tensorHomIso e₁ e₂).hom :=
  h₁.tensorHom₂ P h₂

theorem carried_tensorIdIso (u : U.carrier) (w : V.carrier) :
    Carried (F := P.tensorHom (𝟙 U) (𝟙 V)) (G := 𝟙 (P.obj U V)) (P.pure u w)
      (P.assocData.tensorIdIso U V).hom :=
  P.carried_tensorId u w

theorem carried_tensorNat {a b a' b' c d c' d' : SemisimpleModuleCat.{v, u} k A} {f : a ⟶ a'}
    {f' : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'} {g : c ⟶ c'} {g' : d ⟶ d'} {y : c ⟶ d}
    {y' : c' ⟶ d'} {o : a.carrier} {p : b.carrier} {o' : a'.carrier} {p' : b'.carrier}
    {q : c.carrier} {r : d.carrier} {q' : c'.carrier} {r' : d'.carrier} [Maps f o o']
    [Maps f' p p'] [Maps x o p] [Maps x' o' p'] [Maps g q q'] [Maps g' r r'] [Maps y q r]
    [Maps y' q' r'] {σ : f ≫ x' ≅ x ≫ f'} {τ : g ≫ y' ≅ y ≫ g'} (hσ : Carried o σ.hom)
    (hτ : Carried q τ.hom) :
    Carried (F := P.tensorHom f g ≫ P.tensorHom x' y') (G := P.tensorHom x y ≫ P.tensorHom f' g')
      (P.pure o q) (P.assocData.tensorNat σ τ).hom :=
  (P.carried_tensorComp f x' g y' o q).inv.comp
    ((hσ.tensorHom₂ P hτ).comp (P.carried_tensorComp x f' y g' o q))

theorem carried_tensorIso3 {a b c d b' a' e f g e' : SemisimpleModuleCat.{v, u} k A}
    {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ d} {z₁ : a' ⟶ e}
    {z₂ : e ⟶ f} {z₃ : f ⟶ g} {w₁ : a' ⟶ e'} {w₂ : e' ⟶ g}
    {π₁ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂} {π₂ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂} {o : a.carrier} {p : b.carrier}
    {q : c.carrier} {r : d.carrier} {p' : b'.carrier} {o' : a'.carrier} {s : e.carrier}
    {t : f.carrier} {l : g.carrier} {s' : e'.carrier} [Maps x₁ o p] [Maps x₂ p q] [Maps x₃ q r]
    [Maps y₁ o p'] [Maps y₂ p' r] [Maps z₁ o' s] [Maps z₂ s t] [Maps z₃ t l] [Maps w₁ o' s']
    [Maps w₂ s' l] (h₁ : Carried o π₁.hom) (h₂ : Carried o' π₂.hom) :
    Carried (F := P.tensorHom x₁ z₁ ≫ P.tensorHom x₂ z₂ ≫ P.tensorHom x₃ z₃)
      (G := P.tensorHom y₁ w₁ ≫ P.tensorHom y₂ w₂) (P.pure o o')
      (P.assocData.tensorIso3 π₁ π₂).hom :=
  ((P.carried_tensorComp x₂ x₃ z₂ z₃ p s).inv.whiskerLeft (K := P.tensorHom x₁ z₁)).comp
    ((P.carried_tensorComp x₁ (x₂ ≫ x₃) z₁ (z₂ ≫ z₃) o o').inv.comp
      ((h₁.tensorHom₂ P h₂).comp (P.carried_tensorComp y₁ y₂ w₁ w₂ o o')))

end Normal

theorem ext₄ {F G : P.obj (P.obj (P.obj W X) Y) Z ⟶ T} {η θ : F ⟶ G}
    (h : ∀ a x y z, η.1.app (P.pure (P.pure (P.pure a x) y) z) =
      θ.1.app (P.pure (P.pure (P.pure a x) y) z)) : η = θ :=
  (P.isDense_probe₄ W X Y Z).hom_ext fun i => h i.1.1.1 i.1.1.2 i.1.2 i.2

set_option maxHeartbeats 4000000 in
theorem pentagonCell_naturality {W' X' Y' Z' : SemisimpleModuleCat.{v, u} k A} (f : W ⟶ W')
    (g : X ⟶ X') (h : Y ⟶ Y') (l : Z ⟶ Z') :
    P.assocData.tensorHom (P.assocData.tensorHom (P.assocData.tensorHom f g) h) l ◁
          (P.pentagonCell W' X' Y' Z').hom ≫ (P.assocData.pentagonTargetNat f g h l).hom =
      (P.assocData.pentagonSourceNat f g h l).hom ≫ (P.pentagonCell W X Y Z).hom ▷
          P.assocData.tensorHom f (P.assocData.tensorHom g (P.assocData.tensorHom h l)) := by
  dsimp only [assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    TensorAssociator.pentagonSourceNat, TensorAssociator.pentagonTargetNat]
  refine P.ext₄ fun a x y z => Carried.eq ?_ ?_
  all_goals repeat' first
    | with_reducible exact P.carried_pentagonCell _ _ _ _
    | with_reducible exact P.carried_assocNatIso _ _ _ _ _ _
    | with_reducible exact carried_idNat _ _
    | with_reducible apply Carried.comp
    | with_reducible apply Carried.whiskerLeft
    | with_reducible apply Carried.whiskerRight
    | with_reducible apply carried_pasteNat
    | with_reducible apply P.carried_tensorNat

/-- The pentagonator of the chosen products. -/
def pentagonator : Bicategory.Pentagonator P.assocData where
  app W X Y Z := P.pentagonCell W X Y Z
  naturality f g h l := P.pentagonCell_naturality f g h l

/-- Transformations are determined at all `(((w ⊠ x) ⊠ y) ⊠ z) ⊠ t`. -/
theorem ext₅ {V : SemisimpleModuleCat.{v, u} k A}
    {F G : P.obj (P.obj (P.obj (P.obj W X) Y) Z) V ⟶ T} {η θ : F ⟶ G}
    (h : ∀ a x y z t, η.1.app (P.pure (P.pure (P.pure (P.pure a x) y) z) t) =
      θ.1.app (P.pure (P.pure (P.pure (P.pure a x) y) z) t)) : η = θ :=
  (P.isDense_boxes (P.isDense_probe₄ W X Y Z) Multi.isDense_leafProbe).hom_ext fun i =>
    h i.1.1.1.1 i.1.1.1.2 i.1.1.2 i.1.2 i.2

set_option maxHeartbeats 8000000 in
theorem pentagonator_associahedron : P.pentagonator.Associahedron := by
  intro W X Y Z V
  dsimp only [pentagonator, assocData_tensorHom, assocData_tensorObj, assocData_assocApp,
    assocData_assocNat, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  refine P.ext₅ fun a x y z t => Carried.eq ?_ ?_
  all_goals repeat' first
    | with_reducible exact carried_refl _ _
    | with_reducible exact carried_id _ _
    | with_reducible exact P.carried_pentagonCell _ _ _ _
    | with_reducible exact P.carried_assocNatIso _ _ _ _ _ _
    | with_reducible exact (P.carried_assocNatIso _ _ _ _ _ _).inv
    | with_reducible exact carried_associator _ _ _ _
    | with_reducible exact carried_associator_inv _ _ _ _
    | with_reducible exact carried_leftUnitor _ _
    | with_reducible exact carried_leftUnitor_inv _ _
    | with_reducible exact carried_rightUnitor _ _
    | with_reducible exact carried_rightUnitor_inv _ _
    | with_reducible exact P.carried_tensorIdIso _ _
    | with_reducible apply P.carried_tensorHomIso
    | with_reducible apply P.carried_tensorIso3
    | with_reducible apply Carried.whiskerLeftIso
    | with_reducible apply Carried.comp
    | with_reducible apply Carried.whiskerLeft
    | with_reducible apply Carried.whiskerRight

end Products

end TensorCat.Suspension

end
