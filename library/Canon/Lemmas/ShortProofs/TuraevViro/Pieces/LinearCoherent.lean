/-
The system of pieces of values in linear categories is coherent.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.LinearWordSymbols

/-!
# Coherence of the pieces of values

In linear categories horizontal composites act factorwise on glued vectors and tensor products on
pure tensors, the associator and unitors of composition have identity components, and the
naturality squares of the structure 1-cells are the identifications of pure tensors.  So the
system of values is coherent.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.isCoherent_linearSystem`: coherence.
-/

open CategoryTheory Bicategory TensorProduct
open CategoryTheory.FinSemisimpleLinCat CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w v u' u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable {k : Type w} [Field k] (V : DeligneSymMonBicat.{w, v, u'} k)

section Squares

variable {A A' B B' C C' D : FinSemisimpleLinCat.{w, v, u'} k}

/-- A horizontal composite acts factorwise. -/
theorem app_hcomp_comp {S S' : A ⟶ B} {T T' : B ⟶ C} (η : S ⟶ S') (θ : T ⟶ T') {x : A} {z : B}
    {Y : C} (v : z ⟶ S.functor.obj x) (q : Y ⟶ T.functor.obj z) :
    (q ≫ T.functor.map v) ≫ NatTrans.app (η ▷ T ≫ S' ◁ θ) x =
      (q ≫ NatTrans.app θ z) ≫ T'.functor.map (v ≫ NatTrans.app η x) := by
  simp only [FinSemisimpleLinCat.app_comp, FinSemisimpleLinCat.app_whiskerLeft,
    FinSemisimpleLinCat.app_whiskerRight, Category.assoc]
  refine congrArg (q ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ _) (T.functor.map_comp v (NatTrans.app η x)).symm).trans
    (NatTrans.naturality θ (v ≫ NatTrans.app η x))

/-- A tensor product of cells acts factorwise on pure tensors. -/
theorem app_map₂_union {F F' : A ⟶ B} {G G' : A' ⟶ B'} (η : F ⟶ F') (θ : G ⟶ G') {x : A} {y : A'}
    {X : B} {Y : B'} (v : X ⟶ F.functor.obj x) (q : Y ⟶ G.functor.obj y) :
    (V.box.pureHom v q ≫ (V.box.mapPure F G x y).inv) ≫
        NatTrans.app (V.monoidal.tensor.map₂ (η ×ₘ θ)) (V.box.pure x y) =
      V.box.pureHom (v ≫ NatTrans.app η x) (q ≫ NatTrans.app θ y) ≫
        (V.box.mapPure F' G' x y).inv := by
  rw [app_map₂_pure, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
    ← DeligneBox.pureHom_comp]

/-- The tensorator glues pure tensors factorwise. -/
theorem app_tensorator_union (F' : A ⟶ B) (F : B ⟶ C) (G' : A' ⟶ B') (G : B' ⟶ C') {x : A}
    {y : A'} {z : B} {z' : B'} {X : C} {Y : C'} (v : z ⟶ F'.functor.obj x)
    (v' : z' ⟶ G'.functor.obj y) (q : X ⟶ F.functor.obj z) (q' : Y ⟶ G.functor.obj z') :
    ((V.box.pureHom q q' ≫ (V.box.mapPure F G z z').inv) ≫
        (V.monoidal.tensorHom F G).functor.map
          (V.box.pureHom v v' ≫ (V.box.mapPure F' G' x y).inv)) ≫
        NatTrans.app (CategoryTheory.Bicategory.tensorator V.monoidal.tensor F' F G' G).hom
          (V.box.pure x y) =
      V.box.pureHom (q ≫ F.functor.map v) (q' ≫ G.functor.map v') ≫
        (V.box.mapPure (F' ≫ F) (G' ≫ G) x y).inv := by
  rw [app_tensorator_pure, Functor.map_comp, DeligneBox.pureHom_comp]
  have h := mapPure_natural V F G v v'
  simp only [Category.assoc, Iso.map_inv_hom_id_assoc]
  rw [reassoc_of% h, Iso.inv_hom_id_assoc]

/-- The naturality square of the associator regroups pure tensors. -/
theorem app_assocNat_union (F : A ⟶ A') (G : B ⟶ B') (H : C ⟶ C') {x : A} {y : B} {z : C}
    {X : A'} {Y : B'} {Z : C'} (r : X ⟶ F.functor.obj x) (v : Y ⟶ G.functor.obj y)
    (q : Z ⟶ H.functor.obj z) :
    ((V.box.pureHom r (V.box.pureHom v q ≫ (V.box.mapPure G H y z).inv) ≫
        (V.box.mapPure F (V.monoidal.tensorHom G H) x (V.box.pure y z)).inv) ≫
      (V.monoidal.tensorHom F (V.monoidal.tensorHom G H)).functor.map (V.assocPure x y z).inv) ≫
        NatTrans.app (V.monoidal.assocNat F G H).inv (V.box.pure (V.box.pure x y) z) =
      (V.assocPure X Y Z).inv ≫ (V.monoidal.assocApp A' B' C').functor.map
        (V.box.pureHom (V.box.pureHom r v ≫ (V.box.mapPure F G x y).inv) q ≫
          (V.box.mapPure (V.monoidal.tensorHom F G) H (V.box.pure x y) z).inv) := by
  have hN := congrArg Iso.inv (appIso_assocNat_pure V F G H x y z)
  simp only [appIso_inv, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Functor.mapIso_inv,
    Functor.mapIso_hom, Category.assoc] at hN
  have hn := V.assocPure_natural r v q
  rw [hN]
  simp only [DeligneSymMonBicat.pureIso, Iso.refl_hom, Category.assoc, Iso.map_inv_hom_id_assoc,
    Iso.inv_hom_id_assoc]
  rw [← reassoc_of% DeligneBox.pureHom_comp]
  simp only [Category.comp_id, Category.assoc, Iso.inv_hom_id]
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at hn
  rw [← reassoc_of% hn, ← Functor.map_comp, ← reassoc_of% DeligneBox.pureHom_comp]
  simp only [Iso.refl_inv, Category.comp_id]

/-- The naturality square of the left unitor. -/
theorem app_lNat_union (F : A ⟶ B) {x : A} {Y : B} (v : Y ⟶ F.functor.obj x) :
    (v ≫ F.functor.map (V.leftPure x).inv) ≫
        NatTrans.app (V.monoidal.tensorUnit.lNat F).inv (V.box.pure V.unitObj x) =
      (V.leftPure Y).inv ≫ (V.monoidal.tensorUnit.lApp B).functor.map
        (V.box.pureHom (𝟙 V.unitObj) v ≫
          (V.box.mapPure (𝟙 V.monoidal.tensorUnit.unit) F V.unitObj x).inv) := by
  have hN : appIso (V.monoidal.tensorUnit.lNat F) (V.box.pure V.unitObj x) =
      ((V.monoidal.tensorUnit.lApp B).functor.mapIso
          (V.box.mapPure (𝟙 V.monoidal.tensorUnit.unit) F V.unitObj x) ≪≫
        V.leftPure (F.functor.obj x)) ≪≫ (F.functor.mapIso (V.leftPure x)).symm :=
    eq_trans_symm (Iso.ext (V.leftPure_map F x))
  have hN' := congrArg Iso.inv hN
  simp only [appIso_inv, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
    Functor.mapIso_hom] at hN'
  have hn := V.leftPure_natural v
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at hn
  rw [hN', Category.assoc, Iso.map_inv_hom_id_assoc, ← reassoc_of% hn, Functor.map_comp]

/-- The chase of a vector through the unit and the naturality square of an adjoint
equivalence. -/
theorem rightUnit_chase {E₁ E₂ E₃ E₄ : Type*} [Category E₁] [Category E₂] [Category E₃]
    [Category E₄] (R : E₁ ⥤ E₂) (R' : E₂ ⥤ E₁) (F : E₃ ⥤ E₂) (P : E₄ ⥤ E₁) (r : E₄ ⥤ E₃)
    (η : 𝟭 E₁ ⟶ R ⋙ R') (n : P ⋙ R ⟶ r ⋙ F) {w p : E₄} {x : E₃} (s : w ≅ p)
    (rx : r.obj p ≅ x) {q Q : E₁} {Y : E₂} (rY : R.obj q ≅ Y) (rQ : R.obj Q ≅ F.obj x)
    (mp : P.obj p ≅ Q) (j : q ⟶ Q) (v : Y ⟶ F.obj x) (hj : R.map j ≫ rQ.hom = rY.hom ≫ v)
    (hn : n.app p ≫ F.map rx.hom = R.map mp.hom ≫ rQ.hom) (t : R'.obj Y ≅ q)
    (ht : t.inv = η.app q ≫ R'.map rY.hom) :
    ((j ≫ mp.inv) ≫ P.map s.inv) ≫
        η.app (P.obj w) ≫ R'.map (n.app w ≫ F.map (r.map s.hom ≫ rx.hom)) =
      t.inv ≫ R'.map v := by
  have h₁ : n.app w ≫ F.map (r.map s.hom ≫ rx.hom) = R.map (P.map s.hom ≫ mp.hom) ≫ rQ.hom := by
    rw [F.map_comp, ← Functor.comp_map, ← n.naturality_assoc, hn, Functor.comp_map,
      R.map_comp, Category.assoc]
  have h₂ := η.naturality (j ≫ mp.inv ≫ P.map s.inv)
  rw [h₁]
  simp only [Functor.id_map, Functor.comp_map, Category.assoc] at h₂ ⊢
  rw [reassoc_of% h₂, ht, Category.assoc, ← R'.map_comp, ← R'.map_comp, ← hj]
  simp only [← R.map_comp_assoc, Category.assoc, Iso.map_inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The component of a mate. -/
theorem app_mateNatIso_inv {u : A ⟶ A'} {u' : A' ⟶ A} {w : B ⟶ B'} {w' : B' ⟶ B}
    {p : A ⟶ B} {q : A' ⟶ B'} (ε : u' ≫ u ≅ 𝟙 A') (η' : 𝟙 B ≅ w ≫ w') (n : p ≫ w ≅ u ≫ q)
    (x : A') :
    NatTrans.app (mateNatIso ε η' n).inv x =
      NatTrans.app η'.hom (p.functor.obj (u'.functor.obj x)) ≫
        w'.functor.map (NatTrans.app n.hom (u'.functor.obj x) ≫
          q.functor.map (NatTrans.app ε.hom x)) := by
  simp [mateNatIso, FinSemisimpleLinCat.app_comp, FinSemisimpleLinCat.app_whiskerLeft,
    FinSemisimpleLinCat.app_whiskerRight, FinSemisimpleLinCat.app_associator_inv,
    FinSemisimpleLinCat.app_associator_hom, FinSemisimpleLinCat.app_rightUnitor_inv,
    FinSemisimpleLinCat.app_leftUnitor_hom]

/-- The naturality square of the inverse right unitor. -/
theorem app_rInvNat_union (F : A ⟶ B) {x : A} {Y : B} (v : Y ⟶ F.functor.obj x) :
    ((V.box.pureHom v (𝟙 V.unitObj) ≫
          (V.box.mapPure F (𝟙 V.monoidal.tensorUnit.unit) x V.unitObj).inv) ≫
        (V.monoidal.tensorHom F (𝟙 V.monoidal.tensorUnit.unit)).functor.map
          (invPure (V.monoidal.tensorUnit.rightUnitor.unitAppIso A) (V.rightPure x)).inv) ≫
        NatTrans.app (V.monoidal.tensorUnit.rightUnitor.inv.naturality F).inv x =
      (invPure (V.monoidal.tensorUnit.rightUnitor.unitAppIso B) (V.rightPure Y)).inv ≫
        (V.monoidal.tensorUnit.rightUnitor.inv.app B).functor.map v := by
  let e := V.monoidal.tensorUnit.rightUnitor
  have hN : NatTrans.app (e.inv.naturality F).inv x =
      NatTrans.app (e.unitAppIso B).hom ((V.monoidal.tensorHom F (𝟙 V.monoidal.tensorUnit.unit)).functor.obj
          ((e.inv.app A).functor.obj x)) ≫
        (e.inv.app B).functor.map
          (NatTrans.app (e.hom.naturality F).hom ((e.inv.app A).functor.obj x) ≫
            F.functor.map (NatTrans.app (e.counitAppIso A).hom x)) := by
    rw [e.inv_naturality_eq_mateNatIso F]
    exact app_mateNatIso_inv _ _ _ x
  let s := invPure (e.unitAppIso A) (V.rightPure x)
  have hε : NatTrans.app (e.counitAppIso A).hom x =
      (e.hom.app A).functor.map s.hom ≫ (V.rightPure x).hom :=
    congrArg Iso.hom (appIso_counit_invPure _ _ (app_unit_triangle e A) (V.rightPure x))
  rw [hN, hε]
  exact rightUnit_chase (e.hom.app B).functor (e.inv.app B).functor F.functor
    (V.monoidal.tensorHom F (𝟙 V.monoidal.tensorUnit.unit)).functor (e.hom.app A).functor
    (e.unitAppIso B).hom (e.hom.naturality F).hom s (V.rightPure x)
    (V.rightPure Y) (V.rightPure (F.functor.obj x))
    (V.box.mapPure F (𝟙 V.monoidal.tensorUnit.unit) x V.unitObj) (V.box.pureHom v (𝟙 V.unitObj)) v
    (V.rightPure_natural v) (V.rightPure_map F x) _
    (congrArg Iso.inv (show invPure (e.unitAppIso B) (V.rightPure Y) = _ from rfl))

/-- The naturality square of the braiding. -/
theorem app_bNat_union (F : A ⟶ A') (G : B ⟶ B') {x : A} {y : B} {X : A'} {Y : B'}
    (v : X ⟶ F.functor.obj x) (q : Y ⟶ G.functor.obj y) :
    ((V.box.pureHom q v ≫ (V.box.mapPure G F y x).inv) ≫
        (V.monoidal.tensorHom G F).functor.map (V.braidPure x y).inv) ≫
        NatTrans.app (V.symmetric.braiding.bNat F G).inv (V.box.pure x y) =
      (V.braidPure X Y).inv ≫ (V.symmetric.braiding.bApp A' B').functor.map
        (V.box.pureHom v q ≫ (V.box.mapPure F G x y).inv) := by
  have hN : appIso (V.symmetric.braiding.bNat F G) (V.box.pure x y) =
      ((V.symmetric.braiding.bApp A' B').functor.mapIso (V.box.mapPure F G x y) ≪≫
        V.braidPure (F.functor.obj x) (G.functor.obj y)) ≪≫
      ((V.monoidal.tensorHom G F).functor.mapIso (V.braidPure x y) ≪≫
        V.box.mapPure G F y x).symm :=
    eq_trans_symm (Iso.ext (V.braidPure_map F G x y))
  have hN' := congrArg Iso.inv hN
  simp only [appIso_inv, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Functor.mapIso_inv,
    Functor.mapIso_hom, Category.assoc] at hN'
  have hn := V.braidPure_natural v q
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at hn
  rw [hN']
  simp only [Category.assoc, Iso.map_inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  rw [← reassoc_of% hn, Functor.map_comp]

end Squares

variable {G₀ : Type u} (o : G₀ → FinSemisimpleLinCat.{w, v, u'} k)
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (wordCat V o a ⟶ wordCat V o b))
  {I : Type u} (c : ∀ g, I → o g)
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u}
  (t₂ : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (sentenceMap V o m f ⟶ sentenceMap V o m g))
  (hc : ∀ g, IsSimpleFamily k (c g))

/-- **Coherence.**  The system of pieces of values in linear categories is coherent. -/
theorem isCoherent_linearSystem : (linearSystem V o m c t₂ hc).IsCoherent where
  act_cons x p X Y v := (Category.assoc _ _ _).symm
  act_hcomp p p' X z Y v q := app_hcomp_comp _ _ v q
  act_tensor {a b a' b' f g f' g'} p p' X Y X' Y' v q := by
    refine (congrArg (pieceCell V o m c _ _ _) (pieceUnion_apply V o m c f f' X Y X' Y' v q)).trans ?_
    exact (app_map₂_union V _ _ v q).trans (pieceUnion_apply V o m c g g' X Y X' Y' _ _).symm
  act_ofSym_ofSymInv x X Y v := (Category.assoc _ _ _).trans
    ((congrArg (v ≫ ·) (appIso (symCell V o m x) _).inv_hom_id).trans (Category.comp_id _))
  act_ofSymInv_ofSym x X Y v := (Category.assoc _ _ _).trans
    ((congrArg (v ≫ ·) (appIso (symCell V o m x) _).hom_inv_id).trans (Category.comp_id _))
  act_id f X Y v := Category.comp_id _
  assocComp f f' f'' X y z Y r v q :=
    (Category.comp_id _).trans ((Category.assoc _ _ _).trans (congrArg (q ≫ ·)
      ((sentenceMap V o m f).functor.map_comp v _).symm))
  rightUnitComp f X Y v :=
    (Category.comp_id _).trans ((congrArg (v ≫ ·) ((sentenceMap V o m f).functor.map_id _)).trans
      (Category.comp_id _))
  leftUnitComp f X Y v :=
    (Category.comp_id _).trans (Category.id_comp v)
  tensorator {a b d a' b' d'} f g f' g' X z Y X' z' Y' v v' q q' := by
    refine (congrArg (pieceCell V o m c _ _ _) (congrArg₂ (fun p e => pieceGlue V o m c _ _ _ _ _ p e)
      (pieceUnion_apply V o m c f' g' X z X' z' v v')
      (pieceUnion_apply V o m c f g z Y z' Y' q q'))).trans ?_
    exact (app_tensorator_union V _ _ _ _ v v' q q').trans
      (pieceUnion_apply V o m c _ _ X Y X' Y' _ _).symm
  assocNat {a b d a' b' d'} f g h X X' Y Y' Z Z' r v q := by
    refine (congrArg (pieceCell V o m c _ _ _) (congrArg (pieceGlue V o m c _ _ _ _ _ _)
      ((pieceUnion_apply V o m c f (g.tensor h) X X' (Y, Z) (Y', Z') r _).trans
        (congrArg (fun e => V.box.pureHom r e ≫ _)
          (pieceUnion_apply V o m c g h Y Y' Z Z' v q))))).trans ?_
    refine (app_assocNat_union V _ _ _ r v q).trans ?_
    exact congrArg (fun e => (V.assocPure _ _ _).inv ≫
        (V.monoidal.assocApp _ _ _).functor.map e)
      ((pieceUnion_apply V o m c (f.tensor g) h (X, Y) (X', Y') Z Z' _ q).trans
        (congrArg (fun e => V.box.pureHom e q ≫ _)
          (pieceUnion_apply V o m c f g X X' Y Y' r v))).symm
  leftUnitNat {a b} f X Y v := by
    refine (app_lNat_union V (sentenceMap V o m f) v).trans ?_
    exact congrArg (fun e => (V.leftPure _).inv ≫ (V.monoidal.tensorUnit.lApp _).functor.map e)
      (pieceUnion_apply V o m c (BinarySentence.id .unit) f PUnit.unit PUnit.unit X Y _ v).symm
  rightUnitNat {a b} f X Y v := by
    refine (congrArg (pieceCell V o m c _ _ _) (congrArg (pieceGlue V o m c _ _ _ _ _ _)
      (pieceUnion_apply V o m c f (BinarySentence.id .unit) X Y PUnit.unit PUnit.unit v _))).trans ?_
    exact app_rInvNat_union V (sentenceMap V o m f) v
  braidNat {a b a' b'} f g X X' Y Y' v q := by
    refine (congrArg (pieceCell V o m c _ _ _) (congrArg (pieceGlue V o m c _ _ _ _ _ _)
      (pieceUnion_apply V o m c g f Y Y' X X' q v))).trans ?_
    refine (app_bNat_union V _ _ v q).trans ?_
    exact congrArg (fun e => (V.braidPure _ _).inv ≫
        (V.symmetric.braiding.bApp _ _).functor.map e)
      (pieceUnion_apply V o m c f g X X' Y Y' v q).symm
  act_canon x hx hf hg X := act_canon_linearSystem V o m c t₂ hc x hx hf hg X

end ShortProofs.TuraevViroExtended.Pieces

end
