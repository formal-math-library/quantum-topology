/-
The objects of a system of categories on chains as points of a collage.
-/
import Canon.Lemmas.PrTensor.Proofs.SegalPlanes.ChainSystem
import Canon.PrTensor.Presentation.Proofs.GridPoints.RowPoint

/-!
# The objects of a system of categories on chains as points of a collage
-/

noncomputable section

open CategoryTheory Canon

namespace BraidedDualizability.TensModel.ChainSystem

universe v u

variable {k : Type u} [Field k] {P : Type} [Preorder P] {B : PreCollage k P}
  (T : ChainSystem.{v} B) {r q s : ℕ} {x : Fin (r + 1) →o P}

section

variable {C D : Type*} [Category C] [Category D] (F : C ⥤ D)

theorem inv_map_id_hom {a : C} {b : D} (i : F.obj a ≅ b) : i.inv ≫ F.map (𝟙 a) ≫ i.hom = 𝟙 b := by
  simp

theorem inv_map_comp_hom {a a' a'' : C} {b b' b'' : D} (i : F.obj a ≅ b) (i' : F.obj a' ≅ b')
    (i'' : F.obj a'' ≅ b'') (φ : a ⟶ a') (ψ : a' ⟶ a'') : i.inv ≫ F.map (φ ≫ ψ) ≫ i''.hom =
      (i.inv ≫ F.map φ ≫ i'.hom) ≫ i'.inv ≫ F.map ψ ≫ i''.hom := by
  simp

theorem eq_of_inv_comp_hom {a a' b b' : C} (i : a ≅ b) (i' : a' ≅ b') {φ ψ : a ⟶ a'}
    (h : i.inv ≫ φ ≫ i'.hom = i.inv ≫ ψ ≫ i'.hom) : φ = ψ := by
  simpa using h

end

/-- The collage of a system of categories on chains. -/
abbrev collage : Collage k P :=
  T.points.collage

namespace Presents

variable {T} {V V' V'' : T.obj x} {w w' w'' : PrePoint B x} {κ : T.Presents V w}
  {κ' : T.Presents V' w'} {κ'' : T.Presents V'' w''}

/-- The point of the collage that presents an object. -/
def point (hκ : κ.IsPoint) : CollagePoint (T.collage.restrict x) :=
  SegalPoints.point (W := T.points) ⟨V, κ, hκ⟩

/-- The morphism of points that a morphism of objects gives. -/
def pointHom (hκ : κ.IsPoint) (hκ' : κ'.IsPoint) (φ : V ⟶ V') : point hκ ⟶ point hκ' where
  app i j h := κ.hom κ' φ i j h
  comp_comm h h' := (hκ.isHom φ hκ').comp h h'
  unit_comm i := (hκ.isHom φ hκ').unit i

theorem pointHom_id (hκ : κ.IsPoint) : pointHom hκ hκ (𝟙 V) = 𝟙 _ :=
  CollagePoint.hom_ext fun _ _ h => inv_map_id_hom (T.map x (chain₁ h) ⋙ T.cell _) (κ.iso _)

theorem pointHom_comp (hκ : κ.IsPoint) (hκ' : κ'.IsPoint) (hκ'' : κ''.IsPoint) (φ : V ⟶ V')
    (ψ : V' ⟶ V'') : pointHom hκ hκ'' (φ ≫ ψ) = pointHom hκ hκ' φ ≫ pointHom hκ' hκ'' ψ :=
  CollagePoint.hom_ext fun _ _ h =>
    inv_map_comp_hom (T.map x (chain₁ h) ⋙ T.cell _) (κ.iso _) (κ'.iso _) (κ''.iso _) φ ψ

/-- The morphism of points that a morphism of objects gives is restricted. -/
theorem restrictFunctor_pointHom (hκ : κ.IsPoint) (hκ' : κ'.IsPoint) (φ : V ⟶ V')
    (t : Fin (q + 1) →o Fin (r + 1)) :
    (CollagePoint.restrictFunctor (T.collage.restrict x) t).map (pointHom hκ hκ' φ) =
      pointHom (hκ.restrict t) (hκ'.restrict t) ((T.map x t).map φ) :=
  CollagePoint.hom_ext fun _ _ h =>
    ((κ.face t (chain₁ h)).eq_inv_comp).2 (κ.face_comp_hom κ' φ t h)

/-- The comparison of the restriction along a composite has the identities as its cells. -/
theorem pointHom_mapComp (hκ : κ.IsPoint) (t : Fin (q + 1) →o Fin (r + 1))
    (t' : Fin (s + 1) →o Fin (q + 1)) :
    pointHom ((hκ.restrict t).restrict t') (hκ.restrict (t.comp t'))
      ((T.mapComp x t t').hom.app V) = 𝟙 (point ((hκ.restrict t).restrict t')) :=
  CollagePoint.hom_ext fun _ _ h =>
    (Iso.inv_comp_eq _).2 ((restrict_face κ t t' (chain₁ h)).symm.trans (Category.comp_id _).symm)

end Presents

open Presents

/-- The objects as points of the collage. -/
@[simps]
def pointFunctor (x : Fin (r + 1) →o P) : T.obj x ⥤ CollagePoint (T.collage.restrict x) where
  obj V := point (T.isPoint_presents V)
  map φ := pointHom _ _ φ
  map_id _ := pointHom_id _
  map_comp _ _ := pointHom_comp _ _ _ _ _

/-- The point of a restriction is the restriction of the point. -/
def restrictIso (x : Fin (r + 1) →o P) (t : Fin (q + 1) →o Fin (r + 1)) :
    T.pointFunctor x ⋙ CollagePoint.restrictFunctor (T.collage.restrict x) t ≅
      T.map x t ⋙ T.pointFunctor (x.comp t) :=
  NatIso.ofComponents (fun V =>
    { hom := pointHom ((T.isPoint_presents V).restrict t) (T.isPoint_presents _) (𝟙 _)
      inv := pointHom (T.isPoint_presents _) ((T.isPoint_presents V).restrict t) (𝟙 _)
      hom_inv_id := (pointHom_comp _ _ _ _ _).symm.trans
        ((congrArg (pointHom _ _) (Category.comp_id _)).trans (pointHom_id _))
      inv_hom_id := (pointHom_comp _ _ _ _ _).symm.trans
        ((congrArg (pointHom _ _) (Category.comp_id _)).trans (pointHom_id _)) }) fun {V V'} φ =>
    (congrArg (· ≫ _) (restrictFunctor_pointHom (T.isPoint_presents V)
      (T.isPoint_presents V') φ t)).trans ((pointHom_comp _ _ _ _ _).symm.trans
        ((congrArg (pointHom _ _) ((Category.comp_id _).trans (Category.id_comp _).symm)).trans
          (pointHom_comp _ _ _ _ _)))

/-- The points of restrictions are compatible with composition. -/
theorem restrictIso_comp (V : T.obj x) (t : Fin (q + 1) →o Fin (r + 1))
    (t' : Fin (s + 1) →o Fin (q + 1)) :
    (CollagePoint.restrictFunctor ((T.collage.restrict x).restrict t) t').map
        ((T.restrictIso x t).hom.app V) ≫
      (T.restrictIso (x.comp t) t').hom.app ((T.map x t).obj V) ≫
        (T.pointFunctor _).map ((T.mapComp x t t').hom.app V) =
      (T.restrictIso x (t.comp t')).hom.app V := by
  have hV := T.isPoint_presents V
  have a := restrictFunctor_pointHom (hV.restrict t) (T.isPoint_presents ((T.map x t).obj V))
    (𝟙 _) t'
  refine (congrArg (· ≫ _) a).trans ((congrArg (_ ≫ ·) (pointHom_comp _ _ _ _ _).symm).trans
    ((pointHom_comp _ _ _ _ _).symm.trans ?_))
  refine Eq.trans (congrArg (pointHom _ _) ?_) ((pointHom_comp ((hV.restrict t).restrict t')
    (hV.restrict (t.comp t')) (T.isPoint_presents _) ((T.mapComp x t t').hom.app V) (𝟙 _)).trans
      ((congrArg (· ≫ _) (pointHom_mapComp hV t t')).trans (Category.id_comp _)))
  exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans ((Category.id_comp _).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm))

instance : (T.pointFunctor x).Faithful where
  map_injective e := T.hom_ext x fun s => eq_of_inv_comp_hom _ _
    (congrArg (fun w => CollagePoint.Hom.app w s.castSucc s.succ Fin.castSucc_lt_succ.le) e)

instance : (T.pointFunctor x).Full where
  map_surjective {V V'} v := by
    obtain ⟨φ, hφ⟩ := T.exists_hom x fun s =>
      ((T.presents V).iso (chain₁ Fin.castSucc_lt_succ.le)).hom ≫
        CollagePoint.Hom.app v s.castSucc s.succ Fin.castSucc_lt_succ.le ≫
          ((T.presents V').iso (chain₁ Fin.castSucc_lt_succ.le)).inv
    refine ⟨φ, (CollagePoint.spine _).map_injective (funext fun s => ?_)⟩
    exact (congrArg (fun a => ((T.presents V).iso (chain₁ Fin.castSucc_lt_succ.le)).inv ≫ a ≫
      ((T.presents V').iso (chain₁ Fin.castSucc_lt_succ.le)).hom) (hφ s)).trans
        (inv_comp_hom_comp _ _ _)

instance : (T.pointFunctor x).EssSurj where
  mem_essImage z := by
    obtain ⟨V, hV⟩ := T.exists_obj x fun s => z.cell s.castSucc s.succ Fin.castSucc_lt_succ.le
    exact ⟨V, ⟨(CollagePoint.spine _).preimageIso (Pi.isoMk fun s =>
      ((hV s).some ≪≫ (T.presents V).iso (chain₁ Fin.castSucc_lt_succ.le)).symm)⟩⟩

/-- The objects are the points of the collage. -/
instance : (T.pointFunctor x).IsEquivalence where

end BraidedDualizability.TensModel.ChainSystem
