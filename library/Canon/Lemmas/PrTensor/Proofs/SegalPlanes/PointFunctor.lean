/-
The objects of a system of categories on pairs of chains as points of a plane.
-/
import Canon.Lemmas.PrTensor.Proofs.SegalPlanes.ChainPoints
import Canon.Lemmas.PrTensor.Proofs.SegalPlanes.GridPoints
import Canon.PrTensor.Presentation.Proofs.GridPoints.PlanePoints

/-!
# The objects of a system of categories on pairs of chains as points of a plane
-/

noncomputable section

open CategoryTheory Canon

namespace BraidedDualizability.BrTensModel.GridSystem

open TensModel
open TensModel.ChainSystem (inv_map_id_hom inv_map_comp_hom inv_comp_hom_comp eq_of_inv_comp_hom)

universe v u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {B : PrePlane k P Q}
  (T : GridSystem.{v} B) {m n m' n' m'' n'' : ℕ} {x : Fin (m + 1) →o P} {y : Fin (n + 1) →o Q}

/-- The plane of a system of categories on pairs of chains. -/
abbrev plane : Plane k P Q :=
  T.points.plane

namespace Presents

variable {T} {V V' V'' : T.obj x y} {w w' w'' : PrePlanePoint B x y} {κ : T.Presents V w}
  {κ' : T.Presents V' w'} {κ'' : T.Presents V'' w''}

/-- The point of the plane that presents an object. -/
def point (hκ : κ.IsPoint) : PlanePoint (T.plane.restrict x y) :=
  SegalPlanePoints.point (W := T.points) ⟨V, κ, hκ⟩

/-- The morphism of points that a morphism of objects gives. -/
def pointHom (hκ : κ.IsPoint) (hκ' : κ'.IsPoint) (φ : V ⟶ V') : point hκ ⟶ point hκ' where
  app p q g :=
    { app := fun i j h => κ.hom κ' φ i j h p q g
      comp_comm := fun h h' => ((hκ.isHom φ hκ').row p q g).comp h h'
      unit_comm := fun i => ((hκ.isHom φ hκ').row p q g).unit i }
  vcomp_comm g g' _ _ h := ((hκ.isHom φ hκ').col _ _ h).comp g g'
  vunit_comm p _ _ h := ((hκ.isHom φ hκ').col _ _ h).unit p

theorem pointHom_id (hκ : κ.IsPoint) : pointHom hκ hκ (𝟙 V) = 𝟙 _ :=
  PlanePoint.hom_ext fun _ _ g _ _ h =>
    inv_map_id_hom (T.map x y (chain₁ h) (chain₁ g) ⋙ T.cell _ _) (κ.iso _ _)

theorem pointHom_comp (hκ : κ.IsPoint) (hκ' : κ'.IsPoint) (hκ'' : κ''.IsPoint) (φ : V ⟶ V')
    (ψ : V' ⟶ V'') : pointHom hκ hκ'' (φ ≫ ψ) = pointHom hκ hκ' φ ≫ pointHom hκ' hκ'' ψ :=
  PlanePoint.hom_ext fun _ _ g _ _ h =>
    inv_map_comp_hom (T.map x y (chain₁ h) (chain₁ g) ⋙ T.cell _ _) (κ.iso _ _) (κ'.iso _ _)
      (κ''.iso _ _) φ ψ

/-- The morphism of points that a morphism of objects gives is restricted. -/
theorem restrictFunctor_pointHom (hκ : κ.IsPoint) (hκ' : κ'.IsPoint) (φ : V ⟶ V')
    (f : Fin (m' + 1) →o Fin (m + 1)) (e : Fin (n' + 1) →o Fin (n + 1)) :
    (PlanePoint.restrictFunctor (T.plane.restrict x y) f e).map (pointHom hκ hκ' φ) =
      pointHom (hκ.restrict f e) (hκ'.restrict f e) ((T.map x y f e).map φ) :=
  PlanePoint.hom_ext fun _ _ g _ _ h =>
    ((κ.face f e (chain₁ h) (chain₁ g)).eq_inv_comp).2 (κ.face_comp_hom κ' φ f e h g)

/-- The comparison of the restriction along a composite has the identities as its cells. -/
theorem pointHom_mapComp (hκ : κ.IsPoint) (f : Fin (m' + 1) →o Fin (m + 1))
    (e : Fin (n' + 1) →o Fin (n + 1)) (f' : Fin (m'' + 1) →o Fin (m' + 1))
    (e' : Fin (n'' + 1) →o Fin (n' + 1)) :
    pointHom ((hκ.restrict f e).restrict f' e') (hκ.restrict (f.comp f') (e.comp e'))
      ((T.mapComp x y f e f' e').hom.app V) = 𝟙 (point ((hκ.restrict f e).restrict f' e')) :=
  PlanePoint.hom_ext fun _ _ g _ _ h =>
    (Iso.inv_comp_eq _).2 ((restrict_face κ f e f' e' (chain₁ h) (chain₁ g)).symm.trans
      (Category.comp_id _).symm)

end Presents

open Presents

/-- The objects as points of the plane. -/
@[simps]
def pointFunctor (x : Fin (m + 1) →o P) (y : Fin (n + 1) →o Q) :
    T.obj x y ⥤ PlanePoint (T.plane.restrict x y) where
  obj V := point (T.isPoint_presents V)
  map φ := pointHom _ _ φ
  map_id _ := pointHom_id _
  map_comp _ _ := pointHom_comp _ _ _ _ _

/-- The point of a restriction is the restriction of the point. -/
def restrictIso (x : Fin (m + 1) →o P) (y : Fin (n + 1) →o Q) (f : Fin (m' + 1) →o Fin (m + 1))
    (e : Fin (n' + 1) →o Fin (n + 1)) :
    T.pointFunctor x y ⋙ PlanePoint.restrictFunctor (T.plane.restrict x y) f e ≅
      T.map x y f e ⋙ T.pointFunctor (x.comp f) (y.comp e) :=
  NatIso.ofComponents (fun V =>
    { hom := pointHom ((T.isPoint_presents V).restrict f e) (T.isPoint_presents _) (𝟙 _)
      inv := pointHom (T.isPoint_presents _) ((T.isPoint_presents V).restrict f e) (𝟙 _)
      hom_inv_id := (pointHom_comp _ _ _ _ _).symm.trans
        ((congrArg (pointHom _ _) (Category.comp_id _)).trans (pointHom_id _))
      inv_hom_id := (pointHom_comp _ _ _ _ _).symm.trans
        ((congrArg (pointHom _ _) (Category.comp_id _)).trans (pointHom_id _)) }) fun {V V'} φ =>
    (congrArg (· ≫ _) (restrictFunctor_pointHom (T.isPoint_presents V)
      (T.isPoint_presents V') φ f e)).trans ((pointHom_comp _ _ _ _ _).symm.trans
        ((congrArg (pointHom _ _) ((Category.comp_id _).trans (Category.id_comp _).symm)).trans
          (pointHom_comp _ _ _ _ _)))

/-- The points of restrictions are compatible with composition. -/
theorem restrictIso_comp (V : T.obj x y) (f : Fin (m' + 1) →o Fin (m + 1))
    (e : Fin (n' + 1) →o Fin (n + 1)) (f' : Fin (m'' + 1) →o Fin (m' + 1))
    (e' : Fin (n'' + 1) →o Fin (n' + 1)) :
    (PlanePoint.restrictFunctor ((T.plane.restrict x y).restrict f e) f' e').map
        ((T.restrictIso x y f e).hom.app V) ≫
      (T.restrictIso (x.comp f) (y.comp e) f' e').hom.app ((T.map x y f e).obj V) ≫
        (T.pointFunctor _ _).map ((T.mapComp x y f e f' e').hom.app V) =
      (T.restrictIso x y (f.comp f') (e.comp e')).hom.app V := by
  have hV := T.isPoint_presents V
  have hV' := T.isPoint_presents ((T.map x y f e).obj V)
  have a := restrictFunctor_pointHom (hV.restrict f e) hV' (𝟙 _) f' e'
  refine (congrArg (· ≫ _) a).trans ((congrArg (_ ≫ ·) (pointHom_comp _ _ _ _ _).symm).trans
    ((pointHom_comp _ _ _ _ _).symm.trans ?_))
  refine Eq.trans (congrArg (pointHom _ _) ?_) ((pointHom_comp ((hV.restrict f e).restrict f' e')
    (hV.restrict (f.comp f') (e.comp e')) (T.isPoint_presents _)
    ((T.mapComp x y f e f' e').hom.app V) (𝟙 _)).trans
      ((congrArg (· ≫ _) (pointHom_mapComp hV f e f' e')).trans (Category.id_comp _)))
  exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans ((Category.id_comp _).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm))

instance : (T.pointFunctor x y).Faithful where
  map_injective e := T.hom_ext x y fun s u => by
    have a := PlanePoint.Hom.ext_iff.1 e
    have b := congrArg (fun w => CollagePoint.Hom.app (w u.castSucc u.succ Fin.castSucc_lt_succ.le)
      s.castSucc s.succ Fin.castSucc_lt_succ.le) a
    exact eq_of_inv_comp_hom _ _ b

instance : (T.pointFunctor x y).Full where
  map_surjective {V V'} v := by
    obtain ⟨φ, hφ⟩ := T.exists_hom x y fun s u =>
      ((T.presents V).iso (chain₁ Fin.castSucc_lt_succ.le) (chain₁ Fin.castSucc_lt_succ.le)).hom ≫
        PlanePoint.Hom.box v (Fin.castSucc_lt_succ (i := s)).le (Fin.castSucc_lt_succ (i := u)).le ≫
        ((T.presents V').iso (chain₁ Fin.castSucc_lt_succ.le) (chain₁ Fin.castSucc_lt_succ.le)).inv
    refine ⟨φ, (PlanePoint.spine _).map_injective (funext fun u => funext fun s => ?_)⟩
    exact (congrArg (fun a =>
      ((T.presents V).iso (chain₁ Fin.castSucc_lt_succ.le) (chain₁ Fin.castSucc_lt_succ.le)).inv ≫
        a ≫ ((T.presents V').iso (chain₁ Fin.castSucc_lt_succ.le)
          (chain₁ Fin.castSucc_lt_succ.le)).hom) (hφ s u)).trans (inv_comp_hom_comp _ _ _)

instance : (T.pointFunctor x y).EssSurj where
  mem_essImage z := by
    obtain ⟨V, hV⟩ := T.exists_obj x y fun s u => z.cell s.castSucc s.succ
      Fin.castSucc_lt_succ.le u.castSucc u.succ Fin.castSucc_lt_succ.le
    refine ⟨V, ⟨(PlanePoint.spine _).preimageIso (Pi.isoMk fun u => Pi.isoMk fun s => ?_)⟩⟩
    exact ((hV s u).some ≪≫ (T.presents V).iso (chain₁ Fin.castSucc_lt_succ.le)
      (chain₁ Fin.castSucc_lt_succ.le)).symm

/-- The objects are the points of the plane. -/
instance : (T.pointFunctor x y).IsEquivalence where

end BraidedDualizability.BrTensModel.GridSystem
