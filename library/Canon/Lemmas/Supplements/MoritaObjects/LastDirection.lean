import Canon.HigherCat.DwyerKan
import Canon.HigherCat.UnderlyingSegal

/-!
# The last direction of a 3-uple simplicial space

A 3-uple simplicial space is a simplicial object in 2-uple simplicial spaces, by its last direction.

## Main definitions

* `Supplements.splitThird`, `Supplements.joinThird`: splitting off the last direction, and back.
* `Supplements.splitJoinThird`, `Supplements.joinSplitThird`: they are inverse.
* `Supplements.IsLastCompletion f`: the map `f` is a completion in the last direction.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace Supplements

/-- The last entry of a multi-index, and the others. -/
def lastEntry : (Fin 3 → SimplexCategory) ⥤ SimplexCategory × (Fin 2 → SimplexCategory) :=
  (Pi.eval (fun _ : Fin 3 => SimplexCategory) 2).prod' (initFunctor 2)

/-- A simplex behind a multi-index. -/
def appendEntry : SimplexCategory × (Fin 2 → SimplexCategory) ⥤ (Fin 3 → SimplexCategory) :=
  Functor.pi' ![CategoryTheory.Prod.snd _ _ ⋙ Pi.eval _ 0,
    CategoryTheory.Prod.snd _ _ ⋙ Pi.eval _ 1, CategoryTheory.Prod.fst _ _]

/-- Splitting off the last entry of a multi-index and putting it back changes nothing. -/
def relabelLast : 𝟭 (Fin 3 → SimplexCategory) ≅ lastEntry ⋙ appendEntry :=
  NatIso.ofComponents (fun k =>
    { hom := fun i => match i with | 0 => 𝟙 _ | 1 => 𝟙 _ | 2 => 𝟙 _
      inv := fun i => match i with | 0 => 𝟙 _ | 1 => 𝟙 _ | 2 => 𝟙 _
      hom_inv_id := funext fun i => match i with
        | 0 => Category.comp_id (𝟙 (k 0))
        | 1 => Category.comp_id (𝟙 (k 1))
        | 2 => Category.comp_id (𝟙 (k 2))
      inv_hom_id := funext fun i => match i with
        | 0 => Category.comp_id (𝟙 (k 0))
        | 1 => Category.comp_id (𝟙 (k 1))
        | 2 => Category.comp_id (𝟙 (k 2)) })
    fun f => funext fun i => match i with
      | 0 => (Category.comp_id (f 0)).trans (Category.id_comp (f 0)).symm
      | 1 => (Category.comp_id (f 1)).trans (Category.id_comp (f 1)).symm
      | 2 => (Category.comp_id (f 2)).trans (Category.id_comp (f 2)).symm

/-- Splitting off the last index: a 3-uple simplicial space as a simplicial object in 2-uple
simplicial spaces. -/
def splitThird : NUpleSimplicialSpace.{u} 3 ⥤ SimplicialObject (NUpleSimplicialSpace.{u} 2) :=
  (Functor.whiskeringLeft _ _ _).obj ((prodOpEquiv SimplexCategory).inverse ⋙ appendEntry.op) ⋙
    Functor.curry

/-- Putting the simplicial index behind the others. -/
def joinThird : SimplicialObject (NUpleSimplicialSpace.{u} 2) ⥤ NUpleSimplicialSpace.{u} 3 :=
  Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj
    (lastEntry.op ⋙ (prodOpEquiv SimplexCategory).functor)

/-- Splitting off the last index and putting it back gives the original space. -/
def splitJoinThird : splitThird.{u} ⋙ joinThird ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun k =>
    X.mapIso (relabelLast.app k.unop).op) fun {k k'} φ => by
      have h : (joinThird.obj (splitThird.obj X)).map φ =
          X.map (appendEntry.map (lastEntry.map φ.unop)).op := by
        refine (X.map_comp _ _).symm.trans (congrArg X.map (Quiver.Hom.unop_inj ?_))
        refine (appendEntry.map_comp _ _).symm.trans (congrArg appendEntry.map ?_)
        exact Prod.ext (Category.id_comp _) (Category.comp_id _)
      refine (congrArg (· ≫ X.map (relabelLast.hom.app k'.unop).op) h).trans ?_
      exact (X.map_comp _ _).symm.trans ((congrArg X.map (Quiver.Hom.unop_inj
        (relabelLast.hom.naturality φ.unop).symm)).trans (X.map_comp _ _))) fun {X Y} α => by
      ext k : 2
      exact (α.naturality (relabelLast.hom.app k.unop).op).symm

/-- Putting an entry behind a multi-index and forgetting it changes nothing. -/
def relabelInit (a : SimplexCategory) (κ : Fin 2 → SimplexCategory) :
    κ ≅ (initFunctor 2).obj (appendEntry.obj (a, κ)) where
  hom i := match i with | 0 => 𝟙 _ | 1 => 𝟙 _
  inv i := match i with | 0 => 𝟙 _ | 1 => 𝟙 _
  hom_inv_id := funext fun i => match i with
    | 0 => Category.comp_id (𝟙 (κ 0)) | 1 => Category.comp_id (𝟙 (κ 1))
  inv_hom_id := funext fun i => match i with
    | 0 => Category.comp_id (𝟙 (κ 0)) | 1 => Category.comp_id (𝟙 (κ 1))

/-- The relabelling is natural. -/
theorem relabelInit_naturality {a b : SimplexCategory} {κ μ : Fin 2 → SimplexCategory}
    (f : a ⟶ b) (g : κ ⟶ μ) : (relabelInit a κ).hom ≫ (initFunctor 2).map (appendEntry.map
      ((f, g) : (a, κ) ⟶ (b, μ))) = g ≫ (relabelInit b μ).hom :=
  funext fun i => match i with
    | 0 => (Category.id_comp (g 0)).trans (Category.comp_id (g 0)).symm
    | 1 => (Category.id_comp (g 1)).trans (Category.comp_id (g 1)).symm

/-- Putting the last index back and splitting it off gives the original simplicial object. -/
def joinSplitThird : joinThird.{u} ⋙ splitThird ≅ 𝟭 _ :=
  NatIso.ofComponents (fun S => NatIso.ofComponents (fun a => NatIso.ofComponents (fun κ =>
    (S.obj a).mapIso (relabelInit a.unop κ.unop).op) fun {κ μ} g => by
      have h := congrArg (fun t => (S.obj a).map (Quiver.Hom.op t))
        (relabelInit_naturality (𝟙 a.unop) g.unop)
      have e : (((joinThird ⋙ splitThird).obj S).obj a).map g =
          (S.obj a).map ((initFunctor 2).map (appendEntry.map
            ((𝟙 a.unop, g.unop) : (a.unop, μ.unop) ⟶ (a.unop, κ.unop)))).op := by
        refine Eq.trans ?_ (Category.id_comp _)
        exact congrArg (· ≫ (S.obj a).map ((initFunctor 2).map (appendEntry.map
            ((𝟙 a.unop, g.unop) : (a.unop, μ.unop) ⟶ (a.unop, κ.unop)))).op)
              (NatTrans.congr_app (S.map_id a) _)
      refine (congrArg (· ≫ (S.obj a).map (relabelInit a.unop μ.unop).hom.op) e).trans
        (((S.obj a).map_comp _ _).symm.trans (h.trans ?_))
      exact (S.obj a).map_comp (relabelInit a.unop κ.unop).hom.op g) fun {a b} f => by
      refine NatTrans.ext (funext fun κ => ?_)
      have h := congrArg (fun t => (S.obj b).map (Quiver.Hom.op t))
        (relabelInit_naturality f.unop (𝟙 κ.unop))
      have e : (((joinThird ⋙ splitThird).obj S).map f).app κ =
          (S.map f).app _ ≫ (S.obj b).map ((initFunctor 2).map (appendEntry.map
            ((f.unop, 𝟙 κ.unop) : (b.unop, κ.unop) ⟶ (a.unop, κ.unop)))).op := rfl
      have h' : (S.obj b).map ((initFunctor 2).map (appendEntry.map
          ((f.unop, 𝟙 κ.unop) : (b.unop, κ.unop) ⟶ (a.unop, κ.unop)))).op ≫
            (S.obj b).map (relabelInit b.unop κ.unop).hom.op =
          (S.obj b).map (relabelInit a.unop κ.unop).hom.op :=
        ((S.obj b).map_comp _ _).symm.trans (h.trans (congrArg (fun t => (S.obj b).map
          (Quiver.Hom.op t)) (Category.id_comp (relabelInit a.unop κ.unop).hom)))
      refine (congrArg (· ≫ (S.obj b).map (relabelInit b.unop κ.unop).hom.op) e).trans ?_
      refine (Category.assoc _ _ _).trans ((congrArg ((S.map f).app _ ≫ ·) h').trans ?_)
      exact ((S.map f).naturality (relabelInit a.unop κ.unop).hom.op).symm) fun {S T} σ =>
      NatTrans.ext (funext fun a => NatTrans.ext (funext fun κ =>
        ((σ.app a).naturality (relabelInit a.unop κ.unop).hom.op).symm))

/-- The multi-indices with fixed first entries. -/
def lastDirection (k : Fin 2 → SimplexCategory) :
    (Fin 1 → SimplexCategory) ⥤ (Fin 3 → SimplexCategory) :=
  (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).prod' ((Functor.const _).obj k) ⋙ appendEntry

/-- A map of 3-uple simplicial spaces is *a completion in the last direction* if it is one of the
simplicial spaces in this direction, for all values of the first two indices. -/
def IsLastCompletion {X Y : NUpleSimplicialSpace.{u} 3} (f : X ⟶ Y) : Prop :=
  ∀ k : Fin 2 → SimplexCategory, IsCompletion (Functor.whiskerLeft (lastDirection k).op f)

end Supplements
