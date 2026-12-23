import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.Functors
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.FunctorCells

/-!
# Strict functors on equivalences

A strict functor of linear Gray categories carries the equivalences of its source to those of its
target.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace Supplements

open FurtherNotions.PathGray FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k]

section TwoFun

variable {B C : LinearTwoCat.{w, u} k} {f : B → C} (F : LinearTwoFun B C f)

/-- The image of an equivalence under a strict 2-functor. -/
def mapPath (x : Path B) : Path C :=
  ⟨f x.src, f x.tgt, (F.map _ _).obj x.mor, isEquivalence_map F x.isEquivalence⟩

/-- The image of a square between equivalences under a strict 2-functor. -/
def mapPathHom {x y : Path B} (p : x ⟶ y) : mapPath F x ⟶ mapPath F y :=
  ⟨(F.map _ _).obj p.src, (F.map _ _).obj p.tgt, mapSquare F p.iso⟩

/-- A strict 2-functor on equivalences, as a strict 2-functor. -/
def pathFun : LinearTwoFun (pathTwoCat B) (pathTwoCat C) (mapPath F) where
  map x y :=
    { obj := mapPathHom F
      map := fun η => Path.Hom.homMk ((F.map _ _).map η.1.1) ((F.map _ _).map η.1.2)
        (legsComm_mapSquare F η.2)
      map_id := fun _ => Path.Hom.hom_ext ((F.map _ _).map_id _) ((F.map _ _).map_id _)
      map_comp := fun _ _ => Path.Hom.hom_ext ((F.map _ _).map_comp _ _)
        ((F.map _ _).map_comp _ _) }
  linear x y := by
    obtain ⟨_, _⟩ := F.linear x.src y.src
    obtain ⟨_, _⟩ := F.linear x.tgt y.tgt
    exact ⟨⟨Path.Hom.hom_ext ((F.map _ _).map_add) ((F.map _ _).map_add)⟩,
      ⟨fun _ _ => Path.Hom.hom_ext ((F.map _ _).map_smul _ _) ((F.map _ _).map_smul _ _)⟩⟩
  map_id x := ext_sq (mapSq_endNat F x.mor)
  map_comp p q := ext_sq (mapSq_sqVPaste F p.iso q.iso)
  map_whiskerLeft _ _ _ _ := eq_conj _ _ (cell_map_whiskerLeft F _ _) (cell_map_whiskerLeft F _ _)
  map_whiskerRight _ _ := eq_conj _ _ (cell_map_whiskerRight F _ _) (cell_map_whiskerRight F _ _)

end TwoFun

variable {ι ι' : Type} {D : LinearGrayCat.{w, u} k ι} {D' : LinearGrayCat.{w, u} k ι'} {f : ι → ι'}
  (Φ : LinearGrayCat.Functor D D' f) {i j l : ι}

/-- The image of an interchange square. -/
theorem mapSq_crossSq (p : Quiver.Total (D.hom i j)) (q : Quiver.Total (D.hom j l)) :
    mapSq (Φ.fn i l) (crossSq D p q) =
      crossSq D' (mapArr (Φ.fn i j) p) (mapArr (Φ.fn j l) q) :=
  sq_ext (mapArr_rightArr Φ q.left p) (mapArr_rightArr Φ q.right p) (mapArr_leftArr Φ p.left q)
    (mapArr_leftArr Φ p.right q) ((cell_mapSquare _ _).trans (mapCell_cross Φ p q))

/-- The image of an inverse interchange square. -/
theorem mapSq_crossSqInv (p : Quiver.Total (D.hom i j)) (q : Quiver.Total (D.hom j l)) :
    mapSq (Φ.fn i l) (crossSqInv D p q) =
      crossSqInv D' (mapArr (Φ.fn i j) p) (mapArr (Φ.fn j l) q) :=
  sq_ext (mapArr_leftArr Φ p.left q) (mapArr_leftArr Φ p.right q) (mapArr_rightArr Φ q.left p)
    (mapArr_rightArr Φ q.right p) ((cell_mapSquare _ _).trans (mapCell_crossInv Φ p q))

/-- The image of a square tensored on the left. -/
theorem mapSq_leftSq (a : D.hom i j) (S : Square (D.hom j l)) :
    mapSq (Φ.fn i l) (leftSq D a S) = leftSq D' (Φ.obj i j a) (mapSq (Φ.fn j l) S) :=
  sq_ext (mapArr_leftArr Φ a (arr S.left)) (mapArr_leftArr Φ a (arr S.right))
    (mapArr_leftArr Φ a (arr S.top)) (mapArr_leftArr Φ a (arr S.bottom))
    ((cell_mapSquare _ _).trans ((congrArg _ (cell_leftSq D a S)).trans
      ((mapCell_leftCell Φ a _).trans ((congrArg _ (cell_mapSquare _ _).symm).trans
        (cell_mapSquare (D'.left _) _).symm))))

/-- The image of a square tensored on the right. -/
theorem mapSq_rightSq (b : D.hom j l) (S : Square (D.hom i j)) :
    mapSq (Φ.fn i l) (rightSq D b S) = rightSq D' (Φ.obj j l b) (mapSq (Φ.fn i j) S) :=
  sq_ext (mapArr_rightArr Φ b (arr S.left)) (mapArr_rightArr Φ b (arr S.right))
    (mapArr_rightArr Φ b (arr S.top)) (mapArr_rightArr Φ b (arr S.bottom))
    ((cell_mapSquare _ _).trans ((congrArg _ (cell_rightSq D b S)).trans
      ((mapCell_rightCell Φ b _).trans ((congrArg _ (cell_mapSquare _ _).symm).trans
        (cell_mapSquare (D'.right _) _).symm))))

/-- The image of a tensor product of equivalences. -/
theorem mapPath_tensorPath (a : Path (D.hom i j)) (b : Path (D.hom j l)) :
    mapPath (Φ.fn i l) (tensorPath D a b) =
      tensorPath D' (mapPath (Φ.fn i j) a) (mapPath (Φ.fn j l) b) :=
  Path.ext_arr ((congrArg arr ((Φ.fn i l).map_comp _ _)).trans
    (arr_comp (mapArr_rightArr Φ b.src (arr a.mor)) (mapArr_leftArr Φ a.tgt (arr b.mor))))

/-- The image of a square tensored with an equivalence on the left. -/
theorem sq_mapPathHom_leftHom (a : Path (D.hom i j)) {x y : Path (D.hom j l)} (p : x ⟶ y) :
    sq (mapPathHom (Φ.fn i l) (leftHom a p)).iso =
      sq (leftHom (mapPath (Φ.fn i j) a) (mapPathHom (Φ.fn j l) p)).iso := by
  refine (congrArg (mapSq (Φ.fn i l)) (sq_leftHom a p)).trans
    ((mapSq_hpaste (Φ.fn i l) rfl).trans (Eq.trans ?_ (sq_leftHom _ _).symm))
  exact congrArg₂ hpaste (mapSq_crossSqInv Φ _ _) (mapSq_leftSq Φ _ _)

/-- The image of a square tensored with an equivalence on the right. -/
theorem sq_mapPathHom_rightHom (b : Path (D.hom j l)) {x y : Path (D.hom i j)} (p : x ⟶ y) :
    sq (mapPathHom (Φ.fn i l) (rightHom b p)).iso =
      sq (rightHom (mapPath (Φ.fn j l) b) (mapPathHom (Φ.fn i j) p)).iso := by
  refine (congrArg (mapSq (Φ.fn i l)) (sq_rightHom b p)).trans
    ((mapSq_hpaste (Φ.fn i l) rfl).trans (Eq.trans ?_ (sq_rightHom _ _).symm))
  exact congrArg₂ hpaste (mapSq_rightSq Φ _ _) (mapSq_crossSq Φ _ _)

/-- A strict functor on equivalences preserves tensoring on the left. -/
theorem pathFun_leftPath (a : Path (D.hom i j)) (x y : Path (D.hom j l)) :
    HEq ((leftPath a).map x y ⋙ (pathFun (Φ.fn i l)).map _ _)
      ((pathFun (Φ.fn j l)).map x y ⋙ (leftPath (mapPath (Φ.fn i j) a)).map _ _) :=
  heq_functor (mapPath_tensorPath Φ a x) (mapPath_tensorPath Φ a y)
    (heq_precomp ((source (D.hom j l)).map x y) (Φ.obj_tensor _ _) (Φ.obj_tensor _ _)
      (Φ.fn_left a.src _ _))
    (heq_precomp ((target (D.hom j l)).map x y) (Φ.obj_tensor _ _) (Φ.obj_tensor _ _)
      (Φ.fn_left a.tgt _ _))
    (sq_mapPathHom_leftHom Φ a)

/-- A strict functor on equivalences preserves tensoring on the right. -/
theorem pathFun_rightPath (b : Path (D.hom j l)) (x y : Path (D.hom i j)) :
    HEq ((rightPath b).map x y ⋙ (pathFun (Φ.fn i l)).map _ _)
      ((pathFun (Φ.fn i j)).map x y ⋙ (rightPath (mapPath (Φ.fn j l) b)).map _ _) :=
  heq_functor (mapPath_tensorPath Φ x b) (mapPath_tensorPath Φ y b)
    (heq_precomp ((source (D.hom i j)).map x y) (Φ.obj_tensor _ _) (Φ.obj_tensor _ _)
      (Φ.fn_right b.src _ _))
    (heq_precomp ((target (D.hom i j)).map x y) (Φ.obj_tensor _ _) (Φ.obj_tensor _ _)
      (Φ.fn_right b.tgt _ _))
    (sq_mapPathHom_rightHom Φ b)

/-- The image of a square tensored with an equivalence on the left, with its ends. -/
theorem arr_mapPathHom_leftHom (a : Path (D.hom i j)) {x y : Path (D.hom j l)} (p : x ⟶ y) :
    arr (mapPathHom (Φ.fn i l) (leftHom a p)) =
      arr (leftHom (mapPath (Φ.fn i j) a) (mapPathHom (Φ.fn j l) p)) :=
  arr_of_heq (B := pathTwoCat _) (mapPath_tensorPath Φ a x) (mapPath_tensorPath Φ a y)
    (pathFun_leftPath Φ a x y) p

/-- The image of a square tensored with an equivalence on the right, with its ends. -/
theorem arr_mapPathHom_rightHom (b : Path (D.hom j l)) {x y : Path (D.hom i j)} (p : x ⟶ y) :
    arr (mapPathHom (Φ.fn i l) (rightHom b p)) =
      arr (rightHom (mapPath (Φ.fn j l) b) (mapPathHom (Φ.fn i j) p)) :=
  arr_of_heq (B := pathTwoCat _) (mapPath_tensorPath Φ x b) (mapPath_tensorPath Φ y b)
    (pathFun_rightPath Φ b x y) p

/-- A strict functor on equivalences, as a strict functor. -/
def pathMap : LinearGrayCat.Functor (path D) (path D') f where
  obj i j := mapPath (Φ.fn i j)
  fn i j := pathFun (Φ.fn i j)
  obj_unit i := Path.ext_arr ((congrArg arr ((Φ.fn i i).map_id _)).trans
    (congrArg (fun x => arr (𝟙 x)) (Φ.obj_unit i)))
  obj_tensor := mapPath_tensorPath Φ
  fn_left := pathFun_leftPath Φ
  fn_right := pathFun_rightPath Φ
  fn_interchange {i _ l a a' b b'} p q := heq_hom
    ((congrArg arr ((pathFun (Φ.fn i l)).map_comp _ _)).trans
      (arr_comp (arr_mapPathHom_rightHom Φ b p) (arr_mapPathHom_leftHom Φ a' q)))
    ((congrArg arr ((pathFun (Φ.fn i l)).map_comp _ _)).trans
      (arr_comp (arr_mapPathHom_leftHom Φ a q) (arr_mapPathHom_rightHom Φ b' p)))
    (mapCell_cross Φ (arr p.src) (arr q.src))
    (mapCell_cross Φ (arr p.tgt) (arr q.tgt))

end Supplements
