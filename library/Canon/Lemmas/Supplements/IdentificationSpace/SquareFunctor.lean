import Canon.Lemmas.Supplements.IdentificationSpace.SquareLift

/-!
# Functors to squares of equivalences

A strict functor to the squares of equivalences in `D` is given by its four sides and its image
under a strict functor that is full and faithful on 2-morphisms.

## Main results

* `Supplements.IdentificationSpace.exists_square_functor`
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace Supplements.IdentificationSpace

open FurtherNotions.PathGray FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {C D D' : LinearGrayCat.{w, u} k ι}

/-- The sides of a square and its image. -/
inductive Side
  /-- The first side in the first direction. -/
  | src
  /-- The second side in the first direction. -/
  | tgt
  /-- The first side in the second direction. -/
  | mapSrc
  /-- The second side in the second direction. -/
  | mapTgt
  /-- The image of the square. -/
  | image

variable (D D') in
/-- The values of sides and images. -/
abbrev sideCat : Side → LinearGrayCat.{w, u} k ι
  | .src | .tgt | .mapSrc | .mapTgt => path D
  | .image => path (path D')

/-- The sides of squares and their images. -/
def side (Φ : D ⟶ D') : ∀ s, path (path D) ⟶ sideCat D D' s
  | .src => pathSource (path D)
  | .tgt => pathTarget (path D)
  | .mapSrc => pathMap (pathSource D)
  | .mapTgt => pathMap (pathTarget D)
  | .image => pathMap (pathMap Φ)

/-- Four sides and an image. -/
def sides (a b c d : C ⟶ path D) (x : C ⟶ path (path D')) : ∀ s, C ⟶ sideCat D D' s
  | .src => a
  | .tgt => b
  | .mapSrc => c
  | .mapTgt => d
  | .image => x

section

variable {Φ : D ⟶ D'}
  (hΦ : ∀ i j (x y : D.hom i j), ((LinearGrayCat.Functor.fn Φ i j).map x y).IsEquivalence)
  {a b c d : C ⟶ path D} {x : C ⟶ path (path D')} {i j : ι}

include hΦ in
theorem side_unique (p : Quiver.Total (C.hom i j)) (q q' : Quiver.Total ((path (path D)).hom i j))
    (h : IsOver (side Φ) (sides a b c d x) p q) (h' : IsOver (side Φ) (sides a b c d x) p q') :
    q = q' :=
  path_square_hom_ext (hΦ i j) ((h .src).trans (h' .src).symm) ((h .tgt).trans (h' .tgt).symm)
    ((h .mapSrc).trans (h' .mapSrc).symm) ((h .mapTgt).trans (h' .mapTgt).symm)
    ((h .image).trans (h' .image).symm)

variable (hac : a ≫ (pathSource D : path D ⟶ D) = c ≫ (pathSource D : path D ⟶ D))
  (had : a ≫ (pathTarget D : path D ⟶ D) = d ≫ (pathSource D : path D ⟶ D))
  (hbc : b ≫ (pathSource D : path D ⟶ D) = c ≫ (pathTarget D : path D ⟶ D))
  (hbd : b ≫ (pathTarget D : path D ⟶ D) = d ≫ (pathTarget D : path D ⟶ D))
  (ha : a ≫ (pathMap Φ : path D ⟶ path D') = x ≫ (pathSource (path D') : path (path D') ⟶ path D'))
  (hb : b ≫ (pathMap Φ : path D ⟶ path D') = x ≫ (pathTarget (path D') : path (path D') ⟶ path D'))
  (hc : c ≫ (pathMap Φ : path D ⟶ path D') =
    x ≫ (pathMap (pathSource D') : path (path D') ⟶ path D'))
  (hd : d ≫ (pathMap Φ : path D ⟶ path D') =
    x ≫ (pathMap (pathTarget D') : path (path D') ⟶ path D'))

include hΦ hac had hbc hbd ha hb hc hd

theorem exists_side_obj (y : C.hom i j) :
    ∃ y', IsOver (side Φ) (sides a b c d x) (idArr y) (idArr y') := by
  have e {E : LinearGrayCat.{w, u} k ι} {V V' : C ⟶ E} (h : V = V') :
      LinearGrayCat.Functor.obj V i j y = LinearGrayCat.Functor.obj V' i j y := by rw [h]
  obtain ⟨t, h₁, h₂, h₃, h₄, h₅⟩ := exists_square (hΦ i j) (e hac) (e had) (e hbc) (e hbd) (e ha)
    (e hb) (e hc) (e hd)
  refine ⟨t, fun s => (mapArr_id (LinearGrayCat.Functor.fn (side Φ s) i j) t).trans
    (Eq.trans (congrArg idArr ?_)
      (mapArr_id (LinearGrayCat.Functor.fn (sides a b c d x s) i j) y).symm)⟩
  cases s
  exacts [h₁, h₂, h₃, h₄, h₅]

theorem exists_side_hom {y z : C.hom i j} {y' z' : (path (path D)).hom i j}
    (h : IsOver (side Φ) (sides a b c d x) (idArr y) (idArr y'))
    (h' : IsOver (side Φ) (sides a b c d x) (idArr z) (idArr z')) (p : y ⟶ z) :
    ∃ q : y' ⟶ z', IsOver (side Φ) (sides a b c d x) (arr p) (arr q) := by
  have e {E : LinearGrayCat.{w, u} k ι} {V V' : C ⟶ E} (h : V = V') :
      mapArr (LinearGrayCat.Functor.fn V i j) (arr p) =
        mapArr (LinearGrayCat.Functor.fn V' i j) (arr p) := by rw [h]
  let v (s : Side) := castArr (((LinearGrayCat.Functor.fn (sides a b c d x s) i j).map y z).obj p)
    (h.obj_eq s).symm (h'.obj_eq s).symm
  have hv (s : Side) :
      arr (v s) = mapArr (LinearGrayCat.Functor.fn (sides a b c d x s) i j) (arr p) :=
    arr_castArr _ _ _
  obtain ⟨q, h₁, h₂, h₃, h₄, h₅⟩ := exists_square_hom (hΦ i j) (t := y') (t' := z') (a := v .src)
    (b := v .tgt) (c := v .mapSrc) (d := v .mapTgt) (x := v .image)
    (eq_of_arr ((congrArg (mapArr (source _)) (hv .src)).trans
      ((e hac).trans (congrArg (mapArr (source _)) (hv .mapSrc)).symm)))
    (eq_of_arr ((congrArg (mapArr (target _)) (hv .src)).trans
      ((e had).trans (congrArg (mapArr (source _)) (hv .mapTgt)).symm)))
    (eq_of_arr ((congrArg (mapArr (source _)) (hv .tgt)).trans
      ((e hbc).trans (congrArg (mapArr (target _)) (hv .mapSrc)).symm)))
    (eq_of_arr ((congrArg (mapArr (target _)) (hv .tgt)).trans
      ((e hbd).trans (congrArg (mapArr (target _)) (hv .mapTgt)).symm)))
    (eq_of_arr ((congrArg (mapArr (pathFun (LinearGrayCat.Functor.fn Φ i j))) (hv .src)).trans
      ((e ha).trans (congrArg (mapArr (source _)) (hv .image)).symm)))
    (eq_of_arr ((congrArg (mapArr (pathFun (LinearGrayCat.Functor.fn Φ i j))) (hv .tgt)).trans
      ((e hb).trans (congrArg (mapArr (target _)) (hv .image)).symm)))
    (eq_of_arr ((congrArg (mapArr (pathFun (LinearGrayCat.Functor.fn Φ i j))) (hv .mapSrc)).trans
      ((e hc).trans (congrArg (mapArr (pathFun (source _))) (hv .image)).symm)))
    (eq_of_arr ((congrArg (mapArr (pathFun (LinearGrayCat.Functor.fn Φ i j))) (hv .mapTgt)).trans
      ((e hd).trans (congrArg (mapArr (pathFun (target _))) (hv .image)).symm)))
  refine ⟨q, fun s => Eq.trans ?_ (hv s)⟩
  cases s
  exacts [congrArg arr h₁, congrArg arr h₂, congrArg arr h₃, congrArg arr h₄, congrArg arr h₅]

/-- **Squares of equivalences lift along strict functors** that are full and faithful on
2-morphisms, with given sides. -/
theorem exists_square_functor : ∃ V : C ⟶ path (path D),
    V ≫ (pathSource (path D) : path (path D) ⟶ path D) = a ∧
    V ≫ (pathTarget (path D) : path (path D) ⟶ path D) = b ∧
    V ≫ (pathMap (pathSource D) : path (path D) ⟶ path D) = c ∧
    V ≫ (pathMap (pathTarget D) : path (path D) ⟶ path D) = d ∧
    V ≫ (pathMap (pathMap Φ) : path (path D) ⟶ path (path D')) = x := by
  obtain ⟨P, hP⟩ := exists_valuesOver (G := side Φ) (Y := sides a b c d x)
    (fun _ _ => side_unique hΦ) (fun _ _ => exists_side_obj hΦ hac had hbc hbd ha hb hc hd)
    (fun _ _ _ _ _ _ h h' => exists_side_hom hΦ hac had hbc hbd ha hb hc hd h h') .src
  have hs {E : LinearGrayCat.{w, u} k ι} (i j : ι) (x y : (path E).hom i j) :
      ((LinearGrayCat.Functor.fn (pathSource E) i j).map x y).IsEquivalence :=
    (isEquivalence_source _).1 x y
  have (i j : ι) (x y : (path (path D)).hom i j) :
      ((LinearGrayCat.Functor.fn (side Φ .src) i j).map x y).IsEquivalence := hs i j x y
  let V : C ⟶ path (path D) := P.lift
  have h₁ : V ≫ (pathSource (path D) : path (path D) ⟶ path D) = a := P.lift_comp
  have h₃ : V ≫ (pathMap (pathSource D) : path (path D) ⟶ path D) = c :=
    functor_ext_of_comp (G := (pathSource D : path D ⟶ D)) hs (fun i j p => hP p.hom .mapSrc)
      ((congrArg (· ≫ (pathSource D : path D ⟶ D)) h₁).trans hac)
  refine ⟨V, h₁, ?_, h₃, ?_, ?_⟩
  · exact functor_ext_of_comp (G := (pathSource D : path D ⟶ D)) hs (fun i j p => hP p.hom .tgt)
      ((congrArg (· ≫ (pathTarget D : path D ⟶ D)) h₃).trans hbc.symm)
  · exact functor_ext_of_comp (G := (pathSource D : path D ⟶ D)) hs (fun i j p => hP p.hom .mapTgt)
      ((congrArg (· ≫ (pathTarget D : path D ⟶ D)) h₁).trans had)
  · exact functor_ext_of_comp (G := (pathSource (path D') : path (path D') ⟶ path D')) hs
      (fun i j p => hP p.hom .image)
      ((congrArg (· ≫ (pathMap Φ : path D ⟶ path D')) h₁).trans ha)

end

/-- Functors to squares of equivalences are equal if their sides and their images are. -/
theorem square_functor_ext {Φ : D ⟶ D'}
    (hΦ : ∀ i j (x y : D.hom i j), ((LinearGrayCat.Functor.fn Φ i j).map x y).IsEquivalence)
    {V V' : C ⟶ path (path D)}
    (h₁ : V ≫ (pathSource (path D) : path (path D) ⟶ path D) =
      V' ≫ (pathSource (path D) : path (path D) ⟶ path D))
    (h₂ : V ≫ (pathTarget (path D) : path (path D) ⟶ path D) =
      V' ≫ (pathTarget (path D) : path (path D) ⟶ path D))
    (h₃ : V ≫ (pathMap (pathSource D) : path (path D) ⟶ path D) =
      V' ≫ (pathMap (pathSource D) : path (path D) ⟶ path D))
    (h₄ : V ≫ (pathMap (pathTarget D) : path (path D) ⟶ path D) =
      V' ≫ (pathMap (pathTarget D) : path (path D) ⟶ path D))
    (h₅ : V ≫ (pathMap (pathMap Φ) : path (path D) ⟶ path (path D')) =
      V' ≫ (pathMap (pathMap Φ) : path (path D) ⟶ path (path D'))) : V = V' := by
  have e {E : LinearGrayCat.{w, u} k ι} {U U' : C ⟶ E} (h : U = U') (i j : ι) (p) :
      mapArr (LinearGrayCat.Functor.fn U i j) p = mapArr (LinearGrayCat.Functor.fn U' i j) p := by
    rw [h]
  exact functor_ext_of_comp (G := (pathSource (path D) : path (path D) ⟶ path D))
    (fun _ _ x y => (isEquivalence_source _).1 x y) (fun i j p => path_square_hom_ext (hΦ i j)
      (e h₁ i j p) (e h₂ i j p) (e h₃ i j p) (e h₄ i j p) (e h₅ i j p)) h₁

end Supplements.IdentificationSpace
