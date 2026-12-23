import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells

/-!
# Even cells and squares between points

Let `t` be a vertex of a linear Gray category `X` with even cells.  The objects of the cells are
morphisms from all vertices to `t`, and the cells on `t` are squares between them.  So the even
cells lift to the linear Gray category of squares.

## Main definitions

* `StatementNotions.VertexNames X t`: names for the values of the central functor at a vertex.
* `StatementNotions.EvenCells.lift`: the even cells of the linear Gray category of squares.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace StatementNotions

open FurtherProofs Cells GrayWords
open FurtherProofs.MultifusionClassification (IsInvertible PathObj pathCat pathGray paste
  word_paste word_castEnd pathCatFst pathCatSnd isEquivalence_fstFun pathGrayFst
  isEquivalence_left_of_invertible fst_surjective cell_compatIso_fst cell_compatIso_snd
  pathCatMap pathCatMap_fst)
open UniversalMonoid (word word_comp word_eqToHom word_injective)
open CoherentSections (isEquivalence_eqToHom isEquivalence_map isEquivalence_of_map)

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E]

/-- Surjective equivalences reflect invertible objects. -/
theorem isInvertible_of_map {D D' : LinearGrayCat.{w, u} k ι} (Φ : D ⟶ D')
    (hs : ∀ i j, Function.Surjective (Φ.obj i j))
    (hΦ : ∀ i j x y, ((Φ.fn i j).map x y).IsEquivalence) {i j : ι} {x : D.hom i j}
    (hx : IsInvertible (Φ.obj i j x)) : IsInvertible x := by
  obtain ⟨y, ev, coev, h, h'⟩ := hx
  obtain ⟨y, rfl⟩ := hs _ _ y
  obtain ⟨e, he⟩ := CoherentSections.exists_isEquivalence_of_map (Φ.fn j j) (hΦ j j)
    (a := D.tensor y x) (b := D.unit j) ((isEquivalence_eqToHom (Φ.obj_tensor y x)).comp
      (h.comp (isEquivalence_eqToHom (Φ.obj_unit j).symm)))
  obtain ⟨c, hc⟩ := CoherentSections.exists_isEquivalence_of_map (Φ.fn i i) (hΦ i i)
    (a := D.unit i) (b := D.tensor x y) ((isEquivalence_eqToHom (Φ.obj_unit i)).comp
      (h'.comp (isEquivalence_eqToHom (Φ.obj_tensor x y).symm)))
  exact ⟨y, e, c, he, hc⟩

/-- The first side of the action of an object on a square. -/
theorem rightValue_fst (X : CentralCat.{w, u} k ι E) {t : ι} (p : ∀ i, X.toGrayCat.hom i t)
    {i j : ι} (x : (pathCat X p).toGrayCat.hom i j) (e : E) :
    PathObj.Hom.fst (rightValue (pathCat X p) x e) = rightValue X (PathObj.fst x) e :=
  PathObj.actLeft_fst x (PathObj.centralEnd p j X.central e)

/-- Names for the values of the central functor at a vertex on a family of objects. -/
structure VertexNames (X : CentralCat.{w, u} k ι E) (t : ι) {A : Type*} (ε : A → E) where
  /-- The endomorphisms of the unit. -/
  name (a : A) : X.toGrayCat.EndUnit t
  /-- They are isomorphic to the values. -/
  iso (a : A) : (X.central.fn t).obj (ε a) ≅ name a

namespace VertexNames

variable {X Y : CentralCat.{w, u} k ι E} {t : ι} {A : Type*} {ε : A → E}

/-- The images of names. -/
def map (Φ : X ⟶ Y) (N : VertexNames X t ε) : VertexNames Y t ε where
  name a := (Φ.functor.endMap t).obj (N.name a)
  iso a := (compatIso Φ t (ε a)).symm ≪≫ (Φ.functor.endMap t).mapIso (N.iso a)

/-- The isomorphisms of the images of names. -/
theorem cell_map_iso (Φ : X ⟶ Y) (N : VertexNames X t ε) (a : A) :
    cell (compatIso Φ t (ε a)).hom * cell ((N.map Φ).iso a).hom =
      mapFun (Φ.functor.fn t t) (cell (N.iso a).hom) := by
  rw [← cell_comp]
  refine (congrArg cell ((compatIso Φ t (ε a)).hom_inv_id_assoc _)).trans ?_
  exact cell_endMap Φ.functor _

end VertexNames

/-- 1-morphisms with the same word are equal up to the names of their ends. -/
theorem heq_of_word {B : LinearTwoCat.{w, u} k} {a b a' b' : B} (ha : a = a') (hb : b = b')
    {f : a ⟶ b} {g : a' ⟶ b'} (h : word f = word g) : f ≍ g := by
  subst ha hb
  exact heq_of_eq (word_injective h)

namespace EvenCells

variable {X Y : CentralCat.{w, u} k ι E} {ℓ : ZMod 2 → E} (c : EvenCells X ℓ) (t : ι)

/-- The squares of the objects of even cells. -/
def square (a b : ι) : PathObj X.toGrayCat (fun a => c.obj a t) a b where
  fst := c.obj a b
  snd := X.toGrayCat.unit t
  arrow := c.mul a b t ≫ eqToHom (X.toGrayCat.tensor_unit _).symm
  isEquivalence := (c.isEquivalence_mul a b t).comp (isEquivalence_eqToHom _)

variable {t} (N : VertexNames X t ℓ)

/-- The action of an endomorphism of a unit that is renamed. -/
theorem word_left_unit (D : LinearGrayCat.{w, u} k ι) {i : ι} (x : D.hom i t) (z : D.EndUnit t) :
    word (((D.left x).map _ _).obj (eqToHom (D.unit_tensor (D.unit t)) ≫ z)) =
      word ((D.actLeft x).obj z) := by
  rw [LinearTwoFun.map_comp, word_comp, obj_eqToHom, word_eqToHom, one_mul]
  exact (word_castEnd _ _).symm

/-- The value of an endomorphism of a unit that is renamed. -/
theorem word_fn_unit {D D' : LinearGrayCat.{w, u} k ι} (Φ : D ⟶ D') (z : D.EndUnit t) :
    word (((Φ.fn t t).map _ _).obj (eqToHom (D.unit_tensor (D.unit t)) ≫ z)) =
      word ((Φ.endMap t).obj z) := by
  rw [LinearTwoFun.map_comp, word_comp, obj_eqToHom, word_eqToHom, one_mul]
  exact (word_castEnd _ _).symm

/-- The squares of the multiplications of even cells. -/
def squareMul (a b d : ι) :
    PathObj.Hom (PathObj.tensor (c.square t a b) (c.square t b d)) (c.square t a d) where
  fst := c.mul a b d
  snd := eqToHom (X.toGrayCat.unit_tensor _) ≫ N.name (c.parity a b d t)
  iso := renameIso rfl (X.toGrayCat.tensor_unit _).symm
    (replaceLast (c.assoc a b d t) ((X.toGrayCat.actLeft _).mapIso (N.iso _)))
    (by
      refine (word_comp _ _).trans (Eq.trans ?_ (word_comp _ _).symm)
      simp only [square, word_comp, word_eqToHom, mul_one]
      rfl)
    (by
      refine Eq.trans ?_ ((word_comp _ _).trans (congrArg (_ * ·) (word_left_unit _ _ _))).symm
      simp only [PathObj.tensor, word_comp, word_paste, square, LinearTwoFun.map_comp, obj_eqToHom,
        word_eqToHom, word_unit_right, one_mul, mul_one, mul_assoc])

/-- The isomorphisms of the squares of the multiplications. -/
theorem cell_squareMul (a b d : ι) : cell (c.squareMul N a b d).iso.hom =
    cell (c.assoc a b d t).hom * c.lineCell a b d t (cell (N.iso (c.parity a b d t)).hom) := by
  refine (cell_renameIso _ _ _ _ _).trans ((cell_replaceLast _ _).trans (congrArg (_ * ·) ?_))
  exact congrArg (fun t => left _ (left _ t)) (cell_actLeft _ _ _)

/-- Tensoring with an object of even cells is an equivalence. -/
theorem isEquivalence_left (a b l : ι) : (X.toGrayCat.left (l := l) (c.obj a b)).IsEquivalence := by
  obtain ⟨_, _, _, h, h'⟩ := c.isInvertible_obj a b
  exact isEquivalence_left_of_invertible h h'

/-- The even cells of the linear Gray category of squares. -/
def lift : EvenCells (pathCat X (fun a => c.obj a t)) ℓ where
  obj a b := c.square t a b
  isInvertible_obj a b := isInvertible_of_map pathGrayFst
    (fun i _ => fst_surjective (c.isEquivalence_left i t t))
    (fun i _ => isEquivalence_fstFun (c.isEquivalence_left i t t).1) (c.isInvertible_obj a b)
  mul a b d := c.squareMul N a b d
  isEquivalence_mul a b d := isEquivalence_of_map PathObj.fstFun
    (isEquivalence_fstFun (c.isEquivalence_left a t t).1) (c.isEquivalence_mul a b d)
  parity := c.parity
  assoc a b d e := PathObj.homIso (eqToIso rfl ≪≫ c.assoc a b d e ≪≫ eqToIso (congrArg₂ (· ≫ ·)
    (obj_eqToHom PathObj.fstFun (PathObj.tensor_assoc (c.square t a b) (c.square t b d)
      (c.square t d e))).symm (congrArg (fun f => _ ≫ _ ≫ f)
        (rightValue_fst X _ (c.square t a e) _).symm)))

/-- The associators of the lift are those of the first sides. -/
theorem mapFun_cell_lift (a b d e : ι) : mapFun (pathGrayFst.fn a e)
    (cell ((c.lift N).assoc a b d e).hom) = cell (c.assoc a b d e).hom :=
  PathObj.cell_eqToIso_trans (B := X.toGrayCat.hom a e) _ _ _

/-- The lift projects to the even cells. -/
theorem lift_map_fst : (c.lift N).map (pathCatFst X _) = c :=
  ext' (fun _ _ => rfl) (fun a b d => (c.lift N).word_map_mul (pathCatFst X _) a b d)
    (fun _ _ _ _ => rfl) fun a b d e => by
      rw [cell_map_assoc, cell_compatIso_fst, map_one, mul_one]
      exact c.mapFun_cell_lift N a b d e

/-- Even cells of squares are equal if their squares and their first sides are. -/
theorem ext_squares {p : ∀ i, X.toGrayCat.hom i t} {c c' : EvenCells (pathCat X p) ℓ}
    (ho : ∀ a b, c.obj a b = c'.obj a b) (hm : ∀ a b d, word (c.mul a b d) = word (c'.mul a b d))
    (h : c.map (pathCatFst X p) = c'.map (pathCatFst X p)) : c = c' := by
  have hp (a b d e : ι) : c.parity a b d e = c'.parity a b d e :=
    congrArg (fun c : EvenCells X ℓ => c.parity a b d e) h
  have ha (a b d e : ι) : mapFun (pathGrayFst.fn a e) (cell (c.assoc a b d e).hom) =
      mapFun (pathGrayFst.fn a e) (cell (c'.assoc a b d e).hom) := by
    have h := congrArg (fun c : EvenCells X ℓ => cell (c.assoc a b d e).hom) h
    simp only [cell_map_assoc, cell_compatIso_fst, map_one, mul_one] at h
    exact h
  obtain ⟨o, _, m, _, p, s⟩ := c
  obtain ⟨o', _, m', _, p', s'⟩ := c'
  obtain rfl : o = o' := funext fun a => funext (ho a)
  obtain rfl : m = m' := funext fun a => funext fun b => funext fun d => word_injective (hm a b d)
  obtain rfl : p = p' := funext fun a => funext fun b => funext fun d => funext (hp a b d)
  obtain rfl : s = s' := funext fun a => funext fun b => funext fun d => funext fun e =>
    Iso.ext (PathObj.fst_injective (ha a b d e))
  rfl

section Natural

variable (Φ : X ⟶ Y)

/-- The objects of the image of even cells. -/
theorem obj_map (a b : ι) : Φ.functor.obj a b (c.obj a b) = (c.map Φ).obj a b := rfl

theorem map_square (a b : ι) :
    PathObj.map Φ.functor (c.obj_map Φ · t) (c.square t a b) = (c.map Φ).square t a b := by
  refine PathObj.ext_word rfl (Φ.functor.obj_unit t) ((PathObj.word_map _ _ _).trans ?_)
  refine Eq.trans ?_ ((word_comp _ _).trans (congrArg₂ (· * ·) (c.word_map_mul Φ a b t)
    (word_eqToHom _))).symm
  rw [mul_one]
  simp only [square, LinearTwoFun.map_comp, obj_eqToHom, word_comp, word_eqToHom, mul_one]

theorem map_tensor_square (a b d : ι) : PathObj.map Φ.functor (c.obj_map Φ · t)
    (PathObj.tensor (c.square t a b) (c.square t b d)) =
      PathObj.tensor ((c.map Φ).square t a b) ((c.map Φ).square t b d) := by
  rw [PathObj.map_tensor, map_square, map_square]

theorem map_squareMul (a b d : ι) : PathObj.Hom.map Φ.functor (c.obj_map Φ · t)
    (c.squareMul N a b d) ≍ (c.map Φ).squareMul (N.map Φ) a b d := by
  refine PathObj.Hom.heq (c.map_tensor_square Φ a b d) (c.map_square Φ a d) ?_ ?_ ?_
  · refine heq_of_word (Φ.functor.obj_tensor _ _) rfl ?_
    exact (c.word_map_mul Φ a b d).symm
  · refine heq_of_word (congrArg PathObj.snd (c.map_tensor_square Φ a b d))
      (Φ.functor.obj_unit t) ?_
    refine (word_fn_unit Φ.functor (N.name _)).trans ((word_comp _ _).trans ?_).symm
    exact (congrArg (· * _) (word_eqToHom _)).trans (one_mul _)
  · refine (PathObj.Hom.cell_iso_map _ _ _).trans ?_
    rw [cell_squareMul, cell_squareMul, map_mul, mapFun_lineCell, cell_map_assoc, mul_assoc,
      ← map_mul]
    exact congrArg (fun z => _ * (c.map Φ).lineCell a b d t z) (N.cell_map_iso Φ _).symm

/-- The lift is natural. -/
theorem lift_map :
    (c.lift N).map (pathCatMap Φ (c.obj_map Φ · t)) = (c.map Φ).lift (N.map Φ) := by
  refine ext_squares (c.map_square Φ) (fun a b d => ?_) ?_
  · refine ((c.lift N).word_map_mul _ a b d).trans (UniversalMonoid.word_heq ?_ ?_
      (c.map_squareMul N Φ a b d))
    · exact c.map_tensor_square Φ a b d
    · exact c.map_square Φ a d
  · rw [← map_comp, pathCatMap_fst, map_comp, lift_map_fst, lift_map_fst]

end Natural

end EvenCells

end StatementNotions
