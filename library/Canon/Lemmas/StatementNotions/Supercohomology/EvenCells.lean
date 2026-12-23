import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Path.CentralFunctor
import Canon.Lemmas.StatementNotions.Supercohomology.InvertibleContexts

/-!
# Even cells of a linear Gray category

Let `X` be a linear Gray category over a braided category `E`, with two lines `ℓ 0` and `ℓ 1` of
`E`.  *Even cells* of `X` are invertible objects between any two vertices, multiplications of these
objects and associators of the multiplications, each up to one of the two lines.

## Main definitions

* `StatementNotions.EvenCells X ℓ`: the even cells.
* `StatementNotions.EvenCells.map`: their images under morphisms.
* `StatementNotions.EvenCells.restrict`: their restrictions along maps of vertices.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace StatementNotions

open FurtherProofs Cells GrayWords
open FurtherProofs.MultifusionClassification (IsInvertible word_fn_left word_fn_right
  left_fn_left)
open UniversalMonoid (word word_comp word_eqToHom word_injective)
open CoherentSections (isEquivalence_eqToHom isEquivalence_map)

variable {k : Type w} [Field k] {ι κ : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E]

/-- The last factor of the target of an isomorphism is replaced. -/
def replaceLast {B : Type*} [Bicategory B] {x x' y z t : B} {f : x ⟶ t} {h : x = x'} {g : x' ⟶ y}
    {g' : y ⟶ z} {r r' : z ⟶ t} (e : f ≅ eqToHom h ≫ g ≫ g' ≫ r) (i : r ≅ r') :
    f ≅ eqToHom h ≫ g ≫ g' ≫ r' :=
  e ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ i))

/-- The element of the isomorphism after the replacement. -/
theorem cell_replaceLast {B : Type*} [Bicategory B] [Bicategory.Strict B] {x x' y z t : B}
    {f : x ⟶ t} {h : x = x'} {g : x' ⟶ y} {g' : y ⟶ z} {r r' : z ⟶ t}
    (e : f ≅ eqToHom h ≫ g ≫ g' ≫ r) (i : r ≅ r') :
    cell (replaceLast e i).hom = cell e.hom * left g (left g' (cell i.hom)) := by
  rw [replaceLast, Iso.trans_hom, cell_comp, whiskerLeftIso_hom, ← left_cell, left_eqToHom_cell,
    whiskerLeftIso_hom, ← left_cell, whiskerLeftIso_hom, ← left_cell]

/-- The action of an object of `E` on an object of a linear Gray category over `E`, on its right. -/
abbrev rightValue (X : CentralCat.{w, u} k ι E) {i j : ι} (x : X.toGrayCat.hom i j) (e : E) :
    x ⟶ x :=
  (X.toGrayCat.actLeft x).obj ((X.central.fn j).obj e)

/-- *Even cells* of a linear Gray category over `E` with two lines `ℓ 0`, `ℓ 1` of `E`: invertible
objects between the vertices, with multiplications that are associative up to a line. -/
structure EvenCells (X : CentralCat.{w, u} k ι E) (ℓ : ZMod 2 → E) where
  /-- The objects. -/
  obj (a b : ι) : X.toGrayCat.hom a b
  /-- They are invertible. -/
  isInvertible_obj (a b : ι) : IsInvertible (obj a b)
  /-- The multiplications. -/
  mul (a b c : ι) : X.toGrayCat.tensor (obj a b) (obj b c) ⟶ obj a c
  /-- They are equivalences. -/
  isEquivalence_mul (a b c : ι) : Bicategory.IsEquivalence (mul a b c)
  /-- The parities of the associators. -/
  parity (a b c d : ι) : ZMod 2
  /-- The associators. -/
  assoc (a b c d : ι) : ((X.toGrayCat.right (obj c d)).map _ _).obj (mul a b c) ≫ mul a c d ≅
    eqToHom (X.toGrayCat.tensor_assoc _ _ _) ≫
      ((X.toGrayCat.left (obj a b)).map _ _).obj (mul b c d) ≫ mul a b d ≫
        rightValue X (obj a d) (ℓ (parity a b c d))

namespace EvenCells

variable {X Y Z : CentralCat.{w, u} k ι E} {ℓ : ZMod 2 → E}

/-- Even cells are equal if their objects, multiplications, parities and associators are. -/
theorem ext' {c c' : EvenCells X ℓ} (ho : ∀ a b, c.obj a b = c'.obj a b)
    (hm : ∀ a b d, word (c.mul a b d) = word (c'.mul a b d))
    (hp : ∀ a b d e, c.parity a b d e = c'.parity a b d e)
    (ha : ∀ a b d e, cell (c.assoc a b d e).hom = cell (c'.assoc a b d e).hom) : c = c' := by
  obtain ⟨o, _, m, _, p, s⟩ := c
  obtain ⟨o', _, m', _, p', s'⟩ := c'
  obtain rfl : o = o' := funext fun a => funext (ho a)
  obtain rfl : m = m' := funext fun a => funext fun b => funext fun d => word_injective (hm a b d)
  obtain rfl : p = p' := funext fun a => funext fun b => funext fun d => funext (hp a b d)
  obtain rfl : s = s' := funext fun a => funext fun b => funext fun d => funext fun e =>
    Iso.ext (cell_injective (ha a b d e))
  rfl

/-- The associators of the image of even cells, without the comparison of the lines. -/
def mapAssoc (Φ : X ⟶ Y) (c : EvenCells X ℓ) (a b d e : ι) :
    ((Y.toGrayCat.right (Φ.functor.obj d e (c.obj d e))).map _ _).obj
        (eqToHom (Φ.functor.obj_tensor _ _).symm ≫
          ((Φ.functor.fn a d).map _ _).obj (c.mul a b d)) ≫
        eqToHom (Φ.functor.obj_tensor _ _).symm ≫ ((Φ.functor.fn a e).map _ _).obj (c.mul a d e) ≅
      eqToHom (Y.toGrayCat.tensor_assoc _ _ _) ≫
        ((Y.toGrayCat.left (Φ.functor.obj a b (c.obj a b))).map _ _).obj
          (eqToHom (Φ.functor.obj_tensor _ _).symm ≫
            ((Φ.functor.fn b e).map _ _).obj (c.mul b d e)) ≫
          (eqToHom (Φ.functor.obj_tensor _ _).symm ≫
            ((Φ.functor.fn a e).map _ _).obj (c.mul a b e)) ≫
            (Y.toGrayCat.actLeft (Φ.functor.obj a e (c.obj a e))).obj
              ((Φ.functor.endMap e).obj ((X.central.fn e).obj (ℓ (c.parity a b d e)))) :=
  renameIso (by rw [Φ.functor.obj_tensor, Φ.functor.obj_tensor]) rfl
    (((Φ.functor.fn a e).map _ _).mapIso (c.assoc a b d e))
    (by
      simp only [LinearTwoFun.map_comp, word_comp, word_eqToHom, obj_eqToHom, one_mul,
        word_fn_right])
    (by
      simp only [LinearTwoFun.map_comp, word_comp, word_eqToHom, obj_eqToHom, one_mul,
        word_fn_left]
      exact congrArg (fun f => _ * (_ * word f))
        (Functor.congr_obj (Φ.functor.actLeft_comp_fn (c.obj a e)) _))

/-- The image of even cells under a morphism. -/
def map (Φ : X ⟶ Y) (c : EvenCells X ℓ) : EvenCells Y ℓ where
  obj a b := Φ.functor.obj a b (c.obj a b)
  isInvertible_obj a b := (c.isInvertible_obj a b).map Φ.functor
  mul a b d := eqToHom (Φ.functor.obj_tensor _ _).symm ≫
    ((Φ.functor.fn a d).map _ _).obj (c.mul a b d)
  isEquivalence_mul a b d :=
    (isEquivalence_eqToHom _).comp (isEquivalence_map _ (c.isEquivalence_mul a b d))
  parity := c.parity
  assoc a b d e := replaceLast (c.mapAssoc Φ a b d e)
    ((Y.toGrayCat.actLeft _).mapIso (compatIso Φ e (ℓ (c.parity a b d e))))

/-- 2-morphisms of endomorphisms of a unit at the end of the target of an associator. -/
noncomputable def lineCell (c : EvenCells X ℓ) (a b d e : ι) :
    Cells (X.toGrayCat.hom e e) →* Cells (X.toGrayCat.hom a e) :=
  (left (((X.toGrayCat.left (c.obj a b)).map _ _).obj (c.mul b d e))).comp
    ((left (c.mul a b e)).comp (tensorLeft X.toGrayCat (c.obj a e)))

/-- The multiplications of the image of even cells. -/
theorem word_map_mul (Φ : X ⟶ Y) (c : EvenCells X ℓ) (a b d : ι) :
    word ((c.map Φ).mul a b d) = word (((Φ.functor.fn a d).map _ _).obj (c.mul a b d)) :=
  (word_comp _ _).trans ((congrArg (· * _) (word_eqToHom _)).trans (one_mul _))

/-- The associators of the image of even cells. -/
theorem cell_map_assoc (Φ : X ⟶ Y) (c : EvenCells X ℓ) (a b d e : ι) :
    cell ((c.map Φ).assoc a b d e).hom =
      mapFun (Φ.functor.fn a e) (cell (c.assoc a b d e).hom) *
        (c.map Φ).lineCell a b d e (cell (compatIso Φ e (ℓ (c.parity a b d e))).hom) := by
  refine (cell_replaceLast _ _).trans (congrArg₂ (· * ·) (cell_renameIso _ _ _ _ _) ?_)
  exact congrArg (fun t => left _ (left _ t)) (cell_actLeft _ _ _)

/-- The 2-morphisms at the end of the target of an associator of the image. -/
theorem lineCell_map (Φ : X ⟶ Y) (c : EvenCells X ℓ) (a b d e : ι) : (c.map Φ).lineCell a b d e =
    (left (((Y.toGrayCat.left (Φ.functor.obj a b (c.obj a b))).map _ _).obj
      (((Φ.functor.fn b e).map _ _).obj (c.mul b d e)))).comp
      ((left (((Φ.functor.fn a e).map _ _).obj (c.mul a b e))).comp
        (tensorLeft Y.toGrayCat (Φ.functor.obj a e (c.obj a e)))) := by
  have h₁ : left (((Y.toGrayCat.left (Φ.functor.obj a b (c.obj a b))).map _ _).obj
      (eqToHom (Φ.functor.obj_tensor _ _).symm ≫ ((Φ.functor.fn b e).map _ _).obj (c.mul b d e))) =
      left (((Y.toGrayCat.left (Φ.functor.obj a b (c.obj a b))).map _ _).obj
        (((Φ.functor.fn b e).map _ _).obj (c.mul b d e))) := by
    rw [LinearTwoFun.map_comp, obj_eqToHom, left_eqToHom_comp]
  have h₂ : left ((c.map Φ).mul a b e) = left (((Φ.functor.fn a e).map _ _).obj (c.mul a b e)) :=
    left_eqToHom_comp _ _
  rw [← h₁, ← h₂]
  rfl

/-- Strict functors preserve 2-morphisms of endomorphisms of units. -/
theorem mapFun_lineCell (Φ : X ⟶ Y) (c : EvenCells X ℓ) (a b d e : ι) {z z' : X.toGrayCat.EndUnit e}
    (η : z ⟶ z') : mapFun (Φ.functor.fn a e) (c.lineCell a b d e (cell η)) =
      (c.map Φ).lineCell a b d e (mapFun (Φ.functor.fn e e) (cell η)) := by
  have h : tensorLeft X.toGrayCat (c.obj a e) (cell η) =
    cell ((X.toGrayCat.actLeft (c.obj a e)).map η) := (cell_actLeft _ _ _).symm
  rw [lineCell_map, lineCell, MonoidHom.comp_apply, MonoidHom.comp_apply, h, left_cell, mapFun_left,
    ← mapFun_cell, ← left_cell, mapFun_left, ← mapFun_cell, ← h, mapFun_tensorLeft, left_fn_left]
  rfl

/-- The image under an identity. -/
theorem map_id (c : EvenCells X ℓ) : c.map (𝟙 X) = c :=
  ext' (fun _ _ => rfl) (fun a b d => c.word_map_mul (𝟙 X) a b d) (fun _ _ _ _ => rfl)
    fun a b d e => by
      rw [cell_map_assoc, cell_compatIso_id, map_one, mul_one]
      rfl

/-- The image under a composite. -/
theorem map_comp (Φ : X ⟶ Y) (Ψ : Y ⟶ Z) (c : EvenCells X ℓ) :
    c.map (Φ ≫ Ψ) = (c.map Φ).map Ψ := by
  have hm (a b d : ι) : word (((Ψ.functor.fn a d).map _ _).obj
      (eqToHom (Φ.functor.obj_tensor _ _).symm ≫ ((Φ.functor.fn a d).map _ _).obj (c.mul a b d))) =
      word (((Ψ.functor.fn a d).map _ _).obj (((Φ.functor.fn a d).map _ _).obj (c.mul a b d))) := by
    rw [LinearTwoFun.map_comp, word_comp, obj_eqToHom, word_eqToHom, one_mul]
  have hl (a b d e : ι) : (c.map (Φ ≫ Ψ)).lineCell a b d e =
      ((c.map Φ).map Ψ).lineCell a b d e := by
    let L := Z.toGrayCat.left (l := e) (Ψ.functor.obj a b (Φ.functor.obj a b (c.obj a b)))
    have h₁ : left ((L.map _ _).obj (((Ψ.functor.fn b e).map _ _).obj
        (eqToHom (Φ.functor.obj_tensor _ _).symm ≫
          ((Φ.functor.fn b e).map _ _).obj (c.mul b d e)))) =
        left ((L.map _ _).obj (((Ψ.functor.fn b e).map _ _).obj
          (((Φ.functor.fn b e).map _ _).obj (c.mul b d e)))) := by
      rw [LinearTwoFun.map_comp, LinearTwoFun.map_comp, obj_eqToHom, obj_eqToHom,
        left_eqToHom_comp]
    have h₂ : left (((Ψ.functor.fn a e).map _ _).obj (eqToHom (Φ.functor.obj_tensor _ _).symm ≫
        ((Φ.functor.fn a e).map _ _).obj (c.mul a b e))) = left (((Ψ.functor.fn a e).map _ _).obj
          (((Φ.functor.fn a e).map _ _).obj (c.mul a b e))) := by
      rw [LinearTwoFun.map_comp, obj_eqToHom, left_eqToHom_comp]
    rw [lineCell_map, lineCell_map]
    exact (congrArg₂ (fun f g => MonoidHom.comp f (MonoidHom.comp g _)) h₁ h₂).symm
  refine ext' (fun _ _ => rfl) (fun a b d => ?_) (fun _ _ _ _ => rfl) fun a b d e => ?_
  · rw [word_map_mul, word_map_mul]
    exact (hm a b d).symm
  · rw [cell_map_assoc, cell_map_assoc, cell_map_assoc, map_mul, mapFun_lineCell, hl,
      cell_compatIso_comp, map_mul, mul_assoc]
    rfl

/-- The restriction of even cells along a map of vertices. -/
def restrict (f : κ → ι) (c : EvenCells X ℓ) : EvenCells (X.reindex f) ℓ where
  obj a b := c.obj (f a) (f b)
  isInvertible_obj a b := c.isInvertible_obj (f a) (f b)
  mul a b d := c.mul (f a) (f b) (f d)
  isEquivalence_mul a b d := c.isEquivalence_mul (f a) (f b) (f d)
  parity a b d e := c.parity (f a) (f b) (f d) (f e)
  assoc a b d e := c.assoc (f a) (f b) (f d) (f e)

end EvenCells

end StatementNotions
