/-
Images of strict cells in spaces of arrows with named ends.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Universe.Cells.ArrowFamilies
import Canon.TensorCat.TC.Presentation.Proofs.Transport

/-!
# Strict cells along maps, with fixed ends

The strict cells of a multiple simplicial space give cells of its iterated spaces of arrows. A map
that takes a strict cell to another one takes the first arrow to the second, in the spaces of arrows
between the images of the ends.

## Main results

* `HigherCat.Bridge.objMap_homToMap_of_square`, `HigherCat.Bridge.objMap_homToMap₂_of_square`:
  strict cells along a commuting square.
* `HigherCat.Bridge.objMap_oneMap_homTo`, `HigherCat.Bridge.objMap_twoMap_homTo₂`,
  `HigherCat.Bridge.objMap_threeMap_homTo₃`: strict cells of dimension 1, 2 and 3.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherCat.Bridge

open Canon.MultiSimplicialSpace (Hom mapHom mapCell₁ mapCell₂ mapCell₃ cell cell₃)
open FusionFieldTheory.Transport (oneMap twoMap threeMap)
open BraidedDualizability.BrTensModel (homSpaceMapOfEq_square)

/-- A commuting square of maps gives one on strict morphisms and arrows with named ends. -/
theorem homToMap_square {n : ℕ} {H S H' S' : NUpleSimplicialSpace.{u} (n + 1)}
    {t : H ⟶ S} {s : S ⟶ S'} {m : H ⟶ H'} {t' : H' ⟶ S'} (e : t ≫ s = m ≫ t') {v v' : H.Obj}
    (hv : objMap s (objMap t v) = objMap t' (objMap m v))
    (hv' : objMap s (objMap t v') = objMap t' (objMap m v')) :
    homToMap t v v' ≫ homSpaceMapOfEq s hv hv' =
      mapHom m v v' ≫ homToMap t' (objMap m v) (objMap m v') := by
  refine (Category.assoc _ _ _).trans ((congrArg (homTo H v v' ≫ ·)
    (homSpaceMapOfEq_square e rfl rfl hv hv' rfl rfl rfl rfl)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ homSpaceMap t' _ _)
    (mapHom_comp_homTo m v v').symm).trans (Category.assoc _ _ _))

/-- Along a commuting square the arrow of a strict morphism goes to that of its image. -/
theorem objMap_homToMap_of_square {n : ℕ} {H S H' S' : NUpleSimplicialSpace.{u} (n + 1)}
    {t : H ⟶ S} {s : S ⟶ S'} {m : H ⟶ H'} {t' : H' ⟶ S'} (e : t ≫ s = m ≫ t') {v v' : H.Obj}
    {F F' : H'.Obj} (h : objMap m v = F) (h' : objMap m v' = F')
    (hv : objMap s (objMap t v) = objMap t' F) (hv' : objMap s (objMap t v') = objMap t' F')
    {x : (Hom v v').Object} {f : (Hom F F').Object}
    (hx : mapCell₁ m x.1 = f.1) :
    objMap (homSpaceMapOfEq s hv hv') (objMap (homToMap t v v') x) =
      objMap (homToMap t' F F') f := by
  subst h h'
  obtain rfl : objMap (mapHom m v v') x = f := Subtype.ext hx
  exact congrArg (fun χ => objMap χ x) (homToMap_square e hv hv')

variable {X Y : NUpleSimplicialSpace.{u} 3} (φ : Y ⟶ X) {p q : Y.Obj} {a b : X.Obj}
  (hp : objMap φ p = a) (hq : objMap φ q = b)

/-- The arrow of a strict morphism goes to that of its image. -/
theorem objMap_oneMap_homTo {v : (Hom p q).Object} {F : (Hom a b).Object}
    (h : mapCell₁ φ v.1 = F.1) :
    objMap (oneMap φ hp hq) (objMap (homTo Y p q) v) = objMap (homTo X a b) F := by
  subst hp hq
  obtain rfl : objMap (mapHom φ p q) v = F := Subtype.ext h
  exact congrArg (fun χ => objMap χ v) (mapHom_comp_homTo φ p q).symm

variable {v v' : (Hom p q).Object} {F F' : (Hom a b).Object}
  (hv : objMap (oneMap φ hp hq) (objMap (homTo Y p q) v) = objMap (homTo X a b) F)
  (hv' : objMap (oneMap φ hp hq) (objMap (homTo Y p q) v') = objMap (homTo X a b) F')

/-- The arrow of a strict 2-morphism goes to that of its image. -/
theorem objMap_twoMap_homTo₂ (h : mapCell₁ φ v.1 = F.1) (h' : mapCell₁ φ v'.1 = F'.1)
    {x : (Hom v v').Object} {f : (Hom F F').Object} (hx : mapCell₂ φ (cell x) = cell f) :
    objMap (twoMap φ hp hq hv hv') (objMap (homTo₂ Y v v') x) = objMap (homTo₂ X F F') f := by
  subst hp hq
  exact objMap_homToMap_of_square (mapHom_comp_homTo φ p q).symm (Subtype.ext h) (Subtype.ext h')
    hv hv' (Subtype.ext hx)

/-- Along a commuting square the arrow of a strict 2-morphism goes to that of its image. -/
theorem objMap_homToMap₂_of_square {H S H' S' : NUpleSimplicialSpace.{u} 2}
    {t : H ⟶ S} {s : S ⟶ S'} {m : H ⟶ H'} {t' : H' ⟶ S'} (e : t ≫ s = m ≫ t') {v v' : H.Obj}
    {F F' : H'.Obj} (h : objMap m v = F) (h' : objMap m v' = F')
    (hv : objMap s (objMap t v) = objMap t' F) (hv' : objMap s (objMap t v') = objMap t' F')
    {x x' : (Hom v v').Object}
    {f f' : (Hom F F').Object} (hx : mapCell₁ m x.1 = f.1) (hx' : mapCell₁ m x'.1 = f'.1)
    (ex : objMap (homSpaceMapOfEq s hv hv') (objMap (homToMap t v v') x) =
      objMap (homToMap t' F F') f)
    (ex' : objMap (homSpaceMapOfEq s hv hv') (objMap (homToMap t v v') x') =
      objMap (homToMap t' F F') f')
    {ω : (Hom x x').Object} {η : (Hom f f').Object} (hω : mapCell₂ m (cell ω) = cell η) :
    objMap (homSpaceMapOfEq (homSpaceMapOfEq s hv hv') ex ex')
        (objMap (homToMap (homToMap t v v') x x') ω) =
      objMap (homToMap (homToMap t' F F') f f') η := by
  subst h h'
  exact objMap_homToMap_of_square (homToMap_square e hv hv') (Subtype.ext hx) (Subtype.ext hx') ex
    ex' (Subtype.ext hω)

/-- A map of spaces is, on strict morphisms between objects with named images, a map of the spaces
of these that commutes with the comparisons, and has the images of cells as values. -/
theorem exists_homMap : ∃ m : Hom p q ⟶ Hom a b,
    homTo Y p q ≫ homSpaceMapOfEq φ hp hq = m ≫ homTo X a b ∧
      (∀ {v : (Hom p q).Object} {F : (Hom a b).Object}, mapCell₁ φ v.1 = F.1 → objMap m v = F) ∧
      (∀ {v v' : (Hom p q).Object} {F F' : (Hom a b).Object} {x : (Hom v v').Object}
        {f : (Hom F F').Object}, mapCell₂ φ (cell x) = cell f → mapCell₁ m x.1 = f.1) ∧
      ∀ {v v' : (Hom p q).Object} {F F' : (Hom a b).Object} {x x' : (Hom v v').Object}
        {f f' : (Hom F F').Object} {ω : (Hom x x').Object} {η : (Hom f f').Object},
        mapCell₃ φ (cell₃ ω) = cell₃ η → mapCell₂ m (cell ω) = cell η := by
  subst hp hq
  exact ⟨mapHom φ p q, (mapHom_comp_homTo φ p q).symm, fun h => Subtype.ext h,
    fun h => Subtype.ext h, fun h => Subtype.ext h⟩

/-- The arrow of a strict 3-morphism goes to that of its image. -/
theorem objMap_threeMap_homTo₃ (h : mapCell₁ φ v.1 = F.1) (h' : mapCell₁ φ v'.1 = F'.1)
    {x x' : (Hom v v').Object} {f f' : (Hom F F').Object} (hx : mapCell₂ φ (cell x) = cell f)
    (hx' : mapCell₂ φ (cell x') = cell f')
    (ex : objMap (m := 1) (twoMap φ hp hq hv hv') (objMap (m := 1) (homTo₂ Y v v') x) =
      objMap (m := 1) (homTo₂ X F F') f)
    (ex' : objMap (m := 1) (twoMap φ hp hq hv hv') (objMap (m := 1) (homTo₂ Y v v') x') =
      objMap (m := 1) (homTo₂ X F F') f')
    {ω : (Hom x x').Object} {η : (Hom f f').Object} (hω : mapCell₃ φ (cell₃ ω) = cell₃ η) :
    objMap (m := 0) (threeMap φ hp hq hv hv' ex ex') (objMap (m := 0) (homTo₃ Y x x') ω) =
      objMap (m := 0) (homTo₃ X f f') η :=
  have ⟨_, e, e₁, e₂, e₃⟩ := exists_homMap φ hp hq
  objMap_homToMap₂_of_square e (e₁ h) (e₁ h') hv hv' (e₂ hx) (e₂ hx') ex ex' (e₃ hω)

end HigherCat.Bridge
