import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.SameImage
import Canon.Lemmas.Supplements.Multifusion.PathMap

/-!
# Functoriality of equivalences

Strict functors on equivalences respect identities and composites, the ends of equivalences and the
constant equivalences.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace Supplements

open FurtherNotions.PathGray FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {D D' D'' : LinearGrayCat.{w, u} k ι}

/-- Strict functors on equivalences respect the source. -/
theorem pathMap_pathSource (Φ : D ⟶ D') :
    CategoryStruct.comp (X := path D) (Y := path D') (pathMap Φ) (pathSource D') =
      CategoryStruct.comp (X := path D) (Y := D) (pathSource D) Φ := rfl

/-- Strict functors on equivalences respect the target. -/
theorem pathMap_pathTarget (Φ : D ⟶ D') :
    CategoryStruct.comp (X := path D) (Y := path D') (pathMap Φ) (pathTarget D') =
      CategoryStruct.comp (X := path D) (Y := D) (pathTarget D) Φ := rfl

/-- Squares between equal equivalences are equal with their ends. -/
theorem arr_of_sq {B : LinearTwoCat.{w, u} k} {x y x' y' : Path B} {f : x ⟶ y} {f' : x' ⟶ y'}
    (hx : x = x') (hy : y = y') (h : sq f.iso = sq f'.iso) : arr f = arr f' := by
  subst hx hy
  exact congrArg arr (ext_sq h)

/-- 2-morphisms between equal squares are equal when their components are. -/
theorem cell_path {B : LinearTwoCat.{w, u} k} {x y x' y' : pathTwoCat B} {f g : x ⟶ y}
    {f' g' : x' ⟶ y'} {η : f ⟶ g} {θ : f' ⟶ g'} (hf : arr f = arr f') (hg : arr g = arr g')
    (h₁ : cell η.1.1 = cell θ.1.1) (h₂ : cell η.1.2 = cell θ.1.2) : cell η = cell θ :=
  cell_eq_of_heq hf hg (heq_hom hf hg h₁ h₂)

/-- The identity functor on equivalences is the identity. -/
theorem pathMap_id (D : LinearGrayCat.{w, u} k ι) :
    pathMap (𝟙 D : D ⟶ D) = (𝟙 (path D) : path D ⟶ path D) := by
  have h {i j : ι} {x y : Path (D.hom i j)} (f : x ⟶ y) :
      mapPathHom (LinearTwoFun.id (D.hom i j)) f = f :=
    ext_sq (sq_ext rfl rfl rfl rfl (cell_mapSquare _ _))
  exact functor_ext fun i j θ => cell_path (congrArg arr (h _)) (congrArg arr (h _)) rfl rfl

/-- A composite of strict functors on equivalences is the composite. -/
theorem pathMap_comp (Φ : D ⟶ D') (Ψ : D' ⟶ D'') :
    pathMap (Φ ≫ Ψ) =
      CategoryStruct.comp (X := path D) (Y := path D') (Z := path D'') (pathMap Φ) (pathMap Ψ) := by
  have h {i j : ι} {x y : Path (D.hom i j)} (f : x ⟶ y) :
      mapPathHom (LinearGrayCat.Functor.fn (Φ ≫ Ψ) i j) f =
        mapPathHom (LinearGrayCat.Functor.fn Ψ i j) (mapPathHom (LinearGrayCat.Functor.fn Φ i j) f) :=
    ext_sq (sq_ext rfl rfl rfl rfl ((cell_mapSquare _ _).trans
      ((congrArg _ (cell_mapSquare _ _).symm).trans (cell_mapSquare _ _).symm)))
  exact functor_ext fun i j θ => cell_path (congrArg arr (h _)) (congrArg arr (h _)) rfl rfl

/-- Strict functors respect constant equivalences. -/
theorem pathConstant_pathMap (Φ : D ⟶ D') :
    CategoryStruct.comp (Y := path D) (Z := path D') (pathConstant D) (pathMap Φ) =
      CategoryStruct.comp (Y := D') (Z := path D') Φ (pathConstant D') := by
  have h₀ {i j : ι} (x : D.hom i j) : mapPath (LinearGrayCat.Functor.fn Φ i j) (constObj x) =
      constObj (LinearGrayCat.Functor.obj Φ i j x) :=
    Path.ext_arr (congrArg arr ((LinearGrayCat.Functor.fn Φ i j).map_id x))
  have h {i j : ι} {x y : D.hom i j} (f : x ⟶ y) :
      arr (mapPathHom (LinearGrayCat.Functor.fn Φ i j) (constHom f)) =
        arr (constHom (((LinearGrayCat.Functor.fn Φ i j).map x y).obj f)) :=
    arr_of_sq (h₀ x) (h₀ y) (mapSq_idNat (LinearGrayCat.Functor.fn Φ i j) f)
  exact functor_ext fun i j θ => cell_path (h _) (h _) rfl rfl

end Supplements
