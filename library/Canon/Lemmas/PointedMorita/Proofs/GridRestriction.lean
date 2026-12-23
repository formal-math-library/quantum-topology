import Canon.Lemmas.InfinityCat.Proofs.MapsToPowers
import Canon.Lemmas.PointedMorita.Proofs.FactorizationCategories
import Canon.Lemmas.PointedMorita.Proofs.GridDiagrams

/-!
# Restriction of composite algebras to grids

A map from the nerve of the opposite of `Δⁿ_{/I}` to the simplicial set that contains the `r`-th
power of a symmetric monoidal infinity-category gives a map from grids over a stratification of
shape `I`, together with maps out of the set of `r` copies of `ℝⁿ`.  This is natural for maps
between sets of copies and for collapse maps.

## Main definitions

* `SSet.ihomFst`: maps to a product with a simplicial set of maps give maps of two variables.
* `FactorizationHomology.Stratification.toGrids`: restriction to grids.
* `FactorizationHomology.Stratification.rowsAmbientToGrids`: restriction to grids, as a natural map.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat MonoidalCategory HigherCat
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace SSet

variable {O O' J J' V V' : SSet.{u}}

theorem whiskerLeft_ihomMap_ev (G : J' ⟶ J) {W W' : SSet.{u}} (f : W ⟶ W') :
    J' ◁ ihomMap G f ≫ (ihom.ev J').app W' = G ▷ _ ≫ (ihom.ev J).app W ≫ f := by
  rw [ihomMap, whiskerLeft_comp, Category.assoc, ihom.ev_naturality,
    MonoidalClosed.id_tensor_pre_app_comp_ev_assoc]

/-- The isomorphism between maps out of `J` to maps out of `O` and maps out of `O ⊗ J` is natural
in all variables. -/
theorem ihomMap_ihomMap_comp_ihomTensorIso (F : O' ⟶ O) (G : J' ⟶ J) (g : V ⟶ V') :
    ihomMap G (ihomMap F g) ≫ (ihomTensorIso O' J').hom.app V' =
      (ihomTensorIso O J).hom.app V ≫ ihomMap (F ⊗ₘ G) g := by
  apply MonoidalClosed.uncurry_injective
  have e := uncurry_ihomTensorIso O J V
  rw [MonoidalClosed.uncurry_eq] at e
  rw [MonoidalClosed.uncurry_natural_left, uncurry_ihomTensorIso,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_eq (ihomMap (F ⊗ₘ G) g),
    whiskerLeft_ihomMap_ev, whisker_exchange_assoc, reassoc_of% e, tensor_whiskerLeft,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
    whiskerLeft_ihomMap_ev, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, whiskerLeft_ihomMap_ev]
  refine (congrArg (fun z => (α_ O' J' _).hom ≫ O' ◁ G ▷ _ ≫ z)
    (whisker_exchange_assoc F ((ihom.ev J).app ((ihom O).obj V)) ((ihom.ev O).app V ≫ g))).trans ?_
  simp [MonoidalCategory.tensorHom_def']

/-- A map from `A` to the product of `N` with the simplicial set of maps from `O` to `V` gives a map
from `O ⊗ A` to `V`. -/
def ihomFst (O A N V : SSet.{u}) : (ihom A).obj ((ihom O).obj V ⊗ N) ⟶ (ihom (O ⊗ A)).obj V :=
  (ihom A).map (fst _ _) ≫ (ihomTensorIso O A).hom.app V

theorem ihomFst_naturality {A A' N : SSet.{u}} (F : O' ⟶ O) (G : A' ⟶ A) (g : V ⟶ V') :
    ihomMap G (ihomMap F g ▷ N) ≫ ihomFst O' A' N V' = ihomFst O A N V ≫ ihomMap (F ⊗ₘ G) g := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (ihomMap_comm G
    (CartesianMonoidalCategory.whiskerRight_fst (ihomMap F g) N))).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg _ (ihomMap_ihomMap_comp_ihomTensorIso F G g)

end SSet

namespace FactorizationHomology.Stratification

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}

/-- Restriction to grids, of maps from the nerve of the opposite of `Δⁿ_{/I}` to the simplicial set
that contains the `r`-th power of a symmetric monoidal infinity-category with total space `V`, where
`I` is the shape of a stratification. -/
def toGrids (x : SegalGamma × Stratification n m) (V : SSet.{u}) :
    (ihom (NDelta.over.{u} x.2.shape)).obj
        ((ihom (gammaUnder.{u}.obj (op x.1))).obj V ⊗ NDelta.{u} n) ⟶
      (ihom ((grids n m).obj (op x))).obj V :=
  ihomMap (nerveMap Grid.toOver) (𝟙 _) ≫ ihomFst _ _ _ V

/-- The map between the nerves of the opposites of `Δⁿ_{/I}` that a collapse map gives. -/
abbrev overShapeMap {X Y : Stratification n m} (f : X ⟶ Y) :
    NDelta.over.{u} Y.shape ⟶ NDelta.over.{u} X.shape :=
  nerveMap (Over.map (shapeMap.{u} f)).op

theorem toGrids_naturality {x y : SegalGamma × Stratification n m} (f : x ⟶ y) {V V' : SSet.{u}}
    (g : V ⟶ V') :
    ihomMap (overShapeMap f.2) (ihomMap (gammaUnder.{u}.map f.1.op) g ▷ NDelta.{u} n) ≫
        toGrids y V' =
      toGrids x V ≫ ihomMap ((grids n m).map f.op) g := by
  have e : ihomMap (overShapeMap f.2) (ihomMap (gammaUnder.{u}.map f.1.op) g ▷ NDelta.{u} n) ≫
      ihomMap (nerveMap Grid.toOver) (𝟙 _) =
        ihomMap (nerveMap Grid.toOver) (𝟙 _) ≫ ihomMap (nerveMap (gridsMap f.2))
          (ihomMap (gammaUnder.{u}.map f.1.op) g ▷ NDelta.{u} n) := by
    rw [← ihomMap_comp, ← ihomMap_comp]
    rfl
  exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans
    (Category.assoc _ _ _))).trans ((congrArg (_ ≫ ·) (ihomFst_naturality (N := NDelta.{u} n)
      (gammaUnder.{u}.map f.1.op) (nerveMap (gridsMap f.2)) g)).trans (Category.assoc _ _ _).symm)

variable (n m) in
/-- The simplices whose dimension is the entry `n` of the multi-index of a stratification. -/
def simplices : (SegalGamma × Stratification n m)ᵒᵖ ⥤ SSet.{u} :=
  (chainIndex n m).leftOp ⋙ Pi.eval (fun _ : Fin 1 => SimplexCategory) 0 ⋙ SSet.stdSimplex.{u}

theorem rowsAmbient_map {x y : SegalGamma × Stratification n m} (f : x ⟶ y) :
    ((𝟭 SegalGamma).prod (toIndex n m) ⋙ Functor.uncurry.obj (rowsAmbient 𝒱 n)).map f =
      ihomMap ((simplices n m).map f.op) (ihomMap (overShapeMap f.2)
        (ihomMap (gammaUnder.{u}.map f.1.op) (𝒱.map ((rowIndex n m).map f)) ▷ NDelta.{u} n)) :=
  rfl

/-- Restriction to grids, as a natural map out of the `Γ`-object of all maps into the powers of the
rows. -/
def rowsAmbientToGrids :
    (𝟭 SegalGamma).prod (toIndex n m) ⋙ Functor.uncurry.obj (rowsAmbient 𝒱 n) ⟶
      ihomDiagram (simplices n m) (ihomDiagram (grids n m) (rowIndex n m ⋙ 𝒱)) where
  app x := (ihom _).map (toGrids x _)
  naturality x y f := by
    rw [rowsAmbient_map]
    exact ihomMap_comm _ (toGrids_naturality f _)

end FactorizationHomology.Stratification
