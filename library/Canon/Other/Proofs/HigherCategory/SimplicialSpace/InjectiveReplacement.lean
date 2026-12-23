import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# The cobar replacement of a diagram of spaces

For a diagram `Y` of simplicial sets the cobar constructions at the indices form a diagram, which
receives `Y` by constant families. When all values of `Y` are Kan complexes it is an injectively
fibrant replacement, functorial in `Y`.

## Main definitions

* `Canon.InjectiveReplacement.obj`, with `unit` and `map`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

namespace Canon.InjectiveReplacement

variable {J : Type} [SmallCategory J]

/-- The string of arrows restricted along a map of ordinals. -/
abbrev restrict {m N : ℕ} (σ : ComposableArrows J N)
    (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌) : ComposableArrows J m :=
  θ.toOrderHom.monotone.functor ⋙ σ

/-- The arrow to the first vertex kept. -/
def firstMap {m N : ℕ} (σ : ComposableArrows J N) (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌) :
    σ.left ⟶ (restrict σ θ).left :=
  σ.map (homOfLE (Fin.zero_le _))

/-- The arrow from the last vertex kept. -/
def lastMap {m N : ℕ} (σ : ComposableArrows J N) (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌) :
    (restrict σ θ).right ⟶ σ.right :=
  σ.map (homOfLE (Fin.le_last _))

/-- A family of prisms on the strings under an index, compatible with every map of ordinals: a map
from `C` to the totalisation of the cosimplicial cobar construction at the index. -/
def Family (Y : J ⥤ SSet.{u}) (j : J) (C : SSet.{u}) : Type u :=
  { app : ∀ ⦃m : ℕ⦄ (σ : ComposableArrows J m),
      (j ⟶ σ.left) → (C ⊗ (Δ[m] : SSet.{u}) ⟶ Y.obj σ.right) //
    ∀ ⦃m N : ℕ⦄ (σ : ComposableArrows J N) (a : j ⟶ σ.left)
      (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌),
      C ◁ SSet.stdSimplex.map θ ≫ app σ a =
        app (restrict σ θ) (a ≫ firstMap σ θ) ≫ Y.map (lastMap σ θ) }

variable {Y Z : J ⥤ SSet.{u}} {j j' : J} {C C' : SSet.{u}}

/-- The prism of a string under the index. -/
def Family.app (y : Family Y j C) {m : ℕ} (σ : ComposableArrows J m) (a : j ⟶ σ.left) :
    C ⊗ (Δ[m] : SSet.{u}) ⟶ Y.obj σ.right :=
  y.1 σ a

/-- The prisms commute with the faces and the degeneracies of the strings. -/
theorem Family.app_restrict (y : Family Y j C) {m N : ℕ} (σ : ComposableArrows J N)
    (a : j ⟶ σ.left) (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌) :
    C ◁ SSet.stdSimplex.map θ ≫ y.app σ a =
      y.app (restrict σ θ) (a ≫ firstMap σ θ) ≫ Y.map (lastMap σ θ) :=
  y.2 σ a θ

theorem Family.ext' {y y' : Family Y j C}
    (h : ∀ (m : ℕ) (σ : ComposableArrows J m) (a : j ⟶ σ.left), y.app σ a = y'.app σ a) :
    y = y' :=
  Subtype.ext (funext fun m ↦ funext fun σ ↦ funext fun a ↦ h m σ a)

/-- The prisms of equal strings agree. -/
theorem Family.app_congr (y : Family Y j C) {m : ℕ} {σ σ' : ComposableArrows J m} (e : σ = σ')
    (a : j ⟶ σ.left) :
    y.app σ a = y.app σ' (a ≫ eqToHom (by rw [e])) ≫ Y.map (eqToHom (by rw [e])) := by
  subst e
  simp

/-- Restriction of a family along a map of parameters. -/
def Family.precomp (y : Family Y j C) (c : C' ⟶ C) : Family Y j C' :=
  ⟨fun _ σ a ↦ c ▷ _ ≫ y.app σ a, fun _ _ σ a θ ↦ by
    dsimp only
    rw [whisker_exchange_assoc, y.app_restrict, Category.assoc]⟩

/-- Transport of a family along an arrow of indices. -/
def Family.mapIndex (y : Family Y j C) (b : j ⟶ j') : Family Y j' C :=
  ⟨fun _ σ a ↦ y.app σ (b ≫ a), fun _ _ σ a θ ↦ by
    dsimp only
    rw [y.app_restrict, Category.assoc]⟩

/-- The constant family on a map to the diagram at the index. -/
def Family.const (c : C ⟶ Y.obj j) : Family Y j C :=
  ⟨fun m σ a ↦ fst _ _ ≫ c ≫ Y.map (a ≫ σ.map (homOfLE (Fin.zero_le (Fin.last m)))),
    fun m N σ a θ ↦ by
    rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc, Category.assoc, Category.assoc,
      ← Y.map_comp]
    congr 3
    simp only [Category.assoc]
    congr 1
    exact ((congrArg (σ.map (homOfLE (Fin.zero_le _)) ≫ ·) (σ.map_comp _ _).symm).trans
      (σ.map_comp _ _).symm).symm⟩

/-- The functor `C(J, J, Y)` of Theorem 5.1.1, `j ↦ C(J(j, -), J, Y)`, for a diagram `Y` of
simplicial sets: dually to the functor `B(J, J, Y)` of Example 4.2.5, its value at `j` is the
totalisation of the cosimplicial cobar construction weighted by the representable at `j`, with
simplices the families of prisms on the strings of arrows under `j`. For a diagram of Kan complexes
it is an injectively fibrant replacement, which gives the namespace its name.


-/
def obj (Y : J ⥤ SSet.{u}) : J ⥤ SSet.{u} where
  obj j :=
    { obj := fun l ↦ Family Y j (SSet.stdSimplex.obj l.unop)
      map := fun a ↦ ↾fun y ↦ y.precomp (SSet.stdSimplex.map a.unop)
      map_id := fun l ↦ by
        refine ConcreteCategory.hom_ext _ _ fun y ↦ Family.ext' fun m σ a ↦ ?_
        exact (congrArg (· ▷ _ ≫ y.app σ a) (SSet.stdSimplex.map_id _)).trans
          (by rw [id_whiskerRight]; exact Category.id_comp _)
      map_comp := fun f g ↦ by
        refine ConcreteCategory.hom_ext _ _ fun y ↦ Family.ext' fun m σ a ↦ ?_
        exact (congrArg (· ▷ _ ≫ y.app σ a) (SSet.stdSimplex.map_comp g.unop f.unop)).trans
          (by rw [comp_whiskerRight]; exact Category.assoc _ _ _) }
  map b := { app := fun l ↦ ↾fun y ↦ y.mapIndex b, naturality := fun _ _ _ ↦ rfl }
  map_id j := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ Family.ext' fun m σ a ↦ ?_
    exact congrArg (y.app σ) (Category.id_comp a)
  map_comp f g := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ Family.ext' fun m σ a ↦ ?_
    exact congrArg (y.app σ) (Category.assoc f g a)

/-- The constant families. -/
def unit (Y : J ⥤ SSet.{u}) : Y ⟶ obj Y where
  app j :=
    { app := fun l ↦ ↾fun y ↦ Family.const (SSet.yonedaEquiv.symm y)
      naturality := fun l l' a ↦ by
        refine ConcreteCategory.hom_ext _ _ fun y ↦ Family.ext' fun m σ b ↦ ?_
        change fst _ _ ≫ SSet.yonedaEquiv.symm ((Y.obj j).map a y) ≫ _ =
          SSet.stdSimplex.map a.unop ▷ _ ≫ fst _ _ ≫ SSet.yonedaEquiv.symm y ≫ _
        rw [CartesianMonoidalCategory.whiskerRight_fst_assoc]
        exact congrArg (fun t ↦ fst _ _ ≫ t ≫ _)
          (SSet.yonedaEquiv_symm_naturality_left a.unop y).symm |>.trans (by simp) }
  naturality j j' b := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ Family.ext' fun m σ a ↦ ?_
    change fst _ _ ≫ SSet.yonedaEquiv.symm ((Y.map b).app l y) ≫ _ =
      fst _ _ ≫ SSet.yonedaEquiv.symm y ≫ _
    rw [Category.assoc, Y.map_comp b, ← Category.assoc (SSet.yonedaEquiv.symm y)]
    congr 2
    exact (SSet.yonedaEquiv_symm_comp y (Y.map b)).symm

/-- The map of cobar constructions given by composing the prisms with a map of diagrams. -/
def map (F : Y ⟶ Z) : obj Y ⟶ obj Z where
  app j :=
    { app := fun l ↦ ↾fun y ↦
        ⟨fun m σ a ↦ y.app σ a ≫ F.app σ.right, fun m N σ a θ ↦ by
          dsimp only
          rw [← Category.assoc, y.app_restrict, Category.assoc, F.naturality, Category.assoc]⟩
      naturality := fun _ _ _ ↦
        ConcreteCategory.hom_ext _ _ fun _ ↦ Family.ext' fun _ _ _ ↦ Category.assoc _ _ _ }
  naturality j j' b := rfl

/-- The constant families are natural in the diagram. -/
theorem unit_map (F : Y ⟶ Z) : unit Y ≫ map F = F ≫ unit Z := by
  refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦
    Family.ext' fun m σ a ↦ ?_)
  change (fst _ _ ≫ SSet.yonedaEquiv.symm y ≫ Y.map _) ≫ F.app σ.right =
    fst _ _ ≫ SSet.yonedaEquiv.symm ((F.app j).app l y) ≫ Z.map _
  rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, Category.assoc, Category.assoc, F.naturality]

/-- The map of replacements carries constant families to constant families. -/
theorem map_unit_apply {Y Z : J ⥤ SSet.{u}} (F : Y ⟶ Z) (j : J) {l : SimplexCategoryᵒᵖ}
    (y : (Y.obj j).obj l) :
    ((map F).app j).app l (((unit Y).app j).app l y) = ((unit Z).app j).app l ((F.app j).app l y) := by
  have h := congrArg (fun G ↦ (G.app j).app l y) (unit_map F)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  exact h

theorem map_id (Y : J ⥤ SSet.{u}) : map (𝟙 Y) = 𝟙 (obj Y) :=
  NatTrans.ext (funext fun j ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦
    Family.ext' fun m σ a ↦ Category.comp_id _)

theorem map_comp {W : J ⥤ SSet.{u}} (F : Y ⟶ Z) (G : Z ⟶ W) : map (F ≫ G) = map F ≫ map G :=
  NatTrans.ext (funext fun j ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦
    Family.ext' fun m σ a ↦ (Category.assoc _ _ _).symm)

end Canon.InjectiveReplacement
