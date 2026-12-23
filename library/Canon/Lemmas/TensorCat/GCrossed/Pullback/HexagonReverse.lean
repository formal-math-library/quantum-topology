/-
The hexagon of the pulled back crossed braiding with a tensor product in the first argument.
-/
import Canon.Lemmas.TensorCat.GCrossed.Pullback.Defs

/-!
# The pulled back crossed braiding of a tensor product in the first argument

Let `e : C₀ ≌ D` be an equivalence with `e.functor` monoidal and let `S` be a braided
`G`-crossed structure on `D`.  The crossed braiding pulled back to `C₀`
(`TensorCat.BraidedGCrossed.pullbackBraiding`) satisfies the hexagon identity for a tensor
product `X ⊗ Y` of homogeneous objects in the first argument, with the isomorphisms `γ_{g,h}`
of the pulled back action (`TensorCat.GroupAction.pullbackγ`).

The proof applies the faithful functor `e.functor`: the images of the pulled back braidings are
the crossed braidings of `S` between the comparison isomorphisms of `e.functor` and the counit
of `e`; these are moved to the two ends by the naturality of the crossed braiding of `S`, and
what remains is the hexagon identity of `S` at the images.

* `TensorCat.GroupAction.pullbackγ_inv_app`: the components of the inverse of `γ_{g,h}` of the
  pulled back action.
* `TensorCat.BraidedGCrossed.pullbackBraiding_hexagon_reverse`: the hexagon identity.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v₀ u₀ v u

namespace TensorCat

section Action

variable {G : Type w'} [Group G]
  {C₀ : Type u₀} [Category.{v₀} C₀]
  {D : Type u} [Category.{v} D] [MonoidalCategory D]
  (e : C₀ ≌ D) (A : GroupAction G D)

/-- The component of the inverse of `γ_{g,h}` of the pulled back action. -/
theorem GroupAction.pullbackγ_inv_app (g h : G) (X : C₀) :
    (GroupAction.pullbackγ e A g h).inv.app X =
      e.inverse.map ((A.γ g h).inv.app (e.functor.obj X) ≫
        (A.F g).map (e.counitInv.app ((A.F h).obj (e.functor.obj X)))) := by
  rw [← cancel_epi ((GroupAction.pullbackγ e A g h).hom.app X), Iso.hom_inv_id_app,
    GroupAction.pullbackγ_hom_app, ← Functor.map_comp]
  simp [← Functor.map_comp]

end Action

section Braiding

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C₀ : Type u₀} [Category.{v₀} C₀] [MonoidalCategory C₀]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  (e : C₀ ≌ D) [e.functor.Monoidal] (S : BraidedGCrossed k G D)

/-- The pulled back crossed braiding with a tensor product in the first argument. -/
theorem BraidedGCrossed.pullbackBraiding_hexagon_reverse (g h : G) (X Y : C₀)
    (hX : S.grading.component g (e.functor.obj X))
    (hY : S.grading.component h (e.functor.obj Y))
    (hXY : S.grading.component (g * h) (e.functor.obj (X ⊗ Y))) (Z : C₀) :
    (α_ X Y Z).inv ≫ (BraidedGCrossed.pullbackBraiding e S (g * h) (X ⊗ Y) hXY Z).hom ≫
        (GroupAction.pullbackγ e S.action g h).inv.app Z ▷ (X ⊗ Y) ≫
        (α_ ((e.functor ⋙ S.action.F g ⋙ e.inverse).obj
          ((e.functor ⋙ S.action.F h ⋙ e.inverse).obj Z)) X Y).inv =
      X ◁ (BraidedGCrossed.pullbackBraiding e S h Y hY Z).hom ≫
        (α_ X ((e.functor ⋙ S.action.F h ⋙ e.inverse).obj Z) Y).inv ≫
        (BraidedGCrossed.pullbackBraiding e S g X hX
          ((e.functor ⋙ S.action.F h ⋙ e.inverse).obj Z)).hom ▷ Y := by
  -- the counit of `e` and its inverse cancel under a whiskering
  have hε : ∀ (A T : D), e.counitInv.app A ▷ T ≫ e.counit.app A ▷ T = 𝟙 _ := fun A T => by
    rw [← comp_whiskerRight]
    simp
  -- the crossed braiding of `F (X ⊗ Y)` is the crossed braiding of `F X ⊗ F Y`
  have nat := S.braiding_naturality_left (g * h) (S.grading.tensor_mem hX hY) hXY
    (μ e.functor X Y) (e.functor.obj Z)
  -- the crossed braiding with `F (F⁻¹ (T_h (F Z)))` is the crossed braiding with `T_h (F Z)`
  have natR := S.braiding_naturality_right g (e.functor.obj X) hX
    (e.counitInv.app ((S.action.F h).obj (e.functor.obj Z)))
  have key := S.hexagon_reverse g h (e.functor.obj X) (e.functor.obj Y) hX hY (e.functor.obj Z)
  apply e.functor.map_injective
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    BraidedGCrossed.map_pullbackBraiding_hom, GroupAction.pullbackγ_inv_app,
    Equivalence.fun_inv_map, Category.assoc, Functor.comp_obj,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.μ_δ_assoc,
    Functor.Monoidal.whiskerRight_μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc,
    comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  dsimp only [Functor.id_obj, Functor.comp_obj] at hε nat natR key ⊢
  rw [reassoc_of% hε, reassoc_of% hε, reassoc_of% nat, whisker_exchange_assoc,
    whisker_exchange_assoc, whisker_exchange_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc,
    associator_inv_naturality_left_assoc, associator_inv_naturality_left_assoc,
    reassoc_of% key, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← natR,
    comp_whiskerRight, Category.assoc]

end Braiding

end TensorCat
