import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.ShapeValues

/-!
# The values over a simplex are those at its last object

The simplex of a chain of `A` contracts to its last vertex, and so do the values of a diagram of Kan
complexes over it: they are weakly equivalent to the value at the last object of the chain.

## Main definitions and results

* `SatakeTheory.AnimatedEquivalence.toLastValue s`: the map to the value at the last object.
* `SatakeTheory.AnimatedEquivalence.isWeakEquivalence_toLastValue`: it is a weak equivalence.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityCat

noncomputable section

namespace SatakeTheory.AnimatedEquivalence

/-- A simplex moved to the last vertex on the part marked `1`. -/
def moveLast {n d : SimplexCategory} (θ : d ⟶ n) (τ : d ⟶ ⦋1⦌) : d ⟶ n :=
  SimplexCategory.Hom.mk
    { toFun := fun i => if τ.toOrderHom i = 0 then θ.toOrderHom i else Fin.last n.len
      monotone' := fun i j h => by
        dsimp only
        have h' := τ.toOrderHom.monotone h
        split_ifs with h₁ h₂
        · exact θ.toOrderHom.monotone h
        · exact Fin.le_last _
        · rename_i h₂
          exact absurd (le_antisymm (h₂ ▸ h') (Fin.zero_le _)) h₁
        · exact le_rfl }

theorem le_moveLast {n d : SimplexCategory} (θ : d ⟶ n) (τ : d ⟶ ⦋1⦌) (i : Fin (d.len + 1)) :
    θ.toOrderHom i ≤ (moveLast θ τ).toOrderHom i := by
  change _ ≤ ite _ _ _
  split_ifs
  · exact le_rfl
  · exact Fin.le_last _

theorem comp_moveLast {n d d' : SimplexCategory} (φ : d' ⟶ d) (θ : d ⟶ n) (τ : d ⟶ ⦋1⦌) :
    φ ≫ moveLast θ τ = moveLast (φ ≫ θ) (φ ≫ τ) :=
  rfl

variable {A : Type} [Category.{u} A] {G : A ⥤ Kan.{u}}

/-- The simplex of a chain, as a shape. -/
abbrev chainShape {n : ℕ} (s : ComposableArrows A n) : Over (nerve A) :=
  Over.mk (SSet.yonedaEquiv.symm s : Δ[n] ⟶ nerve A)

theorem chainShape_hom_app {n : ℕ} (s : ComposableArrows A n) {d : SimplexCategoryᵒᵖ}
    (x : (Δ[n] : SSet.{u}).obj d) :
    (chainShape s).hom.app d x =
      (SSet.stdSimplex.objEquiv x).toOrderHom.monotone.functor ⋙ s :=
  rfl

variable {n : ℕ} (s : ComposableArrows A n)

/-- The first object of a simplex of a chain. -/
theorem obj_zero_eq {d : SimplexCategoryᵒᵖ} (z : (shapeValues G (chainShape s)).obj d) :
    (z.1.2.1 : ComposableArrows A d.unop.len).obj 0 =
      s.obj ((SSet.stdSimplex.objEquiv z.1.1).toOrderHom 0) :=
  congrArg (fun t : ComposableArrows A d.unop.len => t.obj 0) z.2

/-- Moving a simplex of a value along a chain and restricting it commute. -/
theorem map_chain_map {i j j' l : Fin (n + 1)} (h₁ : i ≤ j) (h₂ : j ≤ l) (h₃ : i ≤ j')
    (h₄ : j' ≤ l) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (g : (G.obj (s.obj i)).obj.obj d) :
    (G.map (s.map (homOfLE h₂))).hom.app d' ((G.map (s.map (homOfLE h₁))).hom.app d'
      ((G.obj (s.obj i)).obj.map θ g)) =
    (G.map (s.map (homOfLE h₄))).hom.app d' ((G.obj (s.obj j')).obj.map θ
      ((G.map (s.map (homOfLE h₃))).hom.app d g)) := by
  rw [← NatTrans.naturality_apply, map_map_app, map_map_app, ← s.map_comp, ← s.map_comp]
  rfl

theorem map_chain_refl {i : Fin (n + 1)} (h : i ≤ i) {d : SimplexCategoryᵒᵖ}
    (g : (G.obj (s.obj i)).obj.obj d) : (G.map (s.map (homOfLE h))).hom.app d g = g := by
  change (G.map (s.map (𝟙 i))).hom.app d g = g
  rw [s.map_id, G.map_id]
  rfl

/-- The values over the simplex of a chain, moved to its last object. -/
def toLastValue : shapeValues G (chainShape s) ⟶ (G.obj (s.obj (Fin.last n))).obj where
  app d := ↾fun z => (G.map (s.map (homOfLE (Fin.le_last _)))).hom.app d
    (castValue (obj_zero_eq s z) z.1.2.2)
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    obtain ⟨x, g, rfl⟩ := exists_eq_valueOver z
    refine (map_chain_map s _ _ (Fin.le_last _) le_rfl θ g).trans ?_
    exact map_chain_refl s _ _

theorem toLastValue_valueOver {d : SimplexCategoryᵒᵖ} (x : (Δ[n] : SSet.{u}).obj d)
    (g : (G.obj (s.obj ((SSet.stdSimplex.objEquiv x).toOrderHom 0))).obj.obj d) :
    (toLastValue (G := G) s).app d (valueOver (chainShape s) x g) =
      (G.map (s.map (homOfLE (Fin.le_last _)))).hom.app d g :=
  rfl

/-- The value at the last object of a chain, over its simplex. -/
def ofLastValue : (G.obj (s.obj (Fin.last n))).obj ⟶ shapeValues G (chainShape s) where
  app d := ↾fun g => valueOver (chainShape s)
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋n⦌ (Fin.last n))) g
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun g => ?_
    refine shapeValues_ext rfl ?_
    exact congrArg (Sigma.mk _) (map_chain_refl s (le_refl (Fin.last n)) _).symm

theorem ofLastValue_toLastValue : ofLastValue (G := G) s ≫ toLastValue s = 𝟙 _ :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun g =>
    map_chain_refl s (le_refl (Fin.last n)) g

/-- The contraction of the simplex of a chain to its last object, on the values. -/
def contractValues : shapeValues G (chainShape s) ⊗ Δ[1] ⟶ shapeValues G (chainShape s) where
  app d := ↾fun z => valueOver (chainShape s)
    (SSet.stdSimplex.objEquiv.symm (moveLast (SSet.stdSimplex.objEquiv z.1.1.1)
      (SSet.stdSimplex.objEquiv z.2)))
    ((G.map (s.map (homOfLE (le_moveLast _ _ 0)))).hom.app d
      (castValue (obj_zero_eq s z.1) z.1.1.2.2))
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨z, τ⟩ => ?_
    obtain ⟨x, g, rfl⟩ := exists_eq_valueOver z
    refine shapeValues_ext rfl ?_
    refine congrArg (Sigma.mk _) ?_
    exact map_chain_map s _ _ _ _ θ g

theorem valueOver_map_congr {d : SimplexCategoryᵒᵖ} {x x' : (Δ[n] : SSet.{u}).obj d} (h : x = x')
    {i : Fin (n + 1)} (hx : i ≤ (SSet.stdSimplex.objEquiv x).toOrderHom 0)
    (hx' : i ≤ (SSet.stdSimplex.objEquiv x').toOrderHom 0) (g : (G.obj (s.obj i)).obj.obj d) :
    valueOver (chainShape s) x ((G.map (s.map (homOfLE hx))).hom.app d g) =
      valueOver (chainShape s) x' ((G.map (s.map (homOfLE hx'))).hom.app d g) := by
  subst h
  rfl

theorem ι₀_contractValues : ι₀ ≫ contractValues (G := G) s = 𝟙 _ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  obtain ⟨x, g, rfl⟩ := exists_eq_valueOver z
  refine (valueOver_map_congr s (x' := x) ?_ _ le_rfl g).trans ?_
  · exact SSet.stdSimplex.ext _ _ fun _ => rfl
  · exact congrArg (valueOver (chainShape s) x) (map_chain_refl s _ g)

theorem ι₁_contractValues : ι₁ ≫ contractValues (G := G) s = toLastValue s ≫ ofLastValue s := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  obtain ⟨x, g, rfl⟩ := exists_eq_valueOver z
  refine valueOver_map_congr s ?_ _ _ g
  exact SSet.stdSimplex.ext _ _ fun _ => rfl

/-- The values over the simplex of a chain are weakly equivalent to the value at its last
object. -/
theorem isWeakEquivalence_toLastValue : HigherCat.IsWeakEquivalence (toLastValue (G := G) s) :=
  HigherCat.isWeakEquivalence_of_homotopyInverse _ (ofLastValue s)
    (HigherCat.HomotopyClass.mk_eq_of_homotopy
      { h := contractValues s
        h₀ := ι₀_contractValues s
        h₁ := ι₁_contractValues s
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          exact hx.elim }).symm
    (congrArg _ (ofLastValue_toLastValue s))

end SatakeTheory.AnimatedEquivalence

end
