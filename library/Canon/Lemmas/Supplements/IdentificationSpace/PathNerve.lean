import Canon.Lemmas.Supplements.IdentificationSpace.Cocones
import Canon.Lemmas.Supplements.IdentificationSpace.Extension
import Canon.Lemmas.Supplements.IdentificationSpace.ExtraVertex
import Canon.Lemmas.Supplements.IdentificationSpace.PathCocones

/-!
# The space of homotopy coherent simplices

The homotopy coherent simplices of a category with path objects and resolutions form a simplicial
set that is weakly equivalent to the nerve of the category.

## Main results

* `Supplements.IdentificationSpace.areEquivalent_pathSimplices`
-/

universe u

open CategoryTheory HigherCat FurtherProofs.MultifusionClassification

namespace Supplements.IdentificationSpace

variable {W : Type u} [SmallCategory W] (D : PathData W)

/-- The homotopy coherent simplices on all ordered sets. -/
def pathSimplices : OrderSimplices.{u} where
  obj I _ := PathSimplex D I
  map f σ := σ.pullback f
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The homotopy coherent simplices with a cocone to an object. -/
def pathCocones (Z : W) : OrderSimplices.{u} where
  obj I _ := Σ σ : PathSimplex D I, PathCocone σ Z
  map f x := ⟨x.1.pullback f, x.2.pullback f⟩
  map_id _ := rfl
  map_comp _ _ _ := rfl

variable {D}

/-- Simplices with cocones that have equal parts are equal. -/
theorem pathCocones_ext {I : Type} [Preorder I] {Z : W}
    {x y : Σ σ : PathSimplex D I, PathCocone σ Z} (h : x.1.obj = y.1.obj)
    (h₁ : ∀ {i j : I} (p : i ≤ j), HEq (x.1.hom p) (y.1.hom p))
    (h₂ : ∀ {i j l : I} (p : i ≤ j) (q : j ≤ l), HEq (x.1.path p q) (y.1.path p q))
    (h₃ : ∀ {i j l m : I} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m),
      HEq (x.1.square p q r) (y.1.square p q r))
    (h₄ : ∀ i, HEq (x.2.hom i) (y.2.hom i))
    (h₅ : ∀ {i j : I} (p : i ≤ j), HEq (x.2.path p) (y.2.path p))
    (h₆ : ∀ {i j l : I} (p : i ≤ j) (q : j ≤ l), HEq (x.2.square p q) (y.2.square p q)) :
    x = y := by
  obtain ⟨σ, c⟩ := x
  obtain ⟨τ, d⟩ := y
  obtain rfl : σ = τ := PathSimplex.ext' h h₁ h₂ h₃
  exact congrArg _ (PathCocone.ext' (fun i => eq_of_heq (h₄ i)) (fun p => eq_of_heq (h₅ p))
    fun p q => eq_of_heq (h₆ p q))

/-- A simplex with a cocone, extended by the end of the cocone. -/
noncomputable def extendPair {I : Type} [Preorder I] {Z : W} (x : (pathCocones D Z).obj I) :
    (pathCocones D Z).obj (Join I Unit) :=
  ⟨x.2.extend, x.2.extendCocone⟩

theorem extendPair_map {I J : Type} [Preorder I] [Preorder J] {Z : W} (f : J →o I)
    (x : (pathCocones D Z).obj I) : (pathCocones D Z).map (Join.map f OrderHom.id) (extendPair x) =
      extendPair ((pathCocones D Z).map f x) := by
  refine pathCocones_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · funext i
    cases i <;> rfl
  · rintro (_ | _) (_ | _) p <;> first | rfl | exact p.elim
  · rintro (_ | _) (_ | _) (_ | _) p q <;> first | rfl | exact p.elim | exact q.elim
  · rintro (_ | _) (_ | _) (_ | _) (_ | _) p q r <;>
      first | rfl | exact p.elim | exact q.elim | exact r.elim
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) (_ | _) p <;> first | rfl | exact p.elim
  · rintro (_ | _) (_ | _) (_ | _) p q <;> first | rfl | exact p.elim | exact q.elim

/-- The simplex without vertices, with its cocone. -/
def emptyPair (Z : W) : (pathCocones D Z).obj Empty where
  fst :=
    { obj := nofun
      hom := nofun
      path := nofun
      path_src := nofun
      path_tgt := nofun
      square := nofun
      square_src := nofun
      square_tgt := nofun
      square_map_src := nofun
      square_map_tgt := nofun
      cube := nofun
      hom_refl := nofun
      path_refl_left := nofun
      path_refl_right := nofun
      square_refl_left := nofun
      square_refl_right := nofun }
  snd :=
    { hom := nofun
      path := nofun
      path_src := nofun
      path_tgt := nofun
      square := nofun
      square_src := nofun
      square_tgt := nofun
      square_map_src := nofun
      square_map_tgt := nofun
      cube := nofun
      path_refl := nofun
      square_refl := nofun }

/-- The simplices with a cocone to a given object form a contractible simplicial set. -/
theorem isWeakEquivalence_toUnit_pathCocones (Z : W) :
    IsWeakEquivalence (CartesianMonoidalCategory.toUnit (pathCocones D Z).toSSet) :=
  isWeakEquivalence_toUnit_of_extraVertex _ extendPair
    ((pathCocones D Z).map Join.backHom (extendPair (emptyPair Z))) extendPair_map
    (fun _ => rfl) fun _ => rfl

variable (D) in
/-- The simplices with a cocone, carried along by the morphisms. -/
def coconeFunctor : W ⥤ SSet.{u} where
  obj Z := (pathCocones D Z).toSSet
  map g := { app := fun _ => ↾fun x => ⟨x.1, x.2.map g⟩ }
  map_id Z := by
    ext n x
    exact congrArg (Sigma.mk x.1) x.2.map_id
  map_comp g g' := by
    ext n x
    exact congrArg (Sigma.mk x.1) (x.2.map_comp g g')

variable (D) in
/-- The simplex of a cocone. -/
def coconeBase : coconeFunctor D ⟶ (Functor.const W).obj (pathSimplices D).toSSet where
  app Z := { app := fun _ => ↾fun x => x.1 }

/-- The cocone to the last vertex of a simplex. -/
def lastCocones (n : SimplexCategoryᵒᵖ) (σ : (pathSimplices D).toSSet.obj n) :
    Cocones (coconeFunctor D) n :=
  ⟨D.Q (σ.obj (Fin.last _)), ⟨σ, σ.lastCocone Fin.le_last⟩⟩

/-- The cocones of paths. -/
noncomputable def pathsFunctor (n : SimplexCategoryᵒᵖ) :
    Cocones (coconeFunctor D) n ⥤ Cocones (coconeFunctor D) n where
  obj x := ⟨D.P.obj x.1, ⟨x.2.1, x.2.2.toPaths Fin.le_last⟩⟩
  map {x y} g := ⟨D.P.map g.1, (congrArg (Sigma.mk x.2.1) (x.2.2.toPaths_map Fin.le_last g.1)).trans
    (congrArg (fun z : (pathCocones D y.1).obj _ =>
      (⟨z.1, z.2.toPaths Fin.le_last⟩ : (pathCocones D (D.P.obj y.1)).obj _)) g.2)⟩
  map_id _ := Subtype.ext (D.P.map_id _)
  map_comp _ _ := Subtype.ext (D.P.map_comp _ _)

/-- The cocones that factor through the last vertex. -/
def factorsFunctor (n : SimplexCategoryᵒᵖ) :
    Cocones (coconeFunctor D) n ⥤ Cocones (coconeFunctor D) n where
  obj x := ⟨x.1, ⟨x.2.1, (x.2.1.lastCocone Fin.le_last).map (x.2.2.hom (Fin.last _))⟩⟩
  map {x y} g := ⟨g.1, (congrArg (Sigma.mk x.2.1) (PathCocone.map_comp
    (x.2.1.lastCocone Fin.le_last) (x.2.2.hom (Fin.last _)) g.1).symm).trans
      (congrArg (fun z : (pathCocones D y.1).obj _ => (⟨z.1, (z.1.lastCocone Fin.le_last).map
        (z.2.hom (Fin.last _))⟩ : (pathCocones D y.1).obj _)) g.2)⟩

theorem eqToHom_hom {I : Type} [Preorder I] {Z : W} {x y : (pathCocones D Z).obj I} (h : x = y)
    (i : I) (h' : D.Q (x.1.obj i) = D.Q (y.1.obj i)) : eqToHom h' ≫ y.2.hom i = x.2.hom i := by
  subst h
  exact Category.id_comp _

/-- The cocones of a simplex form a contractible category. -/
theorem zigzag_cocones (n : SimplexCategoryᵒᵖ) :
    Zigzag (coconeProj (coconeBase D) n ⋙ Discrete.functor (lastCocones n)) (𝟭 _) := by
  let a : pathsFunctor n ⟶ 𝟭 (Cocones (coconeFunctor D) n) :=
    { app := fun x => ⟨D.tgt x.1, congrArg (Sigma.mk x.2.1) (x.2.2.toPaths_tgt Fin.le_last)⟩
      naturality := fun x y g => Subtype.ext (D.map_tgt g.1) }
  let b : pathsFunctor n ⟶ factorsFunctor (D := D) n :=
    { app := fun x => ⟨D.src x.1, congrArg (Sigma.mk x.2.1) (x.2.2.toPaths_src Fin.le_last)⟩
      naturality := fun x y g => Subtype.ext (D.map_src g.1) }
  let c : coconeProj (coconeBase D) n ⋙ Discrete.functor (lastCocones n) ⟶ factorsFunctor n :=
    { app := fun x => ⟨x.2.2.hom (Fin.last _), rfl⟩
      naturality := fun x y g => Subtype.ext (by
        refine (congrArg (· ≫ y.2.2.hom (Fin.last _))
          (eqToHom_map (CategoryOfElements.π _) (congrArg (lastCocones n)
            (coconeSimplex_eq (coconeBase D) g)))).trans ?_
        exact eqToHom_hom g.2 (Fin.last _) _) }
  exact ((Zigzag.of_hom c).trans (Zigzag.of_inv b)).trans (Zigzag.of_hom a)

/-- The homotopy coherent simplices form a space equivalent to the nerve. -/
theorem areEquivalent_pathSimplices : AreEquivalent (pathSimplices D).toSSet (nerve W) :=
  areEquivalent_of_cocones (coconeBase D) isWeakEquivalence_toUnit_pathCocones lastCocones
    (fun _ _ => rfl) zigzag_cocones

end Supplements.IdentificationSpace
