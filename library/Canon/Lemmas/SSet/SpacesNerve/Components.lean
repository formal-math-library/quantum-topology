import Canon.Lemmas.InfinityCat.CoherentApexNerve
import Canon.Lemmas.InfinityCat.CoherentDiscrete
import Canon.Lemmas.InfinityCat.SiftedConnected
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject

/-!
# Connected components along the coherent nerve of simplicial sets

A simplex of the mapping object from `A` to `Y` sends all simplices over one component of `A`
to one component of `Y`; so an edge of the coherent nerve of simplicial sets gives a map of
connected components, and composition with an endomap that fixes the components met by a
simplex does not change the simplex.

## Main definitions and results

* `NerveComponents.image`: the component to which a simplex of a mapping object sends a vertex.
* `NerveComponents.collapse`: the endomap that sends one component to a vertex.
* `NerveComponents.sComp_collapse`: the simplices that miss the component are not changed.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet CoherentNerve

noncomputable section

namespace NerveComponents

variable {A Y Z : SSet.{u}}

/-- The component of a simplex. -/
def comp (Y : SSet.{u}) {d : SimplexCategoryᵒᵖ} (y : Y.obj d) : π₀ Y :=
  (InfinityCat.toConstπ₀ Y).app d y

/-- The component of a simplex is kept by the simplicial operators. -/
theorem comp_map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (y : Y.obj d) :
    comp Y (Y.map θ y) = comp Y y :=
  NatTrans.naturality_apply (InfinityCat.toConstπ₀ Y) θ y

/-- The component of a vertex. -/
theorem comp_vertex (y : Y _⦋0⦌) : comp Y y = π₀.mk y :=
  InfinityCat.toConstπ₀_app_zero Y y

/-- The component to which a simplex of the mapping object sends a vertex. -/
def image {d : SimplexCategoryᵒᵖ} (w : (sHom A Y).obj d) (a : A _⦋0⦌) : π₀ Y :=
  comp Y (w.app d (𝟙 d) (A.map (SimplexCategory.const d.unop ⦋0⦌ 0).op a))

/-- The component of a value of a simplex of the mapping object is the image of any vertex of
the argument. -/
theorem comp_app {d : SimplexCategoryᵒᵖ} (w : (sHom A Y).obj d) {e : SimplexCategoryᵒᵖ}
    (f : d ⟶ e) (a : A.obj e) (θ : e ⟶ op ⦋0⦌) :
    comp Y (w.app e f a) = image w (A.map θ a) := by
  have h1 : comp Y (w.app (op ⦋0⦌) (f ≫ θ) (A.map θ a)) = comp Y (w.app e f a) := by
    rw [← comp_map θ (w.app e f a)]
    exact congrArg (comp Y) (ConcreteCategory.congr_hom (w.naturality θ f) a)
  have h2 : image w (A.map θ a) = comp Y (w.app (op ⦋0⦌) (f ≫ θ) (A.map θ a)) := by
    unfold image
    rw [← comp_map (f ≫ θ) (w.app d (𝟙 d) _)]
    refine congrArg (comp Y)
      ((ConcreteCategory.congr_hom (w.naturality (f ≫ θ) (𝟙 d)) _).symm.trans ?_)
    have e1 : A.map (f ≫ θ) (A.map (SimplexCategory.const d.unop ⦋0⦌ 0).op (A.map θ a)) =
        A.map θ a := by
      rw [← Functor.map_comp_apply (f := (SimplexCategory.const d.unop ⦋0⦌ 0).op),
        show (SimplexCategory.const d.unop ⦋0⦌ 0).op ≫ (f ≫ θ) = 𝟙 _ from
          Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _),
        Functor.map_id_apply]
    have e2 : (𝟙 d ≫ (f ≫ θ)) = f ≫ θ := Category.id_comp _
    change w.app _ (𝟙 d ≫ (f ≫ θ)) (A.map (f ≫ θ) _) = _
    rw [e1, e2]
  exact (h2.trans h1).symm

/-- The image is kept by the simplicial operators of the mapping object. -/
theorem image_map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (w : (sHom A Y).obj d)
    (a : A _⦋0⦌) : image ((sHom A Y).map θ w) a = image w a := by
  change comp Y (w.app d' (θ ≫ 𝟙 d') _) = _
  refine (comp_app w (θ ≫ 𝟙 d') _ (SimplexCategory.const ⦋0⦌ d'.unop 0).op).trans ?_
  rw [← Functor.map_comp_apply, show (SimplexCategory.const d'.unop ⦋0⦌ 0).op ≫
      (SimplexCategory.const ⦋0⦌ d'.unop 0).op = 𝟙 _ from
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _), Functor.map_id_apply]

/-- Vertices in one component are sent to one component. -/
theorem image_edge {d : SimplexCategoryᵒᵖ} (w : (sHom A Y).obj d) {a a' : A _⦋0⦌}
    (ε : Edge a a') : image w a = image w a' := by
  let w₁ := (sHom A Y).map ((SimplexCategory.const ⦋0⦌ d.unop 0).op ≫
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) w
  have h := fun i : Fin 2 => comp_app w₁ (𝟙 (op ⦋1⦌)) ε.edge (SimplexCategory.δ i).op
  have hh := (h 1).symm.trans (h 0)
  rw [image_map, image_map] at hh
  have e1 : A.map (SimplexCategory.δ 1).op ε.edge = a := ε.src_eq
  have e0 : A.map (SimplexCategory.δ 0).op ε.edge = a' := ε.tgt_eq
  rwa [e1, e0] at hh

/-- The components met by a simplex of a mapping object out of a simplicial set with finitely
many components are finitely many. -/
theorem finite_range_image {d : SimplexCategoryᵒᵖ} (w : (sHom A Y).obj d)
    [Finite (π₀ A)] : (Set.range (image w)).Finite := by
  refine Set.Finite.subset (Set.finite_range
    (π₀.lift (fun a => image w a) fun _ _ ε => image_edge w ε)) ?_
  rintro _ ⟨a, rfl⟩
  exact ⟨π₀.mk a, rfl⟩

open scoped Classical in
/-- The endomap that sends the simplices of a component to a vertex. -/
def collapse (Y : SSet.{u}) (c : π₀ Y) (y : Y _⦋0⦌) : Y ⟶ Y where
  app d := ↾fun z => if comp Y z = c then Y.map (SimplexCategory.const d.unop ⦋0⦌ 0).op y else z
  naturality d d' θ := by
    ext z
    change (if comp Y (Y.map θ z) = c then _ else Y.map θ z) = Y.map θ (ite _ _ _)
    rw [comp_map]
    split_ifs
    · rw [← Functor.map_comp_apply]
      exact congrArg (fun φ => Y.map φ y)
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
    · rfl

/-- The collapse keeps the simplices of the other components. -/
theorem collapse_of_ne {c : π₀ Y} {y : Y _⦋0⦌} {d : SimplexCategoryᵒᵖ} (z : Y.obj d)
    (h : comp Y z ≠ c) : (collapse Y c y).app d z = z :=
  if_neg h

/-- The collapse sends a vertex of the component to the chosen vertex. -/
theorem collapse_of_eq {c : π₀ Y} {y z : Y _⦋0⦌} (h : comp Y z = c) :
    (collapse Y c y).app (op ⦋0⦌) z = y := by
  refine (if_pos h).trans ?_
  rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 _ from
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _), Functor.map_id_apply]

/-- Composition with a collapse does not change a simplex that misses the component. -/
theorem sComp_collapse {c : π₀ Y} {y : Y _⦋0⦌} {d : SimplexCategoryᵒᵖ}
    (w : (sHom A Y).obj d) (h : ∀ a, image w a ≠ c) :
    sComp w (constSimplex (collapse Y c y) d) = w := by
  refine Functor.functorHom_ext fun e f => ?_
  ext a
  change (collapse Y c y).app e (w.app e f a) = w.app e f a
  refine collapse_of_ne _ ?_
  rw [comp_app w f a (SimplexCategory.const ⦋0⦌ e.unop 0).op]
  exact h _

end NerveComponents

end
