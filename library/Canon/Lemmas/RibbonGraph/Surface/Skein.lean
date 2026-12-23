/-
The category of ribbon diagrams and the skein category of an oriented surface, after Cooke,
Excision of skein categories and factorisation homology, Definitions 1.5 and 1.9: their
relations, and the functors out of them.
-/
import Canon.RibbonGraph.Skein
import Canon.Lemmas.RibbonGraph.Surface.Category
import Canon.Lemmas.RibbonGraph.Surface.FreeLift

/-!
# Relations and functors of the skein category

The category `RibbonGraphB.SurfaceRibbonCat` of ribbon diagrams over a surface is presented by
the diagrams and three relations, and the skein category `RibbonGraphB.SkeinCat` is its quotient
by the cube relation. This file proves the relations between the morphisms of diagrams in both
categories, and builds the linear functors out of them from their values on diagrams.

## Main definitions

* `RibbonGraphB.SurfaceRibbonCat.lift`: the linear functor out of the category of ribbon diagrams
  with given values on the diagrams, when these values satisfy the three relations of that
  category.
* `RibbonGraphB.SkeinCat.descend`: the functor out of the skein category induced by a linear
  functor out of the category of ribbon diagrams that respects the cube relation.
* `RibbonGraphB.SkeinCat.lift`: the linear functor out of the skein category with given values on
  the diagrams, when these values satisfy the four relations of the skein category.
* `RibbonGraphB.SkeinCat.inclusion`: the functor between skein categories that an inclusion of
  open subsets of a surface induces.

## Main statements

* `RibbonGraphB.SurfaceRibbonCat.toHom_eq_of_isomorphic`,
  `RibbonGraphB.SurfaceRibbonCat.toHom_comp_toHom`, `RibbonGraphB.SurfaceRibbonCat.toHom_eq_id`:
  the three relations of the category of ribbon diagrams.
* `RibbonGraphB.SurfaceRibbonCat.hom_induction`: every morphism of the category of ribbon
  diagrams is a linear combination of composites of morphisms of diagrams.
* `RibbonGraphB.SkeinCat.proj_map_eq_zero_iff`: a morphism of the category of ribbon diagrams is
  zero in the skein category exactly when it lies in `RibbonGraphB.skeinIdeal`.
* `RibbonGraphB.SkeinCat.homMk_eq_of_isomorphic`, `RibbonGraphB.SkeinCat.homMk_comp_homMk`,
  `RibbonGraphB.SkeinCat.homMk_eq_id`, `RibbonGraphB.SkeinCat.sum_smul_homMk_eq_zero`: the four
  relations of the skein category.
* `RibbonGraphB.SkeinCat.hom_induction`: every morphism of the skein category is a linear
  combination of composites of morphisms of diagrams.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-! ### The category of ribbon diagrams -/

namespace SurfaceRibbonCat

section Relations

variable (k : Type w) [CommRing k] {U : Opens M} {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- Isomorphic diagrams give the same morphism of the category of ribbon diagrams. -/
theorem toHom_eq_of_isomorphic {T T' : SurfaceDiagram U X Y} (h : T.Isomorphic T') :
    T.toHom k = T'.toHom k :=
  congrArg (Free.embedding k (surfaceSystem U C).Presented).map
    (StackSystem.homMk_eq_of_iso (S := surfaceSystem U C) h)

/-- In the category of ribbon diagrams the composite of the morphisms of two diagrams is the
morphism of each of their stacks, the first diagram below the second. -/
theorem toHom_comp_toHom {F : SurfaceDiagram U X Y} {G : SurfaceDiagram U Y Z}
    {H : SurfaceDiagram U X Z} (h : F.IsStack G H) : F.toHom k ≫ G.toHom k = H.toHom k :=
  ((Free.embedding k (surfaceSystem U C).Presented).map_comp _ _).symm.trans
    (congrArg (Free.embedding k (surfaceSystem U C).Presented).map
      (StackSystem.homMk_comp_homMk (S := surfaceSystem U C) h))

/-- In the category of ribbon diagrams a diagram of vertical ribbons over a boundary gives the
identity of that object. -/
theorem toHom_eq_id {E : SurfaceDiagram U X X} (h : E.IsVertical) :
    E.toHom k = 𝟙 (SurfaceRibbonCat.of k X) :=
  (congrArg (Free.embedding k (surfaceSystem U C).Presented).map
    (StackSystem.homMk_eq_id (S := surfaceSystem U C) h)).trans
    ((Free.embedding k (surfaceSystem U C).Presented).map_id _)

/-- Over every oriented surface, the diagram of one vertical ribbon over a framed point, of any
colour and direction, is the identity of the object with that single point in the category of
ribbon diagrams. -/
theorem toHom_vertical (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) (hξ : ξ.proj ∈ U) (hv : ξ.snd ≠ 0)
    (V : C) (d : Bool) :
    (SurfaceDiagram.vertical U ξ hξ hv V d).toHom k =
      𝟙 (SurfaceRibbonCat.of k (SurfaceBoundary.single U ξ hξ hv V d)) :=
  toHom_eq_id k (SurfaceDiagram.isVertical_vertical U ξ hξ hv V d)

/-- The objects of the category of ribbon diagrams over a surface are the boundaries over the
surface. -/
theorem of_bijective :
    Function.Bijective (SurfaceRibbonCat.of k (U := U) (C := C)) :=
  (StackSystem.obj_bijective (S := surfaceSystem U C))

set_option backward.isDefEq.respectTransparency false in
/-- Every morphism of the category of ribbon diagrams is a linear combination of composites of
morphisms of diagrams: a property of morphisms holds for all of them if it holds for the
identities and for zero, and is kept by composing with the morphism of a diagram, by sums and by
multiples. -/
theorem hom_induction {motive : ∀ {P Q : SurfaceRibbonCat k U C}, (P ⟶ Q) → Prop}
    (id : ∀ P : SurfaceRibbonCat k U C, motive (𝟙 P))
    (comp_toHom : ∀ {P : SurfaceRibbonCat k U C} {B Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
      (g : P ⟶ SurfaceRibbonCat.of k B) (T : SurfaceDiagram U B Y), motive g →
        motive (g ≫ T.toHom k))
    (zero : ∀ P Q : SurfaceRibbonCat k U C, motive (0 : P ⟶ Q))
    (add : ∀ {P Q : SurfaceRibbonCat k U C} (f g : P ⟶ Q), motive f → motive g →
      motive (f + g))
    (smul : ∀ {P Q : SurfaceRibbonCat k U C} (a : k) (f : P ⟶ Q), motive f → motive (a • f))
    {P Q : SurfaceRibbonCat k U C} (f : P ⟶ Q) : motive f := by
  have key : ∀ {A B : Paths (surfaceSystem U C).Gen} (p : A ⟶ B),
      motive ((Free.embedding k (surfaceSystem U C).Presented).map
        ((CategoryTheory.Quotient.functor (surfaceSystem U C).Rel).map p)) := by
    intro A B p
    induction p using Paths.induction with
    | id =>
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      exact id _
    | comp p q ih =>
      rw [Functor.map_comp, Functor.map_comp]
      exact comp_toHom _ q ih
  induction f using Finsupp.induction_linear with
  | zero => exact zero P Q
  | add f g hf hg => exact add _ _ hf hg
  | single p r =>
    obtain ⟨p', rfl⟩ := (CategoryTheory.Quotient.functor (surfaceSystem U C).Rel).map_surjective p
    have e : (Finsupp.single ((CategoryTheory.Quotient.functor (surfaceSystem U C).Rel).map p') r :
        P ⟶ Q) = r • (Free.embedding k (surfaceSystem U C).Presented).map
          ((CategoryTheory.Quotient.functor (surfaceSystem U C).Rel).map p') := by
      change _ = r • Finsupp.single _ (1 : k)
      rw [Finsupp.smul_single_one]
    rw [e]
    exact smul r _ (key p')

end Relations

section Lift

variable (k : Type w) [CommRing k] {U : Opens M} {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟]
  [Linear k 𝒟] (o : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C → 𝒟)
  (c : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}, SurfaceDiagram U X Y → (o X ⟶ o Y))
  (h_iso : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {T T' : SurfaceDiagram U X Y},
    T.Isomorphic T' → c T = c T')
  (h_stack : ∀ {X B Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {F : SurfaceDiagram U X B}
    {G : SurfaceDiagram U B Y} {H : SurfaceDiagram U X Y}, F.IsStack G H → c F ≫ c G = c H)
  (h_vert : ∀ {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {E : SurfaceDiagram U X X},
    E.IsVertical → c E = 𝟙 (o X))

/-- The linear functor out of the category of ribbon diagrams over the surface `U` that sends a
boundary `X` to the object `o X` and the morphism of a diagram `T` to the morphism `c T`, for
values `c` that satisfy the three relations of the category: isomorphic diagrams have the same
value, the composite of the values of two diagrams is the value of each of their stacks, and a
diagram of vertical ribbons has an identity as its value. -/
def lift : SurfaceRibbonCat k U C ⥤ 𝒟 :=
  freeLift k (StackSystem.lift (S := surfaceSystem U C) o c h_iso h_stack h_vert)

instance lift_additive : (lift k o c h_iso h_stack h_vert).Additive :=
  freeLift_additive k (StackSystem.lift (S := surfaceSystem U C) o c h_iso h_stack h_vert)

instance lift_linear : (lift k o c h_iso h_stack h_vert).Linear k :=
  freeLift_linear k (StackSystem.lift (S := surfaceSystem U C) o c h_iso h_stack h_vert)

/-- The functor with given values on diagrams sends a boundary to its given object. -/
theorem lift_obj (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    (lift k o c h_iso h_stack h_vert).obj (SurfaceRibbonCat.of k X) = o X :=
  rfl

/-- The functor with given values on diagrams sends the morphism of a diagram to its value. -/
theorem lift_map_toHom {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U X Y) :
    (lift k o c h_iso h_stack h_vert).map (T.toHom k) = c T :=
  (freeLift_map_embedding k _ _).trans
    (StackSystem.lift_map_homMk (S := surfaceSystem U C) o c h_iso h_stack h_vert T)

end Lift

end SurfaceRibbonCat

/-! ### The relations of the skein category -/

namespace SkeinCat

section Relations

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  (θ : 𝟭 C ≅ 𝟭 C) {U : Opens M} {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- A morphism of the category of ribbon diagrams is zero in the skein category exactly when it
is a linear combination of composites of relators with arbitrary morphisms. -/
theorem proj_map_eq_zero_iff {P Q : SurfaceRibbonCat k U C} (f : P ⟶ Q) :
    (proj k θ U).map f = 0 ↔ f ∈ skeinIdeal k θ U P Q := by
  have h0 : (proj k θ U).map (0 : P ⟶ Q) = 0 := Functor.map_zero _ _ _
  rw [← h0]
  refine (CategoryTheory.Quotient.functor_map_eq_iff (skeinRel k θ U) f 0).trans ?_
  unfold skeinRel
  rw [sub_zero]

/-- Two morphisms of the category of ribbon diagrams are equal in the skein category exactly
when their difference is a linear combination of composites of relators with arbitrary
morphisms. -/
theorem proj_map_eq_iff {P Q : SurfaceRibbonCat k U C} (f g : P ⟶ Q) :
    (proj k θ U).map f = (proj k θ U).map g ↔ f - g ∈ skeinIdeal k θ U P Q :=
  CategoryTheory.Quotient.functor_map_eq_iff (skeinRel k θ U) f g

/-- A relator is zero in the skein category. -/
theorem proj_map_relator
    (r : Σ X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C,
      (SurfaceRibbonCat.of k X ⟶ SurfaceRibbonCat.of k Y))
    (hr : r ∈ skeinRelators k θ U) : (proj k θ U).map r.2.2 = 0 :=
  (proj_map_eq_zero_iff k θ r.2.2).2
    (Submodule.subset_span ⟨r, hr, 𝟙 _, 𝟙 _, by rw [Category.id_comp, Category.comp_id]⟩)

/-- Isomorphic diagrams give the same morphism of the skein category. -/
theorem homMk_eq_of_isomorphic {T T' : SurfaceDiagram U X Y} (h : T.Isomorphic T') :
    homMk k θ T = homMk k θ T' :=
  congrArg (proj k θ U).map (SurfaceRibbonCat.toHom_eq_of_isomorphic k h)

/-- The composite of the morphisms of two diagrams is the morphism of each of their stacks, the
first diagram below the second. -/
theorem homMk_comp_homMk {F : SurfaceDiagram U X Y} {G : SurfaceDiagram U Y Z}
    {H : SurfaceDiagram U X Z} (h : F.IsStack G H) :
    homMk k θ F ≫ homMk k θ G = homMk k θ H :=
  ((proj k θ U).map_comp _ _).symm.trans
    (congrArg (proj k θ U).map (SurfaceRibbonCat.toHom_comp_toHom k h))

/-- A diagram of vertical ribbons over a boundary gives the identity of that object. -/
theorem homMk_eq_id {E : SurfaceDiagram U X X} (h : E.IsVertical) :
    homMk k θ E = 𝟙 (obj k θ X) :=
  (congrArg (proj k θ U).map (SurfaceRibbonCat.toHom_eq_id k h)).trans
    ((proj k θ U).map_id _)

/-- The skein relation: a linear combination of diagrams that vanishes in a cube is zero in the
skein category. -/
theorem sum_smul_homMk_eq_zero {n : ℕ} (c : Fin n → k) (T : Fin n → SurfaceDiagram U X Y)
    (h : SurfaceDiagram.IsCubeRelation k θ c T) : ∑ i, c i • homMk k θ (T i) = 0 := by
  have e := proj_map_relator k θ ⟨X, Y, ∑ i, c i • (T i).toHom k⟩ ⟨X, Y, n, c, T, h, rfl⟩
  rw [Functor.map_sum] at e
  simp only [Functor.map_smul] at e
  exact e

/-- Over every oriented surface, the diagram of one vertical ribbon over a framed point, of any
colour and direction, is the identity of the object with that single point. -/
theorem homMk_vertical (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) (hξ : ξ.proj ∈ U) (hv : ξ.snd ≠ 0)
    (V : C) (d : Bool) :
    homMk k θ (SurfaceDiagram.vertical U ξ hξ hv V d) =
      𝟙 (obj k θ (SurfaceBoundary.single U ξ hξ hv V d)) :=
  homMk_eq_id k θ (SurfaceDiagram.isVertical_vertical U ξ hξ hv V d)

/-- The functor from the category of ribbon diagrams to the skein category is bijective on
objects. -/
theorem proj_obj_bijective : Function.Bijective (proj k θ U (C := C)).obj :=
  ⟨fun _ _ h => congrArg (fun P : SkeinCat k θ U => (P.as : SurfaceRibbonCat k U C)) h,
    fun P => ⟨P.as, rfl⟩⟩

/-- The objects of the skein category are the boundaries over the surface. -/
theorem obj_bijective : Function.Bijective (obj k θ (U := U) (C := C)) :=
  (proj_obj_bijective k θ).comp (SurfaceRibbonCat.of_bijective k)

/-- Every morphism of the skein category is the class of a morphism of the category of ribbon
diagrams. -/
theorem proj_map_surjective (P Q : SurfaceRibbonCat k U C) :
    Function.Surjective ((proj k θ U).map (X := P) (Y := Q)) :=
  (CategoryTheory.Quotient.functor (skeinRel k θ U)).map_surjective

instance proj_full : (proj k θ U).Full where
  map_surjective {P Q} := proj_map_surjective k θ P Q

end Relations

/-! ### Morphisms are combinations of composites of diagrams -/

section Induction

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  (θ : 𝟭 C ≅ 𝟭 C) {U : Opens M}

/-- Every morphism of the skein category is a linear combination of composites of morphisms of
diagrams: a property of morphisms holds for all of them if it holds for the identities and for
zero, and is kept by composing with the morphism of a diagram, by sums and by multiples. -/
theorem hom_induction {motive : ∀ {P Q : SkeinCat k θ U}, (P ⟶ Q) → Prop}
    (id : ∀ P : SkeinCat k θ U, motive (𝟙 P))
    (comp_homMk : ∀ {P : SkeinCat k θ U} {B Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
      (g : P ⟶ obj k θ B) (T : SurfaceDiagram U B Y), motive g → motive (g ≫ homMk k θ T))
    (zero : ∀ P Q : SkeinCat k θ U, motive (0 : P ⟶ Q))
    (add : ∀ {P Q : SkeinCat k θ U} (f g : P ⟶ Q), motive f → motive g → motive (f + g))
    (smul : ∀ {P Q : SkeinCat k θ U} (a : k) (f : P ⟶ Q), motive f → motive (a • f))
    {P Q : SkeinCat k θ U} (f : P ⟶ Q) : motive f := by
  have key : ∀ {P' Q' : SurfaceRibbonCat k U C} (f' : P' ⟶ Q'),
      motive ((proj k θ U).map f') := by
    intro P' Q' f'
    induction f' using SurfaceRibbonCat.hom_induction with
    | id P' =>
      rw [CategoryTheory.Functor.map_id]
      exact id _
    | comp_toHom g T ih =>
      rw [Functor.map_comp]
      exact comp_homMk _ T ih
    | zero P' Q' =>
      rw [Functor.map_zero]
      exact zero _ _
    | add f g hf hg =>
      rw [Functor.map_add]
      exact add _ _ hf hg
    | smul a f hf =>
      rw [Functor.map_smul]
      exact smul a _ hf
  obtain ⟨f', rfl⟩ := proj_map_surjective k θ P.as Q.as f
  exact key f'

end Induction

/-! ### Functors out of the skein category -/

section Descend

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  (θ : 𝟭 C ≅ 𝟭 C) {U : Opens M} {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] [Linear k 𝒟]
  (L : SurfaceRibbonCat k U C ⥤ 𝒟) [L.Additive] [L.Linear k]

/-- A linear functor out of the category of ribbon diagrams whose values on diagrams satisfy
the cube relation sends to zero all that the relations of the skein category set to zero. -/
theorem map_eq_zero_of_mem_skeinIdeal
    (h_cube : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {n : ℕ} (a : Fin n → k)
      (T : Fin n → SurfaceDiagram U X Y), SurfaceDiagram.IsCubeRelation k θ a T →
        ∑ i, a i • L.map ((T i).toHom k) = 0)
    {P Q : SurfaceRibbonCat k U C} {f : P ⟶ Q} (hf : f ∈ skeinIdeal k θ U P Q) :
    L.map f = 0 := by
  refine map_eq_zero_of_mem_span_comp k L (SurfaceRibbonCat.of k) (skeinRelators k θ U) ?_ hf
  rintro r ⟨X, Y, n, cf, T, h, rfl⟩
  change L.map (∑ i, cf i • (T i).toHom k) = 0
  rw [Functor.map_sum]
  simp only [Functor.map_smul]
  exact h_cube cf T h

variable
  (h_cube : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {n : ℕ} (a : Fin n → k)
    (T : Fin n → SurfaceDiagram U X Y), SurfaceDiagram.IsCubeRelation k θ a T →
      ∑ i, a i • L.map ((T i).toHom k) = 0)

/-- The functor out of the skein category that a linear functor `L` out of the category of
ribbon diagrams induces, when the values of `L` on diagrams satisfy the cube relation: a linear
combination of diagrams that vanishes in a cube has the value zero. -/
def descend : SkeinCat k θ U ⥤ 𝒟 :=
  CategoryTheory.Quotient.lift (skeinRel k θ U) L fun P Q f g h => by
    have e := map_eq_zero_of_mem_skeinIdeal k θ L h_cube h
    rw [Functor.map_sub] at e
    exact sub_eq_zero.1 e

/-- The induced functor on a class is the given functor on a representative. -/
theorem descend_map_proj {P Q : SurfaceRibbonCat k U C} (f : P ⟶ Q) :
    (descend k θ L h_cube).map ((proj k θ U).map f) = L.map f :=
  rfl

/-- The induced functor sends the morphism of a diagram to the value of the given functor on
the diagram. -/
theorem descend_map_homMk {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U X Y) :
    (descend k θ L h_cube).map (homMk k θ T) = L.map (T.toHom k) :=
  rfl

/-- The induced functor is additive. -/
theorem descend_additive : (descend k θ L h_cube).Additive where
  map_add {_ _} f g := Quot.induction_on₂ f g fun _ _ => L.map_add

/-- The induced functor is linear. -/
theorem descend_linear :
    haveI := descend_additive k θ L h_cube
    (descend k θ L h_cube).Linear k :=
  haveI := descend_additive k θ L h_cube
  { map_smul := fun {_ _} f r => Quot.induction_on f fun f' => L.map_smul r f' }

end Descend

section Lift

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  (θ : 𝟭 C ≅ 𝟭 C) {U : Opens M} {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] [Linear k 𝒟]
  (o : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C → 𝒟)
  (c : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}, SurfaceDiagram U X Y → (o X ⟶ o Y))
  (h_iso : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {T T' : SurfaceDiagram U X Y},
    T.Isomorphic T' → c T = c T')
  (h_stack : ∀ {X B Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {F : SurfaceDiagram U X B}
    {G : SurfaceDiagram U B Y} {H : SurfaceDiagram U X Y}, F.IsStack G H → c F ≫ c G = c H)
  (h_vert : ∀ {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {E : SurfaceDiagram U X X},
    E.IsVertical → c E = 𝟙 (o X))
  (h_cube : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {n : ℕ} (a : Fin n → k)
    (T : Fin n → SurfaceDiagram U X Y), SurfaceDiagram.IsCubeRelation k θ a T →
      ∑ i, a i • c (T i) = 0)

include h_cube in
/-- Values on diagrams that vanish on the linear combinations vanishing in a cube give a
functor out of the category of ribbon diagrams with the same property. -/
theorem lift_sum_eq_zero_of_isCubeRelation {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {n : ℕ}
    (a : Fin n → k) (T : Fin n → SurfaceDiagram U X Y)
    (h : SurfaceDiagram.IsCubeRelation k θ a T) :
    ∑ i, a i • (SurfaceRibbonCat.lift k o c h_iso h_stack h_vert).map ((T i).toHom k) = 0 := by
  simp only [SurfaceRibbonCat.lift_map_toHom]
  exact h_cube a T h

/-- The functor out of the skein category of the surface `U` that sends a boundary `X` to the
object `o X` and the morphism of a diagram `T` to the morphism `c T`, for values `c` that
satisfy the four relations of the skein category: isomorphic diagrams have the same value, the
composite of the values of two diagrams is the value of each of their stacks, a diagram of
vertical ribbons has an identity as its value, and a linear combination of diagrams that
vanishes in a cube has the value zero. -/
def lift : SkeinCat k θ U ⥤ 𝒟 :=
  descend k θ (SurfaceRibbonCat.lift k o c h_iso h_stack h_vert)
    (fun a T h => lift_sum_eq_zero_of_isCubeRelation k θ o c h_iso h_stack h_vert h_cube a T h)

/-- The functor with given values on diagrams sends a boundary to its given object. -/
theorem lift_obj (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    (lift k θ o c h_iso h_stack h_vert h_cube).obj (obj k θ X) = o X :=
  rfl

/-- The functor with given values on diagrams sends the morphism of a diagram to its value. -/
theorem lift_map_homMk {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U X Y) :
    (lift k θ o c h_iso h_stack h_vert h_cube).map (homMk k θ T) = c T :=
  SurfaceRibbonCat.lift_map_toHom k o c h_iso h_stack h_vert T

/-- The functor with given values on diagrams is additive. -/
theorem lift_additive : (lift k θ o c h_iso h_stack h_vert h_cube).Additive :=
  descend_additive k θ (SurfaceRibbonCat.lift k o c h_iso h_stack h_vert)
    (fun a T h => lift_sum_eq_zero_of_isCubeRelation k θ o c h_iso h_stack h_vert h_cube a T h)

/-- The functor with given values on diagrams is linear. -/
theorem lift_linear :
    haveI := lift_additive k θ o c h_iso h_stack h_vert h_cube
    (lift k θ o c h_iso h_stack h_vert h_cube).Linear k :=
  descend_linear k θ (SurfaceRibbonCat.lift k o c h_iso h_stack h_vert)
    (fun a T h => lift_sum_eq_zero_of_isCubeRelation k θ o c h_iso h_stack h_vert h_cube a T h)

end Lift

end SkeinCat

/-! ### Larger surfaces -/

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- An embedded cube of the surface `U` is an embedded cube of every larger open subset of the
same surface. -/
theorem IsSurfaceCube.mono {U V : Opens M} (h : U ≤ V) {ε : ℝ × ℝ × ℝ → M × ℝ}
    (hε : IsSurfaceCube U ε) : IsSurfaceCube V ε :=
  ⟨hε.1, hε.2.1, hε.2.2.1, fun x hx =>
    ⟨h (hε.2.2.2 x hx).1, (hε.2.2.2 x hx).2.1, (hε.2.2.2 x hx).2.2⟩⟩

/-- A linear combination of diagrams that vanishes in a cube of the surface `U` vanishes in a
cube of every larger open subset of the same surface. -/
theorem SurfaceDiagram.IsCubeRelation.inclusion [BraidedCategory C] [Preadditive C]
    (k : Type w) [CommRing k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (θ : 𝟭 C ≅ 𝟭 C) {U V : Opens M} (h : U ≤ V)
    {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {n : ℕ} {c : Fin n → k}
    {T : Fin n → SurfaceDiagram U X Y} (hT : SurfaceDiagram.IsCubeRelation k θ c T) :
    SurfaceDiagram.IsCubeRelation k θ c fun i => (T i).inclusion h := by
  obtain ⟨hθ, ε, A, B, D, hε, h1, h2, h3⟩ := hT
  exact ⟨hθ, ε, A, B, D, hε.mono h, h1, h2, h3⟩

namespace SkeinCat

section Inclusion

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  (θ : 𝟭 C ≅ 𝟭 C) {U V : Opens M}

/-- The linear functor from the skein category of the surface `U` to the skein category of a
larger open subset `V` of the same oriented surface that the inclusion of `U` into `V` induces:
a boundary goes to the same boundary over `V`, and the morphism of a diagram to the morphism of
the same diagram over `V`. -/
def inclusion (h : U ≤ V) : SkeinCat k θ U ⥤ SkeinCat k θ V :=
  lift k θ (fun X => obj k θ (X.inclusion h)) (fun T => homMk k θ (T.inclusion h))
    (fun r => homMk_eq_of_isomorphic k θ (r.inclusion h))
    (fun r => homMk_comp_homMk k θ (r.inclusion h))
    (fun r => homMk_eq_id k θ (r.inclusion h))
    (fun a _ r => sum_smul_homMk_eq_zero k θ a _ (r.inclusion k θ h))

/-- The functor of an inclusion sends a boundary over `U` to the same boundary over `V`. -/
theorem inclusion_obj (h : U ≤ V) (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    (inclusion k θ h).obj (obj k θ X) = obj k θ (X.inclusion h) :=
  rfl

/-- The functor of an inclusion sends the morphism of a diagram over `U` to the morphism of the
same diagram over `V`. -/
theorem inclusion_map_homMk (h : U ≤ V) {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (T : SurfaceDiagram U X Y) :
    (inclusion k θ h).map (homMk k θ T) = homMk k θ (T.inclusion h) :=
  lift_map_homMk k θ (fun X => obj k θ (X.inclusion h)) (fun T => homMk k θ (T.inclusion h))
    (fun r => homMk_eq_of_isomorphic k θ (r.inclusion h))
    (fun r => homMk_comp_homMk k θ (r.inclusion h))
    (fun r => homMk_eq_id k θ (r.inclusion h))
    (fun a _ r => sum_smul_homMk_eq_zero k θ a _ (r.inclusion k θ h)) T

/-- The functor of an inclusion is additive. -/
theorem inclusion_additive (h : U ≤ V) : (inclusion k θ h).Additive :=
  lift_additive k θ (fun X => obj k θ (X.inclusion h)) (fun T => homMk k θ (T.inclusion h))
    (fun r => homMk_eq_of_isomorphic k θ (r.inclusion h))
    (fun r => homMk_comp_homMk k θ (r.inclusion h))
    (fun r => homMk_eq_id k θ (r.inclusion h))
    (fun a _ r => sum_smul_homMk_eq_zero k θ a _ (r.inclusion k θ h))

/-- The functor of an inclusion commutes with multiples. -/
theorem inclusion_map_smul (h : U ≤ V) {P Q : SkeinCat k θ U} (r : k) (f : P ⟶ Q) :
    (inclusion k θ h).map (r • f) = r • (inclusion k θ h).map f :=
  haveI := inclusion_additive k θ h
  (lift_linear k θ (fun X => obj k θ (X.inclusion h))
    (fun T => homMk k θ (T.inclusion h)) (fun r => homMk_eq_of_isomorphic k θ (r.inclusion h))
    (fun r => homMk_comp_homMk k θ (r.inclusion h)) (fun r => homMk_eq_id k θ (r.inclusion h))
    (fun a _ r => sum_smul_homMk_eq_zero k θ a _ (r.inclusion k θ h))).map_smul f r

end Inclusion

end SkeinCat

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- The empty surface has no embedded cube. -/
theorem not_isSurfaceCube_bot (ε : ℝ × ℝ × ℝ → M × ℝ) : ¬ IsSurfaceCube (⊥ : Opens M) ε :=
  fun h => (h.2.2.2 0 ⟨le_rfl, zero_le_one⟩).1

/-- Over the empty surface no linear combination of diagrams vanishes in a cube. -/
theorem SurfaceDiagram.not_isCubeRelation_bot [BraidedCategory C] [Preadditive C] (k : Type w)
    [CommRing k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
    {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊥ : Opens M) C} {n : ℕ} (c : Fin n → k)
    (T : Fin n → SurfaceDiagram (⊥ : Opens M) X Y) : ¬ SurfaceDiagram.IsCubeRelation k θ c T := by
  rintro ⟨-, ε, A, B, D, hε, -⟩
  exact not_isSurfaceCube_bot ε hε

namespace SkeinCat

section Empty

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  (θ : 𝟭 C ≅ 𝟭 C)

/-- The linear functor from the skein category of the empty surface to the modules over `k`
that sends every object to `k` and the morphism of every diagram to the identity. -/
def augmentation : SkeinCat k θ (⊥ : Opens M) ⥤ ModuleCat.{w} k :=
  lift k θ (fun _ => ModuleCat.of k k) (fun _ => 𝟙 (ModuleCat.of k k)) (fun _ => rfl)
    (fun _ => Category.comp_id _) (fun _ => rfl)
    (fun a T h => absurd h (SurfaceDiagram.not_isCubeRelation_bot k θ a T))

/-- The functor from the skein category of the empty surface to the modules is additive. -/
theorem augmentation_additive : (augmentation k θ (M := M) (C := C)).Additive :=
  lift_additive k θ (fun _ => ModuleCat.of k k) (fun _ => 𝟙 (ModuleCat.of k k)) (fun _ => rfl)
    (fun _ => Category.comp_id _) (fun _ => rfl)
    (fun a T h => absurd h (SurfaceDiagram.not_isCubeRelation_bot k θ a T))

/-- Over a non-zero ring of coefficients, the identities of the skein category of the empty
surface are not zero. -/
theorem id_ne_zero_of_bot [Nontrivial k] (P : SkeinCat k θ (⊥ : Opens M)) : 𝟙 P ≠ 0 := by
  intro h
  have := augmentation_additive k θ (M := M) (C := C)
  have e : (augmentation k θ).map (𝟙 P) = (augmentation k θ).map 0 := congrArg _ h
  rw [CategoryTheory.Functor.map_id, Functor.map_zero] at e
  have e' : (𝟙 (ModuleCat.of k k) : ModuleCat.of k k ⟶ ModuleCat.of k k) = 0 := e
  have e'' := congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k k => f.hom (1 : k)) e'
  simp at e''

end Empty

end SkeinCat

end RibbonGraphB

end
