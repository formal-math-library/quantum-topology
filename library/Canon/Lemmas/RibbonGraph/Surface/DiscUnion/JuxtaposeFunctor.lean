/-
The bilinear functor that places objects and morphisms of two skein categories beside each other.
-/
import Canon.Lemmas.RibbonGraph.Surface.DeformationGraph
import Canon.Lemmas.RibbonGraph.Surface.DiscUnion.Juxtapose
import Canon.Lemmas.RibbonGraph.Surface.DiscUnion.VerticalUnit
import Canon.Lemmas.RibbonGraph.Surface.Skein

/-!
# Juxtaposition as a functor

For disjoint open subsets `V` and `W` of the surface `U`, a morphism of the skein category of `V`
acts beside vertical ribbons over `W`, and the other way round. The two actions commute, so they
form one functor on the product of the two skein categories, which is linear in each variable.

## Main definitions

* `RibbonGraphB.SkeinCat.boundary`: the boundary that an object of a skein category is.
* `RibbonGraphB.SkeinCat.insertVertical`: morphisms beside fixed vertical ribbons, with
  `RibbonGraphB.SkeinCat.insertLeft` and `RibbonGraphB.SkeinCat.insertRight`: the two actions.
* `RibbonGraphB.SkeinCat.juxtapose`: the functor on pairs.

## Main statements

* `RibbonGraphB.SkeinCat.insertLeft_comp_insertRight`: the actions commute.
* `RibbonGraphB.SkeinCat.juxtapose_map_homMk`: the value on a pair of diagrams.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open FurtherNotions.RibbonGraphB.SurfaceDiagram (IsDeformationStep)
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M]

namespace SkeinCat

/-- The boundary that an object of the skein category is. -/
def boundary {U : Opens M} (P : SkeinCat k θ U) : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C :=
  P.as.as

/-- The object of the boundary of an object is the object. -/
theorem obj_boundary {U : Opens M} (P : SkeinCat k θ U) : obj k θ (boundary k θ P) = P :=
  rfl

/-- The boundary of the object of a boundary is the boundary. -/
theorem boundary_obj {U : Opens M} (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    boundary k θ (obj k θ X) = X :=
  rfl

variable {U V W : Opens M} (hV : V ≤ U) (hW : W ≤ U) (hVW : Disjoint (V : Set M) W)

section InsertVertical

variable {Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C} (E : SurfaceDiagram W Y Y)
  {o : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C → SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  (glue : ∀ {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C},
    SurfaceDiagram V A B → SurfaceDiagram U (o A) (o B))
  (hglue : ∀ {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C} (T : SurfaceDiagram V A B),
    (glue T).figure = T.figure ⊔ E.figure)
  (hstep : ∀ {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C} {T T' : SurfaceDiagram V A B},
    IsDeformationStep T T' → IsDeformationStep (glue T) (glue T'))

include hV hVW hglue hstep in
/-- Beside fixed ribbons, isomorphic diagrams give one morphism. -/
theorem homMk_glue_eq {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C} {T T' : SurfaceDiagram V A B}
    (r : T.Isomorphic T') : homMk k θ (glue T) = homMk k θ (glue T') :=
  homMk_eq_of_isomorphic k θ
    (SurfaceDiagram.isomorphic_glue (hV := hV) (hVW := hVW) E _ (fun R => hglue R) hstep r)

include hV hVW hglue in
/-- Beside fixed ribbons, combinations vanishing in a cube vanish. -/
theorem sum_smul_homMk_glue {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C} {n : ℕ} (a : Fin n → k)
    (T : Fin n → SurfaceDiagram V A B) (r : SurfaceDiagram.IsCubeRelation k θ a T) :
    ∑ i, a i • homMk k θ (glue (T i)) = 0 :=
  sum_smul_homMk_eq_zero k θ a _
    (SurfaceDiagram.isCubeRelation_glue (hV := hV) (hVW := hVW) E (fun R => glue R)
      (fun R => hglue R) r)

variable (hE : E.IsVertical)

include hglue hE in
/-- Beside vertical ribbons, a stack gives a composite. -/
theorem homMk_glue_comp {A B D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C} {F : SurfaceDiagram V A B}
    {G : SurfaceDiagram V B D} {H : SurfaceDiagram V A D} (r : F.IsStack G H) :
    homMk k θ (glue F) ≫ homMk k θ (glue G) = homMk k θ (glue H) := by
  refine homMk_comp_homMk k θ ?_
  have e : H.figure = F.figure.mapSpace (surfaceSqueeze false) ⊔
      G.figure.mapSpace (surfaceSqueeze true) := Prod.ext r.1 r.2
  have e' : E.figure = E.figure.mapSpace (surfaceSqueeze false) ⊔
      E.figure.mapSpace (surfaceSqueeze true) := Prod.ext hE.isStack.1 hE.isStack.2
  have key : (glue H).figure = (glue F).figure.mapSpace (surfaceSqueeze false) ⊔
      (glue G).figure.mapSpace (surfaceSqueeze true) := by
    rw [hglue, hglue, hglue, SurfaceFigure.mapSpace_sup, SurfaceFigure.mapSpace_sup, e,
      sup_sup_sup_comm, ← e']
  exact ⟨congrArg Prod.fst key, congrArg Prod.snd key⟩

variable (ho : ∀ A, (o A).cylinder = A.cylinder ⊔ Y.cylinder)

include hglue hE ho in
/-- Beside vertical ribbons, vertical ribbons give an identity. -/
theorem homMk_glue_eq_id {A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C} {T : SurfaceDiagram V A A}
    (r : T.IsVertical) : homMk k θ (glue T) = 𝟙 (obj k θ (o A)) := by
  refine homMk_eq_id k θ ?_
  unfold SurfaceDiagram.IsVertical at r hE ⊢
  rw [hglue, ho, r, hE]

/-- The functor that puts morphisms over `V` beside fixed vertical ribbons. -/
def insertVertical : SkeinCat k θ V ⥤ SkeinCat k θ U :=
  lift k θ (fun A => obj k θ (o A)) (fun T => homMk k θ (glue T))
    (homMk_glue_eq k θ hV hVW E glue hglue hstep) (homMk_glue_comp k θ E glue hglue hE)
    (homMk_glue_eq_id k θ E glue hglue hE ho) (sum_smul_homMk_glue k θ hV hVW E glue hglue)

/-- Its value on a diagram. -/
theorem insertVertical_map_homMk {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C}
    (T : SurfaceDiagram V A B) :
    (insertVertical k θ hV hVW E glue hglue hstep hE ho).map (homMk k θ T) = homMk k θ (glue T) :=
  lift_map_homMk k θ _ _ (homMk_glue_eq k θ hV hVW E glue hglue hstep)
    (homMk_glue_comp k θ E glue hglue hE) (homMk_glue_eq_id k θ E glue hglue hE ho)
    (sum_smul_homMk_glue k θ hV hVW E glue hglue) T

instance insertVertical_additive : (insertVertical k θ hV hVW E glue hglue hstep hE ho).Additive :=
  lift_additive k θ _ _ (homMk_glue_eq k θ hV hVW E glue hglue hstep)
    (homMk_glue_comp k θ E glue hglue hE) (homMk_glue_eq_id k θ E glue hglue hE ho)
    (sum_smul_homMk_glue k θ hV hVW E glue hglue)

instance insertVertical_linear : (insertVertical k θ hV hVW E glue hglue hstep hE ho).Linear k :=
  lift_linear k θ _ _ (homMk_glue_eq k θ hV hVW E glue hglue hstep)
    (homMk_glue_comp k θ E glue hglue hE) (homMk_glue_eq_id k θ E glue hglue hE ho)
    (sum_smul_homMk_glue k θ hV hVW E glue hglue)

end InsertVertical

/-- A morphism over `V` beside the vertical ribbons over a boundary of `W`. -/
def insertLeft (Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C) : SkeinCat k θ V ⥤ SkeinCat k θ U :=
  insertVertical k θ hV hVW (SurfaceDiagram.verticals Y)
    (fun T => SurfaceDiagram.juxtapose hV hW hVW T (SurfaceDiagram.verticals Y))
    (fun T => SurfaceDiagram.figure_juxtapose hV hW hVW T _)
    (fun h => SurfaceDiagram.isDeformationStep_juxtapose h (.refl _))
    (SurfaceDiagram.isVertical_verticals Y)
    (fun A => A.cylinder_juxtapose hV hW hVW Y)

/-- A morphism over `W` beside the vertical ribbons over a boundary of `V`. -/
def insertRight (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C) : SkeinCat k θ W ⥤ SkeinCat k θ U :=
  insertVertical k θ hW hVW.symm (SurfaceDiagram.verticals X)
    (fun S => SurfaceDiagram.juxtapose hV hW hVW (SurfaceDiagram.verticals X) S)
    (fun S => (SurfaceDiagram.figure_juxtapose hV hW hVW _ S).trans (sup_comm _ _))
    (fun h => SurfaceDiagram.isDeformationStep_juxtapose (.refl _) h)
    (SurfaceDiagram.isVertical_verticals X)
    (fun A => (X.cylinder_juxtapose hV hW hVW A).trans (sup_comm _ _))

/-- The value of the left action on a diagram. -/
theorem insertLeft_map_homMk (Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C)
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C} (T : SurfaceDiagram V A B) :
    (insertLeft k θ hV hW hVW Y).map (homMk k θ T) =
      homMk k θ (SurfaceDiagram.juxtapose hV hW hVW T (SurfaceDiagram.verticals Y)) :=
  insertVertical_map_homMk k θ hV hVW (SurfaceDiagram.verticals Y)
    (fun T => SurfaceDiagram.juxtapose hV hW hVW T (SurfaceDiagram.verticals Y))
    (fun T => SurfaceDiagram.figure_juxtapose hV hW hVW T _)
    (fun h => SurfaceDiagram.isDeformationStep_juxtapose h (.refl _))
    (SurfaceDiagram.isVertical_verticals Y) (fun A => A.cylinder_juxtapose hV hW hVW Y) T

/-- The value of the right action on a diagram. -/
theorem insertRight_map_homMk (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C)
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C} (S : SurfaceDiagram W A B) :
    (insertRight k θ hV hW hVW X).map (homMk k θ S) =
      homMk k θ (SurfaceDiagram.juxtapose hV hW hVW (SurfaceDiagram.verticals X) S) :=
  insertVertical_map_homMk k θ hW hVW.symm (SurfaceDiagram.verticals X)
    (fun S => SurfaceDiagram.juxtapose hV hW hVW (SurfaceDiagram.verticals X) S)
    (fun S => (SurfaceDiagram.figure_juxtapose hV hW hVW _ S).trans (sup_comm _ _))
    (fun h => SurfaceDiagram.isDeformationStep_juxtapose (.refl _) h)
    (SurfaceDiagram.isVertical_verticals X)
    (fun A => (X.cylinder_juxtapose hV hW hVW A).trans (sup_comm _ _)) S

instance insertLeft_additive (Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C) :
    (insertLeft k θ hV hW hVW Y).Additive :=
  insertVertical_additive k θ hV hVW (SurfaceDiagram.verticals Y)
    (fun T => SurfaceDiagram.juxtapose hV hW hVW T (SurfaceDiagram.verticals Y))
    (fun T => SurfaceDiagram.figure_juxtapose hV hW hVW T _)
    (fun h => SurfaceDiagram.isDeformationStep_juxtapose h (.refl _))
    (SurfaceDiagram.isVertical_verticals Y) (fun A => A.cylinder_juxtapose hV hW hVW Y)

instance insertRight_additive (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C) :
    (insertRight k θ hV hW hVW X).Additive :=
  insertVertical_additive k θ hW hVW.symm (SurfaceDiagram.verticals X)
    (fun S => SurfaceDiagram.juxtapose hV hW hVW (SurfaceDiagram.verticals X) S)
    (fun S => (SurfaceDiagram.figure_juxtapose hV hW hVW _ S).trans (sup_comm _ _))
    (fun h => SurfaceDiagram.isDeformationStep_juxtapose (.refl _) h)
    (SurfaceDiagram.isVertical_verticals X)
    (fun A => (X.cylinder_juxtapose hV hW hVW A).trans (sup_comm _ _))

instance insertLeft_linear (Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C) :
    (insertLeft k θ hV hW hVW Y).Linear k :=
  insertVertical_linear k θ hV hVW (SurfaceDiagram.verticals Y)
    (fun T => SurfaceDiagram.juxtapose hV hW hVW T (SurfaceDiagram.verticals Y))
    (fun T => SurfaceDiagram.figure_juxtapose hV hW hVW T _)
    (fun h => SurfaceDiagram.isDeformationStep_juxtapose h (.refl _))
    (SurfaceDiagram.isVertical_verticals Y) (fun A => A.cylinder_juxtapose hV hW hVW Y)

instance insertRight_linear (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C) :
    (insertRight k θ hV hW hVW X).Linear k :=
  insertVertical_linear k θ hW hVW.symm (SurfaceDiagram.verticals X)
    (fun S => SurfaceDiagram.juxtapose hV hW hVW (SurfaceDiagram.verticals X) S)
    (fun S => (SurfaceDiagram.figure_juxtapose hV hW hVW _ S).trans (sup_comm _ _))
    (fun h => SurfaceDiagram.isDeformationStep_juxtapose (.refl _) h)
    (SurfaceDiagram.isVertical_verticals X)
    (fun A => (X.cylinder_juxtapose hV hW hVW A).trans (sup_comm _ _))

/-- Isomorphic pieces give the same morphism. -/
theorem homMk_juxtapose_congr {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C}
    {A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C} {T T' : SurfaceDiagram V A B}
    {S S' : SurfaceDiagram W A' B'} (hT : T.Isomorphic T') (hS : S.Isomorphic S') :
    homMk k θ (SurfaceDiagram.juxtapose hV hW hVW T S) =
      homMk k θ (SurfaceDiagram.juxtapose hV hW hVW T' S') :=
  (homMk_eq_of_isomorphic k θ (SurfaceDiagram.isomorphic_glue (hV := hV) (hVW := hVW) S _
      (fun R => SurfaceDiagram.figure_juxtapose hV hW hVW R S)
      (fun h => SurfaceDiagram.isDeformationStep_juxtapose h (.refl _)) hT)).trans
    (homMk_eq_of_isomorphic k θ (SurfaceDiagram.isomorphic_glue (hV := hW) (hVW := hVW.symm) T' _
      (fun R => (SurfaceDiagram.figure_juxtapose hV hW hVW T' R).trans (sup_comm _ _))
      (fun h => SurfaceDiagram.isDeformationStep_juxtapose (.refl _) h) hS))

variable [T2Space M]

/-- Two diagrams beside each other are the first, then the second. -/
theorem homMk_juxtapose_eq {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C}
    {A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C} (T : SurfaceDiagram V A B)
    (S : SurfaceDiagram W A' B') :
    (insertLeft k θ hV hW hVW A').map (homMk k θ T) ≫
        (insertRight k θ hV hW hVW B).map (homMk k θ S) =
      homMk k θ (SurfaceDiagram.juxtapose hV hW hVW T S) := by
  obtain ⟨E, hE, hs⟩ := T.exists_isomorphic_isStack_top
  obtain ⟨E', hE', hs'⟩ := S.exists_isomorphic_isStack_bottom
  rw [insertLeft_map_homMk, insertRight_map_homMk]
  exact (homMk_comp_homMk k θ (hs.juxtapose hs')).trans
    (homMk_juxtapose_congr k θ hV hW hVW hE hE').symm

/-- Two diagrams beside each other are the second, then the first. -/
theorem homMk_juxtapose_eq' {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C}
    {A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C} (T : SurfaceDiagram V A B)
    (S : SurfaceDiagram W A' B') :
    (insertRight k θ hV hW hVW A).map (homMk k θ S) ≫
        (insertLeft k θ hV hW hVW B').map (homMk k θ T) =
      homMk k θ (SurfaceDiagram.juxtapose hV hW hVW T S) := by
  obtain ⟨E, hE, hs⟩ := T.exists_isomorphic_isStack_bottom
  obtain ⟨E', hE', hs'⟩ := S.exists_isomorphic_isStack_top
  rw [insertLeft_map_homMk, insertRight_map_homMk]
  exact (homMk_comp_homMk k θ (hs.juxtapose hs')).trans
    (homMk_juxtapose_congr k θ hV hW hVW hE hE').symm

set_option backward.isDefEq.respectTransparency false in
/-- A diagram over `V` commutes with every morphism over `W`. -/
theorem insertLeft_homMk_comp_insertRight {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C}
    (T : SurfaceDiagram V A B) {Q Q' : SkeinCat k θ W} (g : Q ⟶ Q') :
    (insertLeft k θ hV hW hVW (boundary k θ Q)).map (homMk k θ T) ≫
        (insertRight k θ hV hW hVW B).map g =
      (insertRight k θ hV hW hVW A).map g ≫
        (insertLeft k θ hV hW hVW (boundary k θ Q')).map (homMk k θ T) := by
  induction g using hom_induction with
  | id Q =>
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | @comp_homMk Q D Y g S ih =>
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ih, Category.assoc, Category.assoc]
    exact congrArg _ ((homMk_juxtapose_eq k θ hV hW hVW T S).trans
      (homMk_juxtapose_eq' k θ hV hW hVW T S).symm)
  | zero Q Q' =>
    rw [Functor.map_zero, Functor.map_zero]
    exact Limits.comp_zero.trans Limits.zero_comp.symm
  | add f g hf hg => rw [Functor.map_add, Functor.map_add, Preadditive.comp_add,
      Preadditive.add_comp, hf, hg]
  | smul a f hf => rw [Functor.map_smul, Functor.map_smul, Linear.comp_smul, Linear.smul_comp, hf]

set_option backward.isDefEq.respectTransparency false in
/-- **Interchange.** Morphisms over disjoint pieces commute. -/
theorem insertLeft_comp_insertRight {P P' : SkeinCat k θ V} (f : P ⟶ P') {Q Q' : SkeinCat k θ W}
    (g : Q ⟶ Q') :
    (insertLeft k θ hV hW hVW (boundary k θ Q)).map f ≫
        (insertRight k θ hV hW hVW (boundary k θ P')).map g =
      (insertRight k θ hV hW hVW (boundary k θ P)).map g ≫
        (insertLeft k θ hV hW hVW (boundary k θ Q')).map f := by
  induction f using hom_induction with
  | id P =>
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | @comp_homMk P D Y f T ih =>
    rw [Functor.map_comp, Functor.map_comp, Category.assoc]
    refine (congrArg _ (insertLeft_homMk_comp_insertRight k θ hV hW hVW T g)).trans ?_
    exact ((Category.assoc _ _ _).symm.trans (eq_whisker ih _)).trans (Category.assoc _ _ _)
  | zero P P' =>
    rw [Functor.map_zero, Functor.map_zero]
    exact Limits.zero_comp.trans Limits.comp_zero.symm
  | add f f' hf hf' => rw [Functor.map_add, Functor.map_add, Preadditive.comp_add,
      Preadditive.add_comp, hf, hf']
  | smul a f hf => rw [Functor.map_smul, Functor.map_smul, Linear.comp_smul, Linear.smul_comp, hf]

set_option backward.isDefEq.respectTransparency false in
/-- **Juxtaposition.** Objects and morphisms of the skein categories of two disjoint pieces
beside each other. -/
def juxtapose : SkeinCat k θ V × SkeinCat k θ W ⥤ SkeinCat k θ U where
  obj P := obj k θ ((boundary k θ P.1).juxtapose hV hW hVW (boundary k θ P.2))
  map {P Q} f := (insertLeft k θ hV hW hVW (boundary k θ P.2)).map f.1 ≫
    (insertRight k θ hV hW hVW (boundary k θ Q.1)).map f.2
  map_id P := by
    rw [prod_id]
    refine (congrArg₂ CategoryStruct.comp (CategoryTheory.Functor.map_id _ P.1)
      (CategoryTheory.Functor.map_id _ P.2)).trans ?_
    exact Category.id_comp _
  map_comp {P Q R} f g := by
    rw [prod_comp]
    rw [Functor.map_comp, Functor.map_comp]
    have h := insertLeft_comp_insertRight k θ hV hW hVW g.1 f.2
    simp only [Category.assoc]
    congr 1
    rw [← Category.assoc, h, Category.assoc]

/-- The value of juxtaposition on a pair of objects. -/
theorem juxtapose_obj (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C)
    (Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C) :
    (juxtapose k θ hV hW hVW).obj (obj k θ X, obj k θ Y) =
      obj k θ (X.juxtapose hV hW hVW Y) :=
  rfl

/-- The value of juxtaposition on a pair of diagrams. -/
theorem juxtapose_map_homMk {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C}
    {A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C} (T : SurfaceDiagram V A B)
    (S : SurfaceDiagram W A' B') :
    (juxtapose k θ hV hW hVW).map
        (Prod.mkHom (homMk k θ T) (homMk k θ S) :
          (obj k θ A, obj k θ A') ⟶ (obj k θ B, obj k θ B')) =
      homMk k θ (SurfaceDiagram.juxtapose hV hW hVW T S) :=
  homMk_juxtapose_eq k θ hV hW hVW T S

variable {P P' : SkeinCat k θ V} {Q Q' : SkeinCat k θ W}

/-- Juxtaposition is additive in the first variable. -/
theorem juxtapose_map_add_left (f f' : P ⟶ P') (g : Q ⟶ Q') :
    (juxtapose k θ hV hW hVW).map (Prod.mkHom (f + f') g) =
      (juxtapose k θ hV hW hVW).map (Prod.mkHom f g) +
        (juxtapose k θ hV hW hVW).map (Prod.mkHom f' g) :=
  (eq_whisker (Functor.map_add _) _).trans (Preadditive.add_comp _ _ _ _ _ _)

/-- Juxtaposition is additive in the second variable. -/
theorem juxtapose_map_add_right (f : P ⟶ P') (g g' : Q ⟶ Q') :
    (juxtapose k θ hV hW hVW).map (Prod.mkHom f (g + g')) =
      (juxtapose k θ hV hW hVW).map (Prod.mkHom f g) +
        (juxtapose k θ hV hW hVW).map (Prod.mkHom f g') :=
  (whisker_eq ((insertLeft k θ hV hW hVW (boundary k θ Q)).map f)
    (Functor.map_add (insertRight k θ hV hW hVW (boundary k θ P')) (f := g) (g := g'))).trans
    (Preadditive.comp_add _ _ _ _ _ _)

/-- Juxtaposition respects multiples in the first variable. -/
theorem juxtapose_map_smul_left (a : k) (f : P ⟶ P') (g : Q ⟶ Q') :
    (juxtapose k θ hV hW hVW).map (Prod.mkHom (a • f) g) =
      a • (juxtapose k θ hV hW hVW).map (Prod.mkHom f g) :=
  (eq_whisker (Functor.map_smul _ _ _) _).trans (Linear.smul_comp _ _ _ _ _ _)

/-- Juxtaposition respects multiples in the second variable. -/
theorem juxtapose_map_smul_right (a : k) (f : P ⟶ P') (g : Q ⟶ Q') :
    (juxtapose k θ hV hW hVW).map (Prod.mkHom f (a • g)) =
      a • (juxtapose k θ hV hW hVW).map (Prod.mkHom f g) :=
  (whisker_eq ((insertLeft k θ hV hW hVW (boundary k θ Q)).map f)
    (Functor.map_smul (insertRight k θ hV hW hVW (boundary k θ P')) a g)).trans
    (Linear.comp_smul _ _ _ _ _ _)

end SkeinCat

end RibbonGraphB

end
