/-
The skein category of a presented ribbon category: its relations, the functors out of it, and
the functor to the skein category of all colours.
-/
import Canon.RibbonGraph.PresentedSkein
import Canon.Lemmas.RibbonGraph.Surface.DeformationGraph
import Canon.Lemmas.RibbonGraph.Surface.Skein
import Mathlib.CategoryTheory.SingleObj

/-!
# Relations and functors of the skein category of a presentation

The skein category `RibbonGraphB.PresentedSkeinCat` of a surface, for a ribbon category with a
set `G` of generating colours, is built from the ribbon diagrams whose ribbons are coloured by
`G` in the way the skein category `RibbonGraphB.SkeinCat` is built from all ribbon diagrams.
This file proves the relations between the morphisms of diagrams, builds the linear functors
out of it from their values on diagrams, and maps it to `RibbonGraphB.SkeinCat`.

## Main definitions

* `RibbonGraphB.presentedSystem`: the diagrams coloured by `G`, with their three relations, as a
  stack system.
* `RibbonGraphB.PresentedRibbonCat.lift`, `RibbonGraphB.PresentedSkeinCat.lift`: the linear
  functors with given values on the diagrams coloured by `G`.
* `RibbonGraphB.PresentedSkeinCat.toSkein`: the functor to the skein category of all colours
  that sends the morphism of a diagram to the morphism of the same diagram.

## Main statements

* `RibbonGraphB.SurfaceDiagram.isColouredIn_iff_figure`: the ribbons of a diagram are coloured
  by `G` exactly when the colours of the points of its figure lie in `G`; so being coloured by
  `G` is kept by isotopies and stacks, and holds for vertical ribbons over a boundary coloured
  by `G`.
* `RibbonGraphB.PresentedSkeinCat.homMk_eq_of_isomorphic`,
  `RibbonGraphB.PresentedSkeinCat.homMk_comp_homMk`, `RibbonGraphB.PresentedSkeinCat.homMk_eq_id`,
  `RibbonGraphB.PresentedSkeinCat.sum_smul_homMk_eq_zero`: the four relations.
* `RibbonGraphB.PresentedSkeinCat.hom_induction`: every morphism is a linear combination of
  composites of morphisms of diagrams.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace FurtherNotions.CouponTurn
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-! ### The colours of the ribbons -/

namespace SurfaceDiagram

variable {G : Set C} {U : Opens M} {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The ribbons of a diagram are coloured by `G` exactly when the colour of every point of the
ribbons of its figure lies in `G`. -/
theorem isColouredIn_iff_figure (T : SurfaceDiagram U X Y) :
    T.IsColouredIn G ↔ ∀ z ∈ T.figure.1, z.2.2.2 ∈ G := by
  constructor
  · rintro h _ ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    exact h r
  · intro h r
    exact h _ ⟨r, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩

omit [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] in
/-- Moving a figure by a map of `M × ℝ` keeps the colours of its points. -/
theorem colour_mem_of_mem_mapSpace {H : M × ℝ → M × ℝ} {F : SurfaceFigure M C}
    (hF : ∀ z ∈ F.1, z.2.2.2 ∈ G) : ∀ z ∈ (F.mapSpace H).1, z.2.2.2 ∈ G := by
  rintro _ ⟨z, hz, rfl⟩
  exact hF z hz

/-- A diagram reached by an isotopy from a diagram coloured by `G` is coloured by `G`, and
conversely. -/
theorem IsotopicB.isColouredIn_iff {T T' : SurfaceDiagram U X Y} (h : T.IsotopicB T') :
    T.IsColouredIn G ↔ T'.IsColouredIn G := by
  obtain ⟨H, -, -, -, -, h1⟩ := h
  have h2 : T'.figure.1 = (T.figure.mapSpace (H 1)).1 := (congrArg Prod.fst h1 :)
  rw [isColouredIn_iff_figure, isColouredIn_iff_figure, h2]
  constructor
  · exact colour_mem_of_mem_mapSpace
  · intro h z hz
    have e := h _ (Set.mem_image_of_mem _ hz)
    exact e

/-- Isomorphic diagrams are coloured by `G` together. -/
theorem Isomorphic.isColouredIn_iff {T T' : SurfaceDiagram U X Y} (h : T.Isomorphic T') :
    T.IsColouredIn G ↔ T'.IsColouredIn G := by
  induction h with
  | rel _ _ h => exact h.elim (·.isColouredIn_iff) fun h => iff_of_eq (congrArg
      (fun x : Σ Γ : RibbonGraphB, Γ.Colouring C => ∀ r, x.2.ribbon r ∈ G) h.graph_eq)
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A stack of two diagrams coloured by `G` is coloured by `G`. -/
theorem IsStack.isColouredIn {F : SurfaceDiagram U X Y} {F' : SurfaceDiagram U Y Z}
    {H : SurfaceDiagram U X Z} (h : F.IsStack F' H) (hF : F.IsColouredIn G)
    (hF' : F'.IsColouredIn G) : H.IsColouredIn G := by
  rw [isColouredIn_iff_figure] at hF hF' ⊢
  rw [h.1]
  rintro z (hz | hz)
  · exact colour_mem_of_mem_mapSpace hF z hz
  · exact colour_mem_of_mem_mapSpace hF' z hz

/-- A diagram of vertical ribbons over a boundary whose points have their colours in `G` is
coloured by `G`. -/
theorem IsVertical.isColouredIn {E : SurfaceDiagram U X X} (h : E.IsVertical)
    (hX : ∀ a ∈ X.pts, a.2.1 ∈ G) : E.IsColouredIn G := by
  rw [isColouredIn_iff_figure, h]
  rintro _ ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
  exact hX a ha

/-- The colours of the points of a boundary are colours of ribbons of every diagram that ends
at it: a diagram coloured by `G` has its bottom and its top coloured by `G`. -/
theorem IsColouredIn.colour_mem {T : SurfaceDiagram U X Y} (h : T.IsColouredIn G) (top : Bool)
    {a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool} (ha : a ∈ (if top then Y else X).pts) :
    a.2.1 ∈ G := by
  obtain ⟨b, hb, hb'⟩ := T.boundary_covered top a ha
  obtain ⟨top', a', ha', hcol, -, hend, -⟩ := T.free_end b hb
  have hpos : a'.1.proj = a.1.proj ∧ top' = top := by
    have e := hend.symm.trans hb'
    have e2 : level top' = level top := congrArg Prod.snd e
    have e3 : top' = top := by
      cases top <;> cases top' <;> simp [level] at e2 <;> rfl
    exact ⟨congrArg Prod.fst e, e3⟩
  obtain ⟨hp, rfl⟩ := hpos
  have e : a' = a := (if top' then Y else X).position_injective a' ha' a ha hp
  rw [← e, ← hcol]
  exact h b.1

end SurfaceDiagram

/-! ### The category of the diagrams coloured by `G` -/

/-- The stack system of the ribbon diagrams over the surface `U` that are coloured by `G`: the
objects are the boundaries coloured by `G` and directed upwards, the diagrams are the ribbon
diagrams all of whose ribbons have their colour in `G`, with isomorphism, stacking and the
diagrams of vertical ribbons as units. -/
abbrev presentedSystem (U : Opens M) (G : Set C) : StackSystem where
  Obj := PresentedQuiver U G
  Dia := fun X Y => {T : SurfaceDiagram U X.1 Y.1 // T.IsColouredIn G}
  Iso := fun T T' => SurfaceDiagram.Isomorphic T.1 T'.1
  IsStack := fun F F' H => SurfaceDiagram.IsStack F.1 F'.1 H.1
  IsUnit := fun E => SurfaceDiagram.IsVertical E.1

/-- The relations of the stack system of the diagrams coloured by `G` are the relations of
their category. -/
theorem presentedSystem_rel (U : Opens M) (G : Set C) :
    (presentedSystem U G).Rel = presentedRibbonRel U G :=
  rfl

namespace PresentedRibbonCat

section Relations

variable (k : Type w) [CommRing k] {U : Opens M} {G : Set C} {X Y Z : PresentedQuiver U G}

/-- Isomorphic diagrams give the same morphism of the category of the diagrams coloured by
`G`. -/
theorem homOf_eq_of_isomorphic {T T' : X ⟶ Y} (h : T.1.Isomorphic T'.1) :
    homOf k T = homOf k T' :=
  congrArg (Free.embedding k (presentedSystem U G).Presented).map
    (StackSystem.homMk_eq_of_iso (S := presentedSystem U G) h)

/-- The composite of the morphisms of two diagrams coloured by `G` is the morphism of each of
their stacks, the first diagram below the second. -/
theorem homOf_comp_homOf {F : X ⟶ Y} {F' : Y ⟶ Z} {H : X ⟶ Z} (h : F.1.IsStack F'.1 H.1) :
    homOf k F ≫ homOf k F' = homOf k H :=
  ((Free.embedding k (presentedSystem U G).Presented).map_comp _ _).symm.trans
    (congrArg (Free.embedding k (presentedSystem U G).Presented).map
      (StackSystem.homMk_comp_homMk (S := presentedSystem U G) h))

/-- A diagram of vertical ribbons over a boundary gives the identity of that object. -/
theorem homOf_eq_id {E : X ⟶ X} (h : E.1.IsVertical) : homOf k E = 𝟙 (of k X) :=
  (congrArg (Free.embedding k (presentedSystem U G).Presented).map
    (StackSystem.homMk_eq_id (S := presentedSystem U G) h)).trans
    ((Free.embedding k (presentedSystem U G).Presented).map_id _)

/-- The objects of the category of the diagrams coloured by `G` are the boundaries coloured by
`G` and directed upwards. -/
theorem of_bijective : Function.Bijective (of k (U := U) (G := G)) :=
  StackSystem.obj_bijective (S := presentedSystem U G)

set_option backward.isDefEq.respectTransparency false in
/-- Every morphism of the category of the diagrams coloured by `G` is a linear combination of
composites of morphisms of diagrams: a property of morphisms holds for all of them if it holds
for the identities and for zero, and is kept by composing with the morphism of a diagram, by
sums and by multiples. -/
theorem hom_induction {motive : ∀ {P Q : PresentedRibbonCat k U G}, (P ⟶ Q) → Prop}
    (id : ∀ P : PresentedRibbonCat k U G, motive (𝟙 P))
    (comp_homOf : ∀ {P : PresentedRibbonCat k U G} {B Y : PresentedQuiver U G}
      (g : P ⟶ of k B) (T : B ⟶ Y), motive g → motive (g ≫ homOf k T))
    (zero : ∀ P Q : PresentedRibbonCat k U G, motive (0 : P ⟶ Q))
    (add : ∀ {P Q : PresentedRibbonCat k U G} (f g : P ⟶ Q), motive f → motive g →
      motive (f + g))
    (smul : ∀ {P Q : PresentedRibbonCat k U G} (a : k) (f : P ⟶ Q), motive f →
      motive (a • f))
    {P Q : PresentedRibbonCat k U G} (f : P ⟶ Q) : motive f := by
  have key : ∀ {A B : Paths (presentedSystem U G).Gen} (p : A ⟶ B),
      motive ((Free.embedding k (presentedSystem U G).Presented).map
        ((CategoryTheory.Quotient.functor (presentedSystem U G).Rel).map p)) := by
    intro A B p
    induction p using Paths.induction with
    | id =>
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      exact id _
    | comp p q ih =>
      rw [Functor.map_comp, Functor.map_comp]
      exact comp_homOf _ q ih
  induction f using Finsupp.induction_linear with
  | zero => exact zero P Q
  | add f g hf hg => exact add _ _ hf hg
  | single p r =>
    obtain ⟨p', rfl⟩ :=
      (CategoryTheory.Quotient.functor (presentedSystem U G).Rel).map_surjective p
    have e : (Finsupp.single
        ((CategoryTheory.Quotient.functor (presentedSystem U G).Rel).map p') r : P ⟶ Q) =
        r • (Free.embedding k (presentedSystem U G).Presented).map
          ((CategoryTheory.Quotient.functor (presentedSystem U G).Rel).map p') := by
      change _ = r • Finsupp.single _ (1 : k)
      rw [Finsupp.smul_single_one]
    rw [e]
    exact smul r _ (key p')

end Relations

section Lift

variable (k : Type w) [CommRing k] {U : Opens M} {G : Set C} {𝒟 : Type*} [Category 𝒟]
  [Preadditive 𝒟] [Linear k 𝒟] (o : PresentedQuiver U G → 𝒟)
  (c : ∀ {X Y : PresentedQuiver U G}, (X ⟶ Y) → (o X ⟶ o Y))
  (h_iso : ∀ {X Y : PresentedQuiver U G} {T T' : X ⟶ Y}, T.1.Isomorphic T'.1 → c T = c T')
  (h_stack : ∀ {X B Y : PresentedQuiver U G} {F : X ⟶ B} {F' : B ⟶ Y} {H : X ⟶ Y},
    F.1.IsStack F'.1 H.1 → c F ≫ c F' = c H)
  (h_vert : ∀ {X : PresentedQuiver U G} {E : X ⟶ X}, E.1.IsVertical → c E = 𝟙 (o X))

/-- The linear functor out of the category of the diagrams coloured by `G` that sends a boundary
`X` to the object `o X` and the morphism of a diagram `T` to the morphism `c T`, for values `c`
that satisfy the three relations of the category: isomorphic diagrams have the same value, the
composite of the values of two diagrams is the value of each of their stacks, and a diagram of
vertical ribbons has an identity as its value. -/
def lift : PresentedRibbonCat k U G ⥤ 𝒟 :=
  freeLift k (StackSystem.lift (S := presentedSystem U G) o c h_iso h_stack h_vert)

/-- The functor with given values on diagrams is additive. -/
instance lift_additive : (lift k o c h_iso h_stack h_vert).Additive :=
  freeLift_additive k (StackSystem.lift (S := presentedSystem U G) o c h_iso h_stack h_vert)

/-- The functor with given values on diagrams is `k`-linear. -/
instance lift_linear : (lift k o c h_iso h_stack h_vert).Linear k :=
  freeLift_linear k (StackSystem.lift (S := presentedSystem U G) o c h_iso h_stack h_vert)

/-- The functor with given values on diagrams sends a boundary to its given object. -/
theorem lift_obj (X : PresentedQuiver U G) :
    (lift k o c h_iso h_stack h_vert).obj (of k X) = o X :=
  rfl

/-- The functor with given values on diagrams sends the morphism of a diagram to its value. -/
theorem lift_map_homOf {X Y : PresentedQuiver U G} (T : X ⟶ Y) :
    (lift k o c h_iso h_stack h_vert).map (homOf k T) = c T :=
  (freeLift_map_embedding k _ _).trans
    (StackSystem.lift_map_homMk (S := presentedSystem U G) o c h_iso h_stack h_vert T)

end Lift

section Coupons

variable (k : Type w) [CommRing k] {U : Opens M} {G : Set C} {X Y : PresentedQuiver U G}

/-- Isomorphic diagrams have coupons of the same colours. -/
theorem _root_.RibbonGraphB.SurfaceDiagram.Isomorphic.coupon_colours_eq
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {T T' : SurfaceDiagram U A B}
    (h : T.Isomorphic T') : Prod.snd '' T.figure.2 = Prod.snd '' T'.figure.2 := by
  induction h with
  | rel S S' h =>
    obtain ⟨H, -, -, -, -, h⟩ | h := h
    · rw [← image_snd_forgetParameters S'.figure, h, image_snd_forgetParameters]
      simp only [SurfaceFigure.mapSpace, image_image]
    · exact h.coupon_colours_eq
  | refl S => rfl
  | symm S S' _ ih => exact ih.symm
  | trans S S' S'' _ _ ih ih' => exact ih.trans ih'

/-- Over a non-zero ring of coefficients, two diagrams coloured by `G` that give the same
morphism of their category have coupons of the same colours: the relations of the category do
not change the colours of the coupons. -/
theorem coupon_colours_eq_of_homOf_eq [Nontrivial k] {T T' : X ⟶ Y}
    (h : homOf k T = homOf k T') : Prod.snd '' T.1.figure.2 = Prod.snd '' T'.1.figure.2 := by
  have h1 : (presentedSystem U G).homMk T = (presentedSystem U G).homMk T' :=
    Finsupp.single_left_injective (one_ne_zero (α := k)) h
  have hiso : ∀ {A B : PresentedQuiver U G} {D D' : A ⟶ B},
      D.1.Isomorphic D'.1 → (fun s : Set (Arrow C) => s ∪ Prod.snd '' D.1.figure.2) =
        fun s => s ∪ Prod.snd '' D'.1.figure.2 := fun r => by
    rw [r.coupon_colours_eq]
  have hstack : ∀ {A B E : PresentedQuiver U G} {D₁ : A ⟶ B} {D₂ : B ⟶ E} {D : A ⟶ E},
      D₁.1.IsStack D₂.1 D.1 →
      ((fun s : Set (Arrow C) => s ∪ Prod.snd '' D₂.1.figure.2) ∘
        fun s => s ∪ Prod.snd '' D₁.1.figure.2) = fun s => s ∪ Prod.snd '' D.1.figure.2 := by
    intro A B E D₁ D₂ D r
    have e : Prod.snd '' D.1.figure.2 =
        Prod.snd '' D₁.1.figure.2 ∪ Prod.snd '' D₂.1.figure.2 := by
      rw [r.2, image_union]
      simp only [SurfaceFigure.mapSpace, image_image]
    funext s
    change (s ∪ Prod.snd '' D₁.1.figure.2) ∪ Prod.snd '' D₂.1.figure.2 =
      s ∪ Prod.snd '' D.1.figure.2
    rw [e, union_assoc]
  have hunit : ∀ {A : PresentedQuiver U G} {E : A ⟶ A},
      E.1.IsVertical → (fun s : Set (Arrow C) => s ∪ Prod.snd '' E.1.figure.2) = id := by
    intro A E r
    have r' : E.1.figure = A.1.cylinder := r
    funext s
    change s ∪ Prod.snd '' E.1.figure.2 = s
    rw [r']
    simp [SurfaceBoundary.cylinder]
  obtain ⟨F, hF⟩ : ∃ F : (presentedSystem U G).Presented ⥤
      SingleObj (Function.End (Set (Arrow C))),
      ∀ {A B : PresentedQuiver U G} (D : A ⟶ B),
        F.map ((presentedSystem U G).homMk D) = fun s => s ∪ Prod.snd '' D.1.figure.2 :=
    ⟨StackSystem.lift (S := presentedSystem U G) (fun _ => SingleObj.star _)
      (fun D => (fun s : Set (Arrow C) => s ∪ Prod.snd '' D.1.figure.2)) hiso hstack hunit,
      fun D => StackSystem.lift_map_homMk (S := presentedSystem U G) _ _ hiso hstack hunit D⟩
  have h2 := congrArg F.map h1
  rw [hF, hF] at h2
  have h3 := congrFun h2 ∅
  simpa using h3

end Coupons

end PresentedRibbonCat

/-! ### The relations of the skein category of the presentation -/

namespace PresentedSkeinCat

section Relations

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {U : Opens M} {G : Set C} {X Y Z : PresentedQuiver U G}

/-- Isomorphic diagrams give the same morphism of the skein category of the presentation. -/
theorem homMk_eq_of_isomorphic {T T' : X ⟶ Y} (h : T.1.Isomorphic T'.1) :
    homMk k hθ T = homMk k hθ T' :=
  congrArg (proj k hθ U G).map (PresentedRibbonCat.homOf_eq_of_isomorphic k h)

/-- The composite of the morphisms of two diagrams is the morphism of each of their stacks, the
first diagram below the second. -/
theorem homMk_comp_homMk {F : X ⟶ Y} {F' : Y ⟶ Z} {H : X ⟶ Z} (h : F.1.IsStack F'.1 H.1) :
    homMk k hθ F ≫ homMk k hθ F' = homMk k hθ H :=
  ((proj k hθ U G).map_comp _ _).symm.trans
    (congrArg (proj k hθ U G).map (PresentedRibbonCat.homOf_comp_homOf k h))

/-- A diagram of vertical ribbons over a boundary gives the identity of that object. -/
theorem homMk_eq_id {E : X ⟶ X} (h : E.1.IsVertical) : homMk k hθ E = 𝟙 (obj k hθ X) :=
  (congrArg (proj k hθ U G).map (PresentedRibbonCat.homOf_eq_id k h)).trans
    ((proj k hθ U G).map_id _)

/-- The skein relation: a linear combination of diagrams coloured by `G` that vanishes in a
cube is zero in the skein category of the presentation. -/
theorem sum_smul_homMk_eq_zero {n : ℕ} (c : Fin n → k) (T : Fin n → (X ⟶ Y))
    (h : SurfaceDiagram.IsCubeRelation k θ c (fun i => (T i).1)) :
    ∑ i, c i • homMk k hθ (T i) = 0 := by
  have h0 : (proj k hθ U G).map
      (0 : PresentedRibbonCat.of k X ⟶ PresentedRibbonCat.of k Y) = 0 :=
    Functor.map_zero _ _ _
  have e : (proj k hθ U G).map (∑ i, c i • PresentedRibbonCat.homOf k (T i)) = 0 := by
    rw [← h0]
    refine CategoryTheory.Quotient.sound _ ?_
    change _ - 0 ∈ relatorIdeal k _ _ _ _
    rw [sub_zero]
    exact mem_relatorIdeal k (PresentedRibbonCat.of k) (presentedSkeinRelators k θ U G)
      (r := ⟨X, Y, ∑ i, c i • PresentedRibbonCat.homOf k (T i)⟩) ⟨X, Y, n, c, T, h, rfl⟩
  rw [Functor.map_sum] at e
  simp only [Functor.map_smul] at e
  exact e

/-- The objects of the skein category of the presentation are the boundaries over the surface
that are coloured by `G` and directed upwards. -/
theorem obj_bijective : Function.Bijective (obj k hθ (U := U) (G := G)) :=
  Function.Bijective.comp
    (⟨fun _ _ h => congrArg
        (fun P : PresentedSkeinCat k hθ U G => (P.as : PresentedRibbonCat k U G)) h,
      fun P => ⟨P.as, rfl⟩⟩ : Function.Bijective (proj k hθ U G).obj)
    (PresentedRibbonCat.of_bijective k)

/-- Every morphism of the skein category of the presentation is the class of a morphism of the
category of the diagrams coloured by `G`. -/
theorem proj_map_surjective (P Q : PresentedRibbonCat k U G) :
    Function.Surjective ((proj k hθ U G).map (X := P) (Y := Q)) :=
  (CategoryTheory.Quotient.functor
    (relatorRel k (PresentedRibbonCat.of k) (presentedSkeinRelators k θ U G))).map_surjective

/-- Every morphism of the skein category of the presentation is a linear combination of
composites of morphisms of diagrams: a property of morphisms holds for all of them if it holds
for the identities and for zero, and is kept by composing with the morphism of a diagram, by
sums and by multiples. -/
theorem hom_induction {motive : ∀ {P Q : PresentedSkeinCat k hθ U G}, (P ⟶ Q) → Prop}
    (id : ∀ P : PresentedSkeinCat k hθ U G, motive (𝟙 P))
    (comp_homMk : ∀ {P : PresentedSkeinCat k hθ U G} {B Y : PresentedQuiver U G}
      (g : P ⟶ obj k hθ B) (T : B ⟶ Y), motive g → motive (g ≫ homMk k hθ T))
    (zero : ∀ P Q : PresentedSkeinCat k hθ U G, motive (0 : P ⟶ Q))
    (add : ∀ {P Q : PresentedSkeinCat k hθ U G} (f g : P ⟶ Q), motive f → motive g →
      motive (f + g))
    (smul : ∀ {P Q : PresentedSkeinCat k hθ U G} (a : k) (f : P ⟶ Q), motive f →
      motive (a • f))
    {P Q : PresentedSkeinCat k hθ U G} (f : P ⟶ Q) : motive f := by
  have key : ∀ {P' Q' : PresentedRibbonCat k U G} (f' : P' ⟶ Q'),
      motive ((proj k hθ U G).map f') := by
    intro P' Q' f'
    induction f' using PresentedRibbonCat.hom_induction with
    | id P' =>
      rw [CategoryTheory.Functor.map_id]
      exact id _
    | comp_homOf g T ih =>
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
  obtain ⟨f', rfl⟩ := proj_map_surjective k hθ P.as Q.as f
  exact key f'

end Relations

/-! ### Functors out of the skein category of the presentation -/

section Lift

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {U : Opens M} {G : Set C} {𝒟 : Type*}
  [Category 𝒟] [Preadditive 𝒟]
  [Linear k 𝒟] (o : PresentedQuiver U G → 𝒟)
  (c : ∀ {X Y : PresentedQuiver U G}, (X ⟶ Y) → (o X ⟶ o Y))
  (h_iso : ∀ {X Y : PresentedQuiver U G} {T T' : X ⟶ Y}, T.1.Isomorphic T'.1 → c T = c T')
  (h_stack : ∀ {X B Y : PresentedQuiver U G} {F : X ⟶ B} {F' : B ⟶ Y} {H : X ⟶ Y},
    F.1.IsStack F'.1 H.1 → c F ≫ c F' = c H)
  (h_vert : ∀ {X : PresentedQuiver U G} {E : X ⟶ X}, E.1.IsVertical → c E = 𝟙 (o X))
  (h_cube : ∀ {X Y : PresentedQuiver U G} {n : ℕ} (a : Fin n → k) (T : Fin n → (X ⟶ Y)),
    SurfaceDiagram.IsCubeRelation k θ a (fun i => (T i).1) → ∑ i, a i • c (T i) = 0)

include h_cube in
/-- Values on diagrams that vanish on the linear combinations vanishing in a cube give a
functor out of the category of the diagrams coloured by `G` that sends the relators to zero. -/
theorem lift_map_relator
    (r : Σ X Y : PresentedQuiver U G,
      (PresentedRibbonCat.of k X ⟶ PresentedRibbonCat.of k Y))
    (hr : r ∈ presentedSkeinRelators k θ U G) :
    (PresentedRibbonCat.lift k o c h_iso h_stack h_vert).map r.2.2 = 0 := by
  obtain ⟨X, Y, n, a, T, h, rfl⟩ := hr
  change (PresentedRibbonCat.lift k o c h_iso h_stack h_vert).map
    (∑ i, a i • PresentedRibbonCat.homOf k (T i)) = 0
  rw [Functor.map_sum]
  simp only [Functor.map_smul, PresentedRibbonCat.lift_map_homOf]
  exact h_cube a T h

/-- The functor out of the skein category of the presentation that sends a boundary `X` to the
object `o X` and the morphism of a diagram `T` to the morphism `c T`, for values `c` that
satisfy the four relations: isomorphic diagrams have the same value, the composite of the values
of two diagrams is the value of each of their stacks, a diagram of vertical ribbons has an
identity as its value, and a linear combination of diagrams that vanishes in a cube has the
value zero. -/
def lift : PresentedSkeinCat k hθ U G ⥤ 𝒟 :=
  CategoryTheory.Quotient.lift
    (relatorRel k (PresentedRibbonCat.of k) (presentedSkeinRelators k θ U G))
    (PresentedRibbonCat.lift k o c h_iso h_stack h_vert) fun _ _ _ _ h =>
      map_eq_of_relatorRel k (PresentedRibbonCat.of k) (presentedSkeinRelators k θ U G)
        (PresentedRibbonCat.lift k o c h_iso h_stack h_vert)
        (lift_map_relator k o c h_iso h_stack h_vert h_cube) h

/-- The functor with given values on diagrams sends a boundary to its given object. -/
theorem lift_obj (X : PresentedQuiver U G) :
    (lift k hθ o c h_iso h_stack h_vert h_cube).obj (obj k hθ X) = o X :=
  rfl

/-- The functor with given values on diagrams sends the morphism of a diagram to its value. -/
theorem lift_map_homMk {X Y : PresentedQuiver U G} (T : X ⟶ Y) :
    (lift k hθ o c h_iso h_stack h_vert h_cube).map (homMk k hθ T) = c T :=
  PresentedRibbonCat.lift_map_homOf k o c h_iso h_stack h_vert T

/-- The functor with given values on diagrams is additive. -/
theorem lift_additive : (lift k hθ o c h_iso h_stack h_vert h_cube).Additive where
  map_add {_ _} f g := Quot.induction_on₂ f g fun _ _ =>
    (PresentedRibbonCat.lift k o c h_iso h_stack h_vert).map_add

/-- The functor with given values on diagrams is linear. -/
theorem lift_linear :
    haveI := lift_additive k hθ o c h_iso h_stack h_vert h_cube
    (lift k hθ o c h_iso h_stack h_vert h_cube).Linear k :=
  haveI := lift_additive k hθ o c h_iso h_stack h_vert h_cube
  { map_smul := fun {_ _} f r => Quot.induction_on f fun f' =>
      (PresentedRibbonCat.lift k o c h_iso h_stack h_vert).map_smul r f' }

end Lift

/-! ### Functors that send the relators to zero -/

section Desc

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {U : Opens M} {G : Set C} {𝒟 : Type*}
  [Category 𝒟] [Preadditive 𝒟]
  [Linear k 𝒟] (F₀ : PresentedRibbonCat k U G ⥤ 𝒟) [F₀.Additive] [F₀.Linear k]
  (h : ∀ {X Y : PresentedQuiver U G} {n : ℕ} (a : Fin n → k) (T : Fin n → (X ⟶ Y)),
    SurfaceDiagram.IsCubeRelation k θ a (fun i => (T i).1) →
      ∑ i, a i • F₀.map (PresentedRibbonCat.homOf k (T i)) = 0)

include h in
/-- A linear functor on the category of the diagrams coloured by `G` that sends to zero the
linear combinations of diagrams vanishing in a cube sends every relator to zero. -/
theorem map_relator_eq_zero
    (r : Σ X Y : PresentedQuiver U G,
      (PresentedRibbonCat.of k X ⟶ PresentedRibbonCat.of k Y))
    (hr : r ∈ presentedSkeinRelators k θ U G) : F₀.map r.2.2 = 0 := by
  obtain ⟨X, Y, n, a, T, hc, rfl⟩ := hr
  change F₀.map (∑ i, a i • PresentedRibbonCat.homOf k (T i)) = 0
  rw [Functor.map_sum]
  simp only [Functor.map_smul]
  exact h a T hc

/-- The functor on the skein category of the presentation induced by a linear functor on the
category of the diagrams coloured by `G` that sends to zero the linear combinations of diagrams
vanishing in a cube. -/
def desc : PresentedSkeinCat k hθ U G ⥤ 𝒟 :=
  CategoryTheory.Quotient.lift
    (relatorRel k (PresentedRibbonCat.of k) (presentedSkeinRelators k θ U G)) F₀
    fun _ _ _ _ hfg => map_eq_of_relatorRel k (PresentedRibbonCat.of k)
      (presentedSkeinRelators k θ U G) F₀ (map_relator_eq_zero k F₀ h) hfg

/-- The induced functor, after the functor to the skein category, is the given functor. -/
theorem proj_comp_desc : proj k hθ U G ⋙ desc k hθ F₀ h = F₀ :=
  CategoryTheory.Quotient.lift_spec _ _ _

/-- The induced functor is additive. -/
theorem desc_additive : (desc k hθ F₀ h).Additive where
  map_add {_ _} f g := Quot.induction_on₂ f g fun _ _ => F₀.map_add

/-- The induced functor is linear. -/
theorem desc_linear :
    haveI := desc_additive k hθ F₀ h
    (desc k hθ F₀ h).Linear k :=
  haveI := desc_additive k hθ F₀ h
  { map_smul := fun {_ _} f r => Quot.induction_on f fun f' => F₀.map_smul r f' }

end Desc

/-! ### The functor to the skein category of all colours -/

section ToSkein

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) (U : Opens M) (G : Set C)

/-- The functor from the skein category of the presentation to the skein category of all
colours: a boundary coloured by `G` and directed upwards goes to the same boundary, and the
morphism of a diagram coloured by `G` to the morphism of the same diagram. -/
def toSkein : PresentedSkeinCat k hθ U G ⥤ SkeinCat k θ U :=
  lift k hθ (fun X => SkeinCat.obj k θ X.1) (fun T => SkeinCat.homMk k θ T.1)
    (fun h => SkeinCat.homMk_eq_of_isomorphic k θ h)
    (fun h => SkeinCat.homMk_comp_homMk k θ h) (fun h => SkeinCat.homMk_eq_id k θ h)
    (fun a T h => SkeinCat.sum_smul_homMk_eq_zero k θ a (fun i => (T i).1) h)

variable {U G}

/-- The functor to the skein category of all colours keeps the boundaries. -/
theorem toSkein_obj (X : PresentedQuiver U G) :
    (toSkein k hθ U G).obj (obj k hθ X) = SkeinCat.obj k θ X.1 :=
  rfl

/-- The functor to the skein category of all colours sends the morphism of a diagram to the
morphism of the same diagram. -/
theorem toSkein_map_homMk {X Y : PresentedQuiver U G} (T : X ⟶ Y) :
    (toSkein k hθ U G).map (homMk k hθ T) = SkeinCat.homMk k θ T.1 :=
  lift_map_homMk k hθ (fun X => SkeinCat.obj k θ X.1) (fun T => SkeinCat.homMk k θ T.1)
    (fun h => SkeinCat.homMk_eq_of_isomorphic k θ h)
    (fun h => SkeinCat.homMk_comp_homMk k θ h) (fun h => SkeinCat.homMk_eq_id k θ h)
    (fun a T h => SkeinCat.sum_smul_homMk_eq_zero k θ a (fun i => (T i).1) h) T

variable (U G)

/-- The functor to the skein category of all colours is additive. -/
theorem toSkein_additive : (toSkein k hθ U G).Additive :=
  lift_additive k hθ (fun X => SkeinCat.obj k θ X.1) (fun T => SkeinCat.homMk k θ T.1)
    (fun h => SkeinCat.homMk_eq_of_isomorphic k θ h)
    (fun h => SkeinCat.homMk_comp_homMk k θ h) (fun h => SkeinCat.homMk_eq_id k θ h)
    (fun a T h => SkeinCat.sum_smul_homMk_eq_zero k θ a (fun i => (T i).1) h)

/-- The functor to the skein category of all colours is linear. -/
theorem toSkein_linear :
    haveI := toSkein_additive k hθ U G
    (toSkein k hθ U G).Linear k :=
  lift_linear k hθ (fun X => SkeinCat.obj k θ X.1) (fun T => SkeinCat.homMk k θ T.1)
    (fun h => SkeinCat.homMk_eq_of_isomorphic k θ h)
    (fun h => SkeinCat.homMk_comp_homMk k θ h) (fun h => SkeinCat.homMk_eq_id k θ h)
    (fun a T h => SkeinCat.sum_smul_homMk_eq_zero k θ a (fun i => (T i).1) h)

end ToSkein

end PresentedSkeinCat

end RibbonGraphB

end
