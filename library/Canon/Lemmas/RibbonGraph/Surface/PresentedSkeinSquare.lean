/-
The skein category of a presented ribbon category over the open square of the plane: composable
diagrams have stacks, and the morphisms are combinations of classes of single diagrams.
-/
import Canon.Lemmas.RibbonGraph.Surface.PresentedSkeinPlane

/-!
# The skein category of a presentation over the open square

Over the open square of the plane every two composable ribbon diagrams have a stack, as the
diagrams over the square have. So there the composite of the morphisms of two diagrams is the
morphism of one diagram, and every morphism of the category of the diagrams coloured by a set
of generating colours, and of the skein category of the presentation, between two objects is a
linear combination of morphisms of single diagrams.

## Main statements

* `RibbonGraphB.SurfaceDiagram.exists_isStack_of_square`: over the open square every two
  composable diagrams have a stack.
* `RibbonGraphB.PresentedRibbonCat.mem_span_range_homOf_of_exists_isStack`,
  `RibbonGraphB.PresentedSkeinCat.mem_span_range_homMk_of_exists_isStack`: where composable
  diagrams have stacks, the morphisms between two objects are spanned by the morphisms of single
  diagrams.
* `RibbonGraphB.PresentedSkeinCat.mem_span_range_homMk_of_square`: so it is over the open
  square.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Over the open square of the plane every two composable diagrams have a stack: they are
diagrams over the square, which have one. -/
theorem SurfaceDiagram.exists_isStack_of_square
    {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C}
    (F : SurfaceDiagram openSquareOpens X Y) (F' : SurfaceDiagram openSquareOpens Y Z) :
    ∃ H : SurfaceDiagram openSquareOpens X Z, F.IsStack F' H := by
  obtain ⟨A, rfl⟩ : ∃ A : Boundary C, A.toSurface = X := ⟨_, Boundary.surfaceEquiv.right_inv X⟩
  obtain ⟨B, rfl⟩ : ∃ B : Boundary C, B.toSurface = Y := ⟨_, Boundary.surfaceEquiv.right_inv Y⟩
  obtain ⟨D, rfl⟩ : ∃ D : Boundary C, D.toSurface = Z := ⟨_, Boundary.surfaceEquiv.right_inv Z⟩
  obtain ⟨F₀, rfl⟩ : ∃ F₀ : Diagram A B, F₀.toSurface = F :=
    ⟨_, Diagram.surfaceEquiv.right_inv F⟩
  obtain ⟨F₀', rfl⟩ : ∃ F₀' : Diagram B D, F₀'.toSurface = F' :=
    ⟨_, Diagram.surfaceEquiv.right_inv F'⟩
  obtain ⟨H₀, hH⟩ := F₀.exists_isStack F₀'
  exact ⟨H₀.toSurface, (Diagram.isStack_toSurface_iff F₀ F₀' H₀).2 hH⟩

namespace PresentedRibbonCat

section Span

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] (k : Type w) [CommRing k] {U : Opens M}
  {G : Set C} {X Y : PresentedQuiver U G}

/-- Where every two composable diagrams coloured by `G` have a stack, every morphism of the
category of the diagrams coloured by `G`, from an object to an object, is a linear combination
of morphisms of single diagrams: a composite of diagrams is the morphism of a stack, and an
identity is the morphism of the vertical ribbons. -/
theorem mem_span_range_homOf_of_exists_isStack
    (hstack : ∀ {X Y Z : PresentedQuiver U G} (F : X ⟶ Y) (F' : Y ⟶ Z),
      ∃ H : X ⟶ Z, F.1.IsStack F'.1 H.1) (f : of k X ⟶ of k Y) :
    f ∈ Submodule.span k (Set.range fun T : X ⟶ Y => homOf k T) := by
  have key : ∀ {P Q : PresentedRibbonCat k U G} (f : P ⟶ Q)
      (X Y : PresentedQuiver U G) (hP : of k X = P) (hQ : of k Y = Q),
      eqToHom hP ≫ f ≫ eqToHom hQ.symm ∈
        Submodule.span k (Set.range fun T : X ⟶ Y => homOf k T) := by
    intro P Q f
    induction f using hom_induction with
    | id P =>
      intro X Y hP hQ
      subst hP
      obtain rfl := (of_bijective k).1 hQ
      obtain ⟨E, hE⟩ := Y.exists_isVertical
      simp only [eqToHom_refl, Category.id_comp]
      exact Submodule.subset_span ⟨E, homOf_eq_id k hE⟩
    | comp_homOf g T ih =>
      intro X Y hP hQ
      subst hP
      obtain rfl := (of_bijective k).1 hQ
      have hg := ih X _ rfl rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg ⊢
      refine Submodule.span_induction (p := fun g _ => g ≫ homOf k T ∈
        Submodule.span k (Set.range fun T : X ⟶ Y => homOf k T)) ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨T₁, rfl⟩
        obtain ⟨H, hH⟩ := hstack T₁ T
        exact Submodule.subset_span ⟨H, (homOf_comp_homOf k hH).symm⟩
      · rw [Limits.zero_comp]
        exact Submodule.zero_mem _
      · intro a b _ _ ha hb
        rw [Preadditive.add_comp]
        exact Submodule.add_mem _ ha hb
      · intro a x _ hx
        rw [Linear.smul_comp]
        exact Submodule.smul_mem _ a hx
    | zero P Q =>
      intro X Y hP hQ
      subst hP hQ
      simp only [Limits.zero_comp, Limits.comp_zero]
      exact Submodule.zero_mem _
    | add f g hf hg =>
      intro X Y hP hQ
      subst hP hQ
      have h1 := hf X Y rfl rfl
      have h2 := hg X Y rfl rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h1 h2 ⊢
      exact Submodule.add_mem _ h1 h2
    | smul a f hf =>
      intro X Y hP hQ
      subst hP hQ
      have h1 := hf X Y rfl rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h1 ⊢
      exact Submodule.smul_mem _ a h1
  have h := key f X Y rfl rfl
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h

end Span

end PresentedRibbonCat

/-- Over the open square of the plane every two composable diagrams coloured by `G` have a stack
coloured by `G`. -/
theorem PresentedQuiver.exists_isStack_of_square {G : Set C}
    {X Y Z : PresentedQuiver (C := C) openSquareOpens G} (F : X ⟶ Y) (F' : Y ⟶ Z) :
    ∃ H : X ⟶ Z, F.1.IsStack F'.1 H.1 := by
  obtain ⟨H, hH⟩ := F.1.exists_isStack_of_square F'.1
  exact ⟨⟨H, hH.isColouredIn F.2 F'.2⟩, hH⟩

namespace PresentedSkeinCat

section Span

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {U : Opens M} {G : Set C}
  {X Y : PresentedQuiver U G}

/-- Where every two composable diagrams coloured by `G` have a stack, every morphism of the
skein category of the presentation, from an object to an object, is a linear combination of
morphisms of single diagrams coloured by `G`. -/
theorem mem_span_range_homMk_of_exists_isStack
    (hstack : ∀ {X Y Z : PresentedQuiver U G} (F : X ⟶ Y) (F' : Y ⟶ Z),
      ∃ H : X ⟶ Z, F.1.IsStack F'.1 H.1) (f : obj k hθ X ⟶ obj k hθ Y) :
    f ∈ Submodule.span k (Set.range fun T : X ⟶ Y => homMk k hθ T) := by
  obtain ⟨f', rfl⟩ := proj_map_surjective k hθ (PresentedRibbonCat.of k X)
    (PresentedRibbonCat.of k Y) f
  refine Submodule.span_induction (p := fun g _ => (proj k hθ U G).map g ∈
    Submodule.span k (Set.range fun T : X ⟶ Y => homMk k hθ T)) ?_ ?_ ?_ ?_
    (PresentedRibbonCat.mem_span_range_homOf_of_exists_isStack k hstack f')
  · rintro _ ⟨T, rfl⟩
    exact Submodule.subset_span ⟨T, rfl⟩
  · rw [Functor.map_zero]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [Functor.map_add]
    exact Submodule.add_mem _ ha hb
  · intro a x _ hx
    rw [Functor.map_smul]
    exact Submodule.smul_mem _ a hx

end Span

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {G : Set C}
  {X Y Z : PresentedQuiver (C := C) openSquareOpens G}

/-- Over the open square of the plane the composite of the morphisms of two diagrams coloured by
`G`, in the skein category of the presentation, is the morphism of one diagram coloured by `G`,
a stack of the two. -/
theorem exists_homMk_comp_of_square (F : X ⟶ Y) (F' : Y ⟶ Z) :
    ∃ H : X ⟶ Z, F.1.IsStack F'.1 H.1 ∧ homMk k hθ F ≫ homMk k hθ F' = homMk k hθ H := by
  obtain ⟨H, hH⟩ := PresentedQuiver.exists_isStack_of_square F F'
  exact ⟨H, hH, homMk_comp_homMk k hθ hH⟩

/-- Over the open square of the plane every morphism of the skein category of the presentation,
from an object to an object, is a linear combination of morphisms of single diagrams coloured
by `G`. -/
theorem mem_span_range_homMk_of_square (f : obj k hθ X ⟶ obj k hθ Y) :
    f ∈ Submodule.span k (Set.range fun T : X ⟶ Y => homMk k hθ T) :=
  mem_span_range_homMk_of_exists_isStack k hθ PresentedQuiver.exists_isStack_of_square f

end PresentedSkeinCat

end RibbonGraphB

end
