import Canon.Other.Proofs.HigherCategory.Quasicategory.Adjunction
import Canon.Other.Proofs.HigherCategory.Quasicategory.Sifted
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.PathGroupoid
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Composition triangles in the quasicategory of functors

A map out of a cylinder is an edge of the simplicial set of functors, and a composition triangle
is a `2`-simplex there. For a quasicategory of values this is an equation in the homotopy category
of functors.
-/

open CategoryTheory Opposite MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
open SSet.Truncated.HomotopyCategory₂

universe u

namespace SSet

variable {X Y : SSet.{u}}

/-- `σ : X × Δ² ⟶ Y` is a composition triangle for three natural transformations, given as maps
out of cylinders. -/
def IsCompositionTriangle (σ : X ⊗ Δ[2] ⟶ Y) (first second composite : X ⊗ Δ[1] ⟶ Y) : Prop :=
  X ◁ stdSimplex.map (SimplexCategory.δ 2) ≫ σ = first ∧
    X ◁ stdSimplex.map (SimplexCategory.δ 0) ≫ σ = second ∧
      X ◁ stdSimplex.map (SimplexCategory.δ 1) ≫ σ = composite

theorem funEdge_edge {f g : X ⟶ Y} (φ : X ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ φ = f) (h₁ : ι₁ ≫ φ = g) :
    (funEdge φ h₀ h₁).edge = yonedaEquiv (curry φ) :=
  rfl

theorem funEdge_fst (f : X ⟶ Y) :
    funEdge (fst X Δ[1] ≫ f) (ι₀_fst_assoc X f) (ι₁_fst_assoc X f) =
      Edge.id (homVertex_o f) := by
  refine Edge.ext ?_
  rw [funEdge_edge, Edge.id_edge]
  show _ = ((ihom X).obj Y).σ 0 (yonedaEquiv (curry (fst X Δ[0] ≫ f)))
  rw [← stdSimplex.yonedaEquiv_σ_comp, ← curry_natural_left, whiskerLeft_fst_assoc]

/-- Composition triangles are the `2`-simplices of the simplicial set of functors with the given
faces. -/
theorem isCompositionTriangle_iff {f g k : X ⟶ Y} {a b c : X ⊗ Δ[1] ⟶ Y}
    (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g) (b₀ : ι₀ ≫ b = g) (b₁ : ι₁ ≫ b = k)
    (c₀ : ι₀ ≫ c = f) (c₁ : ι₁ ≫ c = k) :
    (∃ σ : X ⊗ Δ[2] ⟶ Y, IsCompositionTriangle σ a b c) ↔
      Nonempty (Edge.CompStruct (funEdge a a₀ a₁) (funEdge b b₀ b₁) (funEdge c c₀ c₁)) := by
  constructor
  · rintro ⟨σ, h₂, h₀, h₁⟩
    exact ⟨Edge.CompStruct.mk (yonedaEquiv (curry σ))
      ((δ_yonedaEquiv_curry σ 2).trans (congrArg (fun ψ ↦ yonedaEquiv (curry ψ)) h₂))
      ((δ_yonedaEquiv_curry σ 0).trans (congrArg (fun ψ ↦ yonedaEquiv (curry ψ)) h₀))
      ((δ_yonedaEquiv_curry σ 1).trans (congrArg (fun ψ ↦ yonedaEquiv (curry ψ)) h₁))⟩
  · rintro ⟨s⟩
    have hs : yonedaEquiv (curry (uncurry (yonedaEquiv.symm s.simplex))) = s.simplex := by
      rw [curry_uncurry, Equiv.apply_symm_apply]
    refine ⟨uncurry (yonedaEquiv.symm s.simplex),
      curry_injective (yonedaEquiv.injective ?_), curry_injective (yonedaEquiv.injective ?_),
      curry_injective (yonedaEquiv.injective ?_)⟩ <;> rw [← δ_yonedaEquiv_curry, hs]
    · exact s.d₂
    · exact s.d₀
    · exact s.d₁

/-- A composition triangle ending in an identity makes two classes inverse on that side. -/
theorem cylinderClass_comp_eq_id {f g : X ⟶ Y} {a b : X ⊗ Δ[1] ⟶ Y} (a₀ : ι₀ ≫ a = f)
    (a₁ : ι₁ ≫ a = g) (b₀ : ι₀ ≫ b = g) (b₁ : ι₁ ≫ b = f)
    (h : ∃ σ : X ⊗ Δ[2] ⟶ Y, IsCompositionTriangle σ a b (fst _ _ ≫ f)) :
    cylinderClass a a₀ a₁ ≫ cylinderClass b b₀ b₁ = 𝟙 _ := by
  rw [isCompositionTriangle_iff a₀ a₁ b₀ b₁ (ι₀_fst_assoc _ f) (ι₁_fst_assoc _ f), funEdge_fst]
    at h
  obtain ⟨s⟩ := h
  exact (Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated).trans
    (Truncated.HomotopyCategory.homMk_id _)

/-- Composition triangles at both adjoints give an adjunction. -/
theorem IsAdjunction.of_triangles {f : X ⟶ Y} {g : Y ⟶ X} {η : Homotopy (𝟙 X) (f ≫ g)}
    {ε : Homotopy (g ≫ f) (𝟙 Y)}
    (hl : ∃ σ : X ⊗ Δ[2] ⟶ Y,
      IsCompositionTriangle σ (η.h ≫ f) (f ▷ Δ[1] ≫ ε.h) (fst _ _ ≫ f))
    (hr : ∃ σ : Y ⊗ Δ[2] ⟶ X,
      IsCompositionTriangle σ (g ▷ Δ[1] ≫ η.h) (ε.h ≫ g) (fst _ _ ≫ g)) :
    IsAdjunction η ε :=
  ⟨cylinderClass_comp_eq_id _ _ _ _ hl, cylinderClass_comp_eq_id _ _ _ _ hr⟩

/-- A map of simplicial sets of functors respects classes of maps out of cylinders. -/
theorem cylinderClass_map_congr {W Z : SSet.{u}} (F : (ihom X).obj Y ⟶ (ihom W).obj Z)
    {f g : X ⟶ Y} {a a' : X ⊗ Δ[1] ⟶ Y} {a₀ : ι₀ ≫ a = f} {a₁ : ι₁ ≫ a = g}
    {a₀' : ι₀ ≫ a' = f} {a₁' : ι₁ ≫ a' = g}
    (h : cylinderClass a a₀ a₁ = cylinderClass a' a₀' a₁')
    {p q : W ⟶ Z} {b b' : W ⊗ Δ[1] ⟶ Z} {b₀ : ι₀ ≫ b = p} {b₁ : ι₁ ≫ b = q}
    {b₀' : ι₀ ≫ b' = p} {b₁' : ι₁ ≫ b' = q}
    (hf : F.app _ (homVertex_o f) = homVertex_o p) (hg : F.app _ (homVertex_o g) = homVertex_o q)
    (hb : curry b = curry a ≫ F) (hb' : curry b' = curry a' ≫ F) :
    cylinderClass b b₀ b₁ = cylinderClass b' b₀' b₁' := by
  have key : ∀ {x y : ((ihom W).obj Z) _⦋0⦌} (e e' : Edge x y),
      F.app _ (homVertex_o f) = x → F.app _ (homVertex_o g) = y →
      e.edge = F.app _ (funEdge a a₀ a₁).edge → e'.edge = F.app _ (funEdge a' a₀' a₁').edge →
      Truncated.HomotopyCategory.homMk e.toTruncated =
        Truncated.HomotopyCategory.homMk e'.toTruncated := by
    intro x y e e' hx hy he he'
    subst hx hy
    obtain rfl : e = (funEdge a a₀ a₁).map F := Edge.ext he
    obtain rfl : e' = (funEdge a' a₀' a₁').map F := Edge.ext he'
    exact congrArg (Truncated.mapHomotopyCategory ((truncation 2).map F)).map h
  refine key _ _ hf hg ?_ ?_
  · exact (congrArg yonedaEquiv hb).trans (yonedaEquiv_comp _ _)
  · exact (congrArg yonedaEquiv hb').trans (yonedaEquiv_comp _ _)

theorem ihom_map_app_homVertex {Z : SSet.{u}} (f : X ⟶ Y) (p : Y ⟶ Z) :
    ((ihom X).map p).app _ (homVertex_o f) = homVertex_o (f ≫ p) := by
  rw [homVertex_o, ← yonedaEquiv_comp, ← curry_natural_right, Category.assoc]
  rfl

/-- Whether a unit and a counit are an adjunction depends only on their classes. -/
theorem IsAdjunction.congr {f : X ⟶ Y} {g : Y ⟶ X} {η η' : Homotopy (𝟙 X) (f ≫ g)}
    {ε ε' : Homotopy (g ≫ f) (𝟙 Y)}
    (hη : cylinderClass η.h η.h₀ η.h₁ = cylinderClass η'.h η'.h₀ η'.h₁)
    (hε : cylinderClass ε.h ε.h₀ ε.h₁ = cylinderClass ε'.h ε'.h₀ ε'.h₁)
    (h : IsAdjunction η ε) : IsAdjunction η' ε' := by
  constructor
  · refine (congrArg₂ (· ≫ ·) ?_ ?_).symm.trans h.left_triangle
    · exact (cylinderClass_map_congr ((ihom X).map f) hη
        (by rw [ihom_map_app_homVertex, Category.id_comp])
        (by rw [ihom_map_app_homVertex, Category.assoc])
        (curry_natural_right _ _) (curry_natural_right _ _))
    · exact (cylinderClass_map_congr ((MonoidalClosed.pre f).app Y) hε
        (by rw [pre_app_homVertex]) (by rw [pre_app_homVertex, Category.comp_id])
        (curry_pre_app _ _).symm (curry_pre_app _ _).symm)
  · refine (congrArg₂ (· ≫ ·) ?_ ?_).symm.trans h.right_triangle
    · exact (cylinderClass_map_congr ((MonoidalClosed.pre g).app X) hη
        (by rw [pre_app_homVertex, Category.comp_id]) (by rw [pre_app_homVertex])
        (curry_pre_app _ _).symm (curry_pre_app _ _).symm)
    · exact (cylinderClass_map_congr ((ihom Y).map g) hε
        (by rw [ihom_map_app_homVertex, Category.assoc])
        (by rw [ihom_map_app_homVertex, Category.id_comp])
        (curry_natural_right _ _) (curry_natural_right _ _))

/-- From the homotopy category of a simplicial set to that of homotopy classes of edges, when the
truncation has the fillers of a quasicategory. -/
noncomputable def Truncated.HomotopyCategory.toClasses (V : Truncated.{u} 2)
    [Truncated.Quasicategory₂ V] : V.HomotopyCategory ⥤ Truncated.HomotopyCategory₂ V :=
  Truncated.HomotopyCategory.lift Truncated.HomotopyCategory₂.mk
    (fun e ↦ Truncated.HomotopyCategory₂.homMk e) (fun _ ↦ rfl) (fun s ↦ s.homotopyCategory₂_fac)

/-- Between quasicategories two classes compose to the identity exactly when a composition
triangle ends in the identity. -/
theorem cylinderClass_comp_eq_id_iff [Quasicategory Y] {f g : X ⟶ Y} {a b : X ⊗ Δ[1] ⟶ Y}
    (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g) (b₀ : ι₀ ≫ b = g) (b₁ : ι₁ ≫ b = f) :
    cylinderClass a a₀ a₁ ≫ cylinderClass b b₀ b₁ = 𝟙 _ ↔
      ∃ σ : X ⊗ Δ[2] ⟶ Y, IsCompositionTriangle σ a b (fst _ _ ≫ f) := by
  refine ⟨fun h ↦ ?_, cylinderClass_comp_eq_id a₀ a₁ b₀ b₁⟩
  let T := Truncated.HomotopyCategory.toClasses ((truncation 2).obj ((ihom X).obj Y))
  have h' := ((T.map_comp _ _).symm.trans (congrArg T.map h)).trans (T.map_id _)
  have ha : T.map (cylinderClass a a₀ a₁) =
      Truncated.HomotopyCategory₂.homMk (funEdge a a₀ a₁).toTruncated :=
    Truncated.HomotopyCategory.lift_map_homMk _ _ _ _ _
  have hb : T.map (cylinderClass b b₀ b₁) =
      Truncated.HomotopyCategory₂.homMk (funEdge b b₀ b₁).toTruncated :=
    Truncated.HomotopyCategory.lift_map_homMk _ _ _ _ _
  rw [isCompositionTriangle_iff a₀ a₁ b₀ b₁ (ι₀_fst_assoc _ f) (ι₁_fst_assoc _ f), funEdge_fst]
  obtain ⟨s⟩ := Truncated.Edge.CompStruct.nonempty_iff.2
    (((congrArg₂ (· ≫ ·) ha hb).symm.trans h').trans
      (Truncated.HomotopyCategory₂.homMk_id _).symm)
  exact ⟨Edge.CompStruct.ofTruncated s⟩

/-- Between quasicategories an adjunction is given by two composition triangles. -/
theorem isAdjunction_iff_triangles [Quasicategory X] [Quasicategory Y] {f : X ⟶ Y} {g : Y ⟶ X}
    (η : Homotopy (𝟙 X) (f ≫ g)) (ε : Homotopy (g ≫ f) (𝟙 Y)) :
    IsAdjunction η ε ↔
      (∃ σ : X ⊗ Δ[2] ⟶ Y,
        IsCompositionTriangle σ (η.h ≫ f) (f ▷ Δ[1] ≫ ε.h) (fst _ _ ≫ f)) ∧
      ∃ σ : Y ⊗ Δ[2] ⟶ X,
        IsCompositionTriangle σ (g ▷ Δ[1] ≫ η.h) (ε.h ≫ g) (fst _ _ ≫ g) :=
  ⟨fun h ↦ ⟨(cylinderClass_comp_eq_id_iff _ _ _ _).1 h.left_triangle,
      (cylinderClass_comp_eq_id_iff _ _ _ _).1 h.right_triangle⟩,
    fun h ↦ IsAdjunction.of_triangles h.1 h.2⟩

variable {A B : SSet.{0}} [Quasicategory A] [Quasicategory B]

/-- The natural transformation given by a homotopy, as a morphism of the homotopy category of
functors. -/
noncomputable def hFunHom {f g : A ⟶ B} (φ : A ⊗ Δ[1] ⟶ B) (h₀ : ι₀ ≫ φ = f)
    (h₁ : ι₁ ≫ φ = g) :
    (Truncated.HomotopyCategory₂.mk (A := (truncation 2).obj ((ihom A).obj B)) (homVertex_o f)) ⟶
      Truncated.HomotopyCategory₂.mk (homVertex_o g) :=
  homMk (funEdge φ h₀ h₁).toTruncated

/-- Between quasicategories an adjunction is given by the two triangle equalities in the homotopy
categories of functors. -/
theorem isAdjunction_iff_hFun {f : A ⟶ B} {g : B ⟶ A} (η : Homotopy (𝟙 A) (f ≫ g))
    (ε : Homotopy (g ≫ f) (𝟙 B)) :
    IsAdjunction η ε ↔
      hFunHom (η.h ≫ f) (f := f) (g := f ≫ g ≫ f) (by simp) (by simp) ≫
          hFunHom (f ▷ Δ[1] ≫ ε.h) (g := f) (by rw [← Category.assoc, ι₀_comp]; simp)
            (by rw [← Category.assoc, ι₁_comp]; simp) = 𝟙 _ ∧
        hFunHom (g ▷ Δ[1] ≫ η.h) (f := g) (g := g ≫ f ≫ g)
            (by rw [← Category.assoc, ι₀_comp]; simp)
            (by rw [← Category.assoc, ι₁_comp]; simp) ≫
          hFunHom (ε.h ≫ g) (g := g) (by simp) (by simp) = 𝟙 _ := by
  have key : ∀ {C D : SSet.{0}} [Quasicategory C] [Quasicategory D] {p q : C ⟶ D}
      {a b : C ⊗ Δ[1] ⟶ D} (a₀ : ι₀ ≫ a = p) (a₁ : ι₁ ≫ a = q) (b₀ : ι₀ ≫ b = q)
      (b₁ : ι₁ ≫ b = p), (∃ σ : C ⊗ Δ[2] ⟶ D, IsCompositionTriangle σ a b (fst _ _ ≫ p)) ↔
        hFunHom a a₀ a₁ ≫ hFunHom b b₀ b₁ = 𝟙 _ := fun {C D} _ _ {p q a b} a₀ a₁ b₀ b₁ ↦ by
    rw [isCompositionTriangle_iff a₀ a₁ b₀ b₁ (ι₀_fst_assoc _ p) (ι₁_fst_assoc _ p), funEdge_fst]
    refine Iff.trans ?_ Truncated.Edge.CompStruct.nonempty_iff
    exact ⟨fun ⟨s⟩ ↦ ⟨s.toTruncated⟩, fun ⟨s⟩ ↦ ⟨Edge.CompStruct.ofTruncated s⟩⟩
  rw [isAdjunction_iff_triangles]
  exact and_congr (key _ _ _ _) (key _ _ _ _)

end SSet
