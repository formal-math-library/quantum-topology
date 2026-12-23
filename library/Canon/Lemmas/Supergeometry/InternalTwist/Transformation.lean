import Canon.Lemmas.Supergeometry.InternalTwist.Functor
import Canon.Lemmas.Supergeometry.TensorFrames
import Canon.Supergeometry.EuclideanLine.FieldTheory.Scalars
import Mathlib.CategoryTheory.Category.Basic

/-!
# Natural transformations of internal functors

A natural transformation between two functors `F` and `G` from the bordism category over a manifold
to the category `TA` of topological algebras is a pair `(n, ν)`.  Here `n` is a functor from the
objects to the bimodules, and `ν` is a natural transformation of symmetric monoidal functors that
gives for a bordism `B` from `A₀` to `A₁` a map of bimodules `G(B) ⊗ n(A₀) → n(A₁) ⊗ F(B)`.  The
algebras are real; the bimodules `n(A₀)` may be real or complex.

## Main definitions

* `Supermanifold.BimoduleSheaf.Composite B₂ B₁`: the composites of two bimodules.
* `Supermanifold.BimoduleFunctor F G`: the functors `n` with source `F` and target `G`.
* `Supermanifold.InternalFunctor.Transformation F G`: the natural transformations from `F` to `G`,
  with their isomorphisms.
-/

open CategoryTheory TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf FurtherNotions
open LineBordism.Over (refl Gluing)

/-- A **composite** of two bimodules `B₂` and `B₁`: a bimodule with a bilinear map that makes it the
tensor product over the algebra in the middle.  There is always one:
`BimoduleSheaf.exists_isComposite`. -/
structure BimoduleSheaf.Composite {S : Supermanifold.{u}} {A₂ A₁ A₀ : AlgebraSheaf S}
    (B₂ : BimoduleSheaf A₂ A₁) (B₁ : BimoduleSheaf A₁ A₀) where
  /-- The bimodule. -/
  bimodule : BimoduleSheaf A₂ A₀
  /-- The tensor product of sections. -/
  tmul : Bilinear B₂.obj B₁.obj bimodule.obj
  isComposite : BimoduleSheaf.IsComposite tmul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type u}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]

/-- A **functor from objects over `X` to bimodules** with source `F` and target `G`: a functor of
symmetric monoidal categories with flip that are fibred over supermanifolds, whose value at an
object is a bimodule over the algebras that `G`, on the left, and `F`, on the right, assign to it.
The values are bimodules over `𝕜`, by default the real numbers: for `𝕜 = ℂ` they are bimodules over
the complexified algebras, and tensor products are taken over the complex functions.  The
isomorphism of the functions with values in `𝕜` with the bimodule of an empty object is given by the
image `one` of the function `1`. -/
structure BimoduleFunctor (F G : ObjectFunctor I X) (𝕜 : Type := ℝ) [RCLike 𝕜] where
  /-- The bimodule of an object. -/
  obj : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S), BimoduleSheaf (G.obj A) (F.obj A)
  /-- The multiplication of its sections by numbers. -/
  scalars : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S), Scalars 𝕜 (obj A).obj
  left_scalars : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) U a c x,
    (obj A).left.app U a ((scalars A).app U c x) = (scalars A).app U c ((obj A).left.app U a x)
  right_scalars : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) U c x a,
    (obj A).right.app U ((scalars A).app U c x) a = (scalars A).app U c ((obj A).right.app U x a)
  /-- The map of bimodules of a map of objects. -/
  map : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A' : LineObject.Over I X S'}
    {A : LineObject.Over I X S} (φ : LineObject.Over.Map f A' A),
      BimoduleSheaf.Map (G.map φ) (F.map φ) (obj A') (obj A)
  map_scalars : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A' : LineObject.Over I X S'}
    {A : LineObject.Over I X S} (φ : LineObject.Over.Map f A' A) U c x,
      (map φ).app U ((scalars A).app U c x) = (scalars A').app _ c ((map φ).app U x)
  map_id : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) U x, (map (.id A)).app U x = x
  map_comp : ∀ {S'' S' S : Supermanifold.{u}} {g : Hom S'' S'} {f : Hom S' S}
    {A'' : LineObject.Over I X S''} {A' : LineObject.Over I X S'} {A : LineObject.Over I X S}
    (φ : LineObject.Over.Map f A' A) (ψ : LineObject.Over.Map g A'' A') U x,
      (map (φ.comp ψ)).app U x = (map ψ).app _ ((map φ).app U x)
  map_flip : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) U x,
    (map A.flip).app U x = (obj A).obj.parity U x
  /-- The bilinear map of a disjoint union. -/
  union : ∀ {S : Supermanifold.{u}} {A C D : LineObject.Over I X S}, LineObject.Over.Union A C D →
    Bilinear (obj A).obj (obj C).obj (obj D).obj
  isTensor_union : ∀ {S : Supermanifold.{u}} {A C D : LineObject.Over I X S}
    (w : LineObject.Over.Union A C D), (scalars A).IsTensor (scalars C) (scalars D) (union w)
  left_union : ∀ {S : Supermanifold.{u}} {A C D : LineObject.Over I X S}
    (w : LineObject.Over.Union A C D) U a c x y p q, (obj A).obj.HasDegree x p →
      (G.obj C).obj.HasDegree c q →
        (obj D).left.app U ((G.union w).app U a c) ((union w).app U x y) =
          (-1 : ℤ) ^ (p * q) • (union w).app U ((obj A).left.app U a x) ((obj C).left.app U c y)
  right_union : ∀ {S : Supermanifold.{u}} {A C D : LineObject.Over I X S}
    (w : LineObject.Over.Union A C D) U x y a c p q, (F.obj A).obj.HasDegree a p →
      (obj C).obj.HasDegree y q →
        (obj D).right.app U ((union w).app U x y) ((F.union w).app U a c) =
          (-1 : ℤ) ^ (p * q) • (union w).app U ((obj A).right.app U x a) ((obj C).right.app U y c)
  map_union : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A' C' D' : LineObject.Over I X S'}
    {A C D : LineObject.Over I X S} (w' : LineObject.Over.Union A' C' D')
    (w : LineObject.Over.Union A C D) (φ : LineObject.Over.Map f A' A)
    (ψ : LineObject.Over.Map f C' C) (χ : LineObject.Over.Map f D' D),
      χ.toMap.comp w'.left = w.left.comp φ.toMap → χ.toMap.comp w'.right = w.right.comp ψ.toMap →
      ∀ U x y, (map χ).app U ((union w).app U x y) =
        (union w').app _ ((map φ).app U x) ((map ψ).app U y)
  union_comm : ∀ {S : Supermanifold.{u}} {A C D : LineObject.Over I X S}
    (w : LineObject.Over.Union A C D) (w' : LineObject.Over.Union C A D), w.left = w'.right →
      w.right = w'.left → ∀ U x y p q, (obj A).obj.HasDegree x p → (obj C).obj.HasDegree y q →
        (union w).app U x y = (-1 : ℤ) ^ (p * q) • (union w').app U y x
  union_assoc : ∀ {S : Supermanifold.{u}} {A₁ A₂ A₃ A₁₂ A₂₃ A : LineObject.Over I X S}
    (w₁₂ : LineObject.Over.Union A₁ A₂ A₁₂) (w : LineObject.Over.Union A₁₂ A₃ A)
    (w₂₃ : LineObject.Over.Union A₂ A₃ A₂₃) (w' : LineObject.Over.Union A₁ A₂₃ A),
      w.left.comp w₁₂.left = w'.left → w.left.comp w₁₂.right = w'.right.comp w₂₃.left →
      w.right = w'.right.comp w₂₃.right → ∀ U x y z,
        (union w).app U ((union w₁₂).app U x y) z = (union w').app U x ((union w₂₃).app U y z)
  /-- The generator of the bimodule of an empty object. -/
  one : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S), IsEmpty A.1.core.space →
    (obj A).obj.sections ⊤
  map_one : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A' : LineObject.Over I X S'}
    {A : LineObject.Over I X S} (φ : LineObject.Over.Map f A' A) (h' : IsEmpty A'.1.core.space)
    (h : IsEmpty A.1.core.space), (map φ).app ⊤ (one A h) = one A' h'
  isFreeOn_one : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) (h : IsEmpty A.1.core.space),
    (scalars A).IsFreeOn (one A h)
  one_union : ∀ {S : Supermanifold.{u}} {A C D : LineObject.Over I X S}
    (w : LineObject.Over.Union A C D) (φ : LineObject.Over.Map (.id S) C D)
    (h : IsEmpty A.1.core.space), φ.toMap = w.right → ∀ U x,
        (map φ).app U ((union w).app U ((obj A).obj.restrict le_top (one A h)) x) = x

namespace InternalFunctor

/-- A **natural transformation of functors of internal categories** from the bordism category over
`X` to topological algebras: a pair `(n, ν)` of a functor `n` from the objects to the bimodules,
with source `F` and target `G`, and a natural transformation `ν` of symmetric monoidal functors that
are fibred over supermanifolds.  For a bordism `B` from `A₀` to `A₁` this is a map of bimodules from
the composite of `G(B)` and `n(A₀)` to the composite `Q` of `n(A₁)` and `F(B)`; it is given by its
bilinear map.  The fields `nu_mu` and `nu_eps` are the two coherence conditions, for composites and
for identities of bordisms.  The maps `ψ`, `m`, `k` and `l` of composites are determined by their
values on tensor products of sections.  That `ν` respects the units of the monoidal structures
follows from `nu_eps`. -/
structure Transformation (F G : InternalFunctor I X) (𝕜 : Type := ℝ) [RCLike 𝕜] where
  /-- The functor on objects. -/
  onObjects : BimoduleFunctor F.onObjects G.onObjects 𝕜
  /-- The natural transformation at a bordism. -/
  nu : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over I X S} (B : LineBordism.Over A₀ A₁)
    (Q : BimoduleSheaf.Composite (onObjects.obj A₁) (F.onBordisms.obj B)),
      Bilinear (G.onBordisms.obj B).obj (onObjects.obj A₀).obj Q.bimodule.obj
  nu_balanced : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over I X S}
    (B : LineBordism.Over A₀ A₁)
    (Q : BimoduleSheaf.Composite (onObjects.obj A₁) (F.onBordisms.obj B)) U x a e,
      (nu B Q).app U ((G.onBordisms.obj B).right.app U x a) e =
        (nu B Q).app U x ((onObjects.obj A₀).left.app U a e)
  nu_left : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over I X S} (B : LineBordism.Over A₀ A₁)
    (Q : BimoduleSheaf.Composite (onObjects.obj A₁) (F.onBordisms.obj B)) U a x e,
      (nu B Q).app U ((G.onBordisms.obj B).left.app U a x) e =
        Q.bimodule.left.app U a ((nu B Q).app U x e)
  nu_right : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over I X S} (B : LineBordism.Over A₀ A₁)
    (Q : BimoduleSheaf.Composite (onObjects.obj A₁) (F.onBordisms.obj B)) U x e a,
      (nu B Q).app U x ((onObjects.obj A₀).right.app U e a) =
        Q.bimodule.right.app U ((nu B Q).app U x e) a
  nu_scalars : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over I X S}
    (B : LineBordism.Over A₀ A₁)
    (Q : BimoduleSheaf.Composite (onObjects.obj A₁) (F.onBordisms.obj B)) c
    (L : Operator Q.bimodule.obj Q.bimodule.obj), (∀ U e y, L.app U (Q.tmul.app U e y) =
        Q.tmul.app U ((onObjects.scalars A₁).app U c e) y) →
      ∀ U x e, (nu B Q).app U x ((onObjects.scalars A₀).app U c e) = L.app U ((nu B Q).app U x e)
  map_nu : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A₀' A₁' : LineObject.Over I X S'}
    {A₀ A₁ : LineObject.Over I X S} {B' : LineBordism.Over A₀' A₁'} {B : LineBordism.Over A₀ A₁}
    (φ : LineBordism.Over.Map f B' B)
    (Q' : BimoduleSheaf.Composite (onObjects.obj A₁') (F.onBordisms.obj B'))
    (Q : BimoduleSheaf.Composite (onObjects.obj A₁) (F.onBordisms.obj B))
    (ψ : Cohomomorphism f Q.bimodule.obj Q'.bimodule.obj),
      (∀ U e y, ψ.app U (Q.tmul.app U e y) = Q'.tmul.app _
        ((onObjects.map φ.targetObject).app U e) ((F.onBordisms.map φ).app U y)) →
      ∀ U x e, ψ.app U ((nu B Q).app U x e) = (nu B' Q').app _ ((G.onBordisms.map φ).app U x)
        ((onObjects.map φ.sourceObject).app U e)
  nu_union : ∀ {S : Supermanifold.{u}} {A₀ A₁ C₀ C₁ D₀ D₁ : LineObject.Over I X S}
    {B : LineBordism.Over A₀ A₁} {C : LineBordism.Over C₀ C₁} {D : LineBordism.Over D₀ D₁}
    (w : LineBordism.Over.Union B C D)
    (Q : BimoduleSheaf.Composite (onObjects.obj A₁) (F.onBordisms.obj B))
    (Q' : BimoduleSheaf.Composite (onObjects.obj C₁) (F.onBordisms.obj C))
    (Q'' : BimoduleSheaf.Composite (onObjects.obj D₁) (F.onBordisms.obj D))
    (m : Bilinear Q.bimodule.obj Q'.bimodule.obj Q''.bimodule.obj),
      (∀ U e y e' y' p q, (F.onBordisms.obj B).obj.HasDegree y p →
        (onObjects.obj C₁).obj.HasDegree e' q → m.app U (Q.tmul.app U e y) (Q'.tmul.app U e' y') =
          (-1 : ℤ) ^ (p * q) • Q''.tmul.app U ((onObjects.union w.targetObject).app U e e')
            ((F.onBordisms.union w).app U y y')) →
      ∀ U x x' e e' p q, (G.onBordisms.obj C).obj.HasDegree x' p →
        (onObjects.obj A₀).obj.HasDegree e q →
          (nu D Q'').app U ((G.onBordisms.union w).app U x x')
              ((onObjects.union w.sourceObject).app U e e') =
            (-1 : ℤ) ^ (p * q) • m.app U ((nu B Q).app U x e) ((nu C Q').app U x' e')
  nu_mu : ∀ {S : Supermanifold.{u}} {A₀ A₁ A₂ : LineObject.Over I X S} {B₁ : LineBordism.Over A₀ A₁}
    {B₂ : LineBordism.Over A₁ A₂} {B : LineBordism.Over A₀ A₂} (g : Gluing B₁ B₂ B)
    (Q₁ : BimoduleSheaf.Composite (onObjects.obj A₁) (F.onBordisms.obj B₁))
    (Q₂ : BimoduleSheaf.Composite (onObjects.obj A₂) (F.onBordisms.obj B₂))
    (Q : BimoduleSheaf.Composite (onObjects.obj A₂) (F.onBordisms.obj B))
    (k : Bilinear Q₂.bimodule.obj (F.onBordisms.obj B₁).obj Q.bimodule.obj)
    (l : Bilinear (G.onBordisms.obj B₂).obj Q₁.bimodule.obj Q.bimodule.obj),
      (∀ U e y₂ y₁, k.app U (Q₂.tmul.app U e y₂) y₁ = Q.tmul.app U e ((F.mu g).app U y₂ y₁)) →
      (∀ U x₂ e y₁, l.app U x₂ (Q₁.tmul.app U e y₁) = k.app U ((nu B₂ Q₂).app U x₂ e) y₁) →
      ∀ U x₂ x₁ e, (nu B Q).app U ((G.mu g).app U x₂ x₁) e =
        l.app U x₂ ((nu B₁ Q₁).app U x₁ e)
  nu_eps : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S)
    (Q : BimoduleSheaf.Composite (onObjects.obj A) (F.onBordisms.obj (refl A))) U a e,
      (nu (refl A) Q).app U ((G.eps A).app U a) e = Q.tmul.app U ((onObjects.obj A).left.app U a e)
        ((F.eps A).app U ((F.onObjects.obj A).obj.restrict le_top (F.onObjects.obj A).one))

variable {F G : InternalFunctor I X} {𝕜 : Type} [RCLike 𝕜]

/-- An **isomorphism of natural transformations**: natural isomorphisms of the bimodules of the
objects that respect disjoint unions and commute with the maps `ν` of the bordisms. -/
@[ext]
structure Transformation.Iso (E E' : F.Transformation G 𝕜) where
  /-- The isomorphism at an object. -/
  hom : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S),
    Operator (E.onObjects.obj A).obj (E'.onObjects.obj A).obj
  /-- Its inverse. -/
  inv : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S),
    Operator (E'.onObjects.obj A).obj (E.onObjects.obj A).obj
  inv_hom : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) U x,
    (inv A).app U ((hom A).app U x) = x
  hom_inv : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) U x,
    (hom A).app U ((inv A).app U x) = x
  hom_scalars : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) U c x,
    (hom A).app U ((E.onObjects.scalars A).app U c x) =
      (E'.onObjects.scalars A).app U c ((hom A).app U x)
  hom_left : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) U a x,
    (hom A).app U ((E.onObjects.obj A).left.app U a x) =
      (E'.onObjects.obj A).left.app U a ((hom A).app U x)
  hom_right : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) U x a,
    (hom A).app U ((E.onObjects.obj A).right.app U x a) =
      (E'.onObjects.obj A).right.app U ((hom A).app U x) a
  hom_map : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A' : LineObject.Over I X S'}
    {A : LineObject.Over I X S} (φ : LineObject.Over.Map f A' A) U x,
      (hom A').app _ ((E.onObjects.map φ).app U x) =
        (E'.onObjects.map φ).app U ((hom A).app U x)
  hom_union : ∀ {S : Supermanifold.{u}} {A C D : LineObject.Over I X S}
    (w : LineObject.Over.Union A C D) U x y, (hom D).app U ((E.onObjects.union w).app U x y) =
      (E'.onObjects.union w).app U ((hom A).app U x) ((hom C).app U y)
  hom_one : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) (h : IsEmpty A.1.core.space),
    (hom A).app ⊤ (E.onObjects.one A h) = E'.onObjects.one A h
  hom_nu : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over I X S} (B : LineBordism.Over A₀ A₁)
    (Q : BimoduleSheaf.Composite (E.onObjects.obj A₁) (F.onBordisms.obj B))
    (Q' : BimoduleSheaf.Composite (E'.onObjects.obj A₁) (F.onBordisms.obj B))
    (L : Operator Q.bimodule.obj Q'.bimodule.obj),
      (∀ U e y, L.app U (Q.tmul.app U e y) = Q'.tmul.app U ((hom A₁).app U e) y) →
      ∀ U x e, L.app U ((E.nu B Q).app U x e) = (E'.nu B Q').app U x ((hom A₀).app U e)

end InternalFunctor

end Supermanifold

end
