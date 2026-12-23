import Canon.Lemmas.Supergeometry.InternalTwist.OddFunctor
import Canon.Lemmas.Supergeometry.InternalTwist.TransformationCategory

/-!
# Natural transformations of internal functors in dimension `0|1`

A natural transformation between two functors `F` and `G` from the bordism category of dimension
`0|1` over a manifold to the category `TA` of topological algebras is a pair `(n, ν)`.  Here `n` is
a functor from the objects to the bimodules; as the empty manifold is the only object, it gives a
bimodule for each parameter space.  And `ν` is a natural transformation of symmetric monoidal
functors that gives for a bordism `B` a map of bimodules `G(B) ⊗ n → n ⊗ F(B)`.

## Main definitions

* `Supermanifold.OddBimoduleFunctor F G`: the functors `n` with source `F` and target `G`.
* `Supermanifold.OddInternalFunctor.Transformation F G`: the natural transformations from `F` to
  `G`, with their isomorphisms.
-/

open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf

/-- A **functor from the objects to bimodules** in dimension `0|1` with source `F` and target `G`: a
functor of symmetric monoidal categories with flip that are fibred over supermanifolds, whose value
at the empty manifold over `S` is a bimodule over the algebras that `G`, on the left, and `F`, on
the right, assign to it. -/
structure OddBimoduleFunctor (F G : OddObjectFunctor.{u}) where
  /-- The bimodule of the empty manifold over `S`. -/
  obj : ∀ S : Supermanifold.{u}, BimoduleSheaf (G.obj S) (F.obj S)
  /-- The map of bimodules of a map of parameter spaces. -/
  map : ∀ {S' S : Supermanifold.{u}} (f : Hom S' S),
    BimoduleSheaf.Map (G.map f) (F.map f) (obj S') (obj S)
  map_id : ∀ {S : Supermanifold.{u}} U x, (map (.id S)).app U x = x
  map_comp : ∀ {S'' S' S : Supermanifold.{u}} (f : Hom S' S) (g : Hom S'' S') U x,
    (map (f.comp g)).app U x = (map g).app _ ((map f).app U x)
  map_flip : ∀ {S : Supermanifold.{u}} U x, (map (parityHom S)).app U x = (obj S).obj.parity U x
  /-- The bilinear map of the disjoint union of two copies of the empty manifold. -/
  union : ∀ S : Supermanifold.{u}, Bilinear (obj S).obj (obj S).obj (obj S).obj
  isTensor_union : ∀ S : Supermanifold.{u},
    BimoduleSheaf.IsTensor (G.union S) (F.union S) (union S)
  map_union : ∀ {S' S : Supermanifold.{u}} (f : Hom S' S) U x y,
    (map f).app U ((union S).app U x y) = (union S').app _ ((map f).app U x) ((map f).app U y)
  union_comm : ∀ {S : Supermanifold.{u}} U x y p q, (obj S).obj.HasDegree x p →
    (obj S).obj.HasDegree y q →
      (union S).app U x y = (-1 : ℤ) ^ (p * q) • (union S).app U y x
  union_assoc : ∀ {S : Supermanifold.{u}} U x y z,
    (union S).app U ((union S).app U x y) z = (union S).app U x ((union S).app U y z)
  /-- The generator of the bimodule. -/
  one : ∀ S : Supermanifold.{u}, (obj S).obj.sections ⊤
  map_one : ∀ {S' S : Supermanifold.{u}} (f : Hom S' S), (map f).app ⊤ (one S) = one S'
  isFreeOn_one : ∀ S : Supermanifold.{u}, (obj S).obj.IsFreeOn (one S)
  one_union : ∀ {S : Supermanifold.{u}} U x,
    (union S).app U ((obj S).obj.restrict le_top (one S)) x = x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X]

namespace OddInternalFunctor

/-- A **natural transformation of functors of internal categories** from the bordism category of
dimension `0|1` over `X` to topological algebras: a pair `(n, ν)` of a functor `n` from the objects
to the bimodules, with source `F` and target `G`, and a natural transformation `ν` of symmetric
monoidal functors that are fibred over supermanifolds.  For a bordism `B` over `S` this is a map of
bimodules from the composite of `G(B)` and `n(S)` to the composite `Q` of `n(S)` and `F(B)`; it is
given by its bilinear map.  The fields `nu_mu` and `nu_eps` are the two coherence conditions, for
composites and for identities of bordisms.  The maps `ψ`, `m`, `k` and `l` of composites are
determined by their values on tensor products of sections.  That `ν` respects the units of the
monoidal structures follows from `nu_eps`. -/
structure Transformation (F G : OddInternalFunctor I X) where
  /-- The functor on objects. -/
  onObjects : OddBimoduleFunctor F.onObjects G.onObjects
  /-- The natural transformation at a bordism. -/
  nu : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S)
    (Q : BimoduleSheaf.Composite (onObjects.obj S) (F.onBordisms.obj B)),
      Bilinear (G.onBordisms.obj B).obj (onObjects.obj S).obj Q.bimodule.obj
  nu_balanced : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S)
    (Q : BimoduleSheaf.Composite (onObjects.obj S) (F.onBordisms.obj B)) U x a e,
      (nu B Q).app U ((G.onBordisms.obj B).right.app U x a) e =
        (nu B Q).app U x ((onObjects.obj S).left.app U a e)
  nu_left : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S)
    (Q : BimoduleSheaf.Composite (onObjects.obj S) (F.onBordisms.obj B)) U a x e,
      (nu B Q).app U ((G.onBordisms.obj B).left.app U a x) e =
        Q.bimodule.left.app U a ((nu B Q).app U x e)
  nu_right : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S)
    (Q : BimoduleSheaf.Composite (onObjects.obj S) (F.onBordisms.obj B)) U x e a,
      (nu B Q).app U x ((onObjects.obj S).right.app U e a) =
        Q.bimodule.right.app U ((nu B Q).app U x e) a
  map_nu : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {B' : EuclideanBordism I X S'}
    {B : EuclideanBordism I X S} (h : EuclideanBordism.Hom f B' B)
    (Q' : BimoduleSheaf.Composite (onObjects.obj S') (F.onBordisms.obj B'))
    (Q : BimoduleSheaf.Composite (onObjects.obj S) (F.onBordisms.obj B))
    (ψ : Cohomomorphism f Q.bimodule.obj Q'.bimodule.obj),
      (∀ U e y, ψ.app U (Q.tmul.app U e y) =
        Q'.tmul.app _ ((onObjects.map f).app U e) ((F.onBordisms.map h).app U y)) →
      ∀ U x e, ψ.app U ((nu B Q).app U x e) =
        (nu B' Q').app _ ((G.onBordisms.map h).app U x) ((onObjects.map f).app U e)
  nu_union : ∀ {S : Supermanifold.{u}} {B C D : EuclideanBordism I X S}
    (w : EuclideanBordism.Union B C D)
    (Q : BimoduleSheaf.Composite (onObjects.obj S) (F.onBordisms.obj B))
    (Q' : BimoduleSheaf.Composite (onObjects.obj S) (F.onBordisms.obj C))
    (Q'' : BimoduleSheaf.Composite (onObjects.obj S) (F.onBordisms.obj D))
    (m : Bilinear Q.bimodule.obj Q'.bimodule.obj Q''.bimodule.obj),
      (∀ U e y e' y' p q, (F.onBordisms.obj B).obj.HasDegree y p →
        (onObjects.obj S).obj.HasDegree e' q → m.app U (Q.tmul.app U e y) (Q'.tmul.app U e' y') =
          (-1 : ℤ) ^ (p * q) • Q''.tmul.app U ((onObjects.union S).app U e e')
            ((F.onBordisms.union w).app U y y')) →
      ∀ U x x' e e' p q, (G.onBordisms.obj C).obj.HasDegree x' p →
        (onObjects.obj S).obj.HasDegree e q →
          (nu D Q'').app U ((G.onBordisms.union w).app U x x') ((onObjects.union S).app U e e') =
            (-1 : ℤ) ^ (p * q) • m.app U ((nu B Q).app U x e) ((nu C Q').app U x' e')
  nu_mu : ∀ {S : Supermanifold.{u}} {B₂ B₁ B : EuclideanBordism I X S}
    (w : EuclideanBordism.Union B₂ B₁ B)
    (Q₁ : BimoduleSheaf.Composite (onObjects.obj S) (F.onBordisms.obj B₁))
    (Q₂ : BimoduleSheaf.Composite (onObjects.obj S) (F.onBordisms.obj B₂))
    (Q : BimoduleSheaf.Composite (onObjects.obj S) (F.onBordisms.obj B))
    (k : Bilinear Q₂.bimodule.obj (F.onBordisms.obj B₁).obj Q.bimodule.obj)
    (l : Bilinear (G.onBordisms.obj B₂).obj Q₁.bimodule.obj Q.bimodule.obj),
      (∀ U e y₂ y₁, k.app U (Q₂.tmul.app U e y₂) y₁ = Q.tmul.app U e ((F.mu w).app U y₂ y₁)) →
      (∀ U x₂ e y₁, l.app U x₂ (Q₁.tmul.app U e y₁) = k.app U ((nu B₂ Q₂).app U x₂ e) y₁) →
      ∀ U x₂ x₁ e, (nu B Q).app U ((G.mu w).app U x₂ x₁) e =
        l.app U x₂ ((nu B₁ Q₁).app U x₁ e)
  nu_eps : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S) (hB : IsEmpty B.total.space)
    (Q : BimoduleSheaf.Composite (onObjects.obj S) (F.onBordisms.obj B)) U a e,
      (nu B Q).app U ((G.eps B hB).app U a) e = Q.tmul.app U ((onObjects.obj S).left.app U a e)
        ((F.eps B hB).app U ((F.onObjects.obj S).obj.restrict le_top (F.onObjects.obj S).one))

namespace Transformation

variable {F G : OddInternalFunctor I X}

/-- An **isomorphism of natural transformations**: natural isomorphisms of the bimodules of the
objects that respect disjoint unions and commute with the maps `ν` of the bordisms. -/
@[ext]
structure Iso (E E' : F.Transformation G) where
  /-- The isomorphism at the empty manifold over `S`. -/
  hom : ∀ S : Supermanifold.{u}, Operator (E.onObjects.obj S).obj (E'.onObjects.obj S).obj
  /-- Its inverse. -/
  inv : ∀ S : Supermanifold.{u}, Operator (E'.onObjects.obj S).obj (E.onObjects.obj S).obj
  inv_hom : ∀ (S : Supermanifold.{u}) U x, (inv S).app U ((hom S).app U x) = x
  hom_inv : ∀ (S : Supermanifold.{u}) U x, (hom S).app U ((inv S).app U x) = x
  hom_left : ∀ (S : Supermanifold.{u}) U a x, (hom S).app U ((E.onObjects.obj S).left.app U a x) =
    (E'.onObjects.obj S).left.app U a ((hom S).app U x)
  hom_right : ∀ (S : Supermanifold.{u}) U x a,
    (hom S).app U ((E.onObjects.obj S).right.app U x a) =
      (E'.onObjects.obj S).right.app U ((hom S).app U x) a
  hom_map : ∀ {S' S : Supermanifold.{u}} (f : Hom S' S) U x,
    (hom S').app _ ((E.onObjects.map f).app U x) = (E'.onObjects.map f).app U ((hom S).app U x)
  hom_union : ∀ (S : Supermanifold.{u}) U x y, (hom S).app U ((E.onObjects.union S).app U x y) =
    (E'.onObjects.union S).app U ((hom S).app U x) ((hom S).app U y)
  hom_one : ∀ S : Supermanifold.{u}, (hom S).app ⊤ (E.onObjects.one S) = E'.onObjects.one S
  hom_nu : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S)
    (Q : BimoduleSheaf.Composite (E.onObjects.obj S) (F.onBordisms.obj B))
    (Q' : BimoduleSheaf.Composite (E'.onObjects.obj S) (F.onBordisms.obj B))
    (L : Operator Q.bimodule.obj Q'.bimodule.obj),
      (∀ U e y, L.app U (Q.tmul.app U e y) = Q'.tmul.app U ((hom S).app U e) y) →
      ∀ U x e, L.app U ((E.nu B Q).app U x e) = (E'.nu B Q').app U x ((hom S).app U e)

variable {E₁ E₂ E₃ : F.Transformation G}

/-- The identity. -/
def Iso.refl (E₁ : F.Transformation G) : E₁.Iso E₁ where
  hom _ := .id _
  inv _ := .id _
  inv_hom _ _ _ := rfl
  hom_inv _ _ _ := rfl
  hom_left _ _ _ _ := rfl
  hom_right _ _ _ _ := rfl
  hom_map _ _ _ := rfl
  hom_union _ _ _ _ := rfl
  hom_one _ := rfl
  hom_nu {S} B Q Q' L hL U x e := by
    let h : EuclideanBordism.Hom (.id S) B B := 𝟙 B
    refine (E₁.map_nu h Q' Q L.toCohomomorphism (fun U e y => (hL U e y).trans
      (congrArg₂ (Q'.tmul.app U · ·) (E₁.onObjects.map_id U e).symm
        (F.onBordisms.map_id h rfl U y).symm)) U x e).trans ?_
    exact congrArg₂ ((E₁.nu B Q').app U · ·) (G.onBordisms.map_id h rfl U x)
      (E₁.onObjects.map_id U e)

/-- The composite of two isomorphisms. -/
def Iso.trans (θ : E₁.Iso E₂) (θ' : E₂.Iso E₃) : E₁.Iso E₃ where
  hom S := (θ'.hom S).comp (θ.hom S)
  inv S := (θ.inv S).comp (θ'.inv S)
  inv_hom S U x := (congrArg ((θ.inv S).app U) (θ'.inv_hom S U _)).trans (θ.inv_hom S U x)
  hom_inv S U x := (congrArg ((θ'.hom S).app U) (θ.hom_inv S U _)).trans (θ'.hom_inv S U x)
  hom_left S U a x :=
    (congrArg ((θ'.hom S).app U) (θ.hom_left S U a x)).trans (θ'.hom_left S U a _)
  hom_right S U x a :=
    (congrArg ((θ'.hom S).app U) (θ.hom_right S U x a)).trans (θ'.hom_right S U _ a)
  hom_map f U x := (congrArg ((θ'.hom _).app _) (θ.hom_map f U x)).trans (θ'.hom_map f U _)
  hom_union S U x y :=
    (congrArg ((θ'.hom S).app U) (θ.hom_union S U x y)).trans (θ'.hom_union S U _ _)
  hom_one S := (congrArg ((θ'.hom S).app ⊤) (θ.hom_one S)).trans (θ'.hom_one S)
  hom_nu {S} B Q Q' L hL U x e := by
    have inv_left : ∀ U a x, (θ.inv S).app U ((E₂.onObjects.obj S).left.app U a x) =
        (E₁.onObjects.obj S).left.app U a ((θ.inv S).app U x) := fun U a x =>
      (congrArg (fun x => (θ.inv S).app U ((E₂.onObjects.obj S).left.app U a x))
        (θ.hom_inv S U x).symm).trans ((congrArg ((θ.inv S).app U)
          (θ.hom_left S U a _).symm).trans (θ.inv_hom S U _))
    have inv_right : ∀ U x a, (θ.inv S).app U ((E₂.onObjects.obj S).right.app U x a) =
        (E₁.onObjects.obj S).right.app U ((θ.inv S).app U x) a := fun U x a =>
      (congrArg (fun x => (θ.inv S).app U ((E₂.onObjects.obj S).right.app U x a))
        (θ.hom_inv S U x).symm).trans ((congrArg ((θ.inv S).app U)
          (θ.hom_right S U _ a).symm).trans (θ.inv_hom S U _))
    let R := Q.transport (θ.inv S) (θ.hom S) (θ.inv_hom S) (θ.hom_inv S) inv_left inv_right
    have h := θ.hom_nu B Q R (.id _) (fun U e y =>
      (congrArg (Q.tmul.app U · y) (θ.inv_hom S U e)).symm) U x e
    have h' := θ'.hom_nu B R Q' L (fun U e y => (hL U _ y).trans
      (congrArg (fun e => Q'.tmul.app U ((θ'.hom S).app U e) y) (θ.hom_inv S U e))) U x
        ((θ.hom _).app U e)
    exact (congrArg (L.app U) h).trans h'

/-- The natural transformations from `F` to `G` with their isomorphisms. -/
instance : Category (F.Transformation G) where
  Hom E₁ E₂ := E₁.Iso E₂
  id E₁ := .refl E₁
  comp θ θ' := .trans θ θ'

end Transformation

end OddInternalFunctor

end Supermanifold

end
