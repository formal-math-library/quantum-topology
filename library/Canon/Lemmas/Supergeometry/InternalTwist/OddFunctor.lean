import Canon.Lemmas.Supergeometry.InternalTwist.Algebras
import Canon.Supergeometry.EuclideanFieldTheory.Bordism

/-!
# Internal functors from the bordism category of dimension `0|1`

In dimension `0|1` the empty manifold is, up to isomorphism, the only object over a parameter space,
and it has one map over each map of parameter spaces.  So two bordisms are composed by their
disjoint union, and the identity is the empty bordism.  A functor of internal categories from the
bordism category over a manifold `X` to the category `TA` of topological algebras is a quadruple
`(T₀, T₁, μ, ε)`, as in dimension `1|1`.

## Main definitions

* `Supermanifold.OddObjectFunctor`: the functors `T₀`, from the objects to algebras.
* `Supermanifold.OddBordismFunctor I X T₀`: the functors `T₁`, from bordisms over `X` to bimodules.
* `Supermanifold.OddInternalFunctor I X`: the functors of internal categories from the bordism
  category over `X` to `TA`.
-/

open TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf

/-- A **functor from the objects to topological algebras** in dimension `0|1`, where the empty
manifold is the only object over a parameter space: a functor of symmetric monoidal categories with
flip that are fibred over supermanifolds.  The isomorphism of the tensor square of the algebra with
the algebra itself is given by its bilinear map `union`, and that of the functions on the parameter
space with the algebra by the unit of the algebra. -/
structure OddObjectFunctor where
  /-- The algebra of the empty manifold over `S`. -/
  obj : ∀ S : Supermanifold.{u}, AlgebraSheaf S
  /-- The map of algebras of a map of parameter spaces. -/
  map : ∀ {S' S : Supermanifold.{u}} (f : Hom S' S), AlgebraSheaf.Map f (obj S') (obj S)
  map_id : ∀ {S : Supermanifold.{u}} U x, (map (.id S)).app U x = x
  map_comp : ∀ {S'' S' S : Supermanifold.{u}} (f : Hom S' S) (g : Hom S'' S') U x,
    (map (f.comp g)).app U x = (map g).app _ ((map f).app U x)
  map_flip : ∀ {S : Supermanifold.{u}} U x, (map (parityHom S)).app U x = (obj S).obj.parity U x
  /-- The bilinear map of the disjoint union of two copies of the empty manifold. -/
  union : ∀ S : Supermanifold.{u}, Bilinear (obj S).obj (obj S).obj (obj S).obj
  isTensor_union : ∀ S : Supermanifold.{u}, AlgebraSheaf.IsTensor (union S)
  map_union : ∀ {S' S : Supermanifold.{u}} (f : Hom S' S) U x y,
    (map f).app U ((union S).app U x y) = (union S').app _ ((map f).app U x) ((map f).app U y)
  union_comm : ∀ {S : Supermanifold.{u}} U x y p q, (obj S).obj.HasDegree x p →
    (obj S).obj.HasDegree y q →
      (union S).app U x y = (-1 : ℤ) ^ (p * q) • (union S).app U y x
  union_assoc : ∀ {S : Supermanifold.{u}} U x y z,
    (union S).app U ((union S).app U x y) z = (union S).app U x ((union S).app U y z)
  isFreeOn_one : ∀ S : Supermanifold.{u}, (obj S).obj.IsFreeOn (obj S).one
  one_union : ∀ {S : Supermanifold.{u}} U x,
    (union S).app U ((obj S).obj.restrict le_top (obj S).one) x = x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- A **functor from bordisms over `X` to bimodules** over the algebras that `T₀` assigns to the
empty manifold: a functor of symmetric monoidal categories with flip that are fibred over
supermanifolds, compatible with sources and targets.  The isomorphism of the functions on the
parameter space with the bimodule of the empty bordism is given by the image `one` of the function
`1`. -/
structure OddBordismFunctor (I : ModelWithCorners ℝ E H) (X : Type u) [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] (T₀ : OddObjectFunctor.{u}) where
  /-- The bimodule of a bordism. -/
  obj : ∀ {S : Supermanifold.{u}}, EuclideanBordism I X S → BimoduleSheaf (T₀.obj S) (T₀.obj S)
  /-- The map of bimodules of a map of bordisms. -/
  map : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {B' : EuclideanBordism I X S'}
    {B : EuclideanBordism I X S}, EuclideanBordism.Hom f B' B →
      BimoduleSheaf.Map (T₀.map f) (T₀.map f) (obj B') (obj B)
  map_id : ∀ {S : Supermanifold.{u}} {B : EuclideanBordism I X S}
    (h : EuclideanBordism.Hom (.id S) B B), h.map = .id _ → ∀ U x, (map h).app U x = x
  map_comp : ∀ {S'' S' S : Supermanifold.{u}} {g : Hom S'' S'} {f : Hom S' S}
    {B'' : EuclideanBordism I X S''} {B' : EuclideanBordism I X S'} {B : EuclideanBordism I X S}
    (h : EuclideanBordism.Hom f B' B) (h' : EuclideanBordism.Hom g B'' B') U x,
      (map (h.comp h')).app U x = (map h').app _ ((map h).app U x)
  map_flip : ∀ {S : Supermanifold.{u}} {B : EuclideanBordism I X S}
    (h : EuclideanBordism.Hom (parityHom S) B B), h.map = parityHom B.total → ∀ U x,
      (map h).app U x = (obj B).obj.parity U x
  /-- The bilinear map of a disjoint union. -/
  union : ∀ {S : Supermanifold.{u}} {B C D : EuclideanBordism I X S},
    EuclideanBordism.Union B C D → Bilinear (obj B).obj (obj C).obj (obj D).obj
  isTensor_union : ∀ {S : Supermanifold.{u}} {B C D : EuclideanBordism I X S}
    (w : EuclideanBordism.Union B C D),
      BimoduleSheaf.IsTensor (T₀.union S) (T₀.union S) (union w)
  map_union : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {B' C' D' : EuclideanBordism I X S'}
    {B C D : EuclideanBordism I X S} (w' : EuclideanBordism.Union B' C' D')
    (w : EuclideanBordism.Union B C D) (h₁ : EuclideanBordism.Hom f B' B)
    (h₂ : EuclideanBordism.Hom f C' C) (h : EuclideanBordism.Hom f D' D),
    h.map.comp w'.left.map = w.left.map.comp h₁.map →
    h.map.comp w'.right.map = w.right.map.comp h₂.map → ∀ U x y,
      (map h).app U ((union w).app U x y) = (union w').app _ ((map h₁).app U x) ((map h₂).app U y)
  union_comm : ∀ {S : Supermanifold.{u}} {B C D : EuclideanBordism I X S}
    (w : EuclideanBordism.Union B C D) (w' : EuclideanBordism.Union C B D), w.left = w'.right →
      w.right = w'.left → ∀ U x y p q, (obj B).obj.HasDegree x p → (obj C).obj.HasDegree y q →
        (union w).app U x y = (-1 : ℤ) ^ (p * q) • (union w').app U y x
  union_assoc : ∀ {S : Supermanifold.{u}} {B₁ B₂ B₃ B₁₂ B₂₃ B : EuclideanBordism I X S}
    (w₁₂ : EuclideanBordism.Union B₁ B₂ B₁₂) (w : EuclideanBordism.Union B₁₂ B₃ B)
    (w₂₃ : EuclideanBordism.Union B₂ B₃ B₂₃) (w' : EuclideanBordism.Union B₁ B₂₃ B),
    w.left.map.comp w₁₂.left.map = w'.left.map →
    w.left.map.comp w₁₂.right.map = w'.right.map.comp w₂₃.left.map →
    w.right.map = w'.right.map.comp w₂₃.right.map → ∀ U x y z,
      (union w).app U ((union w₁₂).app U x y) z = (union w').app U x ((union w₂₃).app U y z)
  /-- The generator of the bimodule of an empty bordism. -/
  one : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S), IsEmpty B.total.space →
    (obj B).obj.sections ⊤
  map_one : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {B' : EuclideanBordism I X S'}
    {B : EuclideanBordism I X S} (h : EuclideanBordism.Hom f B' B) (hB' : IsEmpty B'.total.space)
    (hB : IsEmpty B.total.space), (map h).app ⊤ (one B hB) = one B' hB'
  isFreeOn_one : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S)
    (hB : IsEmpty B.total.space), (obj B).obj.IsFreeOn (one B hB)
  one_union : ∀ {S : Supermanifold.{u}} {B₀ B B' : EuclideanBordism I X S}
    (w : EuclideanBordism.Union B₀ B B') (hB : IsEmpty B₀.total.space)
    (h : EuclideanBordism.Hom (.id S) B B'), h.map = w.right.map → ∀ U x,
      (map h).app U ((union w).app U ((obj B₀).obj.restrict le_top (one B₀ hB)) x) = x

/-- A **functor of internal categories** from the bordism category of dimension `0|1` over `X` to
the category `TA` of topological algebras: a quadruple `(T₀, T₁, μ, ε)` of a functor `T₀` on
objects, a functor `T₁` on bordisms and natural isomorphisms `μ` and `ε` of symmetric monoidal
functors.  The composite of two bordisms over the empty manifold is their disjoint union, and `μ`
goes from the tensor product of their bimodules, over the algebra of the empty manifold, to the
bimodule of the union; it is given by its bilinear map.  The isomorphism `ε` goes from the algebra
of the empty manifold, as a bimodule, to the bimodule of its identity, an empty bordism. -/
structure OddInternalFunctor (I : ModelWithCorners ℝ E H) (X : Type u) [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] where
  /-- The functor on objects. -/
  onObjects : OddObjectFunctor.{u}
  /-- The functor on bordisms. -/
  onBordisms : OddBordismFunctor I X onObjects
  /-- The comparison of composites. -/
  mu : ∀ {S : Supermanifold.{u}} {B₂ B₁ B : EuclideanBordism I X S},
    EuclideanBordism.Union B₂ B₁ B →
      Bilinear (onBordisms.obj B₂).obj (onBordisms.obj B₁).obj (onBordisms.obj B).obj
  isComposite_mu : ∀ {S : Supermanifold.{u}} {B₂ B₁ B : EuclideanBordism I X S}
    (w : EuclideanBordism.Union B₂ B₁ B), BimoduleSheaf.IsComposite (mu w)
  map_mu : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {B₂' B₁' B' : EuclideanBordism I X S'}
    {B₂ B₁ B : EuclideanBordism I X S} (w' : EuclideanBordism.Union B₂' B₁' B')
    (w : EuclideanBordism.Union B₂ B₁ B) (h₂ : EuclideanBordism.Hom f B₂' B₂)
    (h₁ : EuclideanBordism.Hom f B₁' B₁) (h : EuclideanBordism.Hom f B' B),
    h.map.comp w'.left.map = w.left.map.comp h₂.map →
    h.map.comp w'.right.map = w.right.map.comp h₁.map → ∀ U x y,
      (onBordisms.map h).app U ((mu w).app U x y) =
        (mu w').app _ ((onBordisms.map h₂).app U x) ((onBordisms.map h₁).app U y)
  mu_assoc : ∀ {S : Supermanifold.{u}} {B₃ B₂ B₁ B₃₂ B₂₁ B : EuclideanBordism I X S}
    (w₃₂ : EuclideanBordism.Union B₃ B₂ B₃₂) (w : EuclideanBordism.Union B₃₂ B₁ B)
    (w₂₁ : EuclideanBordism.Union B₂ B₁ B₂₁) (w' : EuclideanBordism.Union B₃ B₂₁ B),
    w.left.map.comp w₃₂.left.map = w'.left.map →
    w.left.map.comp w₃₂.right.map = w'.right.map.comp w₂₁.left.map →
    w.right.map = w'.right.map.comp w₂₁.right.map → ∀ U x y z,
      (mu w).app U ((mu w₃₂).app U x y) z = (mu w').app U x ((mu w₂₁).app U y z)
  mu_union : ∀ {S : Supermanifold.{u}} {B₂ B₁ B C₂ C₁ C D₂ D₁ D : EuclideanBordism I X S}
    (v : EuclideanBordism.Union B₂ B₁ B) (v' : EuclideanBordism.Union C₂ C₁ C)
    (v'' : EuclideanBordism.Union D₂ D₁ D) (w₂ : EuclideanBordism.Union B₂ C₂ D₂)
    (w₁ : EuclideanBordism.Union B₁ C₁ D₁) (w : EuclideanBordism.Union B C D),
    w.left.map.comp v.left.map = v''.left.map.comp w₂.left.map →
    w.left.map.comp v.right.map = v''.right.map.comp w₁.left.map →
    w.right.map.comp v'.left.map = v''.left.map.comp w₂.right.map →
    w.right.map.comp v'.right.map = v''.right.map.comp w₁.right.map → ∀ U x₂ y₂ x₁ y₁ p q,
      (onBordisms.obj B₁).obj.HasDegree x₁ p → (onBordisms.obj C₂).obj.HasDegree y₂ q →
        (mu v'').app U ((onBordisms.union w₂).app U x₂ y₂) ((onBordisms.union w₁).app U x₁ y₁) =
          (-1 : ℤ) ^ (p * q) •
            (onBordisms.union w).app U ((mu v).app U x₂ x₁) ((mu v').app U y₂ y₁)
  /-- The comparison of identities. -/
  eps : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S), IsEmpty B.total.space →
    Operator (onObjects.obj S).obj (onBordisms.obj B).obj
  /-- Its inverse. -/
  epsInv : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S), IsEmpty B.total.space →
    Operator (onBordisms.obj B).obj (onObjects.obj S).obj
  epsInv_eps : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S) (hB : IsEmpty B.total.space)
    U x, (epsInv B hB).app U ((eps B hB).app U x) = x
  eps_epsInv : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S) (hB : IsEmpty B.total.space)
    U x, (eps B hB).app U ((epsInv B hB).app U x) = x
  eps_left : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S) (hB : IsEmpty B.total.space)
    U x y, (eps B hB).app U ((onObjects.obj S).mul.app U x y) =
      (onBordisms.obj B).left.app U x ((eps B hB).app U y)
  eps_right : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S) (hB : IsEmpty B.total.space)
    U x y, (eps B hB).app U ((onObjects.obj S).mul.app U x y) =
      (onBordisms.obj B).right.app U ((eps B hB).app U x) y
  map_eps : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {B' : EuclideanBordism I X S'}
    {B : EuclideanBordism I X S} (h : EuclideanBordism.Hom f B' B) (hB' : IsEmpty B'.total.space)
    (hB : IsEmpty B.total.space) U x, (onBordisms.map h).app U ((eps B hB).app U x) =
      (eps B' hB').app _ ((onObjects.map f).app U x)
  eps_union : ∀ {S : Supermanifold.{u}} {B C D : EuclideanBordism I X S}
    (w : EuclideanBordism.Union B C D) (hB : IsEmpty B.total.space) (hC : IsEmpty C.total.space)
    (hD : IsEmpty D.total.space) U x y, (eps D hD).app U ((onObjects.union S).app U x y) =
      (onBordisms.union w).app U ((eps B hB).app U x) ((eps C hC).app U y)
  eps_one : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S) (hB : IsEmpty B.total.space),
    (eps B hB).app ⊤ (onObjects.obj S).one = onBordisms.one B hB
  mu_eps_left : ∀ {S : Supermanifold.{u}} {B₀ B B' : EuclideanBordism I X S}
    (w : EuclideanBordism.Union B₀ B B') (hB : IsEmpty B₀.total.space)
    (h : EuclideanBordism.Hom (.id S) B B'), h.map = w.right.map → ∀ U a x,
      (onBordisms.map h).app U ((mu w).app U ((eps B₀ hB).app U a) x) =
        (onBordisms.obj B).left.app U a x
  mu_eps_right : ∀ {S : Supermanifold.{u}} {B B₀ B' : EuclideanBordism I X S}
    (w : EuclideanBordism.Union B B₀ B') (hB : IsEmpty B₀.total.space)
    (h : EuclideanBordism.Hom (.id S) B B'), h.map = w.left.map → ∀ U x a,
      (onBordisms.map h).app U ((mu w).app U x ((eps B₀ hB).app U a)) =
        (onBordisms.obj B).right.app U x a

end Supermanifold

end
