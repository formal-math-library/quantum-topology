import Canon.Lemmas.Supergeometry.InternalTwist.Algebras
import Canon.Lemmas.Supergeometry.Line.BordismOver

/-!
# Internal functors from the bordism category to topological algebras

The bordism category of dimension `1|1` over a manifold `X` and the category `TA` of topological
algebras are internal categories: their objects and their morphisms form symmetric monoidal
categories with flip that are fibred over supermanifolds.  A functor between them is a quadruple
`(T₀, T₁, μ, ε)`: a functor `T₀` on objects, a functor `T₁` on morphisms, and natural isomorphisms
`μ` and `ε` that compare composites and identities.

## Main definitions

* `Supermanifold.LineObject.Over.Map`, `Supermanifold.LineObject.Over.Union`: the maps and the
  disjoint unions of objects over `X`.
* `Supermanifold.ObjectFunctor I X`: the functors `T₀`, from objects over `X` to algebras.
* `Supermanifold.BordismFunctor T₀`: the functors `T₁`, from bordisms over `X` to bimodules.
* `Supermanifold.InternalFunctor I X`: the functors of internal categories from the bordism category
  over `X` to `TA`.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type u}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]

namespace LineObject.Over

/-- A map of objects over `X`: a map of objects over a morphism `f` of parameter spaces that is
bijective on the fibres of the cores and compatible with the maps to `X`.

See more: stolz-teichner-supersymmetric-field-theories p.32
See more: stolz-teichner-supersymmetric-field-theories p.33
Convention: over one parameter space the objects and their maps form a groupoid, as on p.21; so a map over a morphism of parameter spaces has to be bijective on the fibres, which makes its source a pullback of its target. -/
@[ext]
structure Map {S' S : Supermanifold.{u}} (f : Hom S' S) (A' : LineObject.Over I X S')
    (A : LineObject.Over I X S) extends LineObject.Map f A'.1 A.1 where
  isFibrewise : toMap.IsFibrewise
  isOver : germ.IsOver A'.2 A.2

/-- A way to see the object `D` over `X` as the disjoint union of `A` and `C`.

See more: stolz-teichner-supersymmetric-field-theories p.32 -/
@[ext]
structure Union {S : Supermanifold.{u}} (A C D : LineObject.Over I X S) where
  /-- The map of the first object. -/
  left : LineObject.Map (.id S) A.1 D.1
  /-- The map of the second object. -/
  right : LineObject.Map (.id S) C.1 D.1
  isUnion : left.IsUnion right
  isOver_left : left.germ.IsOver A.2 D.2
  isOver_right : right.germ.IsOver C.2 D.2

variable {S'' S' S : Supermanifold.{u}} {f : Hom S' S} {g : Hom S'' S'}
  {A'' : LineObject.Over I X S''} {A' : LineObject.Over I X S'} {A C D : LineObject.Over I X S}

/-- The identity of an object over `X`. -/
def Map.id (A : LineObject.Over I X S) : Map (.id S) A A :=
  ⟨.id A.1, Germ.isFibrewise_id _ _, Germ.isOver_id _ _⟩

/-- The flip of an object over `X`, which changes the sign of odd functions. -/
def flip (A : LineObject.Over I X S) : Map (parityHom S) A A :=
  ⟨A.1.flip, Germ.isFibrewise_flip _ _, Germ.isOver_flip _ _⟩

/-- The composite of two maps of objects over `X`. -/
def Map.comp (φ : Map f A' A) (ψ : Map g A'' A') : Map (f.comp g) A'' A :=
  ⟨φ.toMap.comp ψ.toMap, φ.isFibrewise.comp ψ.isFibrewise, φ.isOver.comp ψ.isOver⟩

/-- The map of identity bordisms that belongs to a map of objects over `X`. -/
def Map.refl (φ : Map f A' A) : LineBordism.Over.Map f (.refl A') (.refl A) :=
  .ofObject φ.toMap φ.isFibrewise φ.isOver

/-- The disjoint union of identity bordisms. -/
def Union.refl (w : Union A C D) : LineBordism.Over.Union (.refl A) (.refl C) (.refl D) :=
  .ofObject w.left w.right w.isUnion w.isOver_left w.isOver_right

end LineObject.Over

namespace LineBordism.Over

variable {S' S : Supermanifold.{u}} {f : Hom S' S} {A₀' A₁' : LineObject.Over I X S'}
  {A₀ A₁ C₀ C₁ D₀ D₁ : LineObject.Over I X S} {B' : Over A₀' A₁'} {B : Over A₀ A₁} {C : Over C₀ C₁}
  {D : Over D₀ D₁}

/-- The source functor on the maps of bordisms. -/
def Map.sourceObject (φ : Map f B' B) : LineObject.Over.Map f A₀' A₀ :=
  ⟨φ.onSource, φ.isFibrewise.1, isOver_onSource φ.isOver⟩

/-- The target functor on the maps of bordisms. -/
def Map.targetObject (φ : Map f B' B) : LineObject.Over.Map f A₁' A₁ :=
  ⟨φ.onTarget, φ.isFibrewise.2.1, isOver_onTarget φ.isOver⟩

/-- The source functor on disjoint unions. -/
def Union.sourceObject (w : Union B C D) : LineObject.Over.Union A₀ C₀ D₀ :=
  ⟨_, _, w.isUnion.1, isOver_onSource w.isOver_left, isOver_onSource w.isOver_right⟩

/-- The target functor on disjoint unions. -/
def Union.targetObject (w : Union B C D) : LineObject.Over.Union A₁ C₁ D₁ :=
  ⟨_, _, w.isUnion.2.1, isOver_onTarget w.isOver_left, isOver_onTarget w.isOver_right⟩

end LineBordism.Over

open LineBordism.Over (refl Gluing)

variable (I X) in
/-- A **functor from objects over `X` to topological algebras**: a functor of symmetric monoidal
categories with flip that are fibred over supermanifolds.  The isomorphism of the tensor product of
the algebras of two objects with the algebra of their disjoint union is given by its bilinear map
`union`, and that of the functions on the parameter space with the algebra of an empty object by the
unit of this algebra.

See more: stolz-teichner-supersymmetric-field-theories p.53
See more: stolz-teichner-supersymmetric-field-theories p.33 -/
structure ObjectFunctor where
  /-- The algebra of an object. -/
  obj : ∀ {S : Supermanifold.{u}}, LineObject.Over I X S → AlgebraSheaf S
  /-- The map of algebras of a map of objects. -/
  map : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A' : LineObject.Over I X S'}
    {A : LineObject.Over I X S}, LineObject.Over.Map f A' A → AlgebraSheaf.Map f (obj A') (obj A)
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
    (w : LineObject.Over.Union A C D), AlgebraSheaf.IsTensor (union w)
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
  isFreeOn_one : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S), IsEmpty A.1.core.space →
    (obj A).obj.IsFreeOn (obj A).one
  one_union : ∀ {S : Supermanifold.{u}} {A C D : LineObject.Over I X S}
    (w : LineObject.Over.Union A C D) (φ : LineObject.Over.Map (.id S) C D),
      IsEmpty A.1.core.space → φ.toMap = w.right → ∀ U x,
        (map φ).app U ((union w).app U ((obj A).obj.restrict le_top (obj A).one) x) = x

/-- A **functor from bordisms over `X` to bimodules** over the algebras that `T₀` assigns to their
ends: a functor of symmetric monoidal categories with flip that are fibred over supermanifolds,
compatible with sources and targets.  The isomorphism of the functions on the parameter space with
the bimodule of the identity of an empty object is given by the image `one` of the function `1`.

See more: stolz-teichner-supersymmetric-field-theories p.53
See more: stolz-teichner-supersymmetric-field-theories p.33 -/
structure BordismFunctor (T₀ : ObjectFunctor I X) where
  /-- The bimodule of a bordism. -/
  obj : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over I X S}, LineBordism.Over A₀ A₁ →
    BimoduleSheaf (T₀.obj A₁) (T₀.obj A₀)
  /-- The map of bimodules of a map of bordisms. -/
  map : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A₀' A₁' : LineObject.Over I X S'}
    {A₀ A₁ : LineObject.Over I X S} {B' : LineBordism.Over A₀' A₁'} {B : LineBordism.Over A₀ A₁}
    (φ : LineBordism.Over.Map f B' B),
      BimoduleSheaf.Map (T₀.map φ.targetObject) (T₀.map φ.sourceObject) (obj B') (obj B)
  map_id : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over I X S} (B : LineBordism.Over A₀ A₁)
    U x, (map (.id B)).app U x = x
  map_comp : ∀ {S'' S' S : Supermanifold.{u}} {g : Hom S'' S'} {f : Hom S' S}
    {A₀'' A₁'' : LineObject.Over I X S''} {A₀' A₁' : LineObject.Over I X S'}
    {A₀ A₁ : LineObject.Over I X S} {B'' : LineBordism.Over A₀'' A₁''}
    {B' : LineBordism.Over A₀' A₁'} {B : LineBordism.Over A₀ A₁} (φ : LineBordism.Over.Map f B' B)
    (ψ : LineBordism.Over.Map g B'' B') U x,
      (map (φ.comp ψ)).app U x = (map ψ).app _ ((map φ).app U x)
  map_flip : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over I X S}
    (B : LineBordism.Over A₀ A₁) U x, (map B.flip).app U x = (obj B).obj.parity U x
  /-- The bilinear map of a disjoint union. -/
  union : ∀ {S : Supermanifold.{u}} {A₀ A₁ C₀ C₁ D₀ D₁ : LineObject.Over I X S}
    {B : LineBordism.Over A₀ A₁} {C : LineBordism.Over C₀ C₁} {D : LineBordism.Over D₀ D₁},
      LineBordism.Over.Union B C D → Bilinear (obj B).obj (obj C).obj (obj D).obj
  isTensor_union : ∀ {S : Supermanifold.{u}} {A₀ A₁ C₀ C₁ D₀ D₁ : LineObject.Over I X S}
    {B : LineBordism.Over A₀ A₁} {C : LineBordism.Over C₀ C₁} {D : LineBordism.Over D₀ D₁}
    (w : LineBordism.Over.Union B C D),
      BimoduleSheaf.IsTensor (T₀.union w.targetObject) (T₀.union w.sourceObject) (union w)
  map_union : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S}
    {A₀' A₁' C₀' C₁' D₀' D₁' : LineObject.Over I X S'} {A₀ A₁ C₀ C₁ D₀ D₁ : LineObject.Over I X S}
    {B' : LineBordism.Over A₀' A₁'} {C' : LineBordism.Over C₀' C₁'} {D' : LineBordism.Over D₀' D₁'}
    {B : LineBordism.Over A₀ A₁} {C : LineBordism.Over C₀ C₁} {D : LineBordism.Over D₀ D₁}
    (w' : LineBordism.Over.Union B' C' D') (w : LineBordism.Over.Union B C D)
    (φ : LineBordism.Over.Map f B' B) (ψ : LineBordism.Over.Map f C' C)
    (χ : LineBordism.Over.Map f D' D), χ.toMap.comp w'.left = w.left.comp φ.toMap →
      χ.toMap.comp w'.right = w.right.comp ψ.toMap → ∀ U x y,
        (map χ).app U ((union w).app U x y) = (union w').app _ ((map φ).app U x) ((map ψ).app U y)
  union_comm : ∀ {S : Supermanifold.{u}} {A₀ A₁ C₀ C₁ D₀ D₁ : LineObject.Over I X S}
    {B : LineBordism.Over A₀ A₁} {C : LineBordism.Over C₀ C₁} {D : LineBordism.Over D₀ D₁}
    (w : LineBordism.Over.Union B C D) (w' : LineBordism.Over.Union C B D), w.left = w'.right →
      w.right = w'.left → ∀ U x y p q, (obj B).obj.HasDegree x p → (obj C).obj.HasDegree y q →
        (union w).app U x y = (-1 : ℤ) ^ (p * q) • (union w').app U y x
  union_assoc : ∀ {S : Supermanifold.{u}}
    {A₁ C₁ A₂ C₂ A₃ C₃ A₁₂ C₁₂ A₂₃ C₂₃ A C : LineObject.Over I X S} {B₁ : LineBordism.Over A₁ C₁}
    {B₂ : LineBordism.Over A₂ C₂} {B₃ : LineBordism.Over A₃ C₃} {B₁₂ : LineBordism.Over A₁₂ C₁₂}
    {B₂₃ : LineBordism.Over A₂₃ C₂₃} {B : LineBordism.Over A C}
    (w₁₂ : LineBordism.Over.Union B₁ B₂ B₁₂) (w : LineBordism.Over.Union B₁₂ B₃ B)
    (w₂₃ : LineBordism.Over.Union B₂ B₃ B₂₃) (w' : LineBordism.Over.Union B₁ B₂₃ B),
      w.left.comp w₁₂.left = w'.left → w.left.comp w₁₂.right = w'.right.comp w₂₃.left →
      w.right = w'.right.comp w₂₃.right → ∀ U x y z,
        (union w).app U ((union w₁₂).app U x y) z = (union w').app U x ((union w₂₃).app U y z)
  /-- The generator of the bimodule of an empty object. -/
  one : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S), IsEmpty A.1.core.space →
    (obj (refl A)).obj.sections ⊤
  map_one : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A' : LineObject.Over I X S'}
    {A : LineObject.Over I X S} (φ : LineBordism.Over.Map f (refl A') (refl A))
    (h' : IsEmpty A'.1.core.space) (h : IsEmpty A.1.core.space), (map φ).app ⊤ (one A h) = one A' h'
  isFreeOn_one : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) (h : IsEmpty A.1.core.space),
    (obj (refl A)).obj.IsFreeOn (one A h)
  one_union : ∀ {S : Supermanifold.{u}} {A A₀ A₁ C₀ C₁ : LineObject.Over I X S}
    {B : LineBordism.Over A₀ A₁} {C : LineBordism.Over C₀ C₁}
    (w : LineBordism.Over.Union (refl A) B C) (φ : LineBordism.Over.Map (.id S) B C)
    (h : IsEmpty A.1.core.space), φ.toMap = w.right → ∀ U x,
      (map φ).app U ((union w).app U ((obj (refl A)).obj.restrict le_top (one A h)) x) = x

variable (I X) in
/-- A **functor of internal categories** from the bordism category over `X` to the category `TA` of
topological algebras: a quadruple `(T₀, T₁, μ, ε)` of a functor `T₀` on objects, a functor `T₁` on
morphisms and natural isomorphisms `μ` and `ε` of symmetric monoidal functors.  The isomorphism `μ`
of the tensor product of the bimodules of two bordisms, over the algebra of the object in the
middle, with the bimodule of the bordism that is glued from them is given by its bilinear map.  The
isomorphism `ε` goes from the algebra of an object, as a bimodule, to the bimodule of its identity.
That `μ` respects the units of the monoidal structures follows from `eps_one` and `mu_eps_left`.

See more: stolz-teichner-supersymmetric-field-theories p.53
See more: stolz-teichner-supersymmetric-field-theories p.19 -/
structure InternalFunctor where
  /-- The functor on objects. -/
  onObjects : ObjectFunctor I X
  /-- The functor on bordisms. -/
  onBordisms : BordismFunctor onObjects
  /-- The comparison of composites. -/
  mu : ∀ {S : Supermanifold.{u}} {A₀ A₁ A₂ : LineObject.Over I X S} {B₁ : LineBordism.Over A₀ A₁}
    {B₂ : LineBordism.Over A₁ A₂} {B : LineBordism.Over A₀ A₂}, Gluing B₁ B₂ B →
      Bilinear (onBordisms.obj B₂).obj (onBordisms.obj B₁).obj (onBordisms.obj B).obj
  isComposite_mu : ∀ {S : Supermanifold.{u}} {A₀ A₁ A₂ : LineObject.Over I X S}
    {B₁ : LineBordism.Over A₀ A₁} {B₂ : LineBordism.Over A₁ A₂} {B : LineBordism.Over A₀ A₂}
    (g : Gluing B₁ B₂ B), BimoduleSheaf.IsComposite (mu g)
  map_mu : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A₀' A₁' A₂' : LineObject.Over I X S'}
    {A₀ A₁ A₂ : LineObject.Over I X S} {B₁' : LineBordism.Over A₀' A₁'}
    {B₂' : LineBordism.Over A₁' A₂'} {B' : LineBordism.Over A₀' A₂'} {B₁ : LineBordism.Over A₀ A₁}
    {B₂ : LineBordism.Over A₁ A₂} {B : LineBordism.Over A₀ A₂} (g' : Gluing B₁' B₂' B')
    (g : Gluing B₁ B₂ B) (φ₁ : LineBordism.Over.Map f B₁' B₁) (φ₂ : LineBordism.Over.Map f B₂' B₂)
    (φ : LineBordism.Over.Map f B' B), φ.onFamily.comp g'.first = g.first.comp φ₁.onFamily →
      φ.onFamily.comp g'.second = g.second.comp φ₂.onFamily → ∀ U x y,
        (onBordisms.map φ).app U ((mu g).app U x y) =
          (mu g').app _ ((onBordisms.map φ₂).app U x) ((onBordisms.map φ₁).app U y)
  mu_assoc : ∀ {S : Supermanifold.{u}} {A₀ A₁ A₂ A₃ : LineObject.Over I X S}
    {B₁ : LineBordism.Over A₀ A₁} {B₂ : LineBordism.Over A₁ A₂} {B₃ : LineBordism.Over A₂ A₃}
    {B₁₂ : LineBordism.Over A₀ A₂} {B₂₃ : LineBordism.Over A₁ A₃} {B : LineBordism.Over A₀ A₃}
    (g₁₂ : Gluing B₁ B₂ B₁₂) (g : Gluing B₁₂ B₃ B) (g₂₃ : Gluing B₂ B₃ B₂₃) (g' : Gluing B₁ B₂₃ B),
      g.first.comp g₁₂.first = g'.first → g.first.comp g₁₂.second = g'.second.comp g₂₃.first →
      g.second = g'.second.comp g₂₃.second → ∀ U x y z,
        (mu g).app U z ((mu g₁₂).app U y x) = (mu g').app U ((mu g₂₃).app U z y) x
  mu_union : ∀ {S : Supermanifold.{u}} {A₀ A₁ A₂ C₀ C₁ C₂ D₀ D₁ D₂ : LineObject.Over I X S}
    {B₁ : LineBordism.Over A₀ A₁} {B₂ : LineBordism.Over A₁ A₂} {B : LineBordism.Over A₀ A₂}
    {C₁' : LineBordism.Over C₀ C₁} {C₂' : LineBordism.Over C₁ C₂} {C : LineBordism.Over C₀ C₂}
    {D₁' : LineBordism.Over D₀ D₁} {D₂' : LineBordism.Over D₁ D₂} {D : LineBordism.Over D₀ D₂}
    (g : Gluing B₁ B₂ B) (g' : Gluing C₁' C₂' C) (k : Gluing D₁' D₂' D)
    (w₁ : LineBordism.Over.Union B₁ C₁' D₁') (w₂ : LineBordism.Over.Union B₂ C₂' D₂')
    (w : LineBordism.Over.Union B C D),
      w.left.onFamily.comp g.first = k.first.comp w₁.left.onFamily →
      w.left.onFamily.comp g.second = k.second.comp w₂.left.onFamily →
      w.right.onFamily.comp g'.first = k.first.comp w₁.right.onFamily →
      w.right.onFamily.comp g'.second = k.second.comp w₂.right.onFamily → ∀ U x₁ y₁ x₂ y₂ p q,
        (onBordisms.obj B₁).obj.HasDegree x₁ p → (onBordisms.obj C₂').obj.HasDegree y₂ q →
          (mu k).app U ((onBordisms.union w₂).app U x₂ y₂) ((onBordisms.union w₁).app U x₁ y₁) =
            (-1 : ℤ) ^ (p * q) •
              (onBordisms.union w).app U ((mu g).app U x₂ x₁) ((mu g').app U y₂ y₁)
  /-- The comparison of identities. -/
  eps : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S),
    Operator (onObjects.obj A).obj (onBordisms.obj (refl A)).obj
  /-- Its inverse. -/
  epsInv : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S),
    Operator (onBordisms.obj (refl A)).obj (onObjects.obj A).obj
  epsInv_eps : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) U x,
    (epsInv A).app U ((eps A).app U x) = x
  eps_epsInv : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) U x,
    (eps A).app U ((epsInv A).app U x) = x
  eps_left : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) U x y,
    (eps A).app U ((onObjects.obj A).mul.app U x y) =
      (onBordisms.obj (refl A)).left.app U x ((eps A).app U y)
  eps_right : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) U x y,
    (eps A).app U ((onObjects.obj A).mul.app U x y) =
      (onBordisms.obj (refl A)).right.app U ((eps A).app U x) y
  map_eps : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A' : LineObject.Over I X S'}
    {A : LineObject.Over I X S} (φ : LineObject.Over.Map f A' A) U x,
      (onBordisms.map φ.refl).app U ((eps A).app U x) =
        (eps A').app _ ((onObjects.map φ).app U x)
  eps_union : ∀ {S : Supermanifold.{u}} {A C D : LineObject.Over I X S}
    (w : LineObject.Over.Union A C D) U x y, (eps D).app U ((onObjects.union w).app U x y) =
      (onBordisms.union w.refl).app U ((eps A).app U x) ((eps C).app U y)
  eps_one : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) (h : IsEmpty A.1.core.space),
    (eps A).app ⊤ (onObjects.obj A).one = onBordisms.one A h
  mu_eps_left : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over I X S}
    (B : LineBordism.Over A₀ A₁) U a x, (mu (.reflRight B)).app U ((eps A₁).app U a) x =
      (onBordisms.obj B).left.app U a x
  mu_eps_right : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over I X S}
    (B : LineBordism.Over A₀ A₁) U x a, (mu (.reflLeft B)).app U x ((eps A₀).app U a) =
      (onBordisms.obj B).right.app U x a

end Supermanifold

end
