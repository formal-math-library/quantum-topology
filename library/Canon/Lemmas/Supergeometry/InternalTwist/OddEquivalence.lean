import Canon.Lemmas.Supergeometry.InternalTwist.OddUnits
import Mathlib.CategoryTheory.Equivalence

/-!
# Twists of dimension `0|1` are functors of internal categories

A twist of dimension `0|1` over a manifold is the same as a functor of internal categories from the
super Euclidean bordism category over the manifold to the category `TA` of topological algebras and
their bimodules.

## Main definitions and results

* `Supermanifold.EuclideanTwist.Iso T T'`, `Supermanifold.OddInternalFunctor.Iso T T'`: the
  isomorphisms of twists and of functors.
* `Supermanifold.EuclideanTwist.isEquivalence_oddInternalFunctor`: the equivalence of the two
  notions.
-/

open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf

/-- An isomorphism of functors from the objects to topological algebras in dimension `0|1`: natural
isomorphisms of the algebras that respect disjoint unions. -/
@[ext]
structure OddObjectFunctor.Iso (T T' : OddObjectFunctor.{u}) where
  /-- The isomorphism at the empty manifold over `S`. -/
  hom : ∀ S : Supermanifold.{u}, Operator (T.obj S).obj (T'.obj S).obj
  /-- Its inverse. -/
  inv : ∀ S : Supermanifold.{u}, Operator (T'.obj S).obj (T.obj S).obj
  inv_hom : ∀ (S : Supermanifold.{u}) U x, (inv S).app U ((hom S).app U x) = x
  hom_inv : ∀ (S : Supermanifold.{u}) U x, (hom S).app U ((inv S).app U x) = x
  hom_mul : ∀ (S : Supermanifold.{u}) U x y, (hom S).app U ((T.obj S).mul.app U x y) =
    (T'.obj S).mul.app U ((hom S).app U x) ((hom S).app U y)
  hom_one : ∀ S : Supermanifold.{u}, (hom S).app ⊤ (T.obj S).one = (T'.obj S).one
  hom_map : ∀ {S' S : Supermanifold.{u}} (f : Hom S' S) U x,
    (hom S').app _ ((T.map f).app U x) = (T'.map f).app U ((hom S).app U x)
  hom_union : ∀ (S : Supermanifold.{u}) U x y, (hom S).app U ((T.union S).app U x y) =
    (T'.union S).app U ((hom S).app U x) ((hom S).app U y)

/-- The identity. -/
def OddObjectFunctor.Iso.refl (T : OddObjectFunctor.{u}) : T.Iso T where
  hom _ := .id _
  inv _ := .id _
  inv_hom _ _ _ := rfl
  hom_inv _ _ _ := rfl
  hom_mul _ _ _ _ := rfl
  hom_one _ := rfl
  hom_map _ _ _ := rfl
  hom_union _ _ _ _ := rfl

/-- The composite of two isomorphisms. -/
def OddObjectFunctor.Iso.trans {T T' T'' : OddObjectFunctor.{u}} (θ : T.Iso T') (θ' : T'.Iso T'') :
    T.Iso T'' where
  hom S := (θ'.hom S).comp (θ.hom S)
  inv S := (θ.inv S).comp (θ'.inv S)
  inv_hom S U x := (congrArg ((θ.inv S).app U) (θ'.inv_hom S U _)).trans (θ.inv_hom S U x)
  hom_inv S U x := (congrArg ((θ'.hom S).app U) (θ.hom_inv S U _)).trans (θ'.hom_inv S U x)
  hom_mul S U x y := (congrArg ((θ'.hom S).app U) (θ.hom_mul S U x y)).trans (θ'.hom_mul S U _ _)
  hom_one S := (congrArg ((θ'.hom S).app ⊤) (θ.hom_one S)).trans (θ'.hom_one S)
  hom_map f U x := (congrArg ((θ'.hom _).app _) (θ.hom_map f U x)).trans (θ'.hom_map f U _)
  hom_union S U x y :=
    (congrArg ((θ'.hom S).app U) (θ.hom_union S U x y)).trans (θ'.hom_union S U _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X]

/-- An isomorphism of twists of dimension `0|1`: natural isomorphisms of the families of the
bordisms that respect disjoint unions. -/
@[ext]
structure EuclideanTwist.Iso (T T' : EuclideanTwist I X) where
  /-- The isomorphism at a bordism. -/
  hom : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S), Operator (T.obj B) (T'.obj B)
  /-- Its inverse. -/
  inv : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S), Operator (T'.obj B) (T.obj B)
  inv_hom : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S) U x,
    (inv B).app U ((hom B).app U x) = x
  hom_inv : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S) U x,
    (hom B).app U ((inv B).app U x) = x
  hom_map : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {B' : EuclideanBordism I X S'}
    {B : EuclideanBordism I X S} (h : EuclideanBordism.Hom f B' B) U x,
      (hom B').app _ ((T.map h).app U x) = (T'.map h).app U ((hom B).app U x)
  hom_union : ∀ {S : Supermanifold.{u}} {B C D : EuclideanBordism I X S}
    (w : EuclideanBordism.Union B C D) U x y, (hom D).app U ((T.union w).app U x y) =
      (T'.union w).app U ((hom B).app U x) ((hom C).app U y)
  hom_one : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S) (hB : IsEmpty B.total.space),
    (hom B).app ⊤ (T.one B hB) = T'.one B hB

/-- The identity. -/
def EuclideanTwist.Iso.refl (T : EuclideanTwist I X) : T.Iso T where
  hom _ := .id _
  inv _ := .id _
  inv_hom _ _ _ := rfl
  hom_inv _ _ _ := rfl
  hom_map _ _ _ := rfl
  hom_union _ _ _ _ := rfl
  hom_one _ _ := rfl

/-- The composite of two isomorphisms. -/
def EuclideanTwist.Iso.trans {T T' T'' : EuclideanTwist I X} (θ : T.Iso T') (θ' : T'.Iso T'') :
    T.Iso T'' where
  hom B := (θ'.hom B).comp (θ.hom B)
  inv B := (θ.inv B).comp (θ'.inv B)
  inv_hom B U x := (congrArg ((θ.inv B).app U) (θ'.inv_hom B U _)).trans (θ.inv_hom B U x)
  hom_inv B U x := (congrArg ((θ'.hom B).app U) (θ.hom_inv B U _)).trans (θ'.hom_inv B U x)
  hom_map h U x := (congrArg ((θ'.hom _).app _) (θ.hom_map h U x)).trans (θ'.hom_map h U _)
  hom_union w U x y :=
    (congrArg ((θ'.hom _).app U) (θ.hom_union w U x y)).trans (θ'.hom_union w U _ _)
  hom_one B hB := (congrArg ((θ'.hom B).app ⊤) (θ.hom_one B hB)).trans (θ'.hom_one B hB)

/-- The twists of dimension `0|1` over `X` with their isomorphisms. -/
instance : Category (EuclideanTwist I X) where
  Hom T T' := T.Iso T'
  id T := .refl T
  comp θ θ' := .trans θ θ'

/-- An **isomorphism of functors of internal categories** in dimension `0|1`: isomorphisms of the
functors on objects and on bordisms that are compatible with the comparisons of composites and of
identities. -/
@[ext]
structure OddInternalFunctor.Iso (T T' : OddInternalFunctor I X) where
  /-- The isomorphism on objects. -/
  onObjects : T.onObjects.Iso T'.onObjects
  /-- The isomorphism of the bimodules of the bordisms. -/
  onBordisms : T.toTwist.Iso T'.toTwist
  hom_left : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S) U a x,
    (onBordisms.hom B).app U ((T.onBordisms.obj B).left.app U a x) =
      (T'.onBordisms.obj B).left.app U ((onObjects.hom S).app U a) ((onBordisms.hom B).app U x)
  hom_right : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S) U x a,
    (onBordisms.hom B).app U ((T.onBordisms.obj B).right.app U x a) =
      (T'.onBordisms.obj B).right.app U ((onBordisms.hom B).app U x) ((onObjects.hom S).app U a)
  hom_mu : ∀ {S : Supermanifold.{u}} {B₂ B₁ B : EuclideanBordism I X S}
    (w : EuclideanBordism.Union B₂ B₁ B) U x y, (onBordisms.hom B).app U ((T.mu w).app U x y) =
      (T'.mu w).app U ((onBordisms.hom B₂).app U x) ((onBordisms.hom B₁).app U y)
  hom_eps : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S) (hB : IsEmpty B.total.space)
    U a, (onBordisms.hom B).app U ((T.eps B hB).app U a) =
      (T'.eps B hB).app U ((onObjects.hom S).app U a)

open EuclideanBordism (empty isEmpty_empty unionEmpty emptyHom)

namespace OddInternalFunctor

variable {T T' : OddInternalFunctor I X} {S : Supermanifold.{u}}

theorem injective_eps (T : OddInternalFunctor I X) {B : EuclideanBordism I X S}
    (hB : IsEmpty B.total.space) (U : Opens S.space) : Function.Injective ((T.eps B hB).app U) :=
  Function.LeftInverse.injective (T.epsInv_eps B hB U)

theorem left_eq_union (T : OddInternalFunctor I X) {B₀ B : EuclideanBordism I X S}
    (hB : IsEmpty B₀.total.space) (U a x) : (T.onBordisms.obj B).left.app U a x =
      (T.onBordisms.union (unionEmpty B hB).symm).app U ((T.eps B₀ hB).app U a) x :=
  (T.mu_unionEmpty_symm hB U a x).symm.trans (T.mu_eq_union _ U _ x)

theorem right_eq_union (T : OddInternalFunctor I X) {B₀ B : EuclideanBordism I X S}
    (hB : IsEmpty B₀.total.space) (U x a) : (T.onBordisms.obj B).right.app U x a =
      (T.onBordisms.union (unionEmpty B hB)).app U x ((T.eps B₀ hB).app U a) :=
  (T.mu_unionEmpty hB U x a).symm.trans (T.mu_eq_union _ U x _)

/-- The isomorphism of the algebras that belongs to an isomorphism of the twists. -/
def homObject (θ : T.toTwist.Iso T'.toTwist) (S : Supermanifold.{u}) :
    Operator (T.onObjects.obj S).obj (T'.onObjects.obj S).obj :=
  (T'.epsInv (empty I X S) (isEmpty_empty I X S)).comp
    ((θ.hom (empty I X S)).comp (T.eps (empty I X S) (isEmpty_empty I X S)))

/-- It is compatible with the comparisons of identities. -/
theorem eps_homObject (θ : T.toTwist.Iso T'.toTwist) {B : EuclideanBordism I X S}
    (hB : IsEmpty B.total.space) (U a) : (T'.eps B hB).app U ((homObject θ S).app U a) =
      (θ.hom B).app U ((T.eps B hB).app U a) := by
  have h₀ := isEmpty_empty I X S
  let k : EuclideanBordism.Hom (.id S) B (empty I X S) := emptyHom _ hB h₀
  have h := θ.hom_map k U ((T.eps _ h₀).app U a)
  refine Eq.trans ?_ (h.symm.trans (congrArg ((θ.hom B).app U) ((T.map_eps k hB h₀ U a).trans
    (congrArg ((T.eps B hB).app U) (T.onObjects.map_id U a)))))
  refine Eq.trans ?_ (congrArg ((T'.onBordisms.map k).app U) (T'.eps_epsInv _ h₀ U _))
  exact (congrArg ((T'.eps B hB).app U) (T'.onObjects.map_id U _).symm).trans
    (T'.map_eps k hB h₀ U _).symm

theorem hom_left_of_twist (θ : T.toTwist.Iso T'.toTwist) (B : EuclideanBordism I X S) (U a x) :
    (θ.hom B).app U ((T.onBordisms.obj B).left.app U a x) =
      (T'.onBordisms.obj B).left.app U ((homObject θ S).app U a) ((θ.hom B).app U x) := by
  have h₀ := isEmpty_empty I X S
  have h := congrArg ((T'.toTwist.union (unionEmpty B h₀).symm).app U · ((θ.hom B).app U x))
    (eps_homObject θ h₀ U a)
  exact (congrArg ((θ.hom B).app U) (T.left_eq_union h₀ U a x)).trans
    ((θ.hom_union _ U _ x).trans (h.symm.trans (T'.left_eq_union h₀ U _ _).symm))

theorem hom_right_of_twist (θ : T.toTwist.Iso T'.toTwist) (B : EuclideanBordism I X S) (U x a) :
    (θ.hom B).app U ((T.onBordisms.obj B).right.app U x a) =
      (T'.onBordisms.obj B).right.app U ((θ.hom B).app U x) ((homObject θ S).app U a) := by
  have h₀ := isEmpty_empty I X S
  have h := congrArg ((T'.toTwist.union (unionEmpty B h₀)).app U ((θ.hom B).app U x))
    (eps_homObject θ h₀ U a)
  exact (congrArg ((θ.hom B).app U) (T.right_eq_union h₀ U x a)).trans
    ((θ.hom_union _ U x _).trans (h.symm.trans (T'.right_eq_union h₀ U _ _).symm))

/-- The isomorphism of functors that belongs to an isomorphism of their twists. -/
def Iso.ofTwist (θ : T.toTwist.Iso T'.toTwist) : T.Iso T' where
  onObjects :=
    { hom := homObject θ
      inv := fun S => (T.epsInv (empty I X S) (isEmpty_empty I X S)).comp
        ((θ.inv (empty I X S)).comp (T'.eps (empty I X S) (isEmpty_empty I X S)))
      inv_hom := fun S U a => by
        have h₀ := isEmpty_empty I X S
        exact (congrArg (fun x => (T.epsInv _ h₀).app U ((θ.inv _).app U x))
          (eps_homObject θ h₀ U a)).trans ((congrArg ((T.epsInv _ h₀).app U)
            (θ.inv_hom _ U _)).trans (T.epsInv_eps _ h₀ U a))
      hom_inv := fun S U a => by
        have h₀ := isEmpty_empty I X S
        refine T'.injective_eps h₀ U ((eps_homObject θ h₀ U _).trans ?_)
        exact (congrArg ((θ.hom _).app U) (T.eps_epsInv _ h₀ U _)).trans (θ.hom_inv _ U _)
      hom_mul := fun S U a b => by
        have h₀ := isEmpty_empty I X S
        refine T'.injective_eps h₀ U ((eps_homObject θ h₀ U _).trans ?_)
        refine (congrArg ((θ.hom _).app U) (T.eps_left _ h₀ U a b)).trans
          ((hom_left_of_twist θ _ U a _).trans (Eq.trans ?_ (T'.eps_left _ h₀ U _ _).symm))
        exact congrArg ((T'.onBordisms.obj _).left.app U _) (eps_homObject θ h₀ U b).symm
      hom_one := fun S => by
        have h₀ := isEmpty_empty I X S
        refine T'.injective_eps h₀ ⊤ ((eps_homObject θ h₀ ⊤ _).trans ?_)
        exact (congrArg ((θ.hom _).app ⊤) (T.eps_one _ h₀)).trans
          ((θ.hom_one _ h₀).trans (T'.eps_one _ h₀).symm)
      hom_map := fun {S' S} f U a => by
        have h₀ := isEmpty_empty I X S
        have h₀' := isEmpty_empty I X S'
        let k : EuclideanBordism.Hom f (empty I X S') (empty I X S) := emptyHom f h₀' h₀
        refine T'.injective_eps h₀' _ ((eps_homObject θ h₀' _ _).trans ?_)
        refine (congrArg ((θ.hom _).app _) (T.map_eps k h₀' h₀ U a).symm).trans
          ((θ.hom_map k U _).trans (Eq.trans ?_ (T'.map_eps k h₀' h₀ U _)))
        exact congrArg ((T'.onBordisms.map k).app U) (eps_homObject θ h₀ U a).symm
      hom_union := fun S U a b => by
        have h₀ := isEmpty_empty I X S
        refine T'.injective_eps h₀ U ((eps_homObject θ h₀ U _).trans ?_)
        refine (congrArg ((θ.hom _).app U) (T.eps_union (unionEmpty _ h₀) h₀ h₀ h₀ U a b)).trans
          ((θ.hom_union _ U _ _).trans (Eq.trans ?_
            (T'.eps_union (unionEmpty _ h₀) h₀ h₀ h₀ U _ _).symm))
        exact congrArg₂ ((T'.onBordisms.union _).app U · ·) (eps_homObject θ h₀ U a).symm
          (eps_homObject θ h₀ U b).symm }
  onBordisms := θ
  hom_left := hom_left_of_twist θ
  hom_right := hom_right_of_twist θ
  hom_mu w U x y := (congrArg ((θ.hom _).app U) (T.mu_eq_union w U x y)).trans
    ((θ.hom_union w U x y).trans (T'.mu_eq_union w U _ _).symm)
  hom_eps _ hB U a := (eps_homObject θ hB U a).symm

/-- An isomorphism of functors is determined by its maps on the bimodules of the bordisms. -/
theorem Iso.ext_onBordisms {θ θ' : T.Iso T'} (h : θ.onBordisms = θ'.onBordisms) : θ = θ' := by
  have e : θ.onObjects.hom = θ'.onObjects.hom := funext fun S => Operator.ext (funext fun U =>
    LinearMap.ext fun a => T'.injective_eps (isEmpty_empty I X S) U
      ((θ.hom_eps _ _ U a).symm.trans (h ▸ θ'.hom_eps _ _ U a)))
  refine Iso.ext (OddObjectFunctor.Iso.ext e (funext fun S => Operator.ext (funext fun U =>
    LinearMap.ext fun a => ?_))) h
  exact (congrArg ((θ.onObjects.inv S).app U) ((θ'.onObjects.hom_inv S U a).symm.trans (congrArg
    (fun k => (k S).app U ((θ'.onObjects.inv S).app U a)) e.symm))).trans
      (θ.onObjects.inv_hom S U _)

/-- The identity. -/
def Iso.refl (T : OddInternalFunctor I X) : T.Iso T where
  onObjects := .refl _
  onBordisms := .refl _
  hom_left _ _ _ _ := rfl
  hom_right _ _ _ _ := rfl
  hom_mu _ _ _ _ := rfl
  hom_eps _ _ _ _ := rfl

/-- The composite of two isomorphisms. -/
def Iso.trans {T T' T'' : OddInternalFunctor I X} (θ : T.Iso T') (θ' : T'.Iso T'') :
    T.Iso T'' where
  onObjects := θ.onObjects.trans θ'.onObjects
  onBordisms := θ.onBordisms.trans θ'.onBordisms
  hom_left B U a x :=
    (congrArg ((θ'.onBordisms.hom B).app U) (θ.hom_left B U a x)).trans (θ'.hom_left B U _ _)
  hom_right B U x a :=
    (congrArg ((θ'.onBordisms.hom B).app U) (θ.hom_right B U x a)).trans (θ'.hom_right B U _ _)
  hom_mu w U x y :=
    (congrArg ((θ'.onBordisms.hom _).app U) (θ.hom_mu w U x y)).trans (θ'.hom_mu w U _ _)
  hom_eps B hB U a :=
    (congrArg ((θ'.onBordisms.hom B).app U) (θ.hom_eps B hB U a)).trans (θ'.hom_eps B hB U _)

/-- The functors from the bordism category of dimension `0|1` over `X` to `TA` with their
isomorphisms. -/
instance : Category (OddInternalFunctor I X) where
  Hom T T' := T.Iso T'
  id T := .refl T
  comp θ θ' := .trans θ θ'

/-- The twists of the functors from the bordism category over `X` to `TA`. -/
def twist : OddInternalFunctor I X ⥤ EuclideanTwist I X where
  obj T := T.toTwist
  map θ := Iso.onBordisms θ

end OddInternalFunctor

/-- **Twists of dimension `0|1` are functors of internal categories** from the super Euclidean
bordism category over `X` to the category `TA` of topological algebras and their bimodules.  These
functors are the quadruples `(T₀, T₁, μ, ε)` of a functor `T₀` from the objects to families of
algebras `AlgebraSheaf`, which gives an algebra for each parameter space, as the empty manifold is
the only object, a functor `T₁` from the bordisms over `X` to families of bimodules `BimoduleSheaf`,
a natural isomorphism `μ` from the tensor product of the bimodules of two bordisms to the bimodule
of their composite, the disjoint union, and a natural isomorphism `ε` from the algebra of the empty
manifold to the bimodule of its identity.  The twist of the functor consists of the families
`T₁`. -/
theorem EuclideanTwist.isEquivalence_oddInternalFunctor :
    (OddInternalFunctor.twist : OddInternalFunctor I X ⥤ EuclideanTwist I X).IsEquivalence where
  faithful := ⟨fun h => OddInternalFunctor.Iso.ext_onBordisms h⟩
  full := ⟨fun θ => ⟨OddInternalFunctor.Iso.ofTwist θ, rfl⟩⟩
  essSurj := ⟨fun T => ⟨T.toFunctor, ⟨CategoryTheory.Iso.refl T⟩⟩⟩

end Supermanifold

end
