import Canon.Lemmas.Supergeometry.InternalTwist.ToTwist
import Canon.Lemmas.Supergeometry.Line.ChangeOfTwist

/-!
# Isomorphisms of internal functors

An isomorphism of two functors from the bordism category over a manifold to topological algebras
consists of isomorphisms of the algebras of the objects and of the bimodules of the bordisms.  These
isomorphisms are those of the twists that belong to the functors.

## Main definitions

* `Supermanifold.ObjectFunctor.Iso T T'`, `Supermanifold.BordismFunctor.Iso θ T T'`: the monoidal
  natural isomorphisms on objects and on bordisms.
* `Supermanifold.InternalFunctor.Iso T T'`: the isomorphisms of internal functors.
* `Supermanifold.InternalFunctor.isoEquiv T T'`: they are the isomorphisms of the twists.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf LineBordism.Over

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type u}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]

/-- An isomorphism of functors from objects to topological algebras: natural isomorphisms of the
algebras that respect disjoint unions. -/
@[ext]
structure ObjectFunctor.Iso (T T' : ObjectFunctor I X) where
  /-- The isomorphism at an object. -/
  hom : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S), Operator (T.obj A).obj (T'.obj A).obj
  /-- Its inverse. -/
  inv : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S), Operator (T'.obj A).obj (T.obj A).obj
  inv_hom : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) U x,
    (inv A).app U ((hom A).app U x) = x
  hom_inv : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) U x,
    (hom A).app U ((inv A).app U x) = x
  hom_mul : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) U x y,
    (hom A).app U ((T.obj A).mul.app U x y) =
      (T'.obj A).mul.app U ((hom A).app U x) ((hom A).app U y)
  hom_one : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S),
    (hom A).app ⊤ (T.obj A).one = (T'.obj A).one
  hom_map : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A' : LineObject.Over I X S'}
    {A : LineObject.Over I X S} (φ : LineObject.Over.Map f A' A) U x,
      (hom A').app _ ((T.map φ).app U x) = (T'.map φ).app U ((hom A).app U x)
  hom_union : ∀ {S : Supermanifold.{u}} {A C D : LineObject.Over I X S}
    (w : LineObject.Over.Union A C D) U x y,
      (hom D).app U ((T.union w).app U x y) =
        (T'.union w).app U ((hom A).app U x) ((hom C).app U y)

namespace ObjectFunctor.Iso

variable {T T' T'' : ObjectFunctor I X}

/-- The identity. -/
def refl (T : ObjectFunctor I X) : T.Iso T where
  hom _ := .id _
  inv _ := .id _
  inv_hom _ _ _ := rfl
  hom_inv _ _ _ := rfl
  hom_mul _ _ _ _ := rfl
  hom_one _ := rfl
  hom_map _ _ _ := rfl
  hom_union _ _ _ _ := rfl

/-- The composite of two isomorphisms. -/
def trans (θ : T.Iso T') (θ' : T'.Iso T'') : T.Iso T'' where
  hom A := (θ'.hom A).comp (θ.hom A)
  inv A := (θ.inv A).comp (θ'.inv A)
  inv_hom A U x := (congrArg ((θ.inv A).app U) (θ'.inv_hom A U _)).trans (θ.inv_hom A U x)
  hom_inv A U x := (congrArg ((θ'.hom A).app U) (θ.hom_inv A U _)).trans (θ'.hom_inv A U x)
  hom_mul A U x y := (congrArg ((θ'.hom A).app U) (θ.hom_mul A U x y)).trans (θ'.hom_mul A U _ _)
  hom_one A := (congrArg ((θ'.hom A).app ⊤) (θ.hom_one A)).trans (θ'.hom_one A)
  hom_map φ U x := (congrArg ((θ'.hom _).app _) (θ.hom_map φ U x)).trans (θ'.hom_map φ U _)
  hom_union w U x y :=
    (congrArg ((θ'.hom _).app U) (θ.hom_union w U x y)).trans (θ'.hom_union w U _ _)

end ObjectFunctor.Iso

/-- An isomorphism of functors from bordisms to bimodules over the isomorphism `θ` of the functors
on objects: natural isomorphisms of the bimodules that respect disjoint unions. -/
@[ext]
structure BordismFunctor.Iso {T₀ T₀' : ObjectFunctor I X} (θ : T₀.Iso T₀') (T : BordismFunctor T₀)
    (T' : BordismFunctor T₀') where
  /-- The isomorphism at a bordism. -/
  hom : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over I X S} (B : LineBordism.Over A₀ A₁),
    Operator (T.obj B).obj (T'.obj B).obj
  /-- Its inverse. -/
  inv : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over I X S} (B : LineBordism.Over A₀ A₁),
    Operator (T'.obj B).obj (T.obj B).obj
  inv_hom : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over I X S} (B : LineBordism.Over A₀ A₁)
    U x, (inv B).app U ((hom B).app U x) = x
  hom_inv : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over I X S} (B : LineBordism.Over A₀ A₁)
    U x, (hom B).app U ((inv B).app U x) = x
  hom_left : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over I X S} (B : LineBordism.Over A₀ A₁)
    U a x, (hom B).app U ((T.obj B).left.app U a x) =
      (T'.obj B).left.app U ((θ.hom A₁).app U a) ((hom B).app U x)
  hom_right : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over I X S} (B : LineBordism.Over A₀ A₁)
    U x a, (hom B).app U ((T.obj B).right.app U x a) =
      (T'.obj B).right.app U ((hom B).app U x) ((θ.hom A₀).app U a)
  hom_map : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A₀' A₁' : LineObject.Over I X S'}
    {A₀ A₁ : LineObject.Over I X S} {B' : LineBordism.Over A₀' A₁'} {B : LineBordism.Over A₀ A₁}
    (φ : LineBordism.Over.Map f B' B) U x,
      (hom B').app _ ((T.map φ).app U x) = (T'.map φ).app U ((hom B).app U x)
  hom_union : ∀ {S : Supermanifold.{u}} {A₀ A₁ C₀ C₁ D₀ D₁ : LineObject.Over I X S}
    {B : LineBordism.Over A₀ A₁} {C : LineBordism.Over C₀ C₁} {D : LineBordism.Over D₀ D₁}
    (w : LineBordism.Over.Union B C D) U x y,
      (hom D).app U ((T.union w).app U x y) =
        (T'.union w).app U ((hom B).app U x) ((hom C).app U y)
  hom_one : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) (h : IsEmpty A.1.core.space),
    (hom (refl A)).app ⊤ (T.one A h) = T'.one A h

namespace BordismFunctor.Iso

variable {T₀ T₀' T₀'' : ObjectFunctor I X} {θ₀ : T₀.Iso T₀'} {θ₀' : T₀'.Iso T₀''}
  {T : BordismFunctor T₀} {T' : BordismFunctor T₀'} {T'' : BordismFunctor T₀''}

/-- The identity. -/
def refl (T : BordismFunctor T₀) : Iso (.refl T₀) T T where
  hom _ := .id _
  inv _ := .id _
  inv_hom _ _ _ := rfl
  hom_inv _ _ _ := rfl
  hom_left _ _ _ _ := rfl
  hom_right _ _ _ _ := rfl
  hom_map _ _ _ := rfl
  hom_union _ _ _ _ := rfl
  hom_one _ _ := rfl

/-- The composite of two isomorphisms. -/
def trans (θ : Iso θ₀ T T') (θ' : Iso θ₀' T' T'') : Iso (θ₀.trans θ₀') T T'' where
  hom B := (θ'.hom B).comp (θ.hom B)
  inv B := (θ.inv B).comp (θ'.inv B)
  inv_hom B U x := (congrArg ((θ.inv B).app U) (θ'.inv_hom B U _)).trans (θ.inv_hom B U x)
  hom_inv B U x := (congrArg ((θ'.hom B).app U) (θ.hom_inv B U _)).trans (θ'.hom_inv B U x)
  hom_left B U a x :=
    (congrArg ((θ'.hom B).app U) (θ.hom_left B U a x)).trans (θ'.hom_left B U _ _)
  hom_right B U x a :=
    (congrArg ((θ'.hom B).app U) (θ.hom_right B U x a)).trans (θ'.hom_right B U _ _)
  hom_map φ U x := (congrArg ((θ'.hom _).app _) (θ.hom_map φ U x)).trans (θ'.hom_map φ U _)
  hom_union w U x y :=
    (congrArg ((θ'.hom _).app U) (θ.hom_union w U x y)).trans (θ'.hom_union w U _ _)
  hom_one A h := (congrArg ((θ'.hom _).app ⊤) (θ.hom_one A h)).trans (θ'.hom_one A h)

end BordismFunctor.Iso

namespace InternalFunctor

/-- An **isomorphism of functors of internal categories** from the bordism category over `X` to
topological algebras: isomorphisms of the functors on objects and on bordisms that are compatible
with the comparisons of composites and of identities. -/
@[ext]
structure Iso (T T' : InternalFunctor I X) where
  /-- The isomorphism on objects. -/
  onObjects : T.onObjects.Iso T'.onObjects
  /-- The isomorphism on bordisms. -/
  onBordisms : BordismFunctor.Iso onObjects T.onBordisms T'.onBordisms
  hom_mu : ∀ {S : Supermanifold.{u}} {A₀ A₁ A₂ : LineObject.Over I X S}
    {B₁ : LineBordism.Over A₀ A₁} {B₂ : LineBordism.Over A₁ A₂} {B : LineBordism.Over A₀ A₂}
    (g : Gluing B₁ B₂ B) U x y, (onBordisms.hom B).app U ((T.mu g).app U x y) =
      (T'.mu g).app U ((onBordisms.hom B₂).app U x) ((onBordisms.hom B₁).app U y)
  hom_eps : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) U x,
    (onBordisms.hom (refl A)).app U ((T.eps A).app U x) =
      (T'.eps A).app U ((onObjects.hom A).app U x)

variable {T T' T'' : InternalFunctor I X} {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over I X S}

/-- The isomorphism of the twists of isomorphic functors. -/
def Iso.toTwist (θ : T.Iso T') : T.toTwist.Iso T'.toTwist where
  hom := θ.onBordisms.hom
  inv := θ.onBordisms.inv
  inv_hom := θ.onBordisms.inv_hom
  hom_inv := θ.onBordisms.hom_inv
  hom_map := θ.onBordisms.hom_map
  hom_glue := θ.hom_mu
  hom_one A := (θ.hom_eps A ⊤ _).trans (congrArg ((T'.eps A).app ⊤) (θ.onObjects.hom_one A))
  hom_union := θ.onBordisms.hom_union

theorem injective_eps (T : InternalFunctor I X) (A : LineObject.Over I X S) (U : Opens S.space) :
    Function.Injective ((T.eps A).app U) :=
  Function.LeftInverse.injective (T.epsInv_eps A U)

/-- An isomorphism of the twists commutes with the actions of the algebras on the left. -/
theorem toTwistIso_left (θ : T.toTwist.Iso T'.toTwist) (B : LineBordism.Over A₀ A₁)
    (U : Opens S.space) (a x a')
    (h : (θ.hom (refl A₁)).app U ((T.eps A₁).app U a) = (T'.eps A₁).app U a') :
    (θ.hom B).app U ((T.onBordisms.obj B).left.app U a x) =
      (T'.onBordisms.obj B).left.app U a' ((θ.hom B).app U x) :=
  (congrArg ((θ.hom B).app U) (T.mu_eps_left B U a x).symm).trans
    ((θ.hom_glue (.reflRight B) U _ x).trans ((congrArg (fun b => (T'.mu (.reflRight B)).app U b
      ((θ.hom B).app U x)) h).trans (T'.mu_eps_left B U a' _)))

/-- An isomorphism of the twists commutes with the actions of the algebras on the right. -/
theorem toTwistIso_right (θ : T.toTwist.Iso T'.toTwist) (B : LineBordism.Over A₀ A₁)
    (U : Opens S.space) (x a a')
    (h : (θ.hom (refl A₀)).app U ((T.eps A₀).app U a) = (T'.eps A₀).app U a') :
    (θ.hom B).app U ((T.onBordisms.obj B).right.app U x a) =
      (T'.onBordisms.obj B).right.app U ((θ.hom B).app U x) a' :=
  (congrArg ((θ.hom B).app U) (T.mu_eps_right B U x a).symm).trans
    ((θ.hom_glue (.reflLeft B) U x _).trans ((congrArg ((T'.mu (.reflLeft B)).app U
      ((θ.hom B).app U x)) h).trans (T'.mu_eps_right B U _ a')))

/-- The isomorphism of functors that belongs to an isomorphism of their twists. -/
def Iso.ofTwist (θ : T.toTwist.Iso T'.toTwist) : T.Iso T' where
  onObjects :=
    { hom A := (T'.epsInv A).comp ((θ.hom (refl A)).comp (T.eps A))
      inv A := (T.epsInv A).comp ((θ.inv (refl A)).comp (T'.eps A))
      inv_hom A U x := (congrArg ((T.epsInv A).app U) ((congrArg ((θ.inv (refl A)).app U)
        (T'.eps_epsInv A U _)).trans (θ.inv_hom (refl A) U _))).trans (T.epsInv_eps A U x)
      hom_inv A U x := (congrArg ((T'.epsInv A).app U) ((congrArg ((θ.hom (refl A)).app U)
        (T.eps_epsInv A U _)).trans (θ.hom_inv (refl A) U _))).trans (T'.epsInv_eps A U x)
      hom_mul A U x y := T'.injective_eps A U <| by
        refine (T'.eps_epsInv _ _ _).trans ((congrArg _ (T.eps_left _ _ _ _)).trans
          ((toTwistIso_left θ _ U _ _ _ (T'.eps_epsInv _ _ _).symm).trans ?_))
        exact (congrArg _ (T'.eps_epsInv _ _ _).symm).trans (T'.eps_left _ _ _ _).symm
      hom_one A := T'.injective_eps A ⊤ ((T'.eps_epsInv _ _ _).trans (θ.hom_one A))
      hom_map φ U x := T'.injective_eps _ _ <| by
        refine (T'.eps_epsInv _ _ _).trans ((congrArg _ (T.map_eps φ U x).symm).trans
          ((θ.hom_map φ.refl U _).trans ?_))
        exact (congrArg _ (T'.eps_epsInv _ _ _).symm).trans (T'.map_eps φ U _)
      hom_union w U x y := T'.injective_eps _ _ <| by
        refine (T'.eps_epsInv _ _ _).trans ((congrArg _ (T.eps_union w U x y)).trans
          ((θ.hom_union w.refl U _ _).trans ?_))
        exact (congrArg₂ ((T'.onBordisms.union w.refl).app U · ·) (T'.eps_epsInv _ _ _).symm
          (T'.eps_epsInv _ _ _).symm).trans (T'.eps_union w U _ _).symm }
  onBordisms :=
    { hom := θ.hom
      inv := θ.inv
      inv_hom := θ.inv_hom
      hom_inv := θ.hom_inv
      hom_left B U a x := toTwistIso_left θ B U a x _ (T'.eps_epsInv _ _ _).symm
      hom_right B U x a := toTwistIso_right θ B U x a _ (T'.eps_epsInv _ _ _).symm
      hom_map := θ.hom_map
      hom_union := θ.hom_union
      hom_one A h := by
        rw [← T.eps_one, ← T'.eps_one]
        exact θ.hom_one A }
  hom_mu := θ.hom_glue
  hom_eps A U x := (T'.eps_epsInv _ _ _).symm

/-- An isomorphism of functors is determined by its maps on the bimodules of the bordisms. -/
theorem Iso.ext_hom {θ θ' : T.Iso T'} (h : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over I X S}
    (B : LineBordism.Over A₀ A₁), θ.onBordisms.hom B = θ'.onBordisms.hom B) : θ = θ' := by
  obtain ⟨⟨h₀, i₀, hi₀, hh₀, _, _, _, _⟩, ⟨h₁, i₁, hi₁, hh₁, _, _, _, _, _⟩, _, e⟩ := θ
  obtain ⟨⟨k₀, j₀, hj₀, hk₀, _, _, _, _⟩, ⟨k₁, j₁, hj₁, hk₁, _, _, _, _, _⟩, _, e'⟩ := θ'
  obtain rfl : @h₁ = @k₁ := by
    funext S A₀ A₁ B
    exact h B
  obtain rfl : @h₀ = @k₀ := by
    funext S A
    exact Operator.ext (funext fun U => LinearMap.ext fun x => T'.injective_eps A U
      ((e A U x).symm.trans (e' A U x)))
  obtain rfl : @i₁ = @j₁ := by
    funext S A₀ A₁ B
    exact Operator.ext (funext fun U => LinearMap.ext fun x =>
      (congrArg ((i₁ B).app U) (hk₁ B U x).symm).trans (hi₁ B U _))
  obtain rfl : @i₀ = @j₀ := by
    funext S A
    exact Operator.ext (funext fun U => LinearMap.ext fun x =>
      (congrArg ((i₀ A).app U) (hk₀ A U x).symm).trans (hi₀ A U _))
  rfl

variable (T T') in
/-- The isomorphisms of two functors of internal categories are those of their twists. -/
def isoEquiv : T.Iso T' ≃ T.toTwist.Iso T'.toTwist where
  toFun := Iso.toTwist
  invFun := Iso.ofTwist
  left_inv _ := Iso.ext_hom fun _ => rfl
  right_inv _ := rfl

/-- The identity. -/
def Iso.refl (T : InternalFunctor I X) : T.Iso T where
  onObjects := .refl _
  onBordisms := .refl _
  hom_mu _ _ _ _ := rfl
  hom_eps _ _ _ := rfl

/-- The composite of two isomorphisms. -/
def Iso.trans (θ : T.Iso T') (θ' : T'.Iso T'') : T.Iso T'' where
  onObjects := θ.onObjects.trans θ'.onObjects
  onBordisms := θ.onBordisms.trans θ'.onBordisms
  hom_mu g U x y :=
    (congrArg ((θ'.onBordisms.hom _).app U) (θ.hom_mu g U x y)).trans (θ'.hom_mu g U _ _)
  hom_eps A U x :=
    (congrArg ((θ'.onBordisms.hom _).app U) (θ.hom_eps A U x)).trans (θ'.hom_eps A U _)

end InternalFunctor

end Supermanifold

end
