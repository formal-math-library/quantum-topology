/-
Two monads with the same algebras and the same maps of algebras are isomorphic.
-/
import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Monads with equal algebras

A monad is determined by its algebras and their maps: if the algebras of two monads are, up to
isomorphism, the structures of one kind on the objects of a category, and both have the same maps,
then the monads are isomorphic.

* `RefinedNotions.AlgebraTransfer T T'`: a structure of a `T'`-algebra on every `T`-algebra, kept by
  the maps of `T`-algebras; `AlgebraTransfer.app` is the map of monads `T' ⟶ T` that it gives.
* `RefinedNotions.nonempty_monad_iso`: two monads with equal algebras are isomorphic.
-/

universe v u w

open CategoryTheory

namespace RefinedNotions

variable {C : Type u} [Category.{v} C] {T T' : Monad C}

/-- A structure of a `T'`-algebra on every `T`-algebra, kept by the maps of `T`-algebras. -/
structure AlgebraTransfer (T T' : Monad C) where
  /-- The algebra of `T'` on the object of an algebra of `T`. -/
  act (A : T.Algebra) : T'.obj A.A ⟶ A.A
  unit (A : T.Algebra) : T'.η.app A.A ≫ act A = 𝟙 A.A
  assoc (A : T.Algebra) : T'.μ.app A.A ≫ act A = T'.map (act A) ≫ act A
  comm {A B : T.Algebra} (f : A ⟶ B) : T'.map f.f ≫ act B = act A ≫ f.f

namespace AlgebraTransfer

variable (Φ : AlgebraTransfer T T') (Ψ : AlgebraTransfer T' T)

/-- The algebra of `T'` on the object of an algebra of `T`. -/
def algebra (A : T.Algebra) : T'.Algebra where
  A := A.A
  a := Φ.act A
  unit := Φ.unit A
  assoc := Φ.assoc A

/-- The `T'`-algebra on the free `T`-algebra. -/
def freeAct (X : C) : T'.obj (T.obj X) ⟶ T.obj X := Φ.act (T.free.obj X)

/-- The map from the free `T'`-algebra to the free `T`-algebra. -/
def app (X : C) : T'.obj X ⟶ T.obj X := T'.map (T.η.app X) ≫ Φ.freeAct X

theorem map_comp_app {X Y : C} (f : X ⟶ Y) : T'.map f ≫ Φ.app Y = Φ.app X ≫ T.map f := by
  have h : T'.map (T.map f) ≫ Φ.freeAct Y = Φ.freeAct X ≫ T.map f := Φ.comm (T.free.map f)
  rw [app, app, Category.assoc, ← h, ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, T.unit_naturality]

/-- The transferred structure is the old one after the map between the free algebras. -/
theorem app_comp (A : T.Algebra) : Φ.app A.A ≫ A.a = Φ.act A := by
  have h : T'.map A.a ≫ Φ.act A = Φ.freeAct A.A ≫ A.a :=
    Φ.comm (⟨A.a, A.assoc.symm⟩ : T.free.obj A.A ⟶ A)
  rw [app, Category.assoc, ← h, ← Category.assoc, ← Functor.map_comp, A.unit, Functor.map_id,
    Category.id_comp]

theorem eta_comp_app (X : C) : T'.η.app X ≫ Φ.app X = T.η.app X := by
  have h : T'.η.app (T.obj X) ≫ Φ.freeAct X = 𝟙 (T.obj X) := Φ.unit (T.free.obj X)
  rw [app, ← Category.assoc, ← T'.unit_naturality, Category.assoc, h]
  exact Category.comp_id _

theorem mu_comp_app (X : C) :
    T'.μ.app X ≫ Φ.app X = T'.map (Φ.app X) ≫ Φ.app (T.obj X) ≫ T.μ.app X := by
  have h : T'.μ.app (T.obj X) ≫ Φ.freeAct X = T'.map (Φ.freeAct X) ≫ Φ.freeAct X :=
    Φ.assoc (T.free.obj X)
  have h' : Φ.app (T.obj X) ≫ T.μ.app X = Φ.freeAct X := Φ.app_comp (T.free.obj X)
  rw [h', app, ← Category.assoc, ← T'.mu_naturality, Category.assoc, h, Functor.map_comp,
    Category.assoc]

/-- If a transfer back gives the old algebras, the maps between the free algebras are inverse. -/
theorem app_comp_app (h : ∀ B : T'.Algebra, Φ.act (Ψ.algebra B) = B.a) (X : C) :
    Φ.app X ≫ Ψ.app X = 𝟙 _ := by
  have e : Φ.app (T'.obj X) ≫ Ψ.app (T'.obj X) ≫ T'.μ.app X = T'.μ.app X :=
    ((congrArg (_ ≫ ·) (Ψ.app_comp (T'.free.obj X))).trans
      (Φ.app_comp (Ψ.algebra (T'.free.obj X)))).trans (h _)
  have e' := congrArg (T'.map (T'.η.app X) ≫ ·) e
  rw [← Category.assoc, map_comp_app, Category.assoc, ← Category.assoc (T.map _), map_comp_app,
    Category.assoc, T'.right_unit, Category.comp_id] at e'
  exact e'

end AlgebraTransfer

/-- Two transfers that are inverse to each other give an isomorphism of monads. -/
def monadIsoOfTransfer (Φ : AlgebraTransfer T T') (Ψ : AlgebraTransfer T' T)
    (h : ∀ B : T'.Algebra, Φ.act (Ψ.algebra B) = B.a)
    (h' : ∀ A : T.Algebra, Ψ.act (Φ.algebra A) = A.a) : T' ≅ T :=
  MonadIso.mk (NatIso.ofComponents (fun X => ⟨Φ.app X, Ψ.app X, Φ.app_comp_app Ψ h X,
    Ψ.app_comp_app Φ h' X⟩) fun f => Φ.map_comp_app f) Φ.eta_comp_app
    fun X => (Φ.mu_comp_app X).trans (Category.assoc _ _ _).symm

section Transport

variable (B : T.Algebra) {X : C} (j : X ≅ B.A)

/-- The structure of an algebra carried along an isomorphism of objects. -/
def carriedAct : T.obj X ⟶ X := T.map j.hom ≫ B.a ≫ j.inv

theorem eta_comp_carriedAct : T.η.app X ≫ carriedAct B j = 𝟙 X := by
  rw [carriedAct, ← Category.assoc, ← T.unit_naturality, Category.assoc,
    ← Category.assoc (T.η.app B.A), B.unit]
  exact (congrArg (j.hom ≫ ·) (Category.id_comp _)).trans j.hom_inv_id

theorem mu_comp_carriedAct :
    T.μ.app X ≫ carriedAct B j = T.map (carriedAct B j) ≫ carriedAct B j := by
  have h : T.map j.inv ≫ T.map j.hom = 𝟙 _ := by
    rw [← Functor.map_comp, j.inv_hom_id, Functor.map_id]
  rw [carriedAct, ← Category.assoc, ← T.mu_naturality, Category.assoc,
    ← Category.assoc (T.μ.app B.A), B.assoc]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc (T.map j.inv), h, Category.id_comp]

/-- An isomorphism of algebras on the underlying objects, followed by another isomorphism. -/
@[simps]
def objectIso {A : T.Algebra} (i : A ≅ B) (e : B.A ≅ X) : A.A ≅ X where
  hom := i.hom.f ≫ e.hom
  inv := e.inv ≫ i.inv.f
  hom_inv_id := by
    have h : i.hom.f ≫ i.inv.f = 𝟙 A.A := congrArg Monad.Algebra.Hom.f i.hom_inv_id
    simp [h]
  inv_hom_id := by
    have h : i.inv.f ≫ i.hom.f = 𝟙 B.A := congrArg Monad.Algebra.Hom.f i.inv_hom_id
    simp [reassoc_of% h]

end Transport

section

variable {S : Type w} {K : S → T.Algebra} {K' : S → T'.Algebra} (e : ∀ X, (K X).A ≅ (K' X).A)
  (hom : ∀ {X Y : S} (g : K X ⟶ K Y),
    ∃ g' : K' X ⟶ K' Y, g'.f = (e X).inv ≫ g.f ≫ (e Y).hom)
  {x : T.Algebra → S} (i : ∀ A, A ≅ K (x A))

include hom in
/-- The algebra of `T'` carried to `A` agrees with all maps from `A` to the algebras `K Y`. -/
theorem map_comp_a {A : T.Algebra} {Y : S} (g : A ⟶ K Y) :
    T'.map (g.f ≫ (e Y).hom) ≫ (K' Y).a =
      carriedAct (K' (x A)) (objectIso _ (i A) (e _)) ≫ g.f ≫ (e Y).hom := by
  obtain ⟨g', hg'⟩ := hom ((i A).inv ≫ g)
  have h : g.f ≫ (e Y).hom = (objectIso _ (i A) (e _)).hom ≫ g'.f := by
    have h : (i A).hom.f ≫ (i A).inv.f = 𝟙 A.A := congrArg Monad.Algebra.Hom.f (i A).hom_inv_id
    simp [hg', reassoc_of% h]
  rw [h, Functor.map_comp, Category.assoc, g'.h, carriedAct]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The transfer from `T` to `T'` when each algebra of `T` is one of the `K X`, whose object also
carries the algebra `K' X` of `T'`. -/
def indexedTransfer : AlgebraTransfer T T' where
  act A := carriedAct (K' (x A)) (objectIso _ (i A) (e _))
  unit A := eta_comp_carriedAct _ _
  assoc A := mu_comp_carriedAct _ _
  comm {A B} f := by
    have h := map_comp_a e hom i (f ≫ (i B).hom)
    rw [Monad.Algebra.comp_f, Category.assoc, Functor.map_comp, Category.assoc,
      map_comp_a e hom i (i B).hom, ← Category.assoc, ← Category.assoc (carriedAct _ _)] at h
    exact (cancel_mono (objectIso _ (i B) (e _)).hom).1 h

/-- The transfers there and back give the old algebras. -/
theorem indexedTransfer_act_algebra
    (hom' : ∀ {X Y : S} (g : K' X ⟶ K' Y),
      ∃ g' : K X ⟶ K Y, g'.f = (e X).symm.inv ≫ g.f ≫ (e Y).symm.hom)
    {x' : T'.Algebra → S} (i' : ∀ A, A ≅ K' (x' A)) (B : T'.Algebra) :
    (indexedTransfer e hom i).act
      ((indexedTransfer (fun X => (e X).symm) hom' i').algebra B) = B.a := by
  let g : (indexedTransfer (fun X => (e X).symm) hom' i').algebra B ⟶ K (x' B) :=
    ⟨(i' B).hom.f ≫ (e _).inv, map_comp_a (fun X => (e X).symm) hom' i' (i' B).hom⟩
  have hg : g.f ≫ (e _).hom = (i' B).hom.f :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (e _).inv_hom_id).trans (Category.comp_id _))
  have h := map_comp_a e hom i g
  rw [hg] at h
  have hi : (i' B).hom.f ≫ (i' B).inv.f = 𝟙 B.A :=
    congrArg Monad.Algebra.Hom.f (i' B).hom_inv_id
  have : Mono (i' B).hom.f := mono_of_mono_fac hi
  exact (cancel_mono (i' B).hom.f).1 (h.symm.trans (i' B).hom.h)

end

/-- Two monads are isomorphic if the algebras of both are, up to isomorphism, indexed by the same
structures `X`, on isomorphic objects, and have the same maps. -/
theorem nonempty_monad_iso {S : Type w} (K : S → T.Algebra) (K' : S → T'.Algebra)
    (e : ∀ X, (K X).A ≅ (K' X).A) (hK : ∀ A : T.Algebra, ∃ X, Nonempty (A ≅ K X))
    (hK' : ∀ A : T'.Algebra, ∃ X, Nonempty (A ≅ K' X))
    (hom : ∀ (X Y : S) (f : (K X).A ⟶ (K Y).A), (∃ g : K X ⟶ K Y, g.f = f) ↔
      ∃ g : K' X ⟶ K' Y, g.f = (e X).inv ≫ f ≫ (e Y).hom) : Nonempty (T ≅ T') := by
  choose x i using hK
  choose x' i' using hK'
  have h {X Y : S} (g : K X ⟶ K Y) : ∃ g' : K' X ⟶ K' Y, g'.f = (e X).inv ≫ g.f ≫ (e Y).hom :=
    (hom X Y g.f).1 ⟨g, rfl⟩
  have h' {X Y : S} (g : K' X ⟶ K' Y) :
      ∃ g' : K X ⟶ K Y, g'.f = (e X).symm.inv ≫ g.f ≫ (e Y).symm.hom :=
    (hom X Y _).2 ⟨g, by simp⟩
  exact ⟨(monadIsoOfTransfer (indexedTransfer e h fun A => (i A).some)
    (indexedTransfer (fun X => (e X).symm) h' fun A => (i' A).some)
    (indexedTransfer_act_algebra e h _ h' _)
    (indexedTransfer_act_algebra (fun X => (e X).symm) h' _ h _)).symm⟩

end RefinedNotions
