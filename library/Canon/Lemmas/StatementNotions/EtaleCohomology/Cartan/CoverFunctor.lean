/-
Functorial covers and natural retractions of the restriction to them.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Cartan.OverInjective
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Presheaves with natural retractions

A cover functor gives natural maps to each object over `X`, such as the base changes of the maps of
a cover of `X`. A presheaf may have a retraction of the restriction of sections along these maps
that is natural in the object. For a short exact sequence of sheaves with an injective sheaf in the
middle, a retraction for the first sheaf gives retractions for the other two.

## Main definitions

* `EtaleCohomology.CoverFunctor`: families of natural maps to the objects over `X`.
* `EtaleCohomology.CoverFunctor.Retraction`: natural retractions.

## Main results

* `EtaleCohomology.CoverFunctor.Retraction.exists_extend`: retractions extend to injective
  presheaves.
* `EtaleCohomology.CoverFunctor.Retraction.exists_app_eq`: sections lift if they lift on the cover.
* `EtaleCohomology.CoverFunctor.Retraction.nonempty_quotient`: the retraction of the quotient.
-/

universe v u u'

open CategoryTheory Opposite

namespace StatementNotions.EtaleCohomology

variable {C : Type u} [Category.{v} C] {R : Type u'} [Ring R]

/-- A family of maps to each object over `X`, natural in the object. In practice the maps are a
cover. -/
structure CoverFunctor (X : C) where
  /-- The index set of the family. -/
  ι : Type v
  /-- The sources of the maps. -/
  functor (i : ι) : Over X ⥤ C
  /-- The maps. -/
  hom (i : ι) : functor i ⟶ Over.forget X

namespace CoverFunctor

variable {X : C} (T : CoverFunctor X)

/-- The source of a map to an object. -/
def obj (i : T.ι) (E : Over X) : C := (T.functor i).obj E

/-- The map of the sources for a morphism of objects. -/
def map (i : T.ι) {E E' : Over X} (f : E ⟶ E') : T.obj i E ⟶ T.obj i E' := (T.functor i).map f

/-- The maps to an object. -/
def π (i : T.ι) (E : Over X) : T.obj i E ⟶ E.left := (T.hom i).app E

lemma map_π (i : T.ι) {E E' : Over X} (f : E ⟶ E') : T.map i f ≫ T.π i E' = T.π i E ≫ f.left :=
  (T.hom i).naturality f

/-- The families of sections on the sources. -/
def sections (F : Cᵒᵖ ⥤ ModuleCat.{v} R) : (Over X)ᵒᵖ ⥤ ModuleCat.{v} R where
  obj E := .of R (∀ i, F.obj (op (T.obj i E.unop)))
  map f := ModuleCat.ofHom
    (LinearMap.pi fun i => (F.map (T.map i f.unop).op).hom ∘ₗ LinearMap.proj i)
  map_id E := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun i =>
    ConcreteCategory.congr_hom (((T.functor i).op ⋙ F).map_id E) (x i)
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun i =>
    ConcreteCategory.congr_hom (((T.functor i).op ⋙ F).map_comp f g) (x i)

/-- A natural retraction of the restriction of sections to the sources. -/
structure Retraction (F : Cᵒᵖ ⥤ ModuleCat.{v} R) where
  /-- The retraction for an object. -/
  toLinearMap (E : Over X) : (∀ i, F.obj (op (T.obj i E))) →ₗ[R] F.obj (op E.left)
  map {E E' : Over X} (f : E ⟶ E') (x : ∀ i, F.obj (op (T.obj i E'))) :
    toLinearMap E (fun i => F.map (T.map i f).op (x i)) = F.map f.left.op (toLinearMap E' x)
  restrict (E : Over X) (x : F.obj (op E.left)) :
    toLinearMap E (fun i => F.map (T.π i E).op x) = x

namespace Retraction

variable {T} {F I Q : Cᵒᵖ ⥤ ModuleCat.{v} R} {i : F ⟶ I} {p : I ⟶ Q}
  (h0 : ∀ E (x : F.obj E), p.app E (i.app E x) = 0)
  (hip : ∀ E (x : I.obj E), p.app E x = 0 → ∃ y, i.app E y = x)
  (hQ : ∀ (E : Over X) (x y : Q.obj (op E.left)),
    (∀ a, Q.map (T.π a E).op x = Q.map (T.π a E).op y) → x = y)

include h0 hip

include hQ in
/-- A retraction for the kernel of a map of an injective presheaf extends to this presheaf. -/
theorem exists_extend [Injective I] (hi : ∀ E, Function.Injective (i.app E)) (r : T.Retraction F) :
    ∃ s : T.Retraction I, ∀ (E : Over X) (x : ∀ a, F.obj (op (T.obj a E))),
      s.toLinearMap E (fun a => i.app _ (x a)) = i.app _ (r.toLinearMap E x) := by
  have key (E : Over X) (x : I.obj (op E.left)) (y : ∀ a, F.obj (op (T.obj a E)))
      (h : ∀ a, I.map (T.π a E).op x + i.app _ (y a) = 0) :
      x + i.app _ (r.toLinearMap E y) = 0 := by
    obtain ⟨x, rfl⟩ := hip _ x (hQ E _ _ fun a => by
      have h1 := congrArg (p.app _) (h a)
      rw [map_add, h0, add_zero, map_zero, NatTrans.naturality_apply] at h1
      rw [h1, map_zero])
    have h1 : y = -fun a => F.map (T.π a E).op x := funext fun a => hi _ (by
      rw [Pi.neg_apply, map_neg, NatTrans.naturality_apply]
      exact eq_neg_of_add_eq_zero_right (h a))
    rw [h1, map_neg, r.restrict, map_neg, add_neg_cancel]
  let res : (Over.forget X).op ⋙ I ⟶ T.sections I :=
    { app E := ModuleCat.ofHom (LinearMap.pi fun a => (I.map (T.π a E.unop).op).hom)
      naturality E E' f := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun a =>
        ConcreteCategory.congr_hom
          ((Functor.whiskerRight (NatTrans.op (T.hom a)) I).naturality f) x }
  let inc : T.sections F ⟶ T.sections I :=
    { app E := ModuleCat.ofHom (LinearMap.pi fun a => (i.app _).hom ∘ₗ LinearMap.proj a)
      naturality E E' f := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun a =>
        NatTrans.naturality_apply i (T.map a f.unop).op (x a) }
  let ρ : T.sections F ⟶ (Over.forget X).op ⋙ F :=
    { app E := ModuleCat.ofHom (r.toLinearMap E.unop)
      naturality E E' f := ModuleCat.hom_ext <| LinearMap.ext fun x => r.map f.unop x }
  obtain ⟨s, hs, hs'⟩ := exists_comp_eq_and_comp_eq_of_injective res inc (𝟙 _)
    (ρ ≫ Functor.whiskerLeft (Over.forget X).op i) fun E x y h =>
      key E.unop x y fun a => congrFun h a
  exact ⟨
    { toLinearMap E := (s.app (op E)).hom
      map f x := NatTrans.naturality_apply s f.op x
      restrict E x := ConcreteCategory.congr_hom (NatTrans.congr_app hs (op E)) x },
    fun E x => ConcreteCategory.congr_hom (NatTrans.congr_app hs' (op E)) x⟩

omit h0 T in
private lemma map_app_eq (h0 : ∀ E (x : F.obj E), p.app E (i.app E x) = 0) {B : Type v} {Y : C}
    {Z W : B → C} {f : Y ⟶ X} {g : ∀ b, Z b ⟶ W b} {h : ∀ b, W b ⟶ X} {g' : ∀ b, Z b ⟶ Y}
    (hg : ∀ b, g b ≫ h b = g' b ≫ f) (r : (∀ b, F.obj (op (Z b))) → F.obj (op Y))
    (s : (∀ b, I.obj (op (Z b))) →ₗ[R] I.obj (op Y))
    (hs : ∀ x, s (fun b => i.app _ (x b)) = i.app _ (r x)) {y : I.obj (op X)}
    {x : ∀ b, I.obj (op (W b))} {x' : I.obj (op Y)}
    (hy : s (fun b => I.map (g b).op (x b)) = I.map f.op y)
    (hx' : s (fun b => I.map (g' b).op x') = x') {q : Q.obj (op X)}
    (hq : ∀ b, p.app _ (x b) = Q.map (h b).op q) (hq' : p.app _ x' = Q.map f.op q) :
    Q.map f.op (p.app _ y) = Q.map f.op q := by
  choose z hz using fun b => hip _ (I.map (g b).op (x b) - I.map (g' b).op x') (by
    rw [map_sub, sub_eq_zero, NatTrans.naturality_apply, NatTrans.naturality_apply, hq, hq',
      ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Q.map_comp, ← Q.map_comp,
      ← op_comp, ← op_comp, hg])
  have h1 := congrArg (p.app _) (hs z)
  rw [h0, funext hz] at h1
  have h2 := (map_sub s (fun b => I.map (g b).op (x b)) fun b => I.map (g' b).op x').symm.trans rfl
  rw [hy, hx'] at h2
  have h3 := (congrArg (p.app _) h2).trans h1
  rwa [map_sub, sub_eq_zero, NatTrans.naturality_apply, hq'] at h3

variable {r : T.Retraction F} {s : T.Retraction I}
  (hs : ∀ (E : Over X) (x : ∀ a, F.obj (op (T.obj a E))),
    s.toLinearMap E (fun a => i.app _ (x a)) = i.app _ (r.toLinearMap E x))

include hs

include hQ in
/-- A section of the quotient lifts if it lifts on the cover. -/
theorem exists_app_eq {q : Q.obj (op X)} {x : ∀ a, I.obj (op (T.obj a (Over.mk (𝟙 X))))}
    (hx : ∀ a, p.app _ (x a) = Q.map (T.π a (Over.mk (𝟙 X))).op q) : ∃ y, p.app (op X) y = q := by
  refine ⟨s.toLinearMap (Over.mk (𝟙 X)) x, hQ (Over.mk (𝟙 X)) _ _ fun a => ?_⟩
  let E : Over X := Over.mk (T.π a (Over.mk (𝟙 X)))
  let f : E ⟶ Over.mk (𝟙 X) := Over.homMk (T.π a (Over.mk (𝟙 X)))
  exact map_app_eq hip h0 (fun b => T.map_π b f) (r.toLinearMap E) (s.toLinearMap E) (hs E)
    (s.map f x) (s.restrict E (x a)) hx (hx a)

/-- The quotient by a presheaf with a retraction has a retraction. -/
theorem nonempty_quotient (hp : ∀ E, Function.Surjective (p.app E)) :
    Nonempty (T.Retraction Q) := by
  let P (E : Over X) : (∀ a, I.obj (op (T.obj a E))) →ₗ[R] ∀ a, Q.obj (op (T.obj a E)) :=
    LinearMap.pi fun a => (p.app _).hom ∘ₗ LinearMap.proj a
  have hP (E : Over X) : Function.Surjective (P E) := fun y => by
    choose x hx using fun a => hp _ (y a)
    exact ⟨x, funext hx⟩
  have hker (E : Over X) : LinearMap.ker (P E) ≤
      LinearMap.ker ((p.app (op E.left)).hom ∘ₗ s.toLinearMap E) := fun x hx => by
    choose y hy using fun a => hip _ (x a) (congrFun hx a)
    obtain rfl : _ = x := funext hy
    exact (congrArg (p.app _) (hs E y)).trans (h0 _ _)
  let t (E : Over X) : (∀ a, Q.obj (op (T.obj a E))) →ₗ[R] Q.obj (op E.left) :=
    (LinearMap.ker _).liftQ _ (hker E) ∘ₗ ((P E).quotKerEquivOfSurjective (hP E)).symm.toLinearMap
  have ht (E : Over X) (x : ∀ a, I.obj (op (T.obj a E))) :
      t E (fun a => p.app _ (x a)) = p.app _ (s.toLinearMap E x) :=
    congrArg ((LinearMap.ker _).liftQ _ (hker E))
      ((P E).quotKerEquivOfSurjective_symm_apply (hP E) x)
  exact ⟨{
    toLinearMap := t
    map {E E'} f y := by
      choose x hx using fun a => hp _ (y a)
      obtain rfl : _ = y := funext hx
      simp only [← NatTrans.naturality_apply, ht, s.map]
    restrict E y := by
      obtain ⟨x, rfl⟩ := hp _ y
      simp only [← NatTrans.naturality_apply, ht, s.restrict] }⟩

end Retraction

end CoverFunctor

end StatementNotions.EtaleCohomology
