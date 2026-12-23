import Canon.Lemmas.HigherCat.SigmaWeakEquivalence
import Canon.Published3.SimplicialSet.InjectivelyFibrant
import Mathlib.CategoryTheory.Elements

/-!
# Injectively fibrant diagrams on categories of elements

The functor between the categories of elements of a map of diagrams of sets is a discrete
opfibration, so restriction along it has a left adjoint that takes disjoint unions over the fibres.
These keep monomorphisms and weak equivalences, and restriction keeps injectively fibrant diagrams.

## Main definitions

* `Supplements.sumAlong α A`: the disjoint unions of a diagram over the fibres of `α`.

## Main results

* `Supplements.isInjectivelyFibrant_elements`: restriction to the elements of another diagram.
* `Supplements.isInjectivelyFibrant_constant`: restriction from the category itself.
-/

open CategoryTheory Simplicial Opposite HigherCat
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace Supplements

variable {C : Type} [SmallCategory C] {P Q : C ⥤ Type} (α : P ⟶ Q)

/-- The arrow of elements over an arrow that starts at a given element. -/
abbrev elementsPush (P : C ⥤ Type) {c c' : C} (f : c ⟶ c') (x : P.obj c) :
    P.elementsMk c x ⟶ P.elementsMk c' (P.map f x) :=
  ⟨f, rfl⟩

/-- Two arrows of elements with the same underlying arrow have the same target. -/
theorem elements_mk_eq (A : P.Elements ⥤ SSet.{0}) {w : P.Elements} {c : C}
    {p : P.obj c → Prop} {x x' : P.obj c} (hx : p x) (hx' : p x')
    (g : w ⟶ P.elementsMk c x) (g' : w ⟶ P.elementsMk c x') (h : g.1 = g'.1) {n : SimplexCategoryᵒᵖ}
    (s : (A.obj w).obj n) :
    (⟨⟨x, hx⟩, (A.map g).app n s⟩ : Σ x : {x // p x}, (A.obj (P.elementsMk c x.1)).obj n) =
      ⟨⟨x', hx'⟩, (A.map g').app n s⟩ := by
  obtain rfl : x = x' := g.2.symm.trans ((congrArg (fun f => P.map f w.2) h).trans g'.2)
  obtain rfl : g = g' := Subtype.ext h
  rfl

/-- The elements over an element go to elements over its image. -/
theorem app_map_eq {y y' : Q.Elements} (f : y ⟶ y') {x : P.obj y.1} (hx : α.app y.1 x = y.2) :
    α.app y'.1 (P.map f.1 x) = y'.2 := by
  rw [NatTrans.naturality_apply, hx]
  exact f.2

/-- The sum of a diagram on elements along the fibres of a map of functors to types. -/
def sumAlong (A : P.Elements ⥤ SSet.{0}) : Q.Elements ⥤ SSet.{0} where
  obj y := sigmaSSet fun x : {x : P.obj y.1 // α.app y.1 x = y.2} => A.obj (P.elementsMk y.1 x.1)
  map {y y'} f := sigmaDesc fun x => A.map (elementsPush P f.1 x.1) ≫
    sigmaInj (fun x : {x : P.obj y'.1 // α.app y'.1 x = y'.2} => A.obj (P.elementsMk y'.1 x.1))
      ⟨P.map f.1 x.1, app_map_eq α f x.2⟩
  map_id y := by
    ext n ⟨x, s⟩
    refine (elements_mk_eq A _ x.2 (elementsPush P (𝟙 y.1) x.1) (𝟙 _) rfl s).trans ?_
    rw [A.map_id]
    rfl
  map_comp {y y' y''} f g := by
    ext n ⟨x, s⟩
    refine (elements_mk_eq A _ (app_map_eq α g (app_map_eq α f x.2))
      (elementsPush P (f.1 ≫ g.1) x.1)
      (elementsPush P f.1 x.1 ≫ elementsPush P g.1 (P.map f.1 x.1)) rfl s).trans ?_
    rw [A.map_comp]
    rfl

/-- The map of sums given by a map of diagrams. -/
def sumAlong.map {A B : P.Elements ⥤ SSet.{0}} (i : A ⟶ B) : sumAlong α A ⟶ sumAlong α B where
  app y := sigmaMap fun x => i.app (P.elementsMk y.1 x.1)
  naturality y y' f := by
    ext n ⟨x, s⟩
    exact congrArg (Sigma.mk (β := fun x : {x : P.obj y'.1 // α.app y'.1 x = y'.2} =>
      (B.obj (P.elementsMk y'.1 x.1)).obj n) ⟨P.map f.1 x.1, app_map_eq α f x.2⟩)
      (congrArg (fun t => t.app n s) (i.naturality (elementsPush P f.1 x.1)))

theorem sumAlong.mono_map {A B : P.Elements ⥤ SSet.{0}} (i : A ⟶ B) [Mono i] :
    Mono (sumAlong.map α i) := by
  have h (y : Q.Elements) (n : SimplexCategoryᵒᵖ) : Mono (((sumAlong.map α i).app y).app n) := by
    refine (mono_iff_injective _).2 ?_
    rintro ⟨x, s⟩ ⟨x', s'⟩ h
    obtain rfl : x = x' := congrArg Sigma.fst h
    exact congrArg (Sigma.mk x) ((mono_iff_injective ((i.app (P.elementsMk y.1 x.1)).app n)).1
      inferInstance (eq_of_heq (Sigma.mk.inj h).2))
  have (y : Q.Elements) : Mono ((sumAlong.map α i).app y) := NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- An element in a fibre, as an arrow from its image. -/
def fibreArrow {y : Q.Elements} {x : P.obj y.1} (hx : α.app y.1 x = y.2) :
    (CategoryOfElements.map α).obj (P.elementsMk y.1 x) ⟶ y :=
  ⟨𝟙 y.1, (congrArg (Q.map (𝟙 y.1)) hx).trans (Q.map_id_apply y.1 y.2)⟩

variable {α} {A : P.Elements ⥤ SSet.{0}} {F : Q.Elements ⥤ SSet.{0}}

/-- The map out of a sum given by maps on the fibres. -/
def sumAlong.desc (f : A ⟶ CategoryOfElements.map α ⋙ F) : sumAlong α A ⟶ F where
  app y := sigmaDesc fun x => f.app (P.elementsMk y.1 x.1) ≫ F.map (fibreArrow α x.2)
  naturality y y' w := by
    ext n ⟨x, s⟩
    have h := congrArg (fun t => (F.map (fibreArrow α (app_map_eq α w x.2))).app n (t.app n s))
      (f.naturality (elementsPush P w.1 x.1))
    refine h.trans ?_
    have e : (CategoryOfElements.map α).map (elementsPush P w.1 x.1) ≫
        fibreArrow α (app_map_eq α w x.2) = fibreArrow α x.2 ≫ w :=
      Subtype.ext ((Category.comp_id w.1).trans (Category.id_comp w.1).symm)
    have e' := (F.map_comp _ _).symm.trans ((congrArg F.map e).trans (F.map_comp _ _))
    exact congrArg (fun t => t.app n ((f.app (P.elementsMk y.1 x.1)).app n s)) e'

/-- The maps on the fibres given by a map out of a sum. -/
def sumAlong.restrict (g : sumAlong α A ⟶ F) : A ⟶ CategoryOfElements.map α ⋙ F where
  app x := sigmaInj (fun x' : {x' : P.obj x.1 // α.app x.1 x' = α.app x.1 x.2} =>
    A.obj (P.elementsMk x.1 x'.1)) ⟨x.2, rfl⟩ ≫ g.app (Q.elementsMk x.1 (α.app x.1 x.2))
  naturality x x' u := by
    ext n s
    have h := congrArg (fun t => t.app n ⟨⟨x.2, rfl⟩, s⟩)
      (g.naturality ((CategoryOfElements.map α).map u))
    refine Eq.trans ?_ h
    exact congrArg ((g.app (Q.elementsMk x'.1 (α.app x'.1 x'.2))).app n)
      (elements_mk_eq A (w := x) (p := fun x₀ => α.app x'.1 x₀ = α.app x'.1 x'.2) rfl
        (app_map_eq α ((CategoryOfElements.map α).map u) rfl) u (elementsPush P u.1 x.2) rfl s)

theorem sumAlong.isWeakEquivalence_map {A B : P.Elements ⥤ SSet.{0}} (i : A ⟶ B)
    (hi : ∀ x, IsWeakEquivalence (i.app x)) (y : Q.Elements) :
    IsWeakEquivalence ((sumAlong.map α i).app y) :=
  isWeakEquivalence_sigmaMap
    (A := fun x : {x : P.obj y.1 // α.app y.1 x = y.2} => A.obj (P.elementsMk y.1 x.1))
    (B := fun x : {x : P.obj y.1 // α.app y.1 x = y.2} => B.obj (P.elementsMk y.1 x.1))
    (fun x => i.app (P.elementsMk y.1 x.1)) fun _ => hi _

/-- Injectively fibrant diagrams restrict along maps of categories of elements. -/
theorem isInjectivelyFibrant_elements (hF : IsInjectivelyFibrant F) :
    IsInjectivelyFibrant (CategoryOfElements.map α ⋙ F) := fun A B i _ hi f => by
  have := sumAlong.mono_map α i
  obtain ⟨g, hg⟩ := hF (sumAlong.map α i) (sumAlong.isWeakEquivalence_map i hi) (sumAlong.desc f)
  refine ⟨sumAlong.restrict g, ?_⟩
  ext x n s
  refine (congrArg (fun t => (t.app (Q.elementsMk x.1 (α.app x.1 x.2))).app n
    ⟨⟨x.2, rfl⟩, s⟩) hg).trans ?_
  have e : F.map (fibreArrow α (y := (CategoryOfElements.map α).obj x) (x := x.2) rfl) = 𝟙 _ :=
    F.map_id _
  exact congrArg (fun t => t.app n ((f.app x).app n s)) e

/-- The constant families of an injectively fibrant diagram are injectively fibrant. -/
theorem isInjectivelyFibrant_constant {G : C ⥤ SSet.{0}} (hG : IsInjectivelyFibrant G)
    (P : C ⥤ Type) : IsInjectivelyFibrant (CategoryOfElements.π P ⋙ G) := by
  let T : C ⥤ Type := (Functor.const C).obj PUnit
  let s : C ⥤ T.Elements := { obj c := T.elementsMk c ⟨⟩, map f := ⟨f, rfl⟩ }
  have h : IsInjectivelyFibrant (CategoryOfElements.π T ⋙ G) := fun A B i _ hi f => by
    have (c : C) : Mono ((Functor.whiskerLeft s i).app c) :=
      inferInstanceAs (Mono (i.app (s.obj c)))
    have : Mono (Functor.whiskerLeft s i) := NatTrans.mono_of_mono_app _
    obtain ⟨g, hg⟩ := hG (Functor.whiskerLeft s i) (fun c => hi _) (Functor.whiskerLeft s f)
    exact ⟨{ app x := g.app x.1, naturality x x' u := g.naturality u.1 },
      NatTrans.ext (funext fun x => congrArg (fun t => t.app x.1) hg)⟩
  exact isInjectivelyFibrant_elements (α := { app _ := ↾fun _ => PUnit.unit }) h

end Supplements
