import Canon.Lemmas.SatakeTheory.CrystalMaps.FamilyPoints
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ContractedElements
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.CurveUnits

/-!
# Contractions of families of torsors

Let families of units of algebras over those of the points of a prestack act simply transitively on
elements, and let the algebras have retractions that detect units.  Then families of elements
contract to those that differ by units of the algebras of the points.

## Main definitions and results

* `SatakeTheory.contractUnit`: the contraction of a unit.
* `SatakeTheory.HasConstantFunctions.families`: functions on families of elements.
-/

universe u

open CategoryTheory DerivedGeometry
open DerivedGeometry.ClassicalPrestack (deRham elementsPrestack)

noncomputable section

namespace SatakeTheory

section Units

variable {R S R' S' : Type u} [CommRing R] [CommRing S] [CommRing R'] [CommRing S'] {a : R →+* S}
  {r : S →+* R} (hr : ∀ x, r (a x) = x) (hu : ∀ x, IsUnit (r x) → IsUnit x)

include hr hu in
theorem isUnit_contract (u : Sˣ) (t : R) : IsUnit ((1 - a t) * a (r u) + a t * u) := by
  refine hu _ ?_
  have h : r ((1 - a t) * a (r u) + a t * u) = r u := by
    simp only [map_add, map_mul, map_sub, map_one, hr]
    ring
  rw [h]
  exact u.isUnit.map r

/-- **The contraction of a unit** to its retraction along the line. -/
def contractUnit (u : Sˣ) (t : R) : Sˣ := (isUnit_contract hr hu u t).unit

theorem contractUnit_zero (u : Sˣ) :
    contractUnit hr hu u 0 = Units.map a.toMonoidHom (Units.map r.toMonoidHom u) :=
  Units.ext (by simp [contractUnit])

theorem contractUnit_one (u : Sˣ) : contractUnit hr hu u 1 = u :=
  Units.ext (by simp [contractUnit])

/-- Contractions are natural. -/
theorem map_contractUnit {a' : R' →+* S'} {r' : S' →+* R'} (hr' : ∀ x, r' (a' x) = x)
    (hu' : ∀ x, IsUnit (r' x) → IsUnit x) {f : R →+* R'} {g : S →+* S'}
    (ha : ∀ x, g (a x) = a' (f x)) (hg : ∀ x, r' (g x) = f (r x)) (u : Sˣ) (t : R) :
    Units.map g.toMonoidHom (contractUnit hr hu u t) =
      contractUnit hr' hu' (Units.map g.toMonoidHom u) (f t) :=
  Units.ext (by simp [contractUnit, ha, hg])

end Units

section Torsor

variable {k : Type u} [Field k] {P : ClassicalPrestack k} {F : P.obj ⥤ Type u}
  {I : Type} {Γ : P.obj ⥤ CommAlgCat.{u} k} {a : P.p ⟶ Γ} {r : Γ ⟶ P.p}
  {act : ∀ z, F.obj z → (I → (Γ.obj z : Type u)ˣ) → F.obj z}
  (hbij : ∀ z s, Function.Bijective (act z s))

/-- The units by which two elements differ. -/
def unitsBetween {z : P.obj} (s t : F.obj z) : I → (Γ.obj z : Type u)ˣ :=
  ((hbij z s).2 t).choose

theorem act_unitsBetween {z : P.obj} (s t : F.obj z) : act z s (unitsBetween hbij s t) = t :=
  ((hbij z s).2 t).choose_spec

theorem unitsBetween_act {z : P.obj} (s : F.obj z) (u : I → (Γ.obj z : Type u)ˣ) :
    unitsBetween hbij s (act z s u) = u :=
  (hbij z s).1 (act_unitsBetween hbij s _)

variable (hact : ∀ {z z' : P.obj} (m : z ⟶ z') (s : F.obj z) (u : I → (Γ.obj z : Type u)ˣ),
  F.map m (act z s u) =
    act z' (F.map m s) fun i => Units.map (Γ.map m).hom.toRingHom.toMonoidHom (u i))

include hact in
theorem unitsBetween_map {z z' : P.obj} (m : z ⟶ z') (s t : F.obj z) :
    unitsBetween hbij (F.map m s) (F.map m t) =
      fun i => Units.map (Γ.map m).hom.toRingHom.toMonoidHom (unitsBetween hbij s t i) := by
  refine (hbij z' (F.map m s)).1 ((act_unitsBetween hbij _ _).trans ?_)
  exact (congrArg (F.map m) (act_unitsBetween hbij s t).symm).trans (hact m s _)

/-- An element with units of the algebras of the points. -/
@[reducible] def withUnits (F : P.obj ⥤ Type u) (I : Type) : P.obj ⥤ Type u :=
  FunctorToTypes.prod F (P.p ⋙ unitFamilies k I)

variable (r) in
/-- The retraction of families of elements. -/
def retractFamily (m : ℕ) : families F (Fin (m + 1)) ⟶ withUnits F (Fin m × I) where
  app z := ↾fun s => (s 0, fun i => Units.map (r.app z).hom.toRingHom.toMonoidHom
    (unitsBetween hbij (s 0) (s i.1.succ) i.2))
  naturality z z' f := ConcreteCategory.hom_ext _ _ fun s => by
    refine Prod.ext rfl (funext fun i => Units.ext ?_)
    refine (congrArg (fun u => (r.app z').hom (Units.val (u i.2)))
      (unitsBetween_map hbij hact f (s 0) (s i.1.succ))).trans ?_
    exact congrArg (fun g => g.hom (unitsBetween hbij (s 0) (s i.1.succ) i.2).val) (r.naturality f)

variable (a) in
include hact in
/-- Families of elements that differ by units of the algebras of the points. -/
def includeFamily (m : ℕ) : withUnits F (Fin m × I) ⟶ families F (Fin (m + 1)) where
  app z := ↾fun s => Fin.cons s.1 fun i => act z s.1 fun j =>
    Units.map (a.app z).hom.toRingHom.toMonoidHom (s.2 (i, j))
  naturality z z' f := ConcreteCategory.hom_ext _ _ fun s => funext fun i => by
    refine Fin.cases rfl (fun i => ?_) i
    refine Eq.trans (congrArg (act z' _) (funext fun j => Units.ext ?_)) (hact f s.1 _).symm
    exact congrArg (fun g => g.hom (s.2 (i, j)).val) (a.naturality f)

variable (hr : ∀ (z : P.obj) x, (r.app z).hom ((a.app z).hom x) = x)
  (hu : ∀ (z : P.obj) (x : Γ.obj z), IsUnit ((r.app z).hom x) → IsUnit x)

/-- The contraction of families of elements. -/
def contractFamily {m : ℕ} (z : P.obj) (s : Fin (m + 1) → F.obj z) (t : P.p.obj z) :
    Fin (m + 1) → F.obj z :=
  Fin.cons (s 0) fun i => act z (s 0) fun j =>
    contractUnit (a := (a.app z).hom.toRingHom) (r := (r.app z).hom.toRingHom) (hr z) (hu z)
      (unitsBetween hbij (s 0) (s i.succ) j) t

include hact in
theorem map_contractFamily {m : ℕ} {z z' : P.obj} (f : z ⟶ z') (s : Fin (m + 1) → F.obj z)
    (t : P.p.obj z) : (families F (Fin (m + 1))).map f (contractFamily hbij hr hu z s t) =
      contractFamily hbij hr hu z' ((families F (Fin (m + 1))).map f s) ((P.p.map f).hom t) := by
  refine funext fun i => Fin.cases rfl (fun i => ?_) i
  refine (hact f (s 0) _).trans (congrArg (act z' _) (funext fun j => ?_))
  refine (map_contractUnit (hr z) (hu z) (hr z') (hu z') (f := (P.p.map f).hom.toRingHom)
    (fun x => (congrArg (fun g => g.hom x) (a.naturality f)).symm)
    (fun x => congrArg (fun g => g.hom x) (r.naturality f)) _ t).trans ?_
  exact congrArg (fun u : I → (Γ.obj z' : Type u)ˣ => contractUnit
    (a := (a.app z').hom.toRingHom) (r := (r.app z').hom.toRingHom) (hr z') (hu z') (u j)
      ((P.p.map f).hom t)) (unitsBetween_map hbij hact f (s 0) (s i.succ)).symm

variable [CharZero k]

include hbij hact hr hu in
/-- **Functions on families of elements are constant** if they are so on elements with units of the
algebras of the points. -/
theorem HasConstantFunctions.families {m : ℕ}
    (h : HasConstantFunctions (deRham (elementsPrestack P (withUnits F (Fin m × I))))) :
    HasConstantFunctions (deRham (elementsPrestack P (families F (Fin (m + 1))))) :=
  h.of_contraction (retractFamily r hbij hact m) (includeFamily a hact m)
    (contractFamily hbij hr hu) (map_contractFamily hbij hact hr hu)
    (fun z s => funext <| Fin.cases rfl fun _ => congrArg (act z (s 0))
      (funext fun _ => contractUnit_zero _ _ _))
    fun z s => funext <| Fin.cases rfl fun _ => (congrArg (act z (s 0))
      (funext fun _ => contractUnit_one _ _ _)).trans (act_unitsBetween hbij _ _)

end Torsor

end SatakeTheory
