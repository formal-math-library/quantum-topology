import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SystemReading
import Canon.Lemmas.MainEquivalence.Families.Proofs.BundleReading

/-!
# Modules read as sheaves on spaces with points

Let the objects over operators of Hecke actions without Hecke colours be read as tuples of sheaves
on spaces with points of a curve, covariantly in the labels, such that the objects at the module are
some of the sheaves.

## Main definitions

* `SatakeTheory.MainEquivalence.PointedSpaces`: spaces with points of a curve.
* `SatakeTheory.MainEquivalence.BundleRead`: the readings.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement InfinityCat
  InfinityCat.Operators LanglandsSpectral
open CategoryTheory.Functor (BaseChange)
open LanglandsStatement.HeckeActionOperad (moduleObject)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

/-- Spaces with `n` points of a curve for all `n`, such that maps of labels pull points back. -/
structure PointedSpaces (X : Over (Spec (CommRingCat.of k))) where
  /-- The space with `n` points. -/
  space (n : ℕ) : Prestack k
  /-- The map of a map of labels. -/
  relabel {m n : ℕ} (q : Fin m → Fin n) : space n ⟶ space m
  relabel_comp {l m n : ℕ} (q : Fin l → Fin m) (r : Fin m → Fin n) :
    relabel (r ∘ q) = relabel r ≫ relabel q
  /-- The points. -/
  tuple (n : ℕ) : space n ⟶ tuplesDeRham X (ULift.{u} (Fin n))
  relabel_tuple {m n : ℕ} (q : Fin m → Fin n) :
    relabel q ≫ tuple m = tuple n ≫ tuplesDiagonal X fun i => ⟨q i.down⟩

namespace BaseSlots

variable {𝒴 : Type*} [Category* 𝒴] (P : 𝒴 ⥤ HeckeActionOperad.{u + 1})

/-- Objects over operators with labels, at other labels. -/
@[reducible] def relabelObjects {m n : ℕ} (q : Fin m → Fin n) :
    BaseChange (forget.{u} (Fin m)) P ⥤ BaseChange (forget.{u} (Fin n)) P :=
  BaseChange.lift _ P (BaseChange.toBase _ _ ⋙ relabel q) (BaseChange.toTotal (forget _) P)
    fun f => f.isHomLift

/-- The module with `n` labels, with its own labels. -/
@[reducible] def moduleAlone (n : ℕ) : BaseSlots.{u} (Fin n) :=
  ⟨CommonSlots.moduleAlone n, fun a => a.elim0⟩

end BaseSlots

variable [CharZero k] {X : Over (Spec (CommRingCat.of k))} (G : PointedSpaces X)
  {𝒴 : Type*} [Category* 𝒴] (P : 𝒴 ⥤ HeckeActionOperad.{u + 1}) {ℰ ℳ : ℕ → Type*}
  [∀ n, Category* (ℰ n)] (Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}) [∀ n, Category* (ℳ n)]
  (I : ∀ n, ℳ n ⥤ sheafColours (G.space n))

/-- The objects of `𝒴` over operators without Hecke colours with `n` labels are read as tuples of
sheaves on the space with `n` points, and the objects at the module are the sheaves `I n`. -/
structure BundleRead where
  exists_lift {S T : HeckeActionOperad.{u + 1}} (f : S ⟶ T) {a : 𝒴} (_ : P.obj a = S) :
    ∃ (b : 𝒴) (φ : a ⟶ b), P.IsStronglyCocartesian f φ
  /-- The reading. -/
  read (n : ℕ) : BaseChange (BaseSlots.forget.{u} (Fin n)) P ⥤ ℰ n
  read_comp (n : ℕ) : read n ⋙ Z n =
    BaseChange.toBase _ _ ⋙ BaseSlots.forget (Fin n) ⋙ HeckeActionOperad.toFinPtd
  isUniversalArrow_read {n : ℕ} {x y : BaseChange (BaseSlots.forget.{u} (Fin n)) P} (f : x ⟶ y)
    (_ : ∀ r, r = ModuleOperation.modulePosition y.base.obj.operator)
    (_ : P.IsStronglyCocartesian ((BaseSlots.forget (Fin n)).map f.base) f.total) :
    IsUniversalArrow (Z n) ((read n).map f)
  /-- The pullback of tuples along a map of labels. -/
  pull {m n : ℕ} (q : Fin m → Fin n) : OperatorMap (Z m) (Z n)
  relabel_read {m n : ℕ} (q : Fin m → Fin n) :
    BaseSlots.relabelObjects P q ⋙ read n = read m ⋙ (pull q).functor
  isOperatorCategory (n : ℕ) : IsOperatorCategory (Z n)
  /-- Tuples of sheaves. -/
  sheaf (n : ℕ) : OperatorMap (homotopyIndex (sheafTensor (G.space n)).proj) (Z n)
  sheaf_pull {m n : ℕ} (q : Fin m → Fin n) : (sheaf m).functor ⋙ (pull q).functor =
    (ofSymMon (isSymmetricMonoidalFunctor_pullback (G.relabel q))).functor ⋙ (sheaf n).functor
  bijective_sheaf {n : ℕ} {A B : sheafColours (G.space n)} : Function.Bijective fun f : A ⟶ B =>
    (colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory n) (sheaf n)).map f
  bijective_map {n : ℕ} {A B : ℳ n} : Function.Bijective fun f : A ⟶ B => (I n).map f
  /-- The objects at the module. -/
  module (n : ℕ) : ℳ n ⥤ 𝒴
  isHomLift_module {n : ℕ} {A B : ℳ n} (f : A ⟶ B) :
    P.IsHomLift (𝟙 (moduleObject.{u + 1} n)) ((module n).map f)
  module_read (n : ℕ) : BaseChange.lift (BaseSlots.forget (Fin n)) P
      ((Functor.const _).obj (BaseSlots.moduleAlone n)) (module n) isHomLift_module ⋙ read n =
    I n ⋙ Functor.Fiber.fiberInclusion ⋙ (sheaf n).functor
  existsUnique {n : ℕ} {A B : ℳ n} {φ : (module n).obj A ⟶ (module n).obj B}
    (_ : P.IsHomLift (𝟙 (moduleObject.{u + 1} n)) φ) : ∃! f, (module n).map f = φ
  exists_iso {n : ℕ} {T : 𝒴} (_ : P.obj T = moduleObject.{u + 1} n) :
    ∃ A, ∃ i : T ≅ (module n).obj A, P.IsHomLift (𝟙 (moduleObject.{u + 1} n)) i.hom

end SatakeTheory.MainEquivalence

end
