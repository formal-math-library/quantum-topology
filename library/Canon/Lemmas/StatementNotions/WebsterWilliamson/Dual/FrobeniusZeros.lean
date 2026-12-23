import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.FrobeniusPoints
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LargeComplexes
import Mathlib.RepresentationTheory.Rep.Res

/-!
# The zeros of a complex and the Frobenius map

The stalks of a Weil sheaf at a point are isomorphic to its stalks at the image of the point under
a power of the Frobenius map. So a complex has no stalks at a point, if it has none at the image.

## Main results

* `WebsterWilliamson.nonempty_stalkSystem_iso`: the stalks of a Weil sheaf.
* `WebsterWilliamson.IsZeroAt.of_iterate_frobeniusPoint`: the stalks of a complex.
-/

open CategoryTheory Idempotents Opposite

noncomputable section

namespace WebsterWilliamson

open QuotientStack GrothendieckTopology.Point

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]

section

variable [Algebra.IsAlgebraic k F] {O : Type} [CommRing O] {P Q : (lisseEtaleTopology S F).Point}

/-- Isomorphic points have isomorphic images under the powers of the Frobenius map. -/
theorem nonempty_iterate_frobeniusPoint_congr (m : ℕ) (e : P ≅ Q) :
    Nonempty (frobeniusPoint^[m] P ≅ frobeniusPoint^[m] Q) := by
  induction m generalizing P Q with
  | zero => exact ⟨e⟩
  | succ m h =>
    obtain ⟨e'⟩ := nonempty_map_iso e (LisseEtale.conj
      (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm) (lisseEtaleTopology S F)
    exact h e'

/-- The Frobenius map on the stalks of a Weil sheaf is bijective. -/
theorem isIso_stalkFrobenius (V : WeilSystem S F O) (P : (lisseEtaleTopology S F).Point) :
    IsIso (stalkFrobenius V P) :=
  have : IsIso V.obj.str := V.property
  have h₁ : IsIso (Functor.whiskerRight V.obj.str (P.sheafFiber (A := ModuleCat.{0} O))) :=
    inferInstance
  have h₂ : IsIso (Functor.whiskerLeft V.obj.a (P.sheafFiberMapIso (LisseEtale.conj
    (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm) (lisseEtaleTopology S F)
      (ModuleCat.{0} O)).hom) := inferInstance
  @IsIso.comp_isIso _ _ _ _ _ _ _ h₂ h₁

/-- The stalks at a point are isomorphic to the stalks at its image under a power of the Frobenius
map. -/
theorem nonempty_stalkSystem_iso {m : ℕ} (e : frobeniusPoint^[m] P ≅ Q) :
    Nonempty ((stalkSystem P : WeilSystem S F O ⥤ _) ≅ stalkSystem Q) := by
  induction m generalizing P with
  | zero =>
    let e : P ≅ Q := e
    exact ⟨Functor.isoWhiskerLeft (forgetSystem S F O) ((Functor.whiskeringRight _ _ _).mapIso
      { hom := e.inv.sheafFiber
        inv := e.hom.sheafFiber
        hom_inv_id := by
          rw [← CategoryTheory.GrothendieckTopology.Point.Hom.sheafFiber_comp, e.hom_inv_id,
            CategoryTheory.GrothendieckTopology.Point.Hom.sheafFiber_id]
        inv_hom_id := by
          rw [← CategoryTheory.GrothendieckTopology.Point.Hom.sheafFiber_comp, e.inv_hom_id,
            CategoryTheory.GrothendieckTopology.Point.Hom.sheafFiber_id] })⟩
  | succ m h =>
    obtain ⟨i⟩ := h (P := frobeniusPoint P) e
    let j : (stalkSystem (frobeniusPoint P) : WeilSystem S F O ⥤ _) ≅ stalkSystem P :=
      NatIso.ofComponents (fun V ↦ @asIso _ _ _ _ (stalkFrobenius V P)
        (isIso_stalkFrobenius V P)) fun g ↦ stalkHom_comp_stalkFrobenius g P
    exact ⟨j.symm ≪≫ i⟩

/-- A map of projective systems gives a map of the products of the members that commutes with the
transition maps. -/
def productRepHom {A B : Endofunctor.Algebra (𝟭 (ℕᵒᵖ ⥤ ModuleCat.{0} O))} (f : A.a ⟶ B.a) :
    Rep.res (.inr (Multiplicative ℕ) (Multiplicative ℕ)) ((productRep O).obj A) ⟶
      Rep.res (.inr _ _) ((productRep O).obj B) :=
  Rep.ofHom ⟨productMap f, fun m ↦ by
    have h₁ (A) : ((productRep O).obj A).ρ (1, m) = productShift A ^ m.toAdd := one_mul _
    have h₂ : productShift B ∘ₗ productMap f = productMap f ∘ₗ productShift A :=
      LinearMap.ext fun x ↦ funext fun m ↦
        (congr($(f.naturality (homOfLE m.down.le_succ).op) (x (ULift.up (m.down + 1))))).symm
    refine (congrArg (productMap f ∘ₗ ·) (h₁ A)).trans (.trans ?_ (congrArg (· ∘ₗ _) (h₁ B)).symm)
    exact (Module.End.commute_pow_left_of_commute h₂ m.toAdd).symm⟩

variable {n r : ℕ} (f : frobeniusPoint^[n] P ≅ P) (g : frobeniusPoint^[r] Q ≅ Q)

/-- Isomorphic stalks have isomorphic products with the transition maps. -/
def transitionRepIso (i : (stalkSystem P : WeilSystem S F O ⥤ _) ≅ stalkSystem Q) :
    (systemStalk f ⋙ productRep O) ⋙ Rep.resFunctor (.inr (Multiplicative ℕ) (Multiplicative ℕ)) ≅
      (systemStalk g ⋙ productRep O) ⋙ Rep.resFunctor (.inr _ _) :=
  NatIso.ofComponents (fun V ↦
    { hom := productRepHom (A := (systemStalk f).obj V) (B := (systemStalk g).obj V) (i.hom.app V)
      inv := productRepHom (A := (systemStalk g).obj V) (B := (systemStalk f).obj V) (i.inv.app V)
      hom_inv_id := congrArg (productRepHom (A := (systemStalk f).obj V)
        (B := (systemStalk f).obj V)) (i.hom_inv_id_app V)
      inv_hom_id := congrArg (productRepHom (A := (systemStalk g).obj V)
        (B := (systemStalk g).obj V)) (i.inv_hom_id_app V) }) fun {V W} a ↦
      congrArg (productRepHom (A := (systemStalk f).obj V) (B := (systemStalk g).obj W))
        (i.hom.naturality a)

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- Isomorphic stalks of Weil sheaves have isomorphic extensions to the coefficients in the
algebraic closure. -/
def largeTransitionIso
    (i : (stalkSystem P : WeilSystem S F (IntegerRing E) ⥤ _) ≅ stalkSystem Q) :
    largeStalk E f ⋙ Rep.resFunctor (.inr (Multiplicative ℕ) (Multiplicative ℕ)) ≅
      largeStalk E g ⋙ Rep.resFunctor (.inr _ _) :=
  let e : ((systemStalk f ⋙ productRep (IntegerRing E)) ⋙ extendRep _ (AlgebraicClosure ℚ_[ℓ]) _) ⋙
      Rep.resFunctor (.inr (Multiplicative ℕ) (Multiplicative ℕ)) ≅
        ((systemStalk g ⋙ productRep (IntegerRing E)) ⋙ extendRep _ (AlgebraicClosure ℚ_[ℓ]) _) ⋙
          Rep.resFunctor (.inr _ _) :=
    Functor.isoWhiskerRight (transitionRepIso f g i) (extendRep _ _ _)
  ScalarExtension.karoubiNatIso <| (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (largeStalkIso E f) _ ≪≫ e ≪≫
      (Functor.isoWhiskerRight (largeStalkIso E g) _).symm ≪≫ Functor.associator _ _ _

end

variable [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} {P Q : GeometricPoint S F} {m : ℕ}

/-- The image of a geometric point under a power of the Frobenius map is its conjugate. -/
theorem QuotientStack.GeometricPoint.nonempty_iterate_frobeniusPoint_iso (P : GeometricPoint S F)
    (m : ℕ) : Nonempty (frobeniusPoint^[m] P.toPoint ≅
      ((conj (FiniteField.frobeniusAlgEquivOfAlgebraic k F ^ m)).obj P).toPoint) := by
  induction m generalizing P with
  | zero => exact ⟨.refl _⟩
  | succ m h =>
    obtain ⟨i⟩ := P.nonempty_frobeniusPoint_iso
    obtain ⟨i⟩ := nonempty_iterate_frobeniusPoint_congr m i
    obtain ⟨j⟩ := h ((conj (FiniteField.frobeniusAlgEquivOfAlgebraic k F)).obj P)
    exact ⟨i ≪≫ j⟩

/-- A complex has no stalks at a point, if it has none at the image of the point under a power of
the Frobenius map. -/
theorem IsZeroAt.of_iterate_frobeniusPoint (e : frobeniusPoint^[m] P.toPoint ≅ Q.toPoint)
    {X : LargeComplex S F E} (h : IsZeroAt Q X) : IsZeroAt P X := by
  intro r f hr j v hv
  obtain ⟨a⟩ := nonempty_iterate_frobeniusPoint_congr r e
  obtain ⟨b⟩ := nonempty_iterate_frobeniusPoint_congr m f
  let g : frobeniusPoint^[r] Q.toPoint ≅ Q.toPoint :=
    a.symm ≪≫ eqToIso (Function.Commute.iterate_iterate_self _ r m P.toPoint) ≪≫ b ≪≫ e
  obtain ⟨i⟩ := nonempty_stalkSystem_iso (O := IntegerRing E) e
  let i' := (largeTransitionIso (E := E) f g i).app ((largeHomology E j).obj X)
  have h₁ : i'.hom.hom v = 0 := h r g hr j _ <|
    (Rep.hom_comm_apply i'.hom (.ofAdd 1) v).symm.trans (congrArg _ hv)
  exact (congr(($(i'.hom_inv_id)).hom v)).symm.trans ((congrArg i'.inv.hom h₁).trans (map_zero _))

end WebsterWilliamson
