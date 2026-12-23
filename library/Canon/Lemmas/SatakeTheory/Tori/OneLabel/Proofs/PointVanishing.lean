import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.FieldProducts
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.FiniteTypeValues
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ProductArrow

/-!
# Vanishing of D-modules at points

The value of a D-module at a point is its pullback to the morphisms out of the point.  It vanishes
at the targets of these morphisms when it vanishes at the point, and a pullback vanishes at a point
exactly when the D-module vanishes at its image.  A product vanishes at a rational point exactly
when one of its factors does.

## Main results

* `SatakeTheory.Tori.VanishesAt.of_hom`, `SatakeTheory.Tori.vanishesAt_obj_iff`
* `SatakeTheory.Tori.vanishesAt_iff_of_isUnit`, `SatakeTheory.Tori.not_vanishesAt_of_mul`: products.
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet DerivedGeometry LanglandsTheory
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (sheafPullback qcohHo sheafClass pullbackClass underlyingPullback)

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {V W Y : ClassicalPrestack k}

section Objects

variable {M : qcohHo.obj (op (deRham W))}

/-- A D-module that vanishes at a point vanishes at the targets of the morphisms out of it. -/
theorem VanishesAt.of_hom {a b : W.obj} (h : VanishesAt M a) (m : a ⟶ b) : VanishesAt M b :=
  isZero_obj_of_isReduced _ fun x _ => ⟨a, ⟨m ≫ x.2⟩, h⟩

/-- **A pullback vanishes at a point exactly when the D-module vanishes at its image.** -/
theorem vanishesAt_obj_iff (Φ : V.toBasedCategory ⥤ᵇ W.toBasedCategory) (v : V.obj) :
    VanishesAt ((sheafPullback (deRhamMap Φ)).obj M) v ↔ VanishesAt M (Φ.obj v) := by
  have e := congrArg (fun F => IsZero (F.obj M)) (sheafPullback_elementsProj_comp Φ v)
  refine (iff_of_eq e).trans ⟨fun h => ?_, isZero_obj_sheafPullback _⟩
  refine isZero_of_isZero_obj_sheafPullback (isConservative_dmodPullback_of_reached
    (elementsImage Φ v) fun x _ p => ?_) h
  obtain ⟨b, m, -, hm⟩ := holdsSmoothLocally_true x p
  exact ⟨⟨v, 𝟙 v⟩, b, m, ⟨CategoryOfElements.homMk _ _ b.2
    ((congrArg (· ≫ b.2) (Φ.map_id v)).trans (Category.id_comp _))⟩, hm⟩

end Objects

variable {P K : (Prestack.QCoh W.deRham : SSet.{u + 1}) _⦋0⦌} {a : W.obj}

/-- A product with a sheaf that is invertible at a point vanishes there exactly when the other
factor does. -/
theorem vanishesAt_iff_of_isUnit {c : Prestack.SheafClasses W.deRham}
    (h : sheafClass P = sheafClass K * c)
    (hc : IsUnit (pullbackClass (deRhamMap (elementsProj W (coyoneda.obj (op a)))) c)) :
    VanishesAt (hoObj P) a ↔ VanishesAt (hoObj K) a := by
  obtain ⟨C, rfl⟩ := Prestack.exists_sheafClass_eq c
  exact isZero_obj_iff_of_isUnit h _ hc

/-- The value of a sheaf at a point. -/
theorem vanishesAt_hoObj_iff : VanishesAt (hoObj K) a ↔ IsZero (hoObj ((underlyingPullback
    (deRhamMap (elementsProj W (coyoneda.obj (op a))))).app _ K)) := by
  rw [hoObj_underlyingPullback]
  rfl

/-- A product does not vanish at a rational point where its factors do not. -/
theorem not_vanishesAt_of_mul (ha : Nonempty (W.p.obj a ≅ CommAlgCat.of k k))
    {K' : (Prestack.QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass P = sheafClass K * sheafClass K') (hK : ¬VanishesAt (hoObj K) a)
    (hK' : ¬VanishesAt (hoObj K') a) : ¬VanishesAt (hoObj P) a := by
  rw [vanishesAt_hoObj_iff] at hK hK' ⊢
  refine not_isZero_of_sheafClass_eq_mul ha hK hK' ?_
  rw [← Prestack.pullbackClass_sheafClass, h, map_mul, Prestack.pullbackClass_sheafClass,
    Prestack.pullbackClass_sheafClass]

/-- **A product with a pullback does not vanish at a rational point** where the factor and, at its
image, the D-module do not vanish. -/
theorem not_vanishesAt_of_mul_pullback (ha : Nonempty (W.p.obj a ≅ CommAlgCat.of k k))
    {S : W.toBasedCategory ⥤ᵇ Y.toBasedCategory} {N : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass P = sheafClass K * pullbackClass (deRhamMap S) (sheafClass N))
    (hK : ¬VanishesAt (hoObj K) a) (hN : ¬VanishesAt (hoObj N) (S.obj a)) :
    ¬VanishesAt (hoObj P) a := by
  rw [Prestack.pullbackClass_sheafClass] at h
  have hN' := mt (vanishesAt_obj_iff S a).1 hN
  rw [← hoObj_underlyingPullback] at hN'
  exact not_vanishesAt_of_mul ha h hK hN'

end SatakeTheory.Tori

end
