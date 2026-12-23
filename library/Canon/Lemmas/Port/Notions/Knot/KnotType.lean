import Canon.Lemmas.Port.Notions.Knot.Link.Basic
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Knot types

The component of a knot, knots given by a closed curve, and the set of knot types on which knot
invariants are defined.
-/

noncomputable section

open scoped ContDiff

namespace Port

namespace Knot

/-- The parametrised curve of a knot: its one component. -/
def curve (K : Knot) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  K.1.curve ⟨0, Nat.one_pos.trans_eq (K.2 : K.1.numComponents = 1).symm⟩

/-- The knot given by a smooth regular curve of period one which is injective modulo the
period. -/
def ofCurve (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ 1) (hreg : ∀ t, deriv γ t ≠ 0)
    (hinj : ∀ s t, γ s = γ t → (s : UnitAddCircle) = t) : Knot :=
  ⟨{ numComponents := 1
     curve := fun _ => γ
     smooth := fun _ => hγ
     periodic := fun _ => hper
     deriv_ne_zero := fun _ => hreg
     eq_imp := fun i j s t h => by
       refine ⟨Subsingleton.elim i j, ?_⟩
       obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
         ((QuotientAddGroup.eq).mp (hinj s t h))
       exact ⟨k, by simp at hk; linarith⟩ }, rfl⟩

end Knot

/-- The set of knot types: oriented knots up to ambient isotopy. A knot invariant is a function
on this set.
-/
def KnotType : Type := Quotient (Link.isotopySetoid.comap fun K : Knot => K.1)

/-- The type of a knot: its class up to ambient isotopy.
-/
def Knot.type (K : Knot) : KnotType := Quotient.mk _ K

namespace Knot

lemma contDiff_curve (K : Knot) : ContDiff ℝ ∞ K.curve := K.1.smooth _

lemma periodic_curve (K : Knot) : Function.Periodic K.curve 1 := K.1.periodic _

lemma deriv_curve_ne_zero (K : Knot) (t : ℝ) : deriv K.curve t ≠ 0 := K.1.deriv_ne_zero _ t

lemma coe_eq_of_curve_eq (K : Knot) {s t : ℝ} (h : K.curve s = K.curve t) :
    (s : UnitAddCircle) = t := by
  obtain ⟨-, k, hk⟩ := K.1.eq_imp _ _ _ _ h
  refine (QuotientAddGroup.eq).mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩)
  rw [hk]; simp

lemma curve_apply (K : Knot) (i : Fin K.1.numComponents) : K.1.curve i = K.curve := by
  obtain ⟨i, hi⟩ := i
  unfold Knot.curve
  congr 2
  have h : K.1.numComponents = 1 := K.2
  omega

lemma type_eq_iff {K K' : Knot} : K.type = K'.type ↔ K.1.IsIsotopic K'.1 := Quotient.eq

lemma type_eq_of_ambientIsotopy {K K' : Knot} (ψ : AmbientIsotopy) (h : CircleReparam)
    (H : ∀ t, ψ.toFun 1 (K.curve t) = K'.curve (h.toFun t)) : K.type = K'.type :=
  type_eq_iff.mpr ⟨finCongr ((K.2 : K.1.numComponents = 1).trans (K'.2 : K'.1.numComponents = 1).symm),
    ψ, fun _ => h, fun i t => by rw [curve_apply, curve_apply]; exact H t⟩

lemma type_eq_of_curve_eq {K K' : Knot} (h : K.curve = K'.curve) : K.type = K'.type :=
  type_eq_of_ambientIsotopy .refl .id fun t => congrFun h t

end Knot

end Port
