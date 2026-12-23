/-
Handle slides and twists do not change the fundamental class of a surface.
-/
import Canon.Lemmas.SU2Rep.FoxSumInvariance
import Canon.Lemmas.Walker.Perturbation.Slide

/-!
# Fox sums of the new standard generators

The Fox sum of a 2-cocycle over standard generators `a`, `b` of a surface group is its value on the
fundamental class that they define.  The generators after a handle slide, and those after twists
along the curves `a i`, define the same class: in every group, thus also in the central extension of
the cocycle, they have the same product of commutators.

## Main results

* `ComparisonTheorems.Walker.foxSum_slide`, `ComparisonTheorems.Walker.foxSum_turns`
-/

open SU2Rep

namespace ComparisonTheorems.Walker

variable {Γ : Type*} [Group Γ] {g : ℕ} {a b : Fin g → Γ} {i j : Fin g}

/-- Generators with lifts to the central extension of a 2-cocycle that have the same product of
commutators have the same Fox sums of the cocycle. -/
theorem foxSum_eq_of_lift (f : TwoCocycle Γ) {A B A' B' : Fin g → f.Ext}
    (h : commutatorProd A' B' g = commutatorProd A B g) :
    foxSum (fun k => (A' k).elt) (fun k => (B' k).elt) f.toFun =
      foxSum (fun k => (A k).elt) (fun k => (B k).elt) f.toFun := by
  have hc : ∀ p : f.Ext, ∀ q, Commute (p * (⟨0, p.elt⟩ : f.Ext)⁻¹) q := fun p q => by
    have hp : (p * (⟨0, p.elt⟩ : f.Ext)⁻¹).elt = 1 := by
      rw [TwoCocycle.Ext.mul_elt, TwoCocycle.Ext.inv_elt, mul_inv_cancel]
    exact TwoCocycle.Ext.ext' (by
      simp only [TwoCocycle.Ext.mul_val _ q, TwoCocycle.Ext.mul_val q, hp, f.one_left, f.one_right]
      ring) (by simp only [TwoCocycle.Ext.mul_elt _ q, TwoCocycle.Ext.mul_elt q, hp, one_mul,
        mul_one])
  have key : ∀ A B : Fin g → f.Ext, commutatorProd A B g =
      ⟨-f.toFun 1 1 + foxSum (fun k => (A k).elt) (fun k => (B k).elt) f.toFun,
        commutatorProd (fun k => (A k).elt) (fun k => (B k).elt) g⟩ := fun A B => by
    rw [← f.commutatorProd_lift_self]
    unfold commutatorProd
    congr 3
    funext k
    have h1 := commutator_mul_of_forall_commute (p := ⟨0, (A k).elt⟩) (q := ⟨0, (B k).elt⟩)
      (hc (A k)) (hc (B k))
    rwa [inv_mul_cancel_right, inv_mul_cancel_right] at h1
  have e := congrArg TwoCocycle.Ext.val h
  rw [key, key] at e
  exact add_left_cancel e

/-- A handle slide keeps the Fox sums. -/
theorem foxSum_slide (hij : i < j) (f : TwoCocycle Γ) :
    foxSum (slideA a b i j (joinWord a b i j)) (slideB b i (joinWord a b i j)) f.toFun =
      foxSum a b f.toFun := by
  let A : Fin g → f.Ext := fun k => ⟨0, a k⟩
  let B : Fin g → f.Ext := fun k => ⟨0, b k⟩
  have h := foxSum_eq_of_lift f
    (commutatorProd_slide (a := A) (b := B) hij (joinWord A B i j) (Commute.refl _))
  have h1 : (fun k => (slideA A B i j (joinWord A B i j) k).elt) =
      slideA a b i j (joinWord a b i j) := funext fun k => by
    change TwoCocycle.Ext.proj f _ = _
    rw [map_slideA, map_joinWord]
    rfl
  have h2 : (fun k => (slideB B i (joinWord A B i j) k).elt) = slideB b i (joinWord a b i j) :=
    funext fun k => by
      change TwoCocycle.Ext.proj f _ = _
      rw [map_slideB, map_joinWord]
      rfl
  rwa [h1, h2] at h

/-- Twists along some of the curves `a i` keep the Fox sums. -/
theorem foxSum_turns (S : Finset (Fin g)) (f : TwoCocycle Γ) :
    foxSum a (fun k => if k ∈ S then b k * a k else b k) f.toFun = foxSum a b f.toFun := by
  let A : Fin g → f.Ext := fun k => ⟨0, a k⟩
  let B : Fin g → f.Ext := fun k => ⟨0, b k⟩
  have h := foxSum_eq_of_lift f (A := A) (B := B) (A' := A)
    (B' := fun k => if k ∈ S then B k * A k else B k) (by
      unfold commutatorProd
      congr 3
      funext k
      dsimp only
      split_ifs
      · group
      · rfl)
  have h2 : (fun k => (if k ∈ S then B k * A k else B k : f.Ext).elt) =
      fun k => if k ∈ S then b k * a k else b k := funext fun k => by
    split_ifs <;> rfl
  rwa [h2] at h

end ComparisonTheorems.Walker
