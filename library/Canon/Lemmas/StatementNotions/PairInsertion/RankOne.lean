/-
Dots and dotted annuli in the shifted product algebra.
-/
import Canon.Lemmas.Lasagna.CapDiagram
import Canon.Lemmas.Lasagna.ShiftedTheory
import Canon.Lemmas.Lasagna.TwoHandle.KhR.CapValue
import Canon.Lemmas.Lasagna.TwoHandle.Neck.CapDegree

/-!
# Dots in the theory of rank one in every bidegree

In the lasagna algebra whose modules have rank one in every bidegree, the unit of the ring is the
only dot, and an even label multiplies.

## Main results

* `Lasagna.ShiftedTheory.isDot_iff`: the dot.
* `Lasagna.ShiftedTheory.evaluate_option`: the value of a diagram with one even label and another.
-/

open scoped Manifold DirectSum
open Metric

noncomputable section

namespace Lasagna.ShiftedTheory

variable {R : Type} [CommRing R]

/-- The unit is the only dot. -/
theorem isDot_iff {N : ℕ} {x : (shiftedTheory R N).space roundUnknot (0, (N : ℤ) - 1)} :
    (shiftedTheory R N).IsDot x ↔ (show R from x) = 1 := by
  have hone : AtMostOneOdd fun _ : Unit => ((0 : ℤ), (N : ℤ) - 1) :=
    fun _ _ _ _ => Subsingleton.elim _ _
  have hnone : AtMostOneOdd fun e : Empty => (e.elim : ℤ × ℤ) := fun e => e.elim
  have hE : ∀ E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink,
      (show R from (shiftedTheory R N).evaluate E (fun _ => (0, (N : ℤ) - 1)) fun _ => x) = x :=
    fun E => (oddFreeProduct_apply _ _ _).trans ((if_pos hone).trans (Fintype.prod_unique _))
  have hZ : ∀ Z : Diagram (fun e : Empty => (e.elim : SphereLink)) emptySphereLink,
      (show R from (shiftedTheory R N).evaluate Z (fun e => e.elim) fun e => e.elim) = 1 :=
    fun Z => (oddFreeProduct_apply _ _ _).trans ((if_pos hnone).trans Finset.prod_empty)
  constructor
  · intro h
    obtain ⟨E, hcap, -⟩ := CapDiagram.exists_cap
    exact (hE E).symm.trans ((eq_of_of_eq R
      (h E hcap Diagram.noBalls Diagram.noBalls_carrier)).1.trans (hZ _))
  · intro hx E hcap Z hempty
    have := Set.isEmpty_coe_sort.2 hempty
    have hd : (E.surface.degree N fun _ : Unit => ((0 : ℤ), (N : ℤ) - 1)) =
        Z.surface.degree N fun e : Empty => (e.elim : ℤ × ℤ) := by
      simp [Surface.degree, hcap.eulerCharacteristic_eq_one,
        AlgebraicTopology.eulerCharacteristic_of_isEmpty]
    rw [hd]
    exact congrArg (DirectSum.of (fun _ : ℤ × ℤ => R) _) ((hE E).trans (hx.trans (hZ Z).symm))

/-- A diagram with one input ball keeps values. -/
theorem evaluate_unit {N : ℕ} {K K' : SphereLink} (E : Diagram (fun _ : Unit => K) K') {d : ℤ × ℤ}
    (v : (shiftedTheory R N).space K d) :
    (show R from (shiftedTheory R N).evaluate E (fun _ => d) fun _ => v) = v :=
  (oddFreeProduct_apply _ _ _).trans ((if_pos fun _ _ _ _ => Subsingleton.elim _ _).trans
    (Fintype.prod_unique _))

attribute [local instance] optionOrder

/-- A diagram with two input balls, one with a label of homological degree `0`, multiplies. -/
theorem evaluate_option {N : ℕ} {K K' K'' : SphereLink}
    (E : Diagram (fun b : Option Unit => b.elim K fun _ => K') K'') {j : ℤ} {d : ℤ × ℤ}
    (x : (shiftedTheory R N).space K (0, j)) (v : (shiftedTheory R N).space K' d) :
    (show R from (shiftedTheory R N).evaluate E (fun b : Option Unit => b.elim (0, j) fun _ => d)
      fun b => match b with
        | none => x
        | some () => v) = (show R from x) * (show R from v) := by
  have hone : AtMostOneOdd fun b : Option Unit => b.elim ((0 : ℤ), j) fun _ => d := by
    rintro (_ | _) (_ | _) ha hb
    exacts [rfl, absurd ha (by simp), absurd hb (by simp), rfl]
  exact (oddFreeProduct_apply _ _ _).trans ((if_pos hone).trans
    ((Fintype.prod_option _).trans (congrArg _ (Fintype.prod_unique _))))

end Lasagna.ShiftedTheory

end
