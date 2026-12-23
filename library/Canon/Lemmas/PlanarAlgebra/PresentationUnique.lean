/-
A presentation of a planar algebra is determined by its values on boxes, on the
Temperley-Lieb tangles and on the two closures of boxes.
-/
import Canon.Lemmas.PlanarAlgebra.Generation
import Canon.Lemmas.PlanarAlgebra.PresentationCongr

/-!
# Uniqueness of a presentation with given values on generators

Let `Φ` be a presentation of a filtered algebra on labelled tangles in which every element is
the value of a single box, closed loops on the right are not zero divisors, and an element is
determined by the right closures of its products with boxes.  Then any presentation `Φ'` of
the same levels, for any inclusion maps, that agrees with `Φ` on single boxes, on the
Temperley-Lieb tangles `E i`, on boxes with the last string closed around the right and on
boxes with the first string closed around the left, agrees with `Φ` on all tangles.
-/

namespace PlanarAlgebraB

universe u v w

variable {L : ℕ → Type u} {K : Type w} [CommRing K] {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl incl' : ∀ k, P k →ₐ[K] P (k + 1)}

/-- **Uniqueness of a presentation.** Suppose that for `Φ` every element of every level is the
value of a single box, the closed loop on the right of `k` strings is not a left zero divisor,
and two tangles have the same value as soon as the right closures of their products with every
box have the same value.  If `Φ'`, a presentation of the same levels for possibly different
inclusion maps, agrees with `Φ` on single boxes, on the tangles `E i`, on the right closures
of boxes and on the left closures of boxes behind a new first string, then `Φ'` agrees with
`Φ` on every combination of tangles. -/
theorem Presentation.eq_of_eq_on_generators (Φ : Presentation K L P incl)
    (Φ' : Presentation K L P incl')
    (hsurj : ∀ (k : ℕ) (p : P k), ∃ x : L k, Φ.toFun k (MonoidAlgebra.of K _ (TangleB.box x)) = p)
    (hloop : ∀ (k : ℕ) (q : P k),
      Φ.toFun k (MonoidAlgebra.of K _ (1 : TangleB L false (k + 1) (k + 1)).closeRight) * q = 0 →
        q = 0)
    (hnondeg : ∀ (k : ℕ) (S S' : TangleB L false (k + 1) (k + 1)),
      (∀ x : L (k + 1), Φ.toFun k (MonoidAlgebra.of K _ (S * TangleB.box x).closeRight) =
        Φ.toFun k (MonoidAlgebra.of K _ (S' * TangleB.box x).closeRight)) →
      Φ.toFun (k + 1) (MonoidAlgebra.of K _ S) = Φ.toFun (k + 1) (MonoidAlgebra.of K _ S'))
    (hbox : ∀ (k : ℕ) (x : L k), Φ'.toFun k (MonoidAlgebra.of K _ (TangleB.box x)) =
      Φ.toFun k (MonoidAlgebra.of K _ (TangleB.box x)))
    (hE : ∀ k i : ℕ, 1 ≤ i → i + 1 ≤ k →
      Φ'.toFun k (MonoidAlgebra.of K _ (TangleB.jonesE k i)) =
        Φ.toFun k (MonoidAlgebra.of K _ (TangleB.jonesE k i)))
    (hclose : ∀ (k : ℕ) (x : L (k + 1)),
      Φ'.toFun k (MonoidAlgebra.of K _ (TangleB.box x).closeRight) =
        Φ.toFun k (MonoidAlgebra.of K _ (TangleB.box x).closeRight))
    (hcap : ∀ (k : ℕ) (x : L (k + 1)),
      Φ'.toFun (k + 1) (MonoidAlgebra.of K _ (TangleB.box x).capLeft) =
        Φ.toFun (k + 1) (MonoidAlgebra.of K _ (TangleB.box x).capLeft))
    (k : ℕ) (y : MonoidAlgebra K (TangleB L false k k)) : Φ'.toFun k y = Φ.toFun k y := by
  have hcr : ∀ (k : ℕ) (T : TangleB L false (k + 1) (k + 1)),
      Φ'.toFun (k + 1) (MonoidAlgebra.of K _ T) = Φ.toFun (k + 1) (MonoidAlgebra.of K _ T) →
      Φ'.toFun k (MonoidAlgebra.of K _ T.closeRight) =
        Φ.toFun k (MonoidAlgebra.of K _ T.closeRight) := by
    intro k T hT
    obtain ⟨x, hx⟩ := hsurj (k + 1) (Φ.toFun (k + 1) (MonoidAlgebra.of K _ T))
    rw [Φ'.toFun_closeRight_congr (hT.trans (hx.symm.trans (hbox (k + 1) x).symm)), hclose,
      Φ.toFun_closeRight_congr hx]
  have key : TangleB.IsClosedFamily (L := L) fun k T =>
      Φ'.toFun k (MonoidAlgebra.of K _ T) = Φ.toFun k (MonoidAlgebra.of K _ T) := by
    refine ⟨fun k => ?_, fun k T T' hT hT' => ?_, hbox, hE, fun k T hT => ?_, hcr,
      fun k T hT => ?_, fun k T hT => ?_⟩
    · rw [Φ'.toFun_of_one, Φ.toFun_of_one]
    · rw [Φ'.toFun_of_mul, Φ.toFun_of_mul, hT, hT']
    · obtain ⟨xz, hxz⟩ := hsurj (k + 1) (Φ'.toFun (k + 1) (MonoidAlgebra.of K _ T.addStrand))
      have hxz' : Φ'.toFun (k + 1) (MonoidAlgebra.of K _ (TangleB.box xz)) =
          Φ'.toFun (k + 1) (MonoidAlgebra.of K _ T.addStrand) := (hbox (k + 1) xz).trans hxz
      rw [← hxz]
      refine hnondeg k _ _ fun x => ?_
      have h1 : Φ'.toFun (k + 1) (MonoidAlgebra.of K _ (TangleB.box xz * TangleB.box x)) =
          Φ.toFun (k + 1) (MonoidAlgebra.of K _ (TangleB.box xz * TangleB.box x)) := by
        rw [Φ'.toFun_of_mul, Φ.toFun_of_mul, hbox, hbox]
      have h2 : Φ'.toFun (k + 1) (MonoidAlgebra.of K _ (TangleB.box xz * TangleB.box x)) =
          Φ'.toFun (k + 1) (MonoidAlgebra.of K _ (T.addStrand * TangleB.box x)) := by
        rw [Φ'.toFun_of_mul, Φ'.toFun_of_mul, hxz']
      rw [← hcr k _ h1, Φ'.toFun_closeRight_congr h2, TangleB.closeRight_addStrand_mul,
        Φ'.toFun_of_mul, Φ.toFun_of_mul, hT, hclose]
    · obtain ⟨x, hx⟩ := hsurj (k + 1) (Φ.toFun (k + 1) (MonoidAlgebra.of K _ T))
      rw [Φ'.toFun_capLeft_congr (hT.trans (hx.symm.trans (hbox (k + 1) x).symm)), hcap,
        Φ.toFun_capLeft_congr hx]
    · have h1 := hcr k 1 (by rw [Φ'.toFun_of_one, Φ.toFun_of_one])
      rw [Φ'.toFun_of_mul, Φ.toFun_of_mul, h1] at hT
      have h2 : Φ.toFun k (MonoidAlgebra.of K _ (1 : TangleB L false (k + 1) (k + 1)).closeRight) *
          (Φ'.toFun k (MonoidAlgebra.of K _ T) - Φ.toFun k (MonoidAlgebra.of K _ T)) = 0 := by
        rw [mul_sub, hT, sub_self]
      exact sub_eq_zero.1 (hloop k _ h2)
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single T c =>
    have e : MonoidAlgebra.single T c = c • MonoidAlgebra.of K (TangleB L false k k) T := by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul, key.mem k T]

end PlanarAlgebraB
