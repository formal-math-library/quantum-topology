/-
Comparing presentations of planar algebras on different labels through generators.
-/
import Canon.Lemmas.PlanarAlgebra.Generation
import Canon.Lemmas.PlanarAlgebra.PresentationCongr
import Canon.Lemmas.PlanarAlgebra.RelabelOperations

/-!
# Isomorphisms of planar algebras from generators

A family of algebra isomorphisms between the levels of two presentations, on possibly different
labels, commutes with every labelled tangle as soon as it commutes with single boxes, with the
Temperley–Lieb tangles `E i`, with the inclusions and with the two closures.

## Main results

* `PlanarAlgebraB.Presentation.map_toFun_relabel`: the comparison.
-/

namespace PlanarAlgebraB.Presentation

universe u u' v v' w

variable {L : ℕ → Type u} {L' : ℕ → Type u'} {K : Type w} [CommRing K] {P : ℕ → Type v}
  [∀ k, Ring (P k)] [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)} {P' : ℕ → Type v'}
  [∀ k, Ring (P' k)] [∀ k, Algebra K (P' k)] {incl' : ∀ k, P' k →ₐ[K] P' (k + 1)}

/-- Let `Ω k` be algebra isomorphisms of the levels of `Φ'` onto those of `Φ` and `g` a map of
the labels of `Φ` to those of `Φ'`.  If `Ω` carries the box of `g l` to the box of `l` and `E i`
to `E i`, is compatible with the inclusions and with closing the last and the first string, and
the closed loop on the right is not a zero divisor of `Φ`, then `Ω` carries the value in `Φ'` of
every tangle with its labels changed by `g` to the value of the tangle in `Φ`. -/
theorem map_toFun_relabel (Φ : Presentation K L P incl) (Φ' : Presentation K L' P' incl')
    (Ω : ∀ k, P' k ≃ₐ[K] P k) (g : ∀ k, L k → L' k)
    (hbox : ∀ (k : ℕ) (l : L k), Ω k (Φ'.toFun k (MonoidAlgebra.of K _ (TangleB.box (g k l)))) =
      Φ.toFun k (MonoidAlgebra.of K _ (TangleB.box l)))
    (hE : ∀ k i : ℕ, 1 ≤ i → i + 1 ≤ k →
      Ω k (Φ'.toFun k (MonoidAlgebra.of K _ (TangleB.jonesE k i))) =
        Φ.toFun k (MonoidAlgebra.of K _ (TangleB.jonesE k i)))
    (hincl : ∀ (k : ℕ) (x : P' k), Ω (k + 1) (incl' k x) = incl k (Ω k x))
    (hclose : ∀ (k : ℕ) (T' : TangleB L' false (k + 1) (k + 1))
      (T : TangleB L false (k + 1) (k + 1)),
      Ω (k + 1) (Φ'.toFun (k + 1) (MonoidAlgebra.of K _ T')) =
        Φ.toFun (k + 1) (MonoidAlgebra.of K _ T) →
      Ω k (Φ'.toFun k (MonoidAlgebra.of K _ T'.closeRight)) =
        Φ.toFun k (MonoidAlgebra.of K _ T.closeRight))
    (hcap : ∀ (k : ℕ) (T' : TangleB L' false (k + 1) (k + 1))
      (T : TangleB L false (k + 1) (k + 1)),
      Ω (k + 1) (Φ'.toFun (k + 1) (MonoidAlgebra.of K _ T')) =
        Φ.toFun (k + 1) (MonoidAlgebra.of K _ T) →
      Ω (k + 1) (Φ'.toFun (k + 1) (MonoidAlgebra.of K _ T'.capLeft)) =
        Φ.toFun (k + 1) (MonoidAlgebra.of K _ T.capLeft))
    (hloop : ∀ (k : ℕ) (q : P k),
      Φ.toFun k (MonoidAlgebra.of K _ (1 : TangleB L false (k + 1) (k + 1)).closeRight) * q = 0 →
        q = 0)
    (k : ℕ) (T : TangleB L false k k) :
    Ω k (Φ'.toFun k (MonoidAlgebra.of K _ (TangleB.relabel g T))) =
      Φ.toFun k (MonoidAlgebra.of K _ T) := by
  have key : TangleB.IsClosedFamily (L := L) fun k T =>
      Ω k (Φ'.toFun k (MonoidAlgebra.of K _ (TangleB.relabel g T))) =
        Φ.toFun k (MonoidAlgebra.of K _ T) := by
    refine ⟨fun k => ?_, fun k T T' hT hT' => ?_, fun k l => ?_, fun k i hi hik => ?_,
      fun k T hT => ?_, fun k T hT => ?_, fun k T hT => ?_, fun k T hT => ?_⟩
    · rw [TangleB.relabel_one, Φ'.toFun_of_one, map_one, Φ.toFun_of_one]
    · rw [TangleB.relabel_mul, Φ'.toFun_of_mul, map_mul, hT, hT', Φ.toFun_of_mul]
    · rw [TangleB.relabel_box, hbox]
    · rw [TangleB.relabel_jonesE, hE k i hi hik]
    · rw [TangleB.relabel_addStrand, Φ'.map_addStrand, hincl, hT, Φ.map_addStrand]
    · rw [TangleB.relabel_closeRight]
      exact hclose k _ _ hT
    · rw [TangleB.relabel_capLeft]
      exact hcap k _ _ hT
    · have h1 : Ω k (Φ'.toFun k (MonoidAlgebra.of K _
          (1 : TangleB L' false (k + 1) (k + 1)).closeRight)) =
          Φ.toFun k (MonoidAlgebra.of K _ (1 : TangleB L false (k + 1) (k + 1)).closeRight) :=
        hclose k _ _ (by rw [Φ'.toFun_of_one, map_one, Φ.toFun_of_one])
      rw [TangleB.relabel_mul, Φ'.toFun_of_mul, map_mul, Φ.toFun_of_mul,
        TangleB.relabel_closeRight, TangleB.relabel_one, h1] at hT
      refine sub_eq_zero.1 (hloop k _ ?_)
      rw [mul_sub, hT, sub_self]
  exact key.mem k T

end PlanarAlgebraB.Presentation
