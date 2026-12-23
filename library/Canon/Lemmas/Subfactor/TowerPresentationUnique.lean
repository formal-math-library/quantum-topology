/-
Uniqueness of the planar algebra structure on the relative commutants of a Jones tower.
-/
import Canon.Lemmas.Subfactor.JonesTower
import Canon.Subfactor.RelativeCommutant
import Canon.Subfactor.TraceExpectation
import Canon.Lemmas.PlanarAlgebra.PresentationUnique

/-!
# Uniqueness of the planar algebra of a subfactor

Let `T`, `e`, `tr` have the algebraic properties of a Jones tower and let `Φ` be a presentation
of the relative commutants `(T 0)' ∩ T k` on themselves that sends the box of `x` to `x` and the
box of `x` with its last string closed around the right to `δ • E x`, where `E` is the
conditional expectation of `T (k + 1)` onto `T k` that preserves `tr` and `δ ≠ 0`.  Then every
tangle with its last string closed goes to `δ • E` of its image, the closed loop is `δ`, and
the trace being faithful an element is determined by the closures of its products with boxes.
So `Φ` is determined by its values on boxes, on the tangles `E i` and on the two closures of
boxes (`Subfactor.IsAlgebraicJonesTower.presentation_unique`): this is the uniqueness clause of
Jones's theorem that subfactors give planar algebras.
-/

open PlanarAlgebraB

universe v

namespace Subfactor

namespace IsAlgebraicJonesTower

variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The conditional expectation of `T (k + 1)` onto `T k` that preserves the trace fixes the
unit. -/
theorem traceExpectation_one (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {E : B → B}
    (hE : IsTraceExpectation tr (T k) (T (k + 1)) E) : E 1 = 1 := by
  obtain ⟨hmem, htr⟩ := hE.2 1 (one_mem _)
  refine h.eq_of_tr_mul_eq hmem (one_mem _) fun z hz => ?_
  rw [h.tr_mul_comm k _ hmem _ hz, htr z hz, mul_one, one_mul]

section Unique

variable {incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1))}
  (Ψ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
    (fun k => relativeCommutant (T 0) (T k)) incl)

/-- If the boxes with their last string closed around the right go to `δ • E`, so does every
tangle with its last string closed: the closing is well defined on the values. -/
theorem toFun_closeRight
    (hbox : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
      Ψ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x)
    {δ : ℂ} {E : ℕ → B → B}
    (hclose : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Ψ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.closeRight (TangleB.box x))) : B) = δ • E k x)
    {k : ℕ} (S : TangleB (fun k => relativeCommutant (T 0) (T k)) false (k + 1) (k + 1)) :
    (Ψ.toFun k (MonoidAlgebra.of ℂ _ S.closeRight) : B) =
      δ • E k (Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ S)) := by
  rw [Ψ.toFun_closeRight_congr (hbox (k + 1) (Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ S))).symm,
    hclose]

end Unique

/-- **Uniqueness of the planar algebra of a subfactor.** Let `Φ` and `Φ'` be presentations of
the relative commutants `(T 0)' ∩ T k` of a Jones tower on themselves, for any inclusion maps.
If both send the box of `x` to `x`, the tangles `E i` to `δ • e i`, the box of `x` with its
first string closed around the left behind a new first string to `δ • E' x`, and the box of `x`
with its last string closed around the right to `δ • E x`, where `δ ≠ 0`, `E` is the
trace-preserving conditional expectation of `T (k + 1)` onto `T k` and `E'` is any map, then
they have the same values on all combinations of tangles. -/
theorem presentation_unique (h : IsAlgebraicJonesTower T e tr) {δ : ℂ} (hδ : δ ≠ 0)
    {E' E : ℕ → B → B} (hE : ∀ k, IsTraceExpectation tr (T k) (T (k + 1)) (E k))
    {incl incl' : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1))}
    (Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
      (fun k => relativeCommutant (T 0) (T k)) incl)
    (Φ' : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
      (fun k => relativeCommutant (T 0) (T k)) incl')
    (hbox : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
      Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x)
    (hbox' : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
      Φ'.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x)
    (hjones : ∀ k i : ℕ, 1 ≤ i → i + 1 ≤ k →
      (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.jonesE k i)) : B) = δ • e i)
    (hjones' : ∀ k i : ℕ, 1 ≤ i → i + 1 ≤ k →
      (Φ'.toFun k (MonoidAlgebra.of ℂ _ (TangleB.jonesE k i)) : B) = δ • e i)
    (hcap : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
        δ • E' (k + 1) x)
    (hcap' : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Φ'.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
        δ • E' (k + 1) x)
    (hclose : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.closeRight (TangleB.box x))) : B) = δ • E k x)
    (hclose' : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Φ'.toFun k (MonoidAlgebra.of ℂ _ (TangleB.closeRight (TangleB.box x))) : B) = δ • E k x)
    (k : ℕ) (y : MonoidAlgebra ℂ (TangleB (fun k => relativeCommutant (T 0) (T k)) false k k)) :
    Φ'.toFun k y = Φ.toFun k y := by
  refine Presentation.eq_of_eq_on_generators Φ Φ' (fun k p => ⟨p, hbox k p⟩) (fun k q hq => ?_)
    (fun k S S' hS => ?_) (fun k x => (hbox' k x).trans (hbox k x).symm)
    (fun k i hi hk => Subtype.ext ((hjones' k i hi hk).trans (hjones k i hi hk).symm))
    (fun k x => Subtype.ext ((hclose' k x).trans (hclose k x).symm))
    (fun k x => Subtype.ext ((hcap' k x).trans (hcap k x).symm)) k y
  · -- the closed loop on the right is `δ`
    have e2 := toFun_closeRight Φ hbox hclose
      (1 : TangleB (fun k => relativeCommutant (T 0) (T k)) false (k + 1) (k + 1))
    rw [Φ.toFun_of_one] at e2
    have e3 : Φ.toFun k (MonoidAlgebra.of ℂ _
        (1 : TangleB (fun k => relativeCommutant (T 0) (T k)) false (k + 1) (k + 1)).closeRight) =
        δ • 1 := by
      refine Subtype.ext ?_
      rw [e2]
      show δ • E k 1 = δ • (1 : B)
      rw [h.traceExpectation_one (hE k)]
    rw [e3, smul_mul_assoc, one_mul] at hq
    exact (smul_eq_zero.mp hq).resolve_left hδ
  · -- an element is determined by the closures of its products with boxes
    set s := Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ S) with hs
    set s' := Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ S') with hs'
    have hle : relativeCommutant (T 0) (T (k + 1)) ≤ T (k + 1) := inf_le_right
    have hdT : (s : B) - s' ∈ T (k + 1) := sub_mem (hle s.2) (hle s'.2)
    set w : relativeCommutant (T 0) (T (k + 1)) := star (s - s') with hw
    have hwT : (w : B) ∈ T (k + 1) := hle w.2
    have h1 := congrArg (Subtype.val) (hS w)
    rw [toFun_closeRight Φ hbox hclose, toFun_closeRight Φ hbox hclose, Φ.toFun_of_mul,
      Φ.toFun_of_mul, hbox] at h1
    have h2 := congrArg tr (smul_right_injective B hδ h1)
    have hsw : ((s * w : relativeCommutant (T 0) (T (k + 1))) : B) ∈ T (k + 1) := hle (s * w).2
    have hsw' : ((s' * w : relativeCommutant (T 0) (T (k + 1))) : B) ∈ T (k + 1) :=
      hle (s' * w).2
    rw [← one_mul (E k _), ((hE k).2 _ hsw).2 1 (one_mem _), ← one_mul (E k _),
      ((hE k).2 _ hsw').2 1 (one_mem _), one_mul, one_mul] at h2
    have h3 : tr (((s : B) - s') * star ((s : B) - s')) = 0 := by
      rw [sub_mul, map_sub, sub_eq_zero]
      exact h2
    exact Subtype.ext (sub_eq_zero.mp (h.eq_zero_of_tr_mul_star_self hdT h3))

end IsAlgebraicJonesTower

end Subfactor
