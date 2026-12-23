/-
The expectation onto an intermediate algebra and trace-preserving conditional expectations.
-/
import Canon.Lemmas.Subfactor.Intermediate.Expectation
import Canon.Subfactor.TraceExpectation

/-!
# Expectations onto intermediate algebras

`Subfactor.Intermediate.expect tr Q x` is chosen: an element of `Q` with the traces of `x` against
`Q`, if there is one.  The official notion `Subfactor.IsTraceExpectation` is a relation, asked of a
map on a larger algebra `R` on which `tr` is a faithful trace.  The two agree: if there is an
official expectation of `R` onto `Q` at all, then `expect tr Q` is one, and every other one has the
same values on `R`.  In a Jones tower, with `R` a level and `Q` an algebra with a basis between two
levels, there is one.

## Main results

* `SharedLemmas.isTraceExpectation_iff`: the official expectations are the maps that agree with the
  chosen one on `R`.
* `SharedLemmas.isTraceExpectation_expect`: the chosen expectation of a Jones tower is official.
-/

namespace SharedLemmas

open Subfactor Intermediate

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] {tr : B →ₗ[ℂ] ℂ}
  {Q R : StarSubalgebra ℂ B}

/-- An official expectation has the values of the chosen one. -/
theorem eq_expect_of_isTraceExpectation {E : B → B} (h : IsTraceExpectation tr Q R E) {x : B}
    (hx : x ∈ R) : E x = expect tr Q x := by
  obtain ⟨hE, hEx⟩ := h.apply_mem x hx
  have hcomm : ∀ y ∈ Q, ∀ z ∈ Q, tr (y * z) = tr (z * y) := fun y hy z hz =>
    h.tr_mul_comm y (h.le hy) z (h.le hz)
  have hex : ∃ y ∈ Q, ∀ z ∈ Q, tr (y * z) = tr (x * z) := ⟨E x, hE, fun z hz => by
    rw [hcomm _ hE z hz, hEx z hz, h.tr_mul_comm x hx z (h.le hz)]⟩
  have hc : expect tr Q x = hex.choose := dif_pos hex
  obtain ⟨hQ, htr⟩ := hex.choose_spec
  rw [← hc] at hQ htr
  by_contra hne
  have hd : E x - expect tr Q x ∈ Q := sub_mem hE hQ
  obtain ⟨r, hr, hr'⟩ := h.tr_star_mul_self_pos _ (h.le hd) (sub_ne_zero.2 hne)
  have h0 : tr (star (E x - expect tr Q x) * (E x - expect tr Q x)) = 0 := by
    have hs := star_mem hd
    rw [mul_sub, map_sub, hEx _ hs, hcomm _ hs _ hQ, htr _ hs, h.tr_mul_comm x hx _ (h.le hs),
      sub_self]
  rw [h0] at hr'
  exact hr.ne (Complex.ofReal_injective hr')

/-- **The official expectations of `R` onto `Q` are the maps that agree on `R` with the chosen
expectation**, if there is one. -/
theorem isTraceExpectation_iff {E : B → B} :
    IsTraceExpectation tr Q R E ↔
      IsTraceExpectation tr Q R (expect tr Q) ∧ ∀ x ∈ R, E x = expect tr Q x := by
  constructor
  · intro h
    have hE : ∀ x ∈ R, E x = expect tr Q x := fun x hx => eq_expect_of_isTraceExpectation h hx
    exact ⟨{ h with apply_mem := fun x hx => hE x hx ▸ h.apply_mem x hx }, hE⟩
  · rintro ⟨h, hE⟩
    exact { h with apply_mem := fun x hx => (hE x hx).symm ▸ h.apply_mem x hx }

/-- The chosen expectation of a level of a Jones tower onto an algebra with a basis over the level
before is official. -/
theorem isTraceExpectation_expect {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {k n : ℕ}
    {a b : Fin n → B} (h : IsAlgebraicJonesTower T e tr) (hb : IsBasis T tr k Q a b) :
    IsTraceExpectation tr Q (T (k + 1)) (expect tr Q) where
  le := hb.le_right
  apply_mem x hx := ⟨expect_mem tr Q x, fun _ hz => hb.tr_mul_expect h hx hz⟩
  tr_mul_comm := h.tr_mul_comm (k + 1)
  tr_star_mul_self_pos := h.tr_star_mul_self_pos (k + 1)

end SharedLemmas
