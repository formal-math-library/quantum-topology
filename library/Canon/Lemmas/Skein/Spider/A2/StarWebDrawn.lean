/-
Plane A2 webs are drawings of layered webs.
-/
import Canon.Lemmas.Skein.Spider.A2.StarWebJointStep
import Canon.Lemmas.Skein.Spider.A2.StarWebStar

/-!
# Plane A2 webs are drawings of layered webs

Every plane A2 web in the lower half plane, cut into legs, is carried onto the drawing of a layered
web by a homeomorphism of the plane that fixes the upper half plane.

## Main results

* `Skein.A2.IsStarWeb.isDrawn`
-/

open Set

universe u

namespace Skein.A2.IsStarWeb

open PlanarWebSignature

/-- **Plane A2 webs are layered webs.** A plane A2 web in the lower half plane is carried onto the
drawing of a layered web with the same ends by a homeomorphism of the plane that fixes the upper half
plane. -/
theorem isDrawn {Λ : Type u} [Finite Λ] {s : List ℤˣ} {a : Λ → Set ℂ} {c f : Λ → ℂ} {σ : Λ → ℤˣ}
    (h : IsStarWeb {z | z.im < 0} (fun k => (k : ℂ)) s a c f σ) :
    IsDrawn (S := signature) s {z | ∃ i j : Λ, i ≠ j ∧ c i = z ∧ c j = z ∧ σ i = σ j}
      (⋃ n, a n) := by
  suffices key : ∀ (N : ℕ) (Λ : Type u) [Finite Λ] (s : List ℤˣ) (a : Λ → Set ℂ) (c f : Λ → ℂ)
      (σ : Λ → ℤˣ), IsStarWeb {z | z.im < 0} (fun k => (k : ℂ)) s a c f σ →
      Nat.card Λ + {n | (f n).im < 0}.ncard < N →
      IsDrawn (S := signature) s {z | ∃ i j : Λ, i ≠ j ∧ c i = z ∧ c j = z ∧ σ i = σ j}
        (⋃ n, a n) from
    key _ Λ s a c f σ h (Nat.lt_succ_self _)
  intro N
  induction N with
  | zero => exact fun Λ _ s a c f σ _ h => absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro Λ _ s a c f σ h hN
    by_cases hf : ∃ l, (f l).im < 0
    · obtain ⟨l, hl⟩ := hf
      exact h.isDrawn_of_joint hl fun s' a' c' f' h' hlt => ih Λ s' a' c' f' σ h'
        (by linarith [ncard_lt_ncard hlt (toFinite _)])
    rcases isEmpty_or_nonempty Λ with hΛ | hΛ
    · have hc : {z | ∃ i j : Λ, i ≠ j ∧ c i = z ∧ c j = z ∧ σ i = σ j} = ∅ :=
        eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => hΛ.false i
      rw [iUnion_of_empty, hc, List.eq_nil_of_length_eq_zero
        (Nat.eq_zero_of_not_pos fun hs => isEmptyElim (h.place 0 hs).choose)]
      exact isDrawn_empty
    · refine h.isDrawn_of_star (fun n => (h.foot_im n).resolve_left fun hn => hf ⟨n, hn⟩)
        fun l s' a' c' f' h' hf' => ih _ s' a' c' f' _ h' ?_
      have h1 : Nat.card {n // c n ≠ c l} < Nat.card Λ := Finite.card_subtype_lt (x := l) (by simp)
      have h2 : {n | (f' n).im < 0} = ∅ := eq_empty_of_forall_notMem fun n hn =>
        (show (f' n).im < 0 from hn).ne (hf' n)
      rw [h2, ncard_empty]
      linarith

end Skein.A2.IsStarWeb
