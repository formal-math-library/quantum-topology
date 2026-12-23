/-
Plane graphs are drawings of layered webs.
-/
import Canon.Lemmas.Skein.Spider.StarGraph.JointStep
import Canon.Lemmas.Skein.Spider.StarGraph.Star

/-!
# Plane graphs are drawings of layered webs

Every plane graph in the lower half plane, cut into legs, is carried onto the drawing of a layered
web without labels by a homeomorphism of the plane that fixes the upper half plane.

## Main results

* `Skein.IsStarGraph.isDrawn`
-/

open Set

universe u

namespace Skein.IsStarGraph

open PlanarWebSignature

/-- **Plane graphs are layered webs.** A plane graph in the lower half plane is carried onto the
drawing of a layered web with the same ends and the same vertices by a homeomorphism of the plane
that fixes the upper half plane. -/
theorem isDrawn {Λ : Type u} [Finite Λ] {s : List Unit} {V : Set ℂ} {a : Λ → Set ℂ} {c f : Λ → ℂ}
    (h : IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) s.length V a c f) :
    IsDrawn (S := plainSignature) s V (V ∪ ⋃ n, a n) := by
  suffices key : ∀ (N : ℕ) (Λ : Type u) [Finite Λ] (s : List Unit) (V : Set ℂ) (a : Λ → Set ℂ)
      (c f : Λ → ℂ), IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) s.length V a c f →
      Nat.card Λ + V.ncard + {n | (f n).im < 0}.ncard < N →
      IsDrawn (S := plainSignature) s V (V ∪ ⋃ n, a n) from key _ Λ s V a c f h (Nat.lt_succ_self _)
  intro N
  induction N with
  | zero => exact fun Λ _ s V a c f _ h => absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro Λ _ s V a c f h hN
    by_cases hf : ∃ l, (f l).im < 0
    · obtain ⟨l, hl⟩ := hf
      exact h.isDrawn_of_joint hl fun s' V' a' c' f' h' hV' hlt => ih Λ s' V' a' c' f' h'
        (by linarith [ncard_lt_ncard hlt (toFinite _)])
    have hf' : ∀ n, (f n).im = 0 := fun n => (h.foot_im n).resolve_left fun hn => hf ⟨n, hn⟩
    have ih' : ∀ (Λ' : Type u) [Finite Λ'] (s' : List Unit) (V' : Set ℂ) (a' : Λ' → Set ℂ)
        (c' f' : Λ' → ℂ), IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) s'.length V' a' c' f' →
        Nat.card Λ' + V'.ncard < Nat.card Λ + V.ncard → (∀ n, (f' n).im = 0) →
        IsDrawn (S := plainSignature) s' V' (V' ∪ ⋃ n, a' n) :=
      fun Λ' _ s' V' a' c' f' h' hlt hf' => ih Λ' s' V' a' c' f' h' (by
        have h2 : {n | (f' n).im < 0} = ∅ := eq_empty_of_forall_notMem fun n hn =>
          (show (f' n).im < 0 from hn).ne (hf' n)
        rw [h2, ncard_empty]
        linarith)
    by_cases hV : ∃ v ∈ V, ∀ n, c n ≠ v
    · obtain ⟨v, hv, hvc⟩ := hV
      exact h.isDrawn_of_isolated hf' hv hvc ih'
    have hVc : V ⊆ range c := fun v hv => by
      by_contra h1
      exact hV ⟨v, hv, fun n hn => h1 ⟨n, hn⟩⟩
    rcases isEmpty_or_nonempty Λ with hΛ | hΛ
    · have hs : s = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos fun hs =>
        isEmptyElim (h.place 0 hs).choose)
      have hV0 : V = ∅ := subset_empty_iff.1 (hVc.trans (range_eq_empty c).subset)
      rw [iUnion_of_empty, hs, hV0, union_empty]
      exact isDrawn_empty
    · exact h.isDrawn_of_star hf' hVc ih'

end Skein.IsStarGraph
