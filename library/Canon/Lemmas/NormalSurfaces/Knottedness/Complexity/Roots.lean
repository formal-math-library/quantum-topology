/-
Every corner on a side of a normal curve reaches a bridge or an uncrossed region.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Curve

/-!
# Roots of a side

A tail on a side of a curve is a root when one of its edges stays on the side and is a bridge or
bounds an uncrossed region.  Under the rules of normal crossing every tail reaches a root along
uncrossed edges: otherwise all its neighbours see lakes around a single glued region, and three
crossed lakes meet at a corner or the curve runs parallel to the rim.

## Main results

* `PatternedComplex.IsNormalCrossing.kinds_of_crosses`,
  `PatternedComplex.IsCurveSide.exists_reachesIn`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex} (X T : Finset (Fin C.size))

/-- The two darts have one tail. -/
def AtTail (d a : Fin C.size) : Prop :=
  a = d ∨ a = C.rot d ∨ a = C.rot (C.rot d)

/-- An edge that stays on the side and is a bridge or bounds an uncrossed region. -/
def IsRootDart (a : Fin C.size) : Prop :=
  a ∈ T ∧ a ∉ X ∧ (C.IsBridge a ∨ ¬ C.Crosses X a)

/-- The tail of the dart reaches a root over the given number of uncrossed edges. -/
def ReachesIn : ℕ → Fin C.size → Prop
  | 0, d => ∃ a, AtTail d a ∧ IsRootDart X T a
  | n + 1, d => ∃ a, AtTail d a ∧ a ∈ T ∧ a ∉ X ∧ ReachesIn n (C.flip a)

variable {X T}

/-- The tail is the same seen from the next dart at it. -/
theorem atTail_rot {d a : Fin C.size} : AtTail (C.rot d) a ↔ AtTail d a := by
  simp only [AtTail, C.rot_rot_rot]
  tauto

/-- Reaching a root is a property of the tail. -/
theorem reachesIn_rot {n : ℕ} {d : Fin C.size} :
    ReachesIn X T n (C.rot d) ↔ ReachesIn X T n d := by
  cases n <;> simp only [ReachesIn, atTail_rot]

namespace IsNormalCrossing

variable (hX : C.IsNormalCrossing X)
include hX

/-- At a crossed bridge of a capped map the third region is an uncrossed lake or cap. -/
theorem not_crosses_of_bridge_mem (hV : C.IsVertexCapped) {x : Fin C.size} (hx : x ∈ X)
    (hb : C.IsBridge x) : ¬ C.Crosses X (C.rot (C.rot x)) := by
  rcases h : C.kind (C.rot (C.rot x)) with _ | _ | _
  · rcases hV x with h' | h' | h'
    · exact absurd hb.1 h'
    · exact absurd ((kind_rot x).trans hb.2) h'
    · exact absurd h h'
  · exact hX.finger x hx hb h
  · exact fun hc => hX.kind_ne_cap_of_crosses hc h

/-- A glued dart at a tail whose other regions are crossed and none of whose uncrossed edges at
the dart is a bridge sees two lakes. -/
theorem kinds_of_crosses (hV : C.IsVertexCapped) {e : Fin C.size}
    (he₁ : C.Crosses X (C.rot e)) (he₂ : C.Crosses X (C.rot (C.rot e)))
    (hb : e ∉ X → ¬ C.IsBridge e) (hb₂ : C.rot (C.rot e) ∉ X → ¬ C.IsBridge (C.rot (C.rot e)))
    (h : C.kind e = .glued) :
    C.kind (C.flip e) = .lake ∧ C.kind (C.rot (C.rot e)) = .lake := by
  have hnb : ¬ C.IsBridge e := fun hbr => by
    by_cases hx : e ∈ X
    · exact hX.not_crosses_of_bridge_mem hV hx hbr he₂
    · exact hb hx hbr
  have hnb₂ : ¬ C.IsBridge (C.rot (C.rot e)) := fun hbr => by
    by_cases hx : C.rot (C.rot e) ∈ X
    · exact hX.not_crosses_of_bridge_mem hV hx hbr (by rwa [C.rot_rot_rot])
    · exact hb₂ hx hbr
  have e₁ : C.kind (C.flip e) = .lake := by
    rcases hk : C.kind (C.flip e) with _ | _ | _
    · exact absurd ⟨h, hk⟩ hnb
    · rfl
    · exact absurd ((kind_rot e).trans hk) (hX.kind_ne_cap_of_crosses he₁)
  have e₂ : C.kind (C.rot (C.rot e)) = .lake := by
    rcases hk : C.kind (C.rot (C.rot e)) with _ | _ | _
    · exact absurd ⟨hk, (kind_flip_rot_rot e).trans h⟩ hnb₂
    · rfl
    · exact absurd hk (hX.kind_ne_cap_of_crosses he₂)
  exact ⟨e₁, e₂⟩

end IsNormalCrossing

/-- On a side of a normal crossing every tail reaches a root. -/
theorem IsCurveSide.exists_reachesIn (hV : C.IsVertexCapped) (hX : C.IsNormalCrossing X)
    (hT : C.IsCurveSide X T) {d : Fin C.size} (hd : d ∈ T) : ∃ n, ReachesIn X T n d := by
  by_contra hcon
  let N : Fin C.size → Prop := fun e => e ∈ T ∧ ∀ n, ¬ ReachesIn X T n e
  have hN : N d := ⟨hd, fun n h => hcon ⟨n, h⟩⟩
  have nrot : ∀ e, N e → N (C.rot e) := fun e he =>
    ⟨hT.rot_mem e he.1, fun n h => he.2 n (reachesIn_rot.1 h)⟩
  have nflip : ∀ e, N e → e ∉ X → N (C.flip e) := fun e he hx =>
    ⟨(hT.flip_mem_iff e he.1).2 hx, fun n h => he.2 (n + 1) ⟨e, Or.inl rfl, he.1, hx, h⟩⟩
  have ncross : ∀ e, N e → C.Crosses X e := fun e he => by
    by_cases hx : e ∈ X
    · exact crosses_of_mem hx
    · by_contra hc
      exact he.2 0 ⟨e, Or.inl rfl, he.1, hx, Or.inr hc⟩
  have ncap : ∀ e, N e → C.kind e ≠ .cap := fun e he => hX.kind_ne_cap_of_crosses (ncross e he)
  have nbridge : ∀ e, N e → ¬ C.IsBridge e := fun e he hb => by
    by_cases hx : e ∈ X
    · exact hX.not_crosses_of_bridge_mem hV hx hb (ncross _ (nrot _ (nrot _ he)))
    · exact he.2 0 ⟨e, Or.inl rfl, he.1, hx, Or.inl hb⟩
  have nglued : ∀ e, N e → C.kind e = .glued →
      C.kind (C.flip e) = .lake ∧ C.kind (C.rot (C.rot e)) = .lake := fun e he =>
    hX.kinds_of_crosses hV (ncross _ (nrot e he)) (ncross _ (nrot _ (nrot e he)))
      (fun _ => nbridge e he) (fun _ => nbridge _ (nrot _ (nrot e he)))
  obtain ⟨g, hg, hgk⟩ : ∃ g, N g ∧ C.kind g = .glued := by
    by_contra hno
    have hall : ∀ e, N e → C.kind e = .lake := fun e he => by
      rcases hk : C.kind e with _ | _ | _
      · exact absurd ⟨e, he, hk⟩ hno
      · rfl
      · exact absurd hk (ncap e he)
    have h₁ := hall _ (nrot _ hN)
    have h₂ := hall _ (nrot _ (nrot _ hN))
    exact hX.corner d (hall d hN) h₁ h₂
      ⟨ncross d hN, ncross _ (nrot _ hN), ncross _ (nrot _ (nrot _ hN))⟩
  obtain ⟨x₀, hx₀, hgx⟩ := ncross g hg
  have hreg : C.SameRegion (C.next x₀) g :=
    (sameRegion_iterate_next 1 x₀).symm.trans hgx.symm
  obtain ⟨m, hm⟩ := hreg.exists_iterate
  have back : ∀ m g, N g → C.kind g = .glued → C.next^[m] (C.next x₀) = g →
      ∃ g₀, N g₀ ∧ C.kind g₀ = .glued ∧ C.flip (C.rot (C.rot g₀)) ∈ X := by
    intro m
    induction m with
    | zero =>
      intro g hg hk he
      refine ⟨g, hg, hk, ?_⟩
      have : C.flip (C.rot (C.rot g)) = x₀ :=
        C.next.injective ((next_flip_rot_rot g).trans he.symm)
      rwa [this]
    | succ m ih =>
      intro g hg hk he
      by_cases hp : C.flip (C.rot (C.rot g)) ∈ X
      · exact ⟨g, hg, hk, hp⟩
      · refine ih _ (nflip _ (nrot _ (nrot _ hg)) fun h => hp (hX.flip_mem _ h))
          ((kind_flip_rot_rot g).trans hk) (C.next.injective ?_)
        rw [next_flip_rot_rot, ← he, Function.iterate_succ_apply']
  obtain ⟨g₀, hg₀, hk₀, hp₀⟩ := back m g hg hgk hm
  obtain ⟨x₁, hx₁, hr₁⟩ := ncross g₀ hg₀
  classical
  have hex : ∃ n, C.next^[n] g₀ ∈ X := by
    obtain ⟨n, hn⟩ := hr₁.exists_iterate
    exact ⟨n, hn ▸ hx₁⟩
  have hfor : ∀ i ≤ Nat.find hex, N (C.next^[i] g₀) := by
    intro i
    induction i with
    | zero => exact fun _ => hg₀
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', next_apply]
      exact nrot _ (nflip _ (ih (by omega)) (Nat.find_min hex (by omega)))
  have hkind : ∀ i, C.kind (C.next^[i] g₀) = .glued := fun i =>
    (kind_iterate_next i g₀).trans hk₀
  have hshift : ∀ i, C.next^[i + 1] (C.flip (C.rot (C.rot g₀))) = C.next^[i] g₀ := fun i => by
    rw [Function.iterate_succ_apply, next_flip_rot_rot]
  refine hX.not_parallelRun (C.flip (C.rot (C.rot g₀))) (Nat.find hex)
    ⟨(kind_flip_rot_rot g₀).trans hk₀, hp₀, by rw [hshift]; exact Nat.find_spec hex, fun i hi => ?_,
      fun i hi => by rw [hshift]; exact Nat.find_min hex hi,
      fun i _ => ?_⟩
  · cases i with
    | zero =>
      rw [Function.iterate_zero_apply, C.flip_flip]
      exact (nglued g₀ hg₀ hk₀).2
    | succ i =>
      rw [hshift]
      exact (nglued _ (hfor i (by omega)) (hkind i)).1
  · cases i with
    | zero =>
      rw [Function.iterate_zero_apply, C.flip_flip]
      exact ncross _ (nrot _ (nrot _ hg₀))
    | succ i =>
      rw [hshift]
      exact crosses_rot_iff.1 (ncross _ (nrot _ (hfor i (by omega))))

end NormalSurfaces.Knottedness.PatternedComplex
