/-
Removing a set with a connected collar from a connected set.
-/
import Mathlib.Topology.Connected.Basic

/-!
# Removing a set with a connected collar

Removing a set `B` from a preconnected set `X` leaves a preconnected set as soon as the points
of `X` near `B` that are not in `B` lie in one preconnected subset of `X \ B`, a collar of `B`:
two open sets that cover `X \ B` and both meet it can be enlarged, by the points near `B` and
cut down off the closure of `B`, to two open sets that cover `X`.

## Main results

* `IsPreconnected.diff_of_collar`: removing a set from a connected set leaves a connected set
  if the points near the removed set lie in a connected subset of what is left.
-/

open Set

/-- Removing a set `B` from a preconnected set `X` leaves a preconnected set, if the points of
`X` near `B` that are not in `B` lie in a preconnected subset `A` of `X \ B`; the points near
`B` are those of an open set `O` that contains the closure of `B`. -/
theorem IsPreconnected.diff_of_collar {α : Type*} [TopologicalSpace α] {X B O A : Set α}
    (hX : IsPreconnected X) (hO : IsOpen O) (hBO : closure B ⊆ O) (hA : IsPreconnected A)
    (hAX : A ⊆ X \ B) (hOX : O ∩ X ⊆ B ∪ A) : IsPreconnected (X \ B) := by
  have key : ∀ u v : Set α, IsOpen u → IsOpen v → X \ B ⊆ u ∪ v → (X \ B ∩ u).Nonempty →
      (X \ B ∩ v).Nonempty → ¬ (A ∩ v).Nonempty → (X \ B ∩ (u ∩ v)).Nonempty := by
    rintro u v hu hv huv ⟨x, hx, hxu⟩ ⟨y, hy, hyv⟩ hAv
    have hcover : X ⊆ (u ∪ O) ∪ (v \ closure B) := by
      intro z hz
      by_cases hzO : z ∈ O
      · exact Or.inl (Or.inr hzO)
      · have hzB : z ∉ closure B := fun h => hzO (hBO h)
        rcases huv ⟨hz, fun h => hzB (subset_closure h)⟩ with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨h, hzB⟩
    have hyB : y ∉ closure B := by
      intro h
      rcases hOX ⟨hBO h, hy.1⟩ with h' | h'
      · exact hy.2 h'
      · exact hAv ⟨y, h', hyv⟩
    obtain ⟨z, hzX, hzu, hzv, hzB⟩ := hX (u ∪ O) (v \ closure B) (hu.union hO)
      (hv.sdiff isClosed_closure) hcover ⟨x, hx.1, Or.inl hxu⟩ ⟨y, hy.1, hyv, hyB⟩
    have hzB' : z ∉ B := fun h => hzB (subset_closure h)
    rcases hzu with h | h
    · exact ⟨z, ⟨hzX, hzB'⟩, h, hzv⟩
    · rcases hOX ⟨h, hzX⟩ with h' | h'
      · exact absurd h' hzB'
      · exact absurd ⟨z, h', hzv⟩ hAv
  intro u v hu hv huv hxu hyv
  by_cases hAv : (A ∩ v).Nonempty
  · by_cases hAu : (A ∩ u).Nonempty
    · obtain ⟨z, hz, hz'⟩ := hA u v hu hv (hAX.trans huv) hAu hAv
      exact ⟨z, hAX hz, hz'⟩
    · have h := key v u hv hu (by rwa [union_comm]) hyv hxu hAu
      rwa [inter_comm v u] at h
  · exact key u v hu hv huv hxu hyv hAv
