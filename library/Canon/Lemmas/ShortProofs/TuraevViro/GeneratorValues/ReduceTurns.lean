/-
The turns of a decomposition reached by forward moves.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Reduction

/-!
# Turns after forward moves

Forward moves keep the cyclic orders at the vertices: turning once below is turning until the
first dart that is left.  When the darts that are left are those over a spine, the turns of the
new decomposition are the turns from one spine dart to the next.

## Main results

* `ReducesTo.rot_first_return`: turning is the first return.
* `Reduction.rot_eq_of_turn`: the turn to the next spine dart.
-/

universe t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open Equiv

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {A : Set F} {Γ : Set E}
  {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {Φ : F → F'}
  {A' : Set F'} {Γ' : Set E'}

/-- A first return to a smaller set through first returns to a larger one. -/
theorem firstReturn_comp {α β γ : Type*} {f : α → α} {g : β → β} {i : β → α} {j : γ → β}
    (hg : ∀ y, ∃ n, i (g y) = f^[n + 1] (i y) ∧ ∀ m < n, f^[m + 1] (i y) ∉ Set.range i)
    (hi : Function.Injective i) : ∀ (n : ℕ) (y : β),
    (∀ m < n, g^[m + 1] y ∉ Set.range j) →
      ∃ N, i (g^[n + 1] y) = f^[N + 1] (i y) ∧
        ∀ m < N, f^[m + 1] (i y) ∉ Set.range (i ∘ j)
  | 0, y, _ => by
    obtain ⟨n, hn, hm⟩ := hg y
    exact ⟨n, hn, fun m h ⟨z, hz⟩ => hm m h ⟨j z, hz⟩⟩
  | n + 1, y, hy => by
    obtain ⟨N, hN, hNm⟩ := firstReturn_comp hg hi n y fun m h => hy m (by omega)
    obtain ⟨N', hN', hNm'⟩ := hg (g^[n + 1] y)
    refine ⟨N + 1 + N', ?_, fun m hm => ?_⟩
    · rw [Function.iterate_succ_apply' g, hN', hN, ← Function.iterate_add_apply,
        show N' + 1 + (N + 1) = N + 1 + N' + 1 by omega]
    · rintro ⟨z, hz⟩
      rcases lt_trichotomy m N with h | rfl | h
      · exact hNm m h ⟨z, hz⟩
      · rw [← hN] at hz
        exact hy n n.lt_succ_self ⟨z, hi hz⟩
      · refine hNm' (m - N - 1) (by omega) ⟨j z, ?_⟩
        rw [hN, ← Function.iterate_add_apply, show m - N - 1 + 1 + (N + 1) = m + 1 by omega]
        exact hz

/-- **Turning after forward moves is the first return to the darts that are left.** -/
theorem ReducesTo.rot_first_return (h : ReducesTo M A Γ M' ι Φ A' Γ') (x : D') :
    ∃ n, ι (M'.rot x) = M.rot^[n + 1] (ι x) ∧ ∀ m < n, M.rot^[m + 1] (ι x) ∉ Set.range ι := by
  induction h with
  | refl => exact ⟨0, rfl, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | eraseEdge h₁ he hk ih =>
    obtain ⟨n, hn, hm⟩ := he.rot_apply x
    obtain ⟨N, hN, hNm⟩ := firstReturn_comp ih h₁.injective n _ fun m h e => by
      have := hm m h
      rw [he.range_eq] at e
      exact e this
    exact ⟨N, (congrArg _ hn).trans hN, hNm⟩
  | eraseVertex h₁ he hk ih =>
    obtain ⟨N, hN, hNm⟩ := firstReturn_comp ih h₁.injective 0 _
      fun m h => absurd h (Nat.not_lt_zero m)
    exact ⟨N, (congrArg _ (he.rot_apply x)).trans hN, hNm⟩

attribute [local instance] Reduction.finite

/-- **The turn to the next spine dart.** -/
theorem Reduction.rot_eq_of_turn (X : Reduction M A Γ)
    (hX : ∀ y, y ∈ Set.range X.dartBelow ↔ M.edge y ∈ Γ) {x y : X.Dart} {n : ℕ}
    (h : M.rot^[n + 1] (X.dartBelow x) = X.dartBelow y)
    (hm : ∀ m < n, M.edge (M.rot^[m + 1] (X.dartBelow x)) ∉ Γ) : X.map.rot x = y := by
  obtain ⟨N, hN, hNm⟩ := X.reduces.rot_first_return x
  refine X.reduces.injective ?_
  rcases lt_trichotomy N n with hlt | rfl | hgt
  · exact absurd ((hX _).1 ⟨_, hN⟩) (hm N hlt)
  · exact hN.trans h
  · exact absurd ⟨y, h.symm⟩ (hNm n hgt)

end ShortProofs.TuraevViroExtended
