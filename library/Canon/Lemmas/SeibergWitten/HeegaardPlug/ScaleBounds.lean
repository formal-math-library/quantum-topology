/-
Bounds that are chosen before the barriers of fine fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineScale

/-!
# Bounds before the barriers

Some properties of fine fields hold with a number that depends on the neck, the ray and the field of
the plug, but not on the barriers. Finitely many of them hold with one such number, and the bound of
the scale is larger than it.

## Main results

* `SeibergWitten.HeegaardPlug.HoldsWithScale.exists_bound`: one number for finitely many properties.
* `SeibergWitten.HeegaardPlug.holdsWithScale_le_bound`: the bound of the scale is larger.
-/

open Filter
open scoped ContDiff Manifold

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L w : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **Finitely many properties with bounds** that are chosen before the barriers have one common
bound. -/
theorem HoldsWithScale.exists_bound {J : Type*} [Finite J]
    {Q : J → ℕ → ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, FineScale w d → ℝ →
      AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → Prop}
    (hQ : ∀ (j : J) {k k' : ℕ}, k ≤ k' → ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}
      (s : FineScale w d) (η : ℝ) (N : AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B),
      Q j k s η N → Q j k' s η N)
    (h : ∀ j, ∃ k : ℕ → ∀ {d : ℝ}, FineScale w d → ℕ,
      (∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (K : ℝ), k n { s with bound := K } = k n s) ∧
      HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} s η N => Q j (k n s) s η N) :
    ∃ k : ℕ → ∀ {d : ℝ}, FineScale w d → ℕ,
      (∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (K : ℝ), k n { s with bound := K } = k n s) ∧
      HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} s η N => ∀ j, Q j (k n s) s η N := by
  have := Fintype.ofFinite J
  choose k hk h using h
  refine ⟨fun n {_} s => Finset.univ.sup fun j => k j n s, fun n _ s K => by simp only [hk],
    (HoldsWithScale.finite_forall h).mono fun {n _ _ _ _} s η N h j =>
      hQ j (Finset.le_sup (f := fun j => k j n s) (Finset.mem_univ j)) s η N (h j)⟩

/-- The bound of the scale is larger than numbers that are chosen before it. -/
theorem holdsWithScale_le_bound (F : ∀ n, PlugField o ι a b c (thin n) T L) (w : ℝ) (A : ℕ → Set M)
    (P : Fin g ⊕ Fin g → ℂ → S) (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ) (ε δ : ℕ → ℝ)
    (k : ℕ → ∀ {d : ℝ}, FineScale w d → ℝ)
    (hk : ∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (K : ℝ), k n { s with bound := K } = k n s) :
    HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} s _ _ => k n s ≤ s.bound := by
  refine .of_isFlat ⟨0, 0, 1, one_pos, fun l d H a₀ a₁ b₁ _ _ hH _ _ => .of_forall fun n => ?_⟩
  filter_upwards [eventually_ge_atTop (k n ⟨H, l, a₀, a₁, b₁, hH, 0⟩)] with K hK
  exact .of_forall fun _ _ _ _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ _ =>
    (hk n ⟨H, l, a₀, a₁, b₁, hH, 0⟩ K).trans_le hK

end SeibergWitten.HeegaardPlug
