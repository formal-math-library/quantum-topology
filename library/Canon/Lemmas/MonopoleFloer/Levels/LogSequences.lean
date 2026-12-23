/-
Sequences of families of complexes whose levels agree up to factors near one.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ReducedFamilies

/-!
# Sequences of families of complexes

The levels of two successive families agree up to factors near one.  Those of the families with
large numbers still may differ much from those of the first one, by the product of these factors.

## Main definition

* `MonopoleFloer.LevelComplex.IsLogSequence K₀ E θ`: the families `E k`, where `E 0` is close to the
  complex `K₀`.

## Main results

* `MonopoleFloer.LevelComplex.IsLogSequence.areLogClose`: the factors.
* `MonopoleFloer.LevelComplex.IsLogSequence.exists_reduced`: complexes with further properties.
-/

open Filter Topology

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R]

/-- For large `r` and small `δ` the complexes `E 0 r δ` are close to `K₀`, and the levels of the
complexes `E (k + 1) r δ` agree with those of `E k r δ` up to a factor `exp (2 * θ k)` near one. -/
structure IsLogSequence (K₀ : LevelComplex N R) (E : ℕ → ℝ → ℝ → Set (LevelComplex N R))
    (θ : ℕ → ℝ) : Prop where
  exists_abs_level_le (S : Set ℤ) (hS : S.Finite) :
    ∃ V, ∀ k ∈ S, ∀ x, K₀.degree x = k → |K₀.level x k| ≤ V
  exists_isClose (S : Set ℤ) (hS : S.Finite) (V : ℝ) : ∃ η ≥ 0, ∀ᶠ r in atTop, ∃ δ > 0,
    ∀ K ∈ E 0 r δ, IsClose S (V + 2 * η) η K₀ K
  eventually_nonempty (k : ℕ) : ∀ᶠ r in atTop, ∀ δ > 0, (E k r δ).Nonempty
  monotone (k : ℕ) (r : ℝ) : Monotone (E k r)
  nonneg (k : ℕ) : 0 ≤ θ k
  tendsto : Tendsto θ atTop (𝓝 0)
  areLogClose_self (k : ℕ) : AreLogClose (E k) (E k) 0 0
  areLogClose_succ (k : ℕ) : AreLogClose (E k) (E (k + 1)) (θ k) (θ k)

namespace IsLogSequence

variable {K₀ : LevelComplex N R} {E : ℕ → ℝ → ℝ → Set (LevelComplex N R)} {θ : ℕ → ℝ}
  (h : IsLogSequence K₀ E θ)
include h

/-- **The factors** multiply. -/
theorem areLogClose (k : ℕ) :
    AreLogClose (E 0) (E k) (∑ i ∈ Finset.range k, θ i) (∑ i ∈ Finset.range k, θ i) := by
  induction k with
  | zero => simpa using h.areLogClose_self 0
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact ih.trans (Finset.sum_nonneg fun i _ => h.nonneg i) (h.nonneg k) (h.areLogClose_succ k)
      (h.eventually_nonempty k) (h.monotone 0) (h.monotone k) (h.monotone (k + 1))

/-- **Complexes with further properties**, in a sequence of families whose complexes are close to
some with these properties, up to the errors `ζ k`. -/
theorem exists_reduced {ζ : ℕ → ℝ} (hζ : ∀ k, 0 ≤ ζ k)
    {Q : ℕ → Set ℤ → ℝ → LevelComplex N R → Prop}
    (hQ : ∀ {k S S' η η' K}, S ⊆ S' → η' ≤ η → Q k S' η' K → Q k S η K)
    (hl : ∀ {k S η K}, η < 1 → Q k S η K → ∀ j ∈ S, ∀ x, K.degree x = j → -1 < K.level x j)
    (hE : ∀ k, ∀ S : Set ℤ, S.Finite → ∀ η > 0, ∀ᶠ r in atTop, ∀ δ > 0, ∃ K ∈ E k r δ, ∃ K',
      (∀ q, IsClose S q (ζ k + η) K K') ∧ Q k S η K') :
    ∃ D : ℕ → ℝ → ℝ → Set (LevelComplex N R), (∀ k r, Monotone (D k r)) ∧
      (∀ k, AreLogClose (E 0) (D k) (∑ i ∈ Finset.range k, θ i)
        (∑ i ∈ Finset.range k, θ i + ζ k)) ∧
      (∀ k, AreLogClose (D k) (D (k + 1)) (θ k) (ζ k + θ k + ζ (k + 1))) ∧
      ∀ k, ∀ S : Set ℤ, S.Finite → ∀ η > 0, ∀ᶠ r in atTop, ∀ δ > 0, ∃ K ∈ D k r δ, Q k S η K := by
  choose D hm hD h1 using fun k => exists_areLogClose (Q := Q k) (h.monotone k)
    (h.areLogClose_self k) (hζ k) hQ hl (hE k)
  refine ⟨D, hm, fun k => ?_, fun k => ?_, h1⟩
  · simpa using (h.areLogClose k).trans (Finset.sum_nonneg fun i _ => h.nonneg i) (hζ k) (hD k)
      (h.eventually_nonempty k) (h.monotone 0) (h.monotone k) (hm k)
  · simpa using ((hD k).symm.trans (hζ k) (h.nonneg k) (h.areLogClose_succ k)
      (h.eventually_nonempty k) (hm k) (h.monotone k) (h.monotone (k + 1))).trans
        (add_nonneg (hζ k) (h.nonneg k)) (hζ (k + 1)) (hD (k + 1)) (h.eventually_nonempty (k + 1))
        (hm k) (h.monotone (k + 1)) (hm (k + 1))

end IsLogSequence

end MonopoleFloer.LevelComplex
