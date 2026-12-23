/-
Families of complexes whose levels agree up to factors.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Rate

/-!
# Families of complexes whose levels agree up to factors

## Main definition

* `MonopoleFloer.LevelComplex.AreLogClose D D' s η`: for large perturbations the levels of the
  complexes in `D'` are those in `D` times `exp s`, up to the factor `exp η`.
-/

open Filter

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R]

/-- For large `r` and small `δ` the complexes in `D r δ` and in `D' r δ` are close, if the levels
are replaced by their logarithms and the number `s` is subtracted from those of the latter: the maps
raise these levels by little more than `η`. -/
def AreLogClose (D D' : ℝ → ℝ → Set (LevelComplex N R)) (s η : ℝ) : Prop :=
  ∀ S : Set ℤ, S.Finite → ∀ a B ε : ℝ, 2 ≤ B → 0 < ε → ∀ᶠ r in atTop, ∃ δ > 0,
    ∀ K ∈ D r δ, ∀ K' ∈ D' r δ, (∀ k ∈ S, ∀ x, K.degree x = k → -1 < K.level x k) ∧
      (∀ k ∈ S, ∀ x, K'.degree x = k → -1 < K'.level x k) ∧
      IsClose S a (η + ε) (K.withLevel fun l => Real.log (l + B))
        (K'.withLevel fun l => Real.log (l + B) - s)

end MonopoleFloer.LevelComplex
