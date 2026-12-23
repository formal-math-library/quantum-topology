/-
Levels that are the actions.
-/
import Canon.Lemmas.MonopoleFloer.Levels.PlusPart

/-!
# Exact levels

The levels of a counterpart of the plus complex are the actions of the generators up to an error.
They can be changed by this error until they are the actions.

## Main result

* `MonopoleFloer.LevelComplex.IsPlusPart.exists_level`: the new levels.
-/

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R]

/-- **The levels of a counterpart of the plus complex** can be changed a little until they are the
actions. -/
theorem IsPlusPart.exists_level {G : Type*} {A : G → ℝ} {c : G → G → ℤ → R} {d : G × ℕ → ZMod N}
    {S : Set ℤ} {a η : ℝ} {K : LevelComplex N R} {w : G × ℕ → K.Generator} {ε : G × ℕ → Rˣ}
    (h : IsPlusPart A c d S a η K w ε) (hη : 0 ≤ η) : ∃ l : K.Generator → ℤ → ℝ,
      (∀ k ∈ S, ∀ x, K.degree x = k → |l x k - K.level x k| ≤ η) ∧
        ∀ ζ > 0, IsPlusPart A c d S a ζ { K with level := l } w ε := by
  classical
  let P (x : K.Generator) (m : G × ℕ) : Prop := A m.1 + m.2 ≤ a ∧ w m = x
  let l (x : K.Generator) (k : ℤ) : ℝ :=
    if h : ∃ m, P x m then A h.choose.1 + h.choose.2 else max a (K.level x k)
  have hl {m : G × ℕ} (hm : A m.1 + m.2 ≤ a) (k : ℤ) : l (w m) k = A m.1 + m.2 := by
    have h1 : ∃ m', P (w m) m' := ⟨m, hm, rfl⟩
    simp only [l, dif_pos h1]
    rw [h.injOn h1.choose_spec.1 hm h1.choose_spec.2]
  have hl' {x : K.Generator} (hx : ¬∃ m, P x m) (k : ℤ) : l x k = max a (K.level x k) :=
    dif_neg hx
  refine ⟨l, fun k hk x hx => ?_, fun ζ hζ => ⟨⟨h.injOn, h.degree_eq, fun hm k _ _ => ?_,
    fun {k} _ x _ hxa => ?_, h.differential_apply, h.differential_eq_zero⟩, h.action_zero,
      h.action_succ⟩⟩
  · by_cases hP : ∃ m, P x m
    · obtain ⟨m, hm, rfl⟩ := hP
      rw [hl hm, abs_sub_comm]
      exact h.abs_level_sub_le hm hk ((h.degree_eq hm).symm.trans hx)
    · have h1 : a - η < K.level x k := not_le.1 fun h2 => hP (h.exists_eq hk hx h2)
      rw [hl' hP, abs_of_nonneg (sub_nonneg.2 (le_max_right _ _)), sub_le_iff_le_add', max_le_iff]
      constructor <;> linarith
  · simpa [hl hm] using hζ.le
  · by_contra hP
    have h1 : l x k = max a (K.level x k) := hl' hP k
    have h2 := le_max_left a (K.level x k)
    have h3 : l x k ≤ a - ζ := hxa
    linarith

end MonopoleFloer.LevelComplex
