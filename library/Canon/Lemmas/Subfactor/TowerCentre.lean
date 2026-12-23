import Canon.Lemmas.Subfactor.TowerExtremal
import Canon.Lemmas.Subfactor.JonesTowerRestart

/-!
# The levels of a Jones tower have trivial centre

In a Jones tower `T 0 ⊆ T 1 ⊆ ⋯` the centre of `T (k + 2)` is carried into the centre of `T k`
by `z ↦ c` with `z * e (k + 1) = c * e (k + 1)`; so if the centre of `T k` consists of the
scalars, so does the centre of `T (k + 2)`. For the Jones tower of an inclusion of factors this
gives that every level has trivial centre, and that the relative commutants `(T i)' ∩ T j` with
`j ≤ i` consist of the scalars.

## Main results

* `Subfactor.Tower.exists_eq_smul_one_of_mem_relativeCommutant_add_two`: the step.
* `Subfactor.Tower.exists_eq_smul_one_of_mem_relativeCommutant_self`: the centre of every level
  of the Jones tower of a subfactor consists of the scalars.
* `Subfactor.Tower.exists_eq_smul_one_of_mem_relativeCommutant`: the elements of
  `(T i)' ∩ T j` are scalars for `j ≤ i`.
-/

namespace Subfactor

namespace Tower

universe u v

variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- If the centre of the level `T k` of a Jones tower consists of the scalars, then so does the
centre of `T (k + 2)`. -/
theorem exists_eq_smul_one_of_mem_relativeCommutant_add_two (h : IsAlgebraicJonesTower T e tr)
    {k : ℕ} (hk : ∀ x ∈ relativeCommutant (T k) (T k), ∃ c : ℂ, x = c • (1 : B)) :
    ∀ x ∈ relativeCommutant (T (k + 2)) (T (k + 2)), ∃ c : ℂ, x = c • (1 : B) := by
  intro z hz
  rw [mem_relativeCommutant_iff] at hz
  obtain ⟨c, hc, hzc⟩ := h.exists_mul_mul_e_eq k hz.1 (one_mem (T (k + 1)))
  rw [mul_one] at hzc
  -- `c` lies in `T k`
  have hece : e (k + 1) * c * e (k + 1) = c * e (k + 1) := by
    rw [mul_assoc, ← hzc, ← mul_assoc, hz.2 _ (h.e_mem k), mul_assoc, h.e_mul_self k]
  have hcE : cexp T tr k c = c := by
    have h1 : (cexp T tr k c - c) * e (k + 1) = 0 := by
      rw [sub_mul, ← e_mul_mul_e_eq_cexp h hc, hece, sub_self]
    exact sub_eq_zero.1 (h.eq_zero_of_mul_e k (sub_mem (h.mono k (cexp_mem T tr k c)) hc) h1)
  have hck : c ∈ T k := hcE ▸ cexp_mem T tr k c
  -- `c` is central in `T k`
  have hcc : ∀ m ∈ T k, m * c = c * m := fun m hm => by
    have h1 : (m * c - c * m) * e (k + 1) = 0 := by
      rw [sub_mul, mul_assoc, ← hzc, ← mul_assoc, hz.2 m (h.mono_le (by omega) hm),
        mul_assoc c, ← h.e_commute k hm, ← mul_assoc c, ← hzc, mul_assoc, mul_assoc,
        h.e_commute k hm, sub_self]
    exact sub_eq_zero.1 (h.eq_zero_of_mul_e k
      (sub_mem (mul_mem (h.mono k hm) hc) (mul_mem hc (h.mono k hm))) h1)
  obtain ⟨l, rfl⟩ := hk c (mem_relativeCommutant_iff.2 ⟨hck, hcc⟩)
  refine ⟨l, sub_eq_zero.1 ?_⟩
  -- `z - l` commutes with `T (k + 1)` and is killed by `e (k + 1)`
  refine eq_zero_of_mul_e_one (h.restart k) (fun x hx => ?_) ?_
  · have hx2 : x ∈ T (k + 2) := h.mono (k + 1) hx
    rw [sub_mul, mul_sub, hz.2 x hx2, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  · rw [if_neg Nat.one_ne_zero, sub_mul, hzc, sub_self]

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- The centre of every level of the Jones tower of a subfactor consists of the scalars. -/
theorem exists_eq_smul_one_of_mem_relativeCommutant_self (hJ : IsJonesTower N M T e tr)
    (k : ℕ) : ∀ x ∈ relativeCommutant (T k) (T k), ∃ c : ℂ, x = c • (1 : B) := by
  induction k using Nat.twoStepInduction with
  | zero => exact exists_eq_smul_one_of_mem_relativeCommutant_zero hJ
  | one => exact exists_eq_smul_one_of_mem_relativeCommutant_one hJ
  | more k ih _ => exact exists_eq_smul_one_of_mem_relativeCommutant_add_two hJ.isAlgebraic ih

/-- In the Jones tower of a subfactor every element of the relative commutant `(T i)' ∩ T j`
with `j ≤ i` is a scalar. -/
theorem exists_eq_smul_one_of_mem_relativeCommutant (hJ : IsJonesTower N M T e tr) {i j : ℕ}
    (hji : j ≤ i) {x : B} (hx : x ∈ relativeCommutant (T i) (T j)) :
    ∃ c : ℂ, x = c • (1 : B) := by
  rw [mem_relativeCommutant_iff] at hx
  exact exists_eq_smul_one_of_mem_relativeCommutant_self hJ j x
    (mem_relativeCommutant_iff.2 ⟨hx.1, fun s hs => hx.2 s (hJ.isAlgebraic.mono_le hji hs)⟩)

end Tower

end Subfactor
