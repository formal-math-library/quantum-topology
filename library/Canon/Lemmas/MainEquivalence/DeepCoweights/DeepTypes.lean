import Canon.Lemmas.MainEquivalence.DeepCoweights.GrowingVectors
import Canon.Lemmas.MainEquivalence.Reduced.HighestWeights
import Canon.MainEquivalence.DeepTypes

/-!
# Types of bundles that become deep in one direction

## Main results

* `HopfAlgebra.CellDatum.DeepTypes.nonempty`: such types exist.
* `HopfAlgebra.CellDatum.DeepTypes.type_sub_le`: the steps from one type to the next.
* `HopfAlgebra.CellDatum.DeepTypes.eventually_le_sum_bound`: the bundles below the strata have deep
  bounds, too.
-/

universe u

open Filter MainEquivalence

namespace HopfAlgebra.CellDatum.DeepTypes

variable {k H : Type u} {ι Λ Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {b : D.P.Base} {n : b.support → ℕ}
  {V : ∀ i : b.support, D.FundamentalRep b i (n i)} {q μ : Λ →+ ℤ} {j₀ : b.support}

/-- **Deep types exist** if the coweight is negative at one simple root and vanishes at the
others. -/
theorem nonempty [Finite ι] (V : ∀ i : b.support, D.FundamentalRep b i (n i)) (q : Λ →+ ℤ)
    (h₀ : μ (D.P.root j₀) < 0) (h : ∀ j : b.support, j ≠ j₀ → μ (D.P.root j) = 0) :
    Nonempty (DeepTypes V q μ j₀) := by
  have hμ (i : b.support) : ∑ j, weightMatrix V i j * ((-μ ((V j).weight 0) : ℤ) : ℚ) =
      -μ (D.P.root i) := by
    rw [eq_sum_weightMatrix V, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  obtain ⟨g, hg, hg₀, hgj, hN, hB⟩ := exists_deep_growth (A := weightMatrix V)
    (fun i j h ↦ weightMatrix_nonpos V h) (fun v h ↦ nonneg_of_weightMatrix V h)
    (w := fun i ↦ -μ ((V i).weight 0)) (j₀ := j₀) (by rw [hμ]; exact_mod_cast neg_pos.2 h₀)
    (fun i hi ↦ by rw [hμ, h i hi]; simp) fun i ↦ q ((V i).weight 0)
  exact ⟨⟨g, hg, fun m ↦ hg₀ m, hgj, hB, fun N ↦ (hN N).mono fun m hm i ↦ by
    simpa only [mul_neg, ← sub_eq_add_neg] using hm i⟩⟩

variable (θ : DeepTypes V q μ j₀) (m : ℕ)

theorem type_self : θ.type m j₀ = q ((V j₀).weight 0) - m * μ ((V j₀).weight 0) := by
  simp [type, θ.room_self]

theorem le_type (i : b.support) : q ((V i).weight 0) - m * μ ((V i).weight 0) ≤ θ.type m i :=
  le_add_of_nonneg_right (θ.room_nonneg m i)

/-- **The steps from one type to the next** are at least those of the coweight. -/
theorem type_sub_le (i : b.support) : θ.type m i - μ ((V i).weight 0) ≤ θ.type (m + 1) i := by
  have := θ.monotone_room m.le_succ i
  simp only [type]
  push_cast
  linarith

theorem bound_self : θ.bound m j₀ = θ.type m j₀ - 1 := by
  simp [bound]

theorem bound_of_ne {i : b.support} (hi : i ≠ j₀) : θ.bound m i = θ.type m i := by
  simp [bound, hi]

theorem bound_le_type (i : b.support) : θ.bound m i ≤ θ.type m i :=
  sub_le_self _ (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) i)

/-- **The bundles below the strata** have deep bounds, too. -/
theorem eventually_le_sum_bound (N : ℚ) :
    ∀ᶠ m in atTop, ∀ i, N ≤ ∑ j, weightMatrix V i j * θ.bound m j := by
  refine (θ.eventually_le_sum (N + ∑ i, |weightMatrix V i j₀|)).mono fun m hm i ↦ ?_
  have h : ∑ j, weightMatrix V i j * θ.bound m j =
      ∑ j, weightMatrix V i j * θ.type m j - weightMatrix V i j₀ := by
    classical
    rw [eq_sub_iff_add_eq, ← Finset.sum_erase_add _ _ (Finset.mem_univ j₀),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ j₀), bound_self, add_assoc]
    congr 1
    · exact Finset.sum_congr rfl fun j hj ↦ by rw [θ.bound_of_ne m (Finset.ne_of_mem_erase hj)]
    · push_cast
      ring
  rw [h]
  have h₁ := (le_abs_self _).trans
    (Finset.single_le_sum (fun i _ ↦ abs_nonneg (weightMatrix V i j₀)) (Finset.mem_univ i))
  have h₂ : _ ≤ ∑ j, weightMatrix V i j * (θ.type m j : ℚ) := hm i
  linarith

end HopfAlgebra.CellDatum.DeepTypes
