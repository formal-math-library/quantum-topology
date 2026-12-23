/-
The homology of a complex with bounded levels which lies in complexes whose distance grows.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Limit

/-!
# Subcomplexes of complexes whose distance grows

Let `K₀` and `C` be complexes with bounded levels, and let the part of `C` below the level `a n` be
a part of the complex `K n`.  If the distance of `K n` from `K₀` grows less than `a n`, then `C` and
`K₀` have the same homology.

## Main results

* `MonopoleFloer.LevelComplex.exists_isHomologyEquiv_of_eventually`: the homology of `C`.
-/

open Filter

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R] {K₀ : LevelComplex N R} {S : Set ℤ}

/-- **From subcomplexes to the whole complex**, for complexes `K n` whose distance from `K₀` grows,
but less than the levels up to which `C` is a part of `K n`.  The complex `C` has bounded levels. -/
theorem exists_isHomologyEquiv_of_eventually {C : LevelComplex N R} {K : ℕ → LevelComplex N R}
    {a : ℕ → ℝ} (hbdd : ∃ V, ∀ k ∈ S, K₀.chains k ≤ K₀.chainsBelow k V)
    (hbdd' : ∃ V, ∀ k ∈ S, C.chains k ≤ C.chainsBelow k V)
    (hclose : ∀ V : ℝ, ∀ᶠ n in atTop, ∃ η ≥ 0, V + 2 * η ≤ a n ∧ IsClose S (V + 2 * η) η K₀ (K n))
    (hC : ∀ (k : ℤ) b, ∀ x ∈ C.chainsBelow k b, C.differential x ∈ C.chainsBelow (k - 1) b)
    (hJ : ∀ᶠ n in atTop, ∃ J, IsCorrespondence C (K n) S (a n) J) :
    ∃ a₁, ∀ b, ∃ T, IsHomologyEquiv C K₀ S a₁ b T := by
  obtain ⟨V₀, hV₀⟩ := hbdd
  obtain ⟨V₁, hV₁⟩ := hbdd'
  refine ⟨V₁, fun b => ?_⟩
  set V := max V₀ (V₁ + 1)
  have hV : V₁ + 1 ≤ V := le_max_right _ _
  obtain ⟨n, ⟨η, hη, ha, hcl⟩, ⟨η', hη', hb, -⟩, J, hJ⟩ :=
    ((hclose (V + 1)).and ((hclose b).and hJ)).exists
  refine (hJ.exists_isHomologyEquiv hη (hcl.mono subset_rfl (by linarith) le_rfl)
    (fun k hk => (hV₀ k hk).trans (K₀.chainsBelow_mono k (le_max_left _ _))) hC (by linarith) hV
    (fun k hk _ _ x hx => ⟨0, zero_mem _, by simpa using hV₁ k hk hx.2⟩)
    fun k hk _ hk'' x hx h => ?_).imp fun T hT => hT.mono (by linarith)
  obtain ⟨y, hy, rfl⟩ := exists_mem_chains_of_mem_range (C.chainsBelow_le _ _ hx) h
  exact ⟨y, C.chainsBelow_mono _ (by linarith) (hV₁ _ hk'' hy), rfl⟩

end MonopoleFloer.LevelComplex
