/-
The homology of a matrix that describes complexes near those of given data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Close
import Canon.Lemmas.MonopoleFloer.Levels.Coefficients
import Canon.Lemmas.MonopoleFloer.Levels.Twist

/-!
# Complexes near those of given data

For each number `j` we change the data so little that the levels up to `j` change by less than
`1 / (j + 1)`.  If some complexes of the new data have a given matrix up to a level of at least `j`,
over some ring, then the matrix has the homology of the first complexes over this ring.

## Main result

* `MonopoleFloer.LevelComplex.nonempty_matrixHomology_equiv_of_isClose`
-/

open Filter Set Topology

noncomputable section

namespace MonopoleFloer.LevelComplex

variable {R R' : Type*} [CommRing R] [Fact (∀ u : Rˣ, u * u = 1)] [CommRing R'] [Nontrivial R']
  [Fact (∀ u : R'ˣ, u * u = 1)] {G : Type} {A : G → ℝ} {n : G → G → R'} {N : ℕ} {s : ZMod N → Rˣ}

/-- **The homology of a matrix that describes nearby complexes**, up to the signs of the degrees.
The complexes `D₀ r δ`, `r` large and `δ` small, are close to `K₀`.  The complexes `D j r δ` are
close to them up to the level `j`, and over the ring `R'` some of them have the matrix `n` up to the
level `a j`. -/
theorem nonempty_matrixHomology_equiv_of_isClose (φ : R →+* R') (hA : ∀ b, {m | A m ≤ b}.Finite)
    (hn : ∀ p m, n p m ≠ 0 → A m < A p) (hs : Function.Periodic s 2) {K₀ : LevelComplex N R}
    (hK₀ : ∀ S : Set ℤ, S.Finite → ∃ V, ∀ k ∈ S, K₀.chains k ≤ K₀.chainsBelow k V)
    {D₀ : ℝ → ℝ → Set (LevelComplex N R)} (hD₀ : ∀ᶠ r in atTop, ∀ δ > 0, (D₀ r δ).Nonempty)
    (hmono₀ : ∀ r, Monotone (D₀ r))
    (hclose₀ : ∀ S : Set ℤ, S.Finite → ∀ V, ∃ η ≥ 0, ∀ᶠ r in atTop, ∃ δ > 0, ∀ K ∈ D₀ r δ,
      IsClose S (V + 2 * η) η K₀ K)
    {D : ℕ → ℝ → ℝ → Set (LevelComplex N R)} (hmono : ∀ j r, Monotone (D j r))
    (hclose : ∀ j : ℕ, ∀ S : Set ℤ, S.Finite → ∀ᶠ r in atTop, ∃ δ > 0, ∀ K ∈ D₀ r δ,
      ∀ K' ∈ D j r δ, IsClose S j (1 / (j + 1)) K K')
    {a : ℕ → ℝ} (ha : ∀ j, j ≤ a j)
    (h : ∀ j, ∃ d : G → ZMod N, ∀ S : Set ℤ, S.Finite → ∀ η > 0, ∀ᶠ r in atTop, ∀ δ > 0,
      ∃ K ∈ D j r δ, ∃ w ε,
        IsCounterpart A n d S (a j) η ((K.twist hs).map φ).withoutAction w ε) :
    matrixEndomorphism n ∘ₗ matrixEndomorphism n = 0 ∧
      Nonempty (matrixHomology n ≃ₗ[R'] ((K₀.twist hs).map φ).totalHomology) := by
  have hcl (j : ℕ) (S : Set ℤ) (hS : S.Finite) : ∀ᶠ r in atTop, ∃ δ₀ > 0, ∀ δ ≤ δ₀, ∀ K ∈ D₀ r δ,
      ∀ K' ∈ D j r δ, IsClose S j (1 / (j + 1)) K K' := by
    filter_upwards [hclose j S hS] with r ⟨δ₀, hδ₀, h⟩
    exact ⟨δ₀, hδ₀, fun δ hδ K hK K' hK' => h K (hmono₀ _ hδ hK) K' (hmono _ _ hδ hK')⟩
  have := φ.domain_nontrivial
  refine nonempty_matrixHomology_equiv hA hn (K₀ := ((K₀.twist hs).map φ).withoutAction)
    (fun S hS => (hK₀ S hS).imp fun V hV k hk => Finsupp.supported_mono
      fun (x : K₀.Generator) hx => hV k hk (Finsupp.single_mem_supported R 1 hx) (by simp))
    (D := fun j r δ => (fun K => ((K.twist hs).map φ).withoutAction) '' D j r δ)
    (fun j r δ δ' h => image_mono (hmono _ _ h)) (fun S hS V => ?_) (fun c η hη => ?_)
    (tendsto_atTop_mono ha tendsto_natCast_atTop_atTop) fun j => ?_
  · obtain ⟨η, hη, h⟩ := hclose₀ S hS (V + 2)
    refine ⟨η + 1, add_nonneg hη zero_le_one, ?_⟩
    filter_upwards [eventually_ge_atTop ⌈V + 2 * (η + 1)⌉₊] with j hj
    filter_upwards [h, hcl j S hS, hD₀] with r ⟨δ₁, hδ₁, h1⟩ ⟨δ₂, hδ₂, h2⟩ h3
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    rintro _ ⟨K', hK', rfl⟩
    obtain ⟨K, hK⟩ := h3 _ (lt_min hδ₁ hδ₂)
    have h6 : (1 : ℝ) / (j + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
    exact (((((h1 K (hmono₀ _ (min_le_left _ _) hK)).mono subset_rfl (by linarith) le_rfl).trans hη
      (by positivity) ((h2 _ (min_le_right _ _) K hK K' hK').mono subset_rfl (Nat.ceil_le.1 hj)
        le_rfl)).mono subset_rfl le_rfl (add_le_add le_rfl h6)).twist hs).map
  · obtain ⟨j₀, h0⟩ := exists_nat_one_div_lt (half_pos hη)
    have h6 {i : ℕ} (hi : max j₀ ⌈c⌉₊ ≤ i) : c ≤ i ∧ (1 : ℝ) / (i + 1) ≤ η / 2 :=
      ⟨Nat.ceil_le.1 (le_of_max_le_right hi), (one_div_le_one_div_of_le (by positivity)
        (by simpa using le_of_max_le_left hi)).trans h0.le⟩
    refine ⟨max j₀ ⌈c⌉₊, fun j hj j' hj' S hS => ?_⟩
    filter_upwards [hcl j S hS, hcl j' S hS, hD₀] with r ⟨δ₁, hδ₁, h1⟩ ⟨δ₂, hδ₂, h2⟩ h3
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    rintro _ ⟨K, hK, rfl⟩ _ ⟨K', hK', rfl⟩
    obtain ⟨K₁, hK₁⟩ := h3 _ (lt_min hδ₁ hδ₂)
    exact (((((h1 _ (min_le_left _ _) K₁ hK₁ K hK).symm.mono subset_rfl (h6 hj).1 (h6 hj).2).trans
      (half_pos hη).le (half_pos hη).le ((h2 _ (min_le_right _ _) K₁ hK₁ K' hK').mono subset_rfl
        (h6 hj').1 (h6 hj').2)).mono subset_rfl le_rfl (by linarith)).twist hs).map
  · obtain ⟨d, hd⟩ := h j
    refine ⟨d, fun S hS η hη => ?_⟩
    filter_upwards [hd S hS η hη] with r h δ hδ
    obtain ⟨K, hK, h⟩ := h δ hδ
    exact ⟨_, ⟨K, hK, rfl⟩, h⟩

end MonopoleFloer.LevelComplex
