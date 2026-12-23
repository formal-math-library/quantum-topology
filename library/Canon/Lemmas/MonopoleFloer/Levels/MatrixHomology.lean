/-
The homology of a matrix that belongs to complexes of all levels.
-/
import Canon.Lemmas.MonopoleFloer.Levels.AllDegrees
import Canon.Lemmas.MonopoleFloer.Levels.DegreeLimit
import Canon.Lemmas.MonopoleFloer.Levels.Limit
import Canon.Lemmas.MonopoleFloer.Levels.MatrixComplex
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The homology of a matrix that belongs to complexes of all levels

For a sequence of data some complexes of large perturbations have the matrix of the generators up to
levels that tend to infinity. They are close to one complex, and close to each other for late data.
Then the matrix has the homology of this complex.

## Main results

* `MonopoleFloer.LevelComplex.nonempty_matrixHomology_equiv`
-/

open Filter Finsupp Topology

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R] {G : Type} {A : G → ℝ} {n : G → G → R}

/-- The part of bounded action. -/
theorem IsCounterpart.restrict {d d' : G → ZMod N} {S : Set ℤ} {a a' η : ℝ} {K : LevelComplex N R}
    {w : G → K.Generator} {ε : G → Rˣ} (h : IsCounterpart A n d S a η K w ε)
    (hn : ∀ p m, n p m ≠ 0 → A m < A p) (ha : a' ≤ a) (hd : ∀ m, A m ≤ a' → d m = d' m) :
    IsCounterpart A n d' S a' η K w ε where
  injOn := h.injOn.mono fun _ hm => le_trans hm ha
  degree_eq {m} hm := (h.degree_eq (hm.trans ha)).trans (hd m hm)
  abs_level_sub_le {m} hm k hk hdm := h.abs_level_sub_le (hm.trans ha) hk ((hd m hm).trans hdm)
  exists_eq {k} hk x hx hx' := by
    obtain ⟨m, -, rfl, h1⟩ := h.exists_abs_le hk hx (by linarith)
    exact ⟨m, by linarith [(abs_le.1 h1).1], rfl⟩
  differential_apply hp hm := h.differential_apply (hp.trans ha) (hm.trans ha)
  differential_eq_zero {p} hp x hx := by
    by_cases hx' : ∃ m, A m ≤ a ∧ w m = x
    · obtain ⟨m, hm, rfl⟩ := hx'
      rw [h.differential_apply (hp.trans ha) hm, not_not.1 fun h0 => hx m ((hn p m h0).le.trans hp)
        rfl, mul_zero]
    · push Not at hx'
      exact h.differential_eq_zero (hp.trans ha) hx'

/-- The other actions keep a distance from a given number. -/
theorem exists_gap (hA : ∀ b, {m | A m ≤ b}.Finite) (b : ℝ) :
    ∃ ρ > 0, ∀ m, A m ≠ b → ρ < |A m - b| := by
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ m ∈ {m | A m ≤ b + 1 ∧ A m ≠ b}, ρ < |A m - b| :=
    (eventually_all_finite ((hA (b + 1)).subset fun m hm => hm.1)).2 fun m hm =>
      nhdsWithin_le_nhds (Iio_mem_nhds (abs_pos.2 (sub_ne_zero.2 hm.2)))
  have h2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  obtain ⟨ρ, ⟨h1, h2⟩, h3⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  refine ⟨ρ, h3, fun m hm => ?_⟩
  by_cases hmb : A m ≤ b + 1
  · exact h1 m ⟨hmb, hm⟩
  · exact h2.trans (lt_abs.2 (.inl (by linarith)))

/-- Close complexes are close without their actions. -/
theorem IsClose.withoutAction {S : Set ℤ} {c η : ℝ} {K K' : LevelComplex N R}
    (h : IsClose S c η K K') : IsClose S c η K.withoutAction K'.withoutAction := by
  obtain ⟨F, F', H, H', hF, hF', hH, hH'⟩ := h
  have h0 {K K' : LevelComplex N R} {F : (K.Generator →₀ R) →ₗ[R] (K'.Generator →₀ R)}
      (hF : IsChainMap K K' S c η F) : IsChainMap K.withoutAction K'.withoutAction S c η F :=
    ⟨hF.mem_chains, hF.map_differential, fun _ _ _ _ _ => ⟨0, zero_mem _, by
      change F 0 - 0 = K'.differential 0
      rw [map_zero, map_zero, sub_zero]⟩, hF.mem_chainsBelow⟩
  exact ⟨F, F', H, H', h0 hF, h0 hF', ⟨hH.mem_chains, hH.sub_eq, hH.mem_chainsBelow⟩,
    ⟨hH'.mem_chains, hH'.sub_eq, hH'.mem_chainsBelow⟩⟩

/-- **The homology of a matrix that belongs to complexes of all levels.**  For each `j` some of the
complexes `D j r δ`, `r` large and `δ` small, have the matrix `n` up to the level `a j`; all are
close to the complex `K₀`, and close to each other for large `j`. -/
theorem nonempty_matrixHomology_equiv [Nontrivial R] [Fact (∀ u : Rˣ, u * u = 1)]
    (hA : ∀ b, {m | A m ≤ b}.Finite) (hn : ∀ p m, n p m ≠ 0 → A m < A p) {K₀ : LevelComplex N R}
    (hK₀ : ∀ S : Set ℤ, S.Finite → ∃ V, ∀ k ∈ S, K₀.chains k ≤ K₀.chainsBelow k V)
    {D : ℕ → ℝ → ℝ → Set (LevelComplex N R)}
    (hmono : ∀ j r, Monotone (D j r))
    (hclose : ∀ S : Set ℤ, S.Finite → ∀ V : ℝ, ∃ η ≥ 0, ∀ᶠ j in atTop, ∀ᶠ r in atTop, ∃ δ > 0,
      ∀ K ∈ D j r δ, IsClose S (V + 2 * η) η K₀ K)
    (hsmall : ∀ c, ∀ η > 0, ∃ j₀, ∀ j ≥ j₀, ∀ j' ≥ j₀, ∀ S : Set ℤ, S.Finite → ∀ᶠ r in atTop,
      ∃ δ > 0, ∀ K ∈ D j r δ, ∀ K' ∈ D j' r δ, IsClose S c η K K')
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (h : ∀ j, ∃ d : G → ZMod N, ∀ S : Set ℤ, S.Finite → ∀ η > 0, ∀ᶠ r in atTop, ∀ δ > 0,
      ∃ K ∈ D j r δ, ∃ w ε, IsCounterpart A n d S (a j) η K w ε) :
    matrixEndomorphism n ∘ₗ matrixEndomorphism n = 0 ∧
      Nonempty (matrixHomology n ≃ₗ[R] K₀.totalHomology) := by
  choose d hd using h
  have small {j r} {P : LevelComplex N R → Prop} (h : ∃ δ > 0, ∀ K ∈ D j r δ, P K) :
      ∀ᶠ δ in 𝓝[>] 0, ∀ K ∈ D j r δ, P K := by
    obtain ⟨δ, hδ, h⟩ := h
    exact mem_of_superset (Ioc_mem_nhdsGT hδ) fun δ' h' K hK => h K (hmono j r h'.2 hK)
  -- the degrees
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : G → ZMod N, ∀ b, ∃ᶠ j in atTop, ∀ m, A m ≤ b → d j m = d₀ m := by
    refine exists_forall_frequently_eq hA fun b => ?_
    obtain ⟨ρ, hρ, hb⟩ := exists_gap hA b
    obtain ⟨j₁, h₁⟩ := hsmall (b + ρ) (ρ / 7) (by linarith)
    obtain ⟨j₂, h₂⟩ := (tendsto_atTop.1 ha (b + ρ)).exists_forall_of_atTop
    refine ⟨max j₁ j₂, fun j hj j' hj' k => ?_⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective k
    have hS : ({k - 1, k, k + 1} : Set ℤ).Finite := Set.toFinite _
    obtain ⟨r, ⟨δ, hδ, h₃⟩, h₄, h₅⟩ :=
      ((h₁ j (le_of_max_le_left hj) j' (le_of_max_le_left hj') _ hS).and
        ((hd j _ hS (ρ / 7) (by linarith)).and (hd j' _ hS (ρ / 7) (by linarith)))).exists
    obtain ⟨K, hK, w, ε, h₈⟩ := h₄ δ hδ
    obtain ⟨K', hK', w', ε', h₉⟩ := h₅ δ hδ
    exact (h₈.restrict hn (h₂ j (le_of_max_le_right hj)) fun _ _ => rfl).ncard_eq hA hn hn
      (by linarith) (by linarith) hb le_rfl le_rfl (by simp) (by simp) (by simp)
      (h₉.restrict hn (h₂ j' (le_of_max_le_right hj')) fun _ _ => rfl)
      (h₃ K hK K' hK')
  have hc (b : ℝ) : ∃ a ≥ b, ∃ S η, ∃ K : LevelComplex N R, ∃ w ε,
      IsCounterpart A n d₀ S a η K w ε := by
    obtain ⟨j, hj, hja⟩ := ((hd₀ b).and_eventually (tendsto_atTop.1 ha b)).exists
    obtain ⟨r, hr⟩ := (hd j ∅ Set.finite_empty 1 one_pos).exists
    obtain ⟨K, -, w, ε, h⟩ := hr 1 one_pos
    exact ⟨b, le_rfl, ∅, 1, K, w, ε, h.restrict hn hja hj⟩
  refine ⟨IsCounterpart.matrixEndomorphism_comp_self hA hn fun b =>
    (hc b).imp fun a ha => ⟨ha.1, d₀, ha.2⟩, ?_⟩
  obtain ⟨C, ⟨e⟩, hC, hJ⟩ := IsCounterpart.exists_isCorrespondence hA hn hc
  obtain ⟨e'⟩ : Nonempty (C.totalHomology ≃ₗ[R] K₀.withoutAction.totalHomology) := by
    refine nonempty_totalHomology_equiv fun k => ?_
    have hS : ({k - 1, k, k + 1} : Set ℤ).Finite := Set.toFinite _
    choose η hη hcl using hclose _ hS
    have hK (i : ℕ) : ∃ K : LevelComplex N R,
        (∃ w ε, IsCounterpart A n d₀ {k - 1, k, k + 1} i 1 K w ε) ∧
          ∀ V ∈ Set.Iic i, IsClose {k - 1, k, k + 1} (V + 2 * η V) (η V) K₀ K := by
      obtain ⟨j, hj, hja, h₁⟩ := ((hd₀ i).and_eventually ((tendsto_atTop.1 ha i).and
        ((eventually_all_finite (Set.finite_Iic i)).2 fun V _ => hcl V))).exists
      obtain ⟨r, h₂, h₃⟩ := ((hd j _ hS 1 one_pos).and
        ((eventually_all_finite (Set.finite_Iic i)).2 h₁)).exists
      obtain ⟨δ, h₄, hδ⟩ := (((eventually_all_finite (Set.finite_Iic i)).2
        fun V hV => small (h₃ V hV)).and self_mem_nhdsWithin).exists
      obtain ⟨K, hK, w, ε, h⟩ := h₂ δ hδ
      exact ⟨K, ⟨w, ε, h.restrict hn hja hj⟩, fun V hV => h₄ V hV K hK⟩
    choose K hK₁ hK₂ using hK
    obtain ⟨a₁, h₁⟩ := exists_isHomologyEquiv (K₀ := K₀.withoutAction)
      (K := fun i => (K i).withoutAction) (hK₀ _ hS)
      (fun V => ⟨η ⌈V⌉₊, hη _, (eventually_ge_atTop ⌈V⌉₊).mono fun i hi =>
        ((hK₂ i _ hi).mono subset_rfl (by linarith [Nat.le_ceil V]) le_rfl).withoutAction⟩) hC
      fun b => (eventually_ge_atTop ⌈b⌉₊).mono fun i hi => by
        obtain ⟨w, ε, h⟩ := hK₁ i
        exact hJ _ b 1 (K i) w ε le_rfl (h.restrict hn (Nat.ceil_le.1 hi) fun _ _ => rfl)
    obtain ⟨T, hT⟩ := h₁ a₁
    exact hT.nonempty_homology_equiv le_rfl
  exact ⟨e.trans e'⟩

end MonopoleFloer.LevelComplex
