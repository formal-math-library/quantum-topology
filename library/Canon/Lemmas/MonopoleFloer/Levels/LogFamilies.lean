/-
Composition of families of complexes whose levels agree up to factors.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LogClose

/-!
# Families of complexes whose levels agree up to factors

The relation `AreLogClose` is symmetric and transitive.  If the factors are near one, then small
levels agree up to a small error.  A complex with bounded levels which is close to the complexes of
one family is close to those of the other, too, and the distance grows as the factor of the levels.

## Main results

* `MonopoleFloer.LevelComplex.AreLogClose.symm`, `MonopoleFloer.LevelComplex.AreLogClose.trans`.
* `MonopoleFloer.LevelComplex.AreLogClose.eventually_isClose`: small levels.
* `MonopoleFloer.LevelComplex.exists_forall_isClose_of_areLogClose`: complexes with bounded levels.
-/

open Filter Finsupp Topology

noncomputable section

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R] {D D' D'' : ℝ → ℝ → Set (LevelComplex N R)}
  {s s' η η' : ℝ} {K₀ K K' : LevelComplex N R} {S : Set ℤ}

/-- Complexes are close if the same number is added to all levels. -/
theorem IsClose.withLevel_add {f f' : ℝ → ℝ} {c : ℝ}
    (h : IsClose S c η (K.withLevel f) (K'.withLevel f')) (t : ℝ) :
    IsClose S (c + t) η (K.withLevel fun l => f l + t) (K'.withLevel fun l => f' l + t) := by
  have h1 (K : LevelComplex N R) (f : ℝ → ℝ) (k : ℤ) (a : ℝ) :
      (K.withLevel fun l => f l + t).chainsBelow k a = (K.withLevel f).chainsBelow k (a - t) := by
    simp only [chainsBelow, withLevel, le_sub_iff_add_le]
    rfl
  obtain ⟨F, G, H, H', hF, hG, hH, hH'⟩ := h
  refine ⟨F, G, H, H',
    ⟨hF.mem_chains, hF.map_differential, hF.map_action, fun {k} hk a ha x hx => ?_⟩,
    ⟨hG.mem_chains, hG.map_differential, hG.map_action, fun {k} hk a ha x hx => ?_⟩,
    ⟨hH.mem_chains, hH.sub_eq, fun {k} hk hk' a ha x hx => ?_⟩,
    ⟨hH'.mem_chains, hH'.sub_eq, fun {k} hk hk' a ha x hx => ?_⟩⟩
  · rw [h1] at hx ⊢
    exact add_sub_right_comm a η t ▸ hF.mem_chainsBelow hk (by linarith) hx
  · rw [h1] at hx ⊢
    exact add_sub_right_comm a η t ▸ hG.mem_chainsBelow hk (by linarith) hx
  · rw [h1] at hx ⊢
    exact add_sub_right_comm a (2 * η) t ▸ hH.mem_chainsBelow hk hk' (by linarith) hx
  · rw [h1] at hx ⊢
    exact add_sub_right_comm a (2 * η) t ▸ hH'.mem_chainsBelow hk hk' (by linarith) hx

/-- Complexes whose levels agree up to a factor near one are close, up to a bounded level. -/
theorem IsClose.of_log {B b c ζ : ℝ} (hs : |s| ≤ η) (hζ : 0 ≤ ζ)
    (hb : (b + B) * (Real.exp (2 * η) - 1) ≤ ζ) (hc : Real.log (b + B) + 3 * η ≤ c)
    (h : IsClose S c η (K.withLevel fun l => Real.log (l + B))
      (K'.withLevel fun l => Real.log (l + B) - s))
    (hK : ∀ k ∈ S, ∀ x, K.degree x = k → -B < K.level x k)
    (hK' : ∀ k ∈ S, ∀ x, K'.degree x = k → -B < K'.level x k) : IsClose S b ζ K K' := by
  have hη : 0 ≤ η := (abs_nonneg s).trans hs
  have hs' := abs_le.1 hs
  have h1 {a q : ℝ} (ha : a ≤ b) (hq : 0 ≤ q) (hq' : q ≤ 2 * η) :
      (a + B) * Real.exp q - B ≤ a + ζ := by
    have h2 := Real.one_le_exp hq
    have h3 := Real.exp_le_exp.2 hq'
    obtain h4 | h4 := le_or_gt (a + B) 0
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left h3 h4.le,
        mul_le_mul_of_nonneg_right (show a + B ≤ b + B by linarith)
          (show 0 ≤ Real.exp (2 * η) - 1 by linarith)]
  have h2 {a : ℝ} (ha : a ≤ b) (h : 0 < a + B) : Real.log (a + B) ≤ Real.log (b + B) :=
    Real.log_le_log h (by linarith)
  obtain ⟨F, G, H, H', hF, hG, hH, hH'⟩ := h
  refine ⟨F, G, H, H',
    ⟨hF.mem_chains, hF.map_differential, hF.map_action, fun {k} hk a ha x hx => ?_⟩,
    ⟨hG.mem_chains, hG.map_differential, hG.map_action, fun {k} hk a ha x hx => ?_⟩,
    ⟨hH.mem_chains, hH.sub_eq, fun {k} hk hk' a ha x hx => ?_⟩,
    ⟨hH'.mem_chains, hH'.sub_eq, fun {k} hk hk' a ha x hx => ?_⟩⟩
  · have ha' : a ≤ b := by linarith
    exact K'.chainsBelow_mono _ (h1 ha' (by linarith) (by linarith))
      (mem_chainsBelow_of_log (s := 0) (s' := s) (by simp) (fun _ => rfl) (hK k hk) (hK' k hk)
        (hF.mem_chainsBelow hk) rfl (fun h => by linarith [h2 ha' h]) hx)
  · have ha' : a ≤ b := by linarith
    exact K.chainsBelow_mono _ (h1 ha' (by linarith) (by linarith))
      (mem_chainsBelow_of_log (s := s) (s' := 0) (fun _ => rfl) (by simp) (hK' k hk) (hK k hk)
        (hG.mem_chainsBelow hk) rfl (fun h => by linarith [h2 ha' h]) hx)
  · have ha' : a ≤ b := by linarith
    exact K.chainsBelow_mono _ ((h1 ha' (by linarith) (by linarith)).trans (by linarith))
      (mem_chainsBelow_of_log (s := 0) (s' := 0) (by simp) (by simp) (hK k hk) (hK _ hk')
        (hH.mem_chainsBelow hk hk') rfl (fun h => by linarith [h2 ha' h]) hx)
  · have ha' : a ≤ b := by linarith
    exact K'.chainsBelow_mono _ ((h1 ha' (by linarith) (by linarith)).trans (by linarith))
      (mem_chainsBelow_of_log (s := s) (s' := s) (fun _ => rfl) (fun _ => rfl) (hK' k hk)
        (hK' _ hk') (hH'.mem_chainsBelow hk hk') rfl (fun h => by linarith [h2 ha' h]) hx)

theorem AreLogClose.symm (h : AreLogClose D D' s η) : AreLogClose D' D (-s) η :=
  fun S hS a B ε hB hε => (h S hS (a - s) B ε hB hε).mono fun r ⟨δ, hδ, h1⟩ =>
    ⟨δ, hδ, fun K hK K' hK' => by
      obtain ⟨h2, h3, h4⟩ := h1 K' hK' K hK
      exact ⟨h3, h2, by simpa using (h4.withLevel_add s).symm⟩⟩

theorem AreLogClose.trans (hη : 0 ≤ η) (hη' : 0 ≤ η') (h : AreLogClose D D' s η)
    (h' : AreLogClose D' D'' s' η') (hD' : ∀ᶠ r in atTop, ∀ δ > 0, (D' r δ).Nonempty)
    (hm : ∀ r, Monotone (D r)) (hm' : ∀ r, Monotone (D' r)) (hm'' : ∀ r, Monotone (D'' r)) :
    AreLogClose D D'' (s + s') (η + η') := by
  intro S hS a B ε hB hε
  filter_upwards [h S hS a B (ε / 2) hB (half_pos hε), h' S hS (a + s) B (ε / 2) hB (half_pos hε),
    hD'] with r ⟨δ₁, hδ₁, h1⟩ ⟨δ₂, hδ₂, h2⟩ h3
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun K hK K'' hK'' => ?_⟩
  obtain ⟨K', hK'⟩ := h3 _ (lt_min hδ₁ hδ₂)
  obtain ⟨h4, h5, h6⟩ := h1 K (hm r (min_le_left _ _) hK) K' (hm' r (min_le_left _ _) hK')
  obtain ⟨-, h7, h8⟩ := h2 K' (hm' r (min_le_right _ _) hK') K'' (hm'' r (min_le_right _ _) hK'')
  refine ⟨h4, h7, ?_⟩
  have h9 : IsClose S a (η' + ε / 2) (K'.withLevel fun l => Real.log (l + B) - s)
      (K''.withLevel fun l => Real.log (l + B) - (s + s')) := by
    simpa [← sub_eq_add_neg, sub_sub, add_comm s] using h8.withLevel_add (-s)
  convert h6.trans (by positivity) (by positivity) h9 using 1
  ring

/-- **Small levels** are close if the factors are near one. -/
theorem AreLogClose.eventually_isClose (h : AreLogClose D D' s η) (hs : |s| ≤ η) (hS : S.Finite)
    {b ζ : ℝ} (hζ : 0 < ζ) (hb : (b + 2) * (Real.exp (2 * η) - 1) < ζ) :
    ∀ᶠ r in atTop, ∃ δ > 0, ∀ K ∈ D r δ, ∀ K' ∈ D' r δ, IsClose S b ζ K K' := by
  obtain ⟨ε, hε, h1⟩ : ∃ ε > 0, (b + 2) * (Real.exp (2 * (η + ε)) - 1) ≤ ζ := by
    have h1 : Tendsto (fun ε => (b + 2) * (Real.exp (2 * (η + ε)) - 1)) (𝓝[>] 0)
        (𝓝 ((b + 2) * (Real.exp (2 * (η + 0)) - 1))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    rw [add_zero] at h1
    exact ((h1.eventually_le_const hb).and self_mem_nhdsWithin).exists.imp fun ε h => ⟨h.2, h.1⟩
  refine (h S hS (Real.log (b + 2) + 3 * (η + ε)) 2 ε le_rfl hε).mono fun r ⟨δ, hδ, h2⟩ =>
    ⟨δ, hδ, fun K hK K' hK' => ?_⟩
  obtain ⟨h3, h4, h5⟩ := h2 K hK K' hK'
  exact h5.of_log (hs.trans (by linarith)) hζ.le h1 le_rfl
    (fun k hk x hx => by linarith [h3 k hk x hx]) fun k hk x hx => by linarith [h4 k hk x hx]

/-- **Complexes close to one with bounded levels**: the distance grows as the factor of the
levels. -/
theorem exists_forall_isClose_of_areLogClose (hS : S.Finite) {V : ℝ}
    (hV : ∀ k ∈ S, ∀ x, K₀.degree x = k → |K₀.level x k| ≤ V)
    (hD : ∀ᶠ r in atTop, ∀ δ > 0, (D r δ).Nonempty) (hm : ∀ r, Monotone (D r))
    (hK₀ : ∀ V', ∃ η₀ ≥ 0, ∀ᶠ r in atTop, ∃ δ > 0, ∀ K ∈ D r δ, IsClose S (V' + 2 * η₀) η₀ K₀ K) :
    ∃ C, ∀ (D' : ℝ → ℝ → Set (LevelComplex N R)) (s η : ℝ), (∀ r, Monotone (D' r)) → |s| ≤ η →
      η ≤ s + 1 → AreLogClose D D' s η → ∃ ζ ≥ 0, ζ ≤ C * Real.exp (2 * η) ∧ ∀ᶠ r in atTop,
        ∃ δ > 0, ∀ K' ∈ D' r δ, IsClose S (V + 2 * ζ) ζ K₀ K' := by
  set B := |V| + 2
  have hB : 0 < V + B := by linarith [neg_abs_le V]
  obtain ⟨η₀, hη₀, h₀⟩ := hK₀ ((V + B) * Real.exp 2 - B)
  refine ⟨(V + 2 * η₀ + B) * Real.exp 2, fun D' s η hm' hs hη h => ?_⟩
  have he : 1 ≤ Real.exp (2 * (η + 1)) :=
    Real.one_le_exp (by linarith [(abs_nonneg s).trans hs])
  refine ⟨(V + 2 * η₀ + B) * Real.exp (2 * (η + 1)) - (V + B), by nlinarith, ?_, ?_⟩
  · rw [mul_add 2 η, add_comm (2 * η), Real.exp_add, mul_one, mul_assoc]
    linarith
  filter_upwards [h₀, hD, h S hS (Real.log ((V + B) * Real.exp 2 - B + 2 * η₀ + B) + 4 * (η + 1))
    B 1 (by simp [B]) one_pos] with r ⟨δ₁, hδ₁, h1⟩ h2 ⟨δ₂, hδ₂, h3⟩
  refine ⟨δ₂, hδ₂, fun K' hK' => ?_⟩
  obtain ⟨K, hK⟩ := h2 _ (lt_min hδ₁ hδ₂)
  obtain ⟨h4, h5, h6⟩ := h3 K (hm r (min_le_right _ _) hK) K' hK'
  have h7 := Real.add_one_le_exp 2
  exact IsClose.trans_of_log hη₀ (hs.trans (by linarith)) (by nlinarith)
    (by
      rw [sub_add_cancel]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hB.le) le_rfl
    (h1 K (hm r (min_le_left _ _) hK)) h6
    (fun k hk x hx => by
      have h8 := abs_le.1 (hV k hk x hx)
      exact ⟨by linarith [le_abs_self V], h8.2⟩)
    (fun k hk x hx => by linarith [h4 k hk x hx, abs_nonneg V])
    fun k hk x hx => by linarith [h5 k hk x hx, abs_nonneg V]

end MonopoleFloer.LevelComplex
