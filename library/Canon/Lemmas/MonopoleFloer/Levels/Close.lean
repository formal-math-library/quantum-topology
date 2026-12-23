/-
Closeness of complexes with levels: composition, levels near few values.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Basic

/-!
# Close complexes with levels

Closeness of complexes is transitive.  If the levels of two complexes lie near few values, then maps
which raise levels by less than the gaps of these values raise them by the distances from the values
only.

## Main results

* `MonopoleFloer.LevelComplex.IsClose.trans`: closeness is transitive.
* `MonopoleFloer.LevelComplex.IsClose.of_abs_level_sub_le`: a bounded change of the levels.
* `MonopoleFloer.LevelComplex.IsClose.of_level_le`: complexes with bounded levels.
* `MonopoleFloer.LevelComplex.IsClose.of_values`: levels near few values.
-/

open Finsupp

noncomputable section

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R] {K K' K'' : LevelComplex N R} {S : Set ℤ} {c η η' : ℝ}

/-- A chain map maps cycles to cycles. -/
theorem IsChainMap.mem_cycles {F} (h : IsChainMap K K' S c η F) {k : ℤ} (hk : k ∈ S)
    (hk' : k - 1 ∈ S) {x} (hx : x ∈ K.cycles k) : F x ∈ K'.cycles k := by
  refine ⟨?_, h.mem_chains hk hx.2⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← h.map_differential hk hk' hx.2,
    LinearMap.mem_ker.1 hx.1, map_zero]

/-- Composition of maps that raise levels by bounded amounts. -/
theorem IsChainMap.comp {F F'} (hη' : 0 ≤ η') (h : IsChainMap K K' S c η F)
    (h' : IsChainMap K' K'' S c η' F') : IsChainMap K K'' S c (η + η') (F' ∘ₗ F) where
  mem_chains hk _ hx := h'.mem_chains hk (h.mem_chains hk hx)
  map_differential hk hk' _ hx := by
    rw [LinearMap.comp_apply, h.map_differential hk hk' hx,
      h'.map_differential hk hk' (h.mem_chains hk hx), LinearMap.comp_apply]
  map_action {k} hk hk' hk'' x hx := by
    obtain ⟨y, hy, h1⟩ := h.map_action hk hk' hk'' hx
    obtain ⟨y', hy', h2⟩ := h'.map_action hk hk' hk'' (h.mem_cycles hk hk' hx)
    refine ⟨F' y + y', add_mem (h'.mem_chains hk' hy) hy', ?_⟩
    rw [map_add, ← h2, ← h'.map_differential hk' (by rwa [sub_sub, one_add_one_eq_two]) hy, ← h1,
      map_sub, sub_add_sub_cancel, LinearMap.comp_apply, LinearMap.comp_apply]
  mem_chainsBelow hk _ ha _ hx := by
    rw [← add_assoc]
    exact h'.mem_chainsBelow hk (by linarith) (h.mem_chainsBelow hk (by linarith) hx)

/-- The homotopy of a composition of homotopy equivalences. -/
theorem IsHomotopy.comp {F G H H'} {F' : (K'.Generator →₀ R) →ₗ[R] (K''.Generator →₀ R)}
    {G' : (K''.Generator →₀ R) →ₗ[R] (K'.Generator →₀ R)} (hH : IsHomotopy K S c (2 * η) (G ∘ₗ F) H)
    (hη : 0 ≤ η) (hη' : 0 ≤ η') (hF : IsChainMap K K' S c η F) (hG : IsChainMap K' K S c η G)
    (hH' : IsHomotopy K' S c (2 * η') (G' ∘ₗ F') H') :
    IsHomotopy K S c (2 * (η + η')) ((G ∘ₗ G') ∘ₗ F' ∘ₗ F) (H + G ∘ₗ H' ∘ₗ F) where
  mem_chains hk hk' _ hx := add_mem (hH.mem_chains hk hk' hx)
    (hG.mem_chains hk' (hH'.mem_chains hk hk' (hF.mem_chains hk hx)))
  sub_eq {k} hk hk' hk'' x hx := by
    have h1 := hH.sub_eq hk hk' hk'' hx
    have h2 := congrArg G (hH'.sub_eq hk hk' hk'' (hF.mem_chains hk hx))
    have h3 := hG.map_differential hk'' (by simpa using hk)
      (hH'.mem_chains hk hk'' (hF.mem_chains hk hx))
    simp only [LinearMap.comp_apply, map_sub, map_add, LinearMap.add_apply, h3,
      ← hF.map_differential hk hk' hx] at h1 h2 ⊢
    rw [← sub_add_sub_cancel _ (G (F x)) x, h1, h2]
    abel
  mem_chainsBelow {k} hk hk' a ha x hx := by
    refine add_mem (K.chainsBelow_mono _ (by linarith) (hH.mem_chainsBelow hk hk' (by linarith) hx))
      ?_
    have h1 := hG.mem_chainsBelow hk' (by linarith) (hH'.mem_chainsBelow hk hk' (by linarith)
      (hF.mem_chainsBelow hk (by linarith) hx))
    exact K.chainsBelow_mono _ (by linarith) h1

/-- Closeness is **transitive**. -/
theorem IsClose.trans (hη : 0 ≤ η) (hη' : 0 ≤ η') (h : IsClose S c η K K')
    (h' : IsClose S c η' K' K'') : IsClose S c (η + η') K K'' := by
  obtain ⟨F, G, H, H', hF, hG, hH, hH'⟩ := h
  obtain ⟨F₁, G₁, H₁, H₁', hF₁, hG₁, hH₁, hH₁'⟩ := h'
  exact ⟨F₁ ∘ₗ F, G ∘ₗ G₁, _, _, hF.comp hη' hF₁, add_comm η' η ▸ hG₁.comp hη hG,
    hH.comp hη hη' hF hG hH₁, add_comm η' η ▸ hH₁'.comp hη' hη hG₁ hF₁ hH'⟩

/-- A change of the levels by at most `B` raises the distance by at most `B`. -/
theorem IsClose.of_abs_level_sub_le {K₀ : LevelComplex N R} {b B ζ : ℝ} (h : IsClose S b ζ K₀ K)
    {l : K.Generator → ℤ → ℝ} (hB : 0 ≤ B)
    (hl : ∀ k ∈ S, ∀ x, K.degree x = k → |l x k - K.level x k| ≤ B) :
    IsClose S b (ζ + B) K₀ { K with level := l } := by
  obtain ⟨F, F', H, H', hF, hF', hH, hH'⟩ := h
  set K' : LevelComplex N R := { K with level := l }
  have h1 {k} (hk : k ∈ S) (a : ℝ) : K'.chainsBelow k a ≤ K.chainsBelow k (a + B) :=
    supported_mono fun x hx => ⟨hx.1, by
      linarith [neg_le_of_abs_le (hl k hk x hx.1), (hx.2 : l x k ≤ a)]⟩
  have h2 {k} (hk : k ∈ S) (a : ℝ) : K.chainsBelow k a ≤ K'.chainsBelow k (a + B) :=
    supported_mono fun x hx => ⟨hx.1, by
      change l x k ≤ a + B
      linarith [le_of_abs_le (hl k hk x hx.1), (hx.2 : K.level x k ≤ a)]⟩
  refine ⟨F, F', H, H', ⟨hF.1, hF.2, hF.3, fun {k} hk a ha x hx => ?_⟩,
    ⟨hF'.1, hF'.2, hF'.3, fun {k} hk a ha x hx => ?_⟩, hH.mono subset_rfl le_rfl (by linarith),
    ⟨hH'.1, hH'.2, fun {k} hk hk' a ha x hx => ?_⟩⟩
  · rw [← add_assoc]
    exact h2 hk _ (hF.mem_chainsBelow hk (by linarith) hx)
  · rw [add_comm ζ, ← add_assoc]
    exact hF'.mem_chainsBelow hk (by linarith) (h1 hk _ hx)
  · convert h2 hk' _ (hH'.mem_chainsBelow hk hk' (by linarith) (h1 hk _ hx)) using 1
    ring_nf

/-- If there are no levels above `V`, closeness up to the level `V + 2 * η` is closeness up to every
level. -/
theorem IsClose.of_level_le {V : ℝ} (h : IsClose S (V + 2 * η) η K K') (hη : 0 ≤ η)
    (hK : ∀ k ∈ S, ∀ x, K.degree x = k → K.level x k ≤ V)
    (hK' : ∀ k ∈ S, ∀ x, K'.degree x = k → K'.level x k ≤ V) (c : ℝ) : IsClose S c η K K' := by
  have hV {K : LevelComplex N R} {k : ℤ} {a : ℝ} (hK : ∀ x, K.degree x = k → K.level x k ≤ V) :
      K.chainsBelow k a ≤ K.chainsBelow k (min a V) :=
    supported_mono fun x hx => ⟨hx.1, le_min hx.2 (hK x hx.1)⟩
  obtain ⟨F, G, H, H', hF, hG, hH, hH'⟩ := h
  refine ⟨F, G, H, H',
    ⟨hF.mem_chains, hF.map_differential, hF.map_action, fun {k} hk a ha x hx => ?_⟩,
    ⟨hG.mem_chains, hG.map_differential, hG.map_action, fun {k} hk a ha x hx => ?_⟩,
    ⟨hH.mem_chains, hH.sub_eq, fun {k} hk hk' a ha x hx => ?_⟩,
    ⟨hH'.mem_chains, hH'.sub_eq, fun {k} hk hk' a ha x hx => ?_⟩⟩
  · exact K'.chainsBelow_mono _ (by simp)
      (hF.mem_chainsBelow hk (by linarith [min_le_right a V]) (hV (hK k hk) hx))
  · exact K.chainsBelow_mono _ (by simp)
      (hG.mem_chainsBelow hk (by linarith [min_le_right a V]) (hV (hK' k hk) hx))
  · exact K.chainsBelow_mono _ (by simp)
      (hH.mem_chainsBelow hk hk' (by linarith [min_le_right a V]) (hV (hK k hk) hx))
  · exact K'.chainsBelow_mono _ (by simp)
      (hH'.mem_chainsBelow hk hk' (by linarith [min_le_right a V]) (hV (hK' k hk) hx))

/-- If all levels lie near few values, a map which raises levels by less than the gaps of the values
raises them by small amounts. -/
private theorem mem_chainsBelow_of_values {V : Set ℝ} {ρ ρ' a : ℝ} {k k' : ℤ} (hη : 0 ≤ η)
    (hV : V.Pairwise fun v w => ρ + ρ' + η < |v - w|)
    (hK : ∀ x, K.degree x = k → K.level x k ≤ c → ∃ v ∈ V, |K.level x k - v| ≤ ρ)
    (hK' : ∀ x, K'.degree x = k' → K'.level x k' ≤ c → ∃ v ∈ V, |K'.level x k' - v| ≤ ρ')
    {T : (K.Generator →₀ R) →ₗ[R] (K'.Generator →₀ R)}
    (hT : ∀ b, b + η ≤ c → ∀ x ∈ K.chainsBelow k b, T x ∈ K'.chainsBelow k' (b + η))
    (ha : a + η ≤ c) {x} (hx : x ∈ K.chainsBelow k a) : T x ∈ K'.chainsBelow k' (a + (ρ + ρ')) := by
  suffices K.chainsBelow k a ≤ (K'.chainsBelow k' (a + (ρ + ρ'))).comap T from this hx
  rw [chainsBelow, supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨x, ⟨hxk, hxa⟩, rfl⟩
  have h1 := hT (K.level x k) (by linarith) (single x 1) (single_mem_supported R 1 ⟨hxk, le_rfl⟩)
  intro y hy
  obtain ⟨hyk, hya⟩ := h1 hy
  obtain ⟨v, hv, hxv⟩ := hK x hxk (by linarith)
  obtain ⟨w, hw, hyw⟩ := hK' y hyk (by linarith)
  rw [abs_le] at hxv hyw
  refine ⟨hyk, ?_⟩
  obtain rfl | hvw := eq_or_ne v w
  · linarith
  · obtain h2 | h2 := lt_abs.1 (hV hv hw hvw) <;> linarith

/-- **Levels near few values.**  If the levels of two close complexes lie in small neighbourhoods of
few values, then the complexes are close with an error given by these neighbourhoods. -/
theorem IsClose.of_values {V : Set ℝ} {ρ ρ' : ℝ} (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ')
    (h : IsClose S (c + 2 * η) η K K') (hV : V.Pairwise fun v w => 2 * (ρ + ρ' + η) < |v - w|)
    (hK : ∀ k ∈ S, ∀ x, K.degree x = k → K.level x k ≤ c + 2 * η → ∃ v ∈ V, |K.level x k - v| ≤ ρ)
    (hK' : ∀ k ∈ S, ∀ x, K'.degree x = k → K'.level x k ≤ c + 2 * η →
      ∃ v ∈ V, |K'.level x k - v| ≤ ρ') :
    IsClose S c (ρ + ρ') K K' := by
  obtain ⟨F, G, H, H', hF, hG, hH, hH'⟩ := h
  have hV' {r : ℝ} (hr : r ≤ 2 * (ρ + ρ' + η)) : V.Pairwise fun v w => r < |v - w| :=
    hV.mono' fun v w h => hr.trans_lt h
  refine ⟨F, G, H, H',
    ⟨hF.mem_chains, hF.map_differential, hF.map_action, fun {k} hk a ha x hx => ?_⟩,
    ⟨hG.mem_chains, hG.map_differential, hG.map_action, fun {k} hk a ha x hx => ?_⟩,
    ⟨hH.mem_chains, hH.sub_eq, fun {k} hk hk' a ha x hx => ?_⟩,
    ⟨hH'.mem_chains, hH'.sub_eq, fun {k} hk hk' a ha x hx => ?_⟩⟩
  · exact mem_chainsBelow_of_values hη (hV' (by linarith)) (hK k hk) (hK' k hk)
      (fun b hb x hx => hF.mem_chainsBelow hk hb hx) (by linarith) hx
  · exact add_comm ρ' ρ ▸ mem_chainsBelow_of_values hη (hV' (by linarith)) (hK' k hk) (hK k hk)
      (fun b hb x hx => hG.mem_chainsBelow hk hb hx) (by linarith) hx
  · exact K.chainsBelow_mono _ (by linarith) (mem_chainsBelow_of_values (by linarith)
      (hV' (by linarith)) (hK k hk) (hK _ hk') (fun b hb x hx => hH.mem_chainsBelow hk hk' hb hx)
      (by linarith) hx)
  · exact K'.chainsBelow_mono _ (by linarith) (mem_chainsBelow_of_values (by linarith)
      (hV' (by linarith)) (hK' k hk) (hK' _ hk') (fun b hb x hx => hH'.mem_chainsBelow hk hk' hb hx)
      (by linarith) hx)

end MonopoleFloer.LevelComplex
