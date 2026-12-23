/-
Smoothing of chains relative to a subset, for families of simplices closed under affine maps.
-/
import Canon.Lemmas.Manifold.DeRhamPeriods.RelativeCycles

/-!
# Smoothing chains of a family of simplices

For a family of simplices closed under affine maps, chains of the family can be smoothed near a
compact set when those whose boundary is smooth relative to `R` become smooth relative to `R` by
adding the boundary of a chain of the family.  The union of two such compact sets whose
intersection is one is again one.  With all simplices this is the smoothing of chains; with the
simplices of class `C¹` it keeps the primitives of class `C¹`.

## Main definitions

* `Manifold.DeRhamPeriods.CanSmooth I R A K`

## Main results

* `Manifold.DeRhamPeriods.CanSmooth.union`
* `Manifold.DeRhamPeriods.CanSmooth.exists_relCycle_eq_add`
-/

open Set Filter SingularSubdivision Finsupp
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Manifold.DeRhamPeriods

open LocalCohomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {R : Set M} {A : ∀ j, Set C(Splx j, M)}

omit [ChartedSpace H M] in
/-- All simplices form a family closed under affine maps. -/
theorem isAffineStable_univ :
    IsAffineStable fun j => (univ : Set C(Splx j, M)) :=
  fun _ _ _ _ _ => mem_univ _

variable (I R A) in
/-- Near `K`, the chains of the family `A` with boundary smooth relative to `R` are smoothed
relative to `R` by boundaries of chains of the family. -/
def CanSmooth (K : Set M) : Prop :=
  ∀ U : Set M, IsOpen U → K ⊆ U → ∃ W, IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧
    ∀ (k : ℕ), ∀ c ∈ chainsIn W (k + 1) ⊓ supported ℤ ℤ (A (k + 1)),
      sbdry M k c ∈ relSmoothChains I R k → ∃ w ∈ chainsIn U (k + 2) ⊓ supported ℤ ℤ (A (k + 2)),
        c + sbdry M (k + 1) w ∈ relSmoothChains I R (k + 1)

/-- Near the empty set chains are smoothed. -/
theorem canSmooth_empty : CanSmooth I R A (∅ : Set M) := fun U _ _ =>
  ⟨∅, isOpen_empty, subset_rfl, empty_subset U, fun k c hc _ => by
    have : c = 0 := support_eq_empty.1 <| Finset.eq_empty_of_forall_notMem fun σ hσ =>
      (hc.1 hσ ⟨stdSimplex.vertex 0, rfl⟩).elim
    exact ⟨0, zero_mem _, by rw [this, map_zero, add_zero]; exact zero_mem _⟩⟩

/-- A set with sets near which chains are smoothed arbitrarily close above it is one of them. -/
theorem canSmooth_of_forall_exists_between {K : Set M}
    (h : ∀ U, IsOpen U → K ⊆ U → ∃ K', K ⊆ K' ∧ K' ⊆ U ∧ CanSmooth I R A K') :
    CanSmooth I R A K := fun U hU hKU => by
  obtain ⟨K', hKK', hK'U, hK'⟩ := h U hU hKU
  obtain ⟨W, hW, hKW, hWU, hex⟩ := hK' U hU hK'U
  exact ⟨W, hW, hKK'.trans hKW, hWU, hex⟩

variable [IsManifold I ∞ M]

section Union

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] {K₁ K₂ : Set M}

/-- Two open neighbourhoods of compact sets shrink to ones meeting inside a given neighbourhood
of the intersection, with a function separating them outside it. -/
theorem exists_separated (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) {W₁ W₂ W : Set M}
    (h₁ : IsOpen W₁) (h₂ : IsOpen W₂) (hW : IsOpen W) (hKW₁ : K₁ ⊆ W₁) (hKW₂ : K₂ ⊆ W₂)
    (hKW : K₁ ∩ K₂ ⊆ W) :
    ∃ (f : M → ℝ) (V₁ V₂ : Set M), ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ IsOpen V₁ ∧ IsOpen V₂ ∧
      K₁ ⊆ V₁ ∧ K₂ ⊆ V₂ ∧ V₁ ⊆ W₁ ∧ V₂ ⊆ W₂ ∧ V₁ ⊆ interior {x | f x = 0} ∪ W ∧
      V₂ ⊆ interior {x | f x = 1} ∪ W ∧ V₁ ∩ V₂ ⊆ W := by
  obtain ⟨f, hf, hf₁, hf₂, hf₁₂⟩ := exists_cutoff (I := I) hK₁ hK₂ hW hKW
  exact ⟨f, W₁ ∩ (interior {x | f x = 0} ∪ W), W₂ ∩ (interior {x | f x = 1} ∪ W), hf,
    h₁.inter (isOpen_interior.union hW), h₂.inter (isOpen_interior.union hW),
    subset_inter hKW₁ hf₁, subset_inter hKW₂ hf₂, inter_subset_left, inter_subset_left,
    inter_subset_right, inter_subset_right, fun x hx => hf₁₂ ⟨hx.1.2, hx.2.2⟩⟩

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- Two chains with boundaries cancelling, outside the chains smooth relative to `R`, have a
common part of boundary, made of simplices of the boundary of the first. -/
theorem exists_connecting_chain {V₁ V₂ : Set M} {k : ℕ} {a b : SChain M (k + 2)}
    (ha : a ∈ chainsIn V₁ (k + 2)) (hb : b ∈ chainsIn V₂ (k + 2))
    (hab : sbdry M (k + 1) a + sbdry M (k + 1) b ∈ relSmoothChains I R (k + 1)) :
    ∃ u ∈ chainsIn (V₁ ∩ V₂) (k + 1), u.support ⊆ (sbdry M (k + 1) a).support ∧
      sbdry M k u ∈ relSmoothChains I R k ∧
      sbdry M (k + 1) a - u ∈ relSmoothChains I R (k + 1) := by
  obtain ⟨u, hua, hub, h₁, -⟩ := exists_common_part _ hab
  refine ⟨u, fun σ hσ => subset_inter ((sbdry_mem_chainsIn ha) (hua hσ))
      ((sbdry_mem_chainsIn hb) (hub hσ)), hua, ?_, h₁⟩
  have h := sbdry_mem_relSmoothChains h₁
  rw [map_sub, sbdry_sbdry, zero_sub] at h
  exact neg_mem_iff.1 h

/-- **Smoothing near a union**, from smoothing near the two sets and their intersection. -/
theorem CanSmooth.union (hA : IsAffineStable A) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (h₁ : CanSmooth I R A K₁) (h₂ : CanSmooth I R A K₂) (h₁₂ : CanSmooth I R A (K₁ ∩ K₂)) :
    CanSmooth I R A (K₁ ∪ K₂) := fun U hU hKU => by
  obtain ⟨W₁, hW₁, hKW₁, hW₁U, hs₁⟩ := h₁ U hU (subset_union_left.trans hKU)
  obtain ⟨W₂, hW₂, hKW₂, hW₂U, hs₂⟩ := h₂ U hU (subset_union_right.trans hKU)
  obtain ⟨W, hWo, hKW, hWW, hs⟩ :=
    h₁₂ (W₁ ∩ W₂) (hW₁.inter hW₂) (inter_subset_inter hKW₁ hKW₂)
  obtain ⟨f, V₁, V₂, -, hV₁, hV₂, hKV₁, hKV₂, hV₁W, hV₂W, -, -, hVW⟩ :=
    exists_separated (I := I) hK₁ hK₂ hW₁ hW₂ hWo hKW₁ hKW₂ hKW
  have hVU : V₁ ∪ V₂ ⊆ U :=
    union_subset (hV₁W.trans hW₁U) (hV₂W.trans hW₂U)
  refine ⟨V₁ ∪ V₂, hV₁.union hV₂, union_subset_union hKV₁ hKV₂, hVU, fun k c hc hdc => ?_⟩
  obtain ⟨D, hDin, hDs, a, ha, b, hb, heq, hparts⟩ :=
    exists_small_decomposition hV₁ hV₂ hc.1
  obtain ⟨haA, hbA⟩ := hparts A hA hc.2
  have hD₀ : D k (sbdry M k c) ∈ relSmoothChains I R (k + 1) := by
    rw [relSmoothChains_eq] at hdc ⊢
    obtain ⟨s, hs', r, hr, hsr⟩ := Submodule.mem_sup.1 hdc
    rw [← hsr, map_add]
    exact Submodule.add_mem_sup (hDs _ (isAffineStable_smoothMaps I M) _ _ hs') (hDin _ _ _ hr)
  have hab : sbdry M k a + sbdry M k b ∈ relSmoothChains I R k := by
    rw [show sbdry M k a + sbdry M k b = sbdry M k c - sbdry M k (D k (sbdry M k c)) by
      conv_rhs => arg 1; rw [heq]
      simp only [map_add, sbdry_sbdry]
      abel]
    exact sub_mem hdc (sbdry_mem_relSmoothChains hD₀)
  -- a correction in the intersection
  obtain ⟨v, hv, hav⟩ : ∃ v ∈ chainsIn (W₁ ∩ W₂) (k + 1) ⊓ supported ℤ ℤ (A (k + 1)),
      sbdry M k (a + v) ∈ relSmoothChains I R k := by
    cases k with
    | zero =>
      exact ⟨0, zero_mem _, smoothChains_le _ (mem_smoothChains_zero _)⟩
    | succ j =>
      obtain ⟨u, hu, hua, hdu, hau⟩ := exists_connecting_chain ha hb hab
      obtain ⟨v, hv, huv⟩ := hs j u
        ⟨chainsIn_mono hVW hu, fun σ hσ => hA.sbdry_mem haA (hua hσ)⟩ hdu
      refine ⟨v, hv, ?_⟩
      rw [map_add, show sbdry M (j + 1) a + sbdry M (j + 1) v =
        (sbdry M (j + 1) a - u) + (u + sbdry M (j + 1) v) by abel]
      exact add_mem hau huv
  have hbv : sbdry M k (b - v) ∈ relSmoothChains I R k := by
    rw [map_sub, show sbdry M k b - sbdry M k v =
      (sbdry M k a + sbdry M k b) - sbdry M k (a + v) by rw [map_add]; abel]
    exact sub_mem hab hav
  obtain ⟨w₁, hw₁, ha'⟩ := hs₁ k (a + v)
    ⟨add_mem (chainsIn_mono hV₁W ha) (chainsIn_mono inter_subset_left hv.1), add_mem haA hv.2⟩ hav
  obtain ⟨w₂, hw₂, hb'⟩ := hs₂ k (b - v)
    ⟨sub_mem (chainsIn_mono hV₂W hb) (chainsIn_mono inter_subset_right hv.1), sub_mem hbA hv.2⟩ hbv
  refine ⟨w₁ + w₂ - D (k + 1) c, sub_mem (add_mem hw₁ hw₂)
    ⟨chainsIn_mono hVU (hDin _ _ _ hc.1), hDs A hA _ _ hc.2⟩, ?_⟩
  rw [show c + sbdry M (k + 1) (w₁ + w₂ - D (k + 1) c) =
    ((a + v) + sbdry M (k + 1) w₁) + ((b - v) + sbdry M (k + 1) w₂) + D k (sbdry M k c) by
      conv_lhs => arg 1; rw [heq]
      simp only [map_add, map_sub]
      abel]
  exact add_mem (add_mem ha' hb') hD₀

end Union

omit [IsManifold I ∞ M] in
/-- **A relative cycle of the family is homologous to a smooth one**, by chains of the family. -/
theorem CanSmooth.exists_relCycle_eq_add (h : CanSmooth I R A (univ : Set M))
    (hA : IsAffineStable A) {q : ℕ} {z : SChain M q} (hz : IsRelCycle R q z)
    (hzA : z ∈ supported ℤ ℤ (A q)) :
    ∃ a ∈ relCycles I R univ q, ∃ w ∈ supported ℤ ℤ (A (q + 1)),
      ∃ r ∈ chainsIn R q, r ∈ supported ℤ ℤ (A q) ∧ z = a + sbdry M q w + r := by
  classical
  cases q with
  | zero =>
    exact ⟨z, ⟨mem_smoothChains_zero z, fun _ _ => subset_univ _⟩, 0, zero_mem _, 0, zero_mem _,
      zero_mem _, by rw [map_zero, add_zero, add_zero]⟩
  | succ q =>
    obtain ⟨W, -, hW, -, hs⟩ := h univ isOpen_univ subset_rfl
    obtain ⟨w, hwm, hw⟩ := hs q z ⟨fun _ _ => (subset_univ _).trans hW, hzA⟩
      (chainsIn_le_relSmoothChains R hz)
    set s := z + sbdry M (q + 1) w
    have hsA : s ∈ supported ℤ ℤ (A (q + 1)) := add_mem hzA (hA.sbdry_mem hwm.2)
    set p : C(Splx (q + 1), M) → Prop := fun σ => σ ∈ smoothMaps I M (q + 1)
    have ha : s.filter p ∈ smoothChains I M (q + 1) := fun σ hσ => by
      rw [Finset.mem_coe, support_filter, Finset.mem_filter] at hσ
      exact hσ.2
    have hr : s.filter (fun σ => ¬ p σ) ∈ chainsIn R (q + 1) := fun σ hσ => by
      rw [Finset.mem_coe, support_filter, Finset.mem_filter] at hσ
      exact (hw hσ.1).resolve_left hσ.2
    have hrA : s.filter (fun σ => ¬ p σ) ∈ supported ℤ ℤ (A (q + 1)) := fun σ hσ => by
      rw [Finset.mem_coe, support_filter, Finset.mem_filter] at hσ
      exact hsA hσ.1
    have e : s.filter p + s.filter (fun σ => ¬ p σ) = z + sbdry M (q + 1) w :=
      filter_add_filter_not s p
    refine ⟨s.filter p, ⟨⟨ha, fun _ _ => subset_univ _⟩, ?_⟩, -w, neg_mem hwm.2,
      s.filter fun σ => ¬ p σ, hr, hrA, ?_⟩
    · show sbdry M q (s.filter p) ∈ chainsIn R q
      have := congrArg (sbdry M q) e
      rw [map_add, map_add, sbdry_sbdry, add_zero] at this
      rw [eq_sub_of_add_eq this]
      exact sub_mem hz (sbdry_mem_chainsIn hr)
    · rw [map_neg]
      linear_combination (norm := abel) -e

end Manifold.DeRhamPeriods
