/-
Full subcomplexes and graphs.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.FullSubcomplex

/-!
# Full sets and graphs in triangulations

A point of a full set lies in a face with vertices in it, and an affinely independent set whose
hull is covered by finitely many segments has at most two points.

## Main results

* `Manifold3.IsFullIn.exists_face`.
* `Manifold3.card_le_two_of_subset_segments`.
-/

open Set Geometry Canon Filter Topology

namespace Manifold3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {B : Set E} {s : Finset E}

/-- Points of a full set lie in faces with vertices in it. -/
theorem IsFullIn.exists_face (hB : IsFullIn K B) {x : E} (hx : x ∈ B) :
    ∃ t ∈ K.faces, ↑t ⊆ B ∧ x ∈ convexHull ℝ (t : Set E) := by
  rw [← hB] at hx
  obtain ⟨t, ⟨ht, htB⟩, hxt⟩ := mem_iUnion₂.1 hx
  exact ⟨t, ht, htB, hxt⟩

/-- Two points of a segment or point differ by a multiple of one vector. -/
theorem exists_vector_of_card_le_two {t : Finset E} (h : t.card ≤ 2) :
    ∃ v : E, ∀ x ∈ convexHull ℝ (t : Set E), ∀ y ∈ convexHull ℝ (t : Set E),
      ∃ c : ℝ, y - x = c • v := by
  classical
  suffices h' : ∃ v : E, vectorSpan ℝ (t : Set E) ≤ Submodule.span ℝ {v} by
    obtain ⟨v, hv⟩ := h'
    refine ⟨v, fun x hx y hy => ?_⟩
    obtain ⟨c, hc⟩ :=
      Submodule.mem_span_singleton.1 (hv (sub_mem_vectorSpan_of_mem_convexHull hy hx))
    exact ⟨c, hc.symm⟩
  rcases Nat.lt_or_ge t.card 2 with h2 | h2
  · refine ⟨0, ?_⟩
    rcases t.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (le_antisymm (by omega) hne.card_pos)
      simp
  · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 (le_antisymm h h2)
    exact ⟨a -ᵥ b, by rw [Finset.coe_pair, vectorSpan_pair]⟩

/-- An affinely independent set whose hull finitely many segments cover has two points at most. -/
theorem card_le_two_of_subset_segments (hs : AffineIndependent ℝ ((↑) : s → E))
    {𝒯 : Set (Finset E)} (hT : 𝒯.Finite) (h2 : ∀ t ∈ 𝒯, t.card ≤ 2)
    (hhull : convexHull ℝ (s : Set E) ⊆ ⋃ t ∈ 𝒯, convexHull ℝ (t : Set E)) : s.card ≤ 2 := by
  classical
  by_contra! hcard
  obtain ⟨r, hrs, hr3⟩ := Finset.exists_subset_card_eq (show 3 ≤ s.card by omega)
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hr3
  have : Finite 𝒯 := hT.to_subtype
  choose V hV using fun t : 𝒯 => exists_vector_of_card_le_two (h2 _ t.2)
  -- a segment from `a` lies in finitely many edges, hence one edge has two points of it
  have hkey : ∀ θ : Ioo (0 : ℝ) 1, ∃ (t : 𝒯) (l : ℝ),
      (1 - (θ : ℝ)) • (b - a) + (θ : ℝ) • (c - a) = l • V t := by
    intro θ
    let p := (1 - (θ : ℝ)) • (b - a) + (θ : ℝ) • (c - a)
    have hmem : ∀ n : ℕ, ∃ t : 𝒯, a + (1 / (n + 1) : ℝ) • p ∈ convexHull ℝ (↑(t : Finset E) : Set E) := by
      intro n
      have hx : a + (1 / (n + 1) : ℝ) • p ∈ ⋃ t ∈ 𝒯, convexHull ℝ (t : Set E) := hhull <| by
        set ε : ℝ := 1 / (n + 1)
        have hε : 0 < ε ∧ ε ≤ 1 := ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])⟩
        rw [Finset.mem_convexHull']
        refine ⟨fun x => (if x = a then 1 - ε else 0) + (if x = b then ε * (1 - θ) else 0) +
          (if x = c then ε * θ else 0), fun x _ => ?_, ?_, ?_⟩
        · have h1 := θ.2.1
          have h2 := θ.2.2
          have : 0 ≤ 1 - ε := by linarith [hε.2]
          have : 0 ≤ ε * (1 - θ) := mul_nonneg hε.1.le (by linarith)
          have : 0 ≤ ε * θ := mul_nonneg hε.1.le h1.le
          dsimp only
          split_ifs <;> linarith
        · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
            Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (hrs (by simp)), if_pos (hrs (by simp)),
            if_pos (hrs (by simp))]
          ring
        · simp only [add_smul, ite_smul, zero_smul]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
            Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (hrs (by simp)), if_pos (hrs (by simp)),
            if_pos (hrs (by simp))]
          show _ = a + ε • ((1 - (θ : ℝ)) • (b - a) + (θ : ℝ) • (c - a))
          match_scalars <;> ring
      obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
      exact ⟨⟨t, ht⟩, hxt⟩
    choose f hf using hmem
    obtain ⟨m, n, hmn, he⟩ := Finite.exists_ne_map_eq_of_infinite f
    obtain ⟨l, hl⟩ := hV _ _ (hf m) _ (he ▸ hf n)
    have hk : (1 / (n + 1) : ℝ) - 1 / (m + 1) ≠ 0 := sub_ne_zero.2 fun h => hmn <| by
      rw [one_div, one_div, inv_inj, add_left_inj, Nat.cast_inj] at h
      exact h.symm
    refine ⟨f m, ((1 / (n + 1) : ℝ) - 1 / (m + 1))⁻¹ * l, ?_⟩
    rw [mul_smul, ← hl, show a + (1 / (n + 1) : ℝ) • p - (a + (1 / (m + 1) : ℝ) • p) =
      ((1 / (n + 1) : ℝ) - 1 / (m + 1)) • p by rw [sub_smul]; abel, smul_smul,
      inv_mul_cancel₀ hk, one_smul]
  choose t l hl using hkey
  have : Infinite (Ioo (0 : ℝ) 1) := (Ioo_infinite zero_lt_one).to_subtype
  obtain ⟨θ, θ', hne, he⟩ := Finite.exists_ne_map_eq_of_infinite t
  -- both directions are multiples of the vector of one edge
  have hlin : LinearIndependent ℝ ![b - a, c - a] := by
    have hi : AffineIndependent ℝ ![a, b, c] := by
      let ι : Fin 3 ↪ (s : Set E) :=
        ⟨![⟨a, hrs (by simp)⟩, ⟨b, hrs (by simp)⟩, ⟨c, hrs (by simp)⟩], by
          intro i j h
          fin_cases i <;> fin_cases j <;> simp_all⟩
      have h := hs.comp_embedding ι
      have e : (fun i => ((ι i : (s : Set E)) : E)) = ![a, b, c] :=
        funext fun i => by fin_cases i <;> rfl
      exact (congrArg (AffineIndependent ℝ) e).mp h
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)] at hi
    let e : Fin 2 → {x : Fin 3 // x ≠ 0} := ![⟨1, by decide⟩, ⟨2, by decide⟩]
    have := hi.comp e (by decide)
    rwa [show ((fun i : {x : Fin 3 // x ≠ 0} => (![a, b, c] i -ᵥ ![a, b, c] 0 : E)) ∘ e) =
      ![b - a, c - a] from funext fun i => by fin_cases i <;> simp [e]] at this
  set u := V (t θ)
  set m := l θ
  set m' := l θ'
  have hm : (1 - (θ : ℝ)) • (b - a) + (θ : ℝ) • (c - a) = m • u := hl θ
  have hm' : (1 - (θ' : ℝ)) • (b - a) + (θ' : ℝ) • (c - a) = m' • u := by
    rw [show u = V (t θ') from congrArg V he]
    exact hl θ'
  have hzero : (m' * (1 - (θ : ℝ)) - m * (1 - (θ' : ℝ))) • (b - a) +
      (m' * θ - m * θ') • (c - a) = 0 := by
    have : m' • ((1 - (θ : ℝ)) • (b - a) + (θ : ℝ) • (c - a)) -
        m • ((1 - (θ' : ℝ)) • (b - a) + (θ' : ℝ) • (c - a)) = 0 := by
      rw [hm, hm', smul_smul, smul_smul, mul_comm, sub_self]
    rw [← this]
    module
  obtain ⟨h1, h3⟩ := LinearIndependent.pair_iff.1 hlin _ _ hzero
  have hmm : m' = m := by linarith
  rcases eq_or_ne m 0 with h0 | h0
  · rw [h0, zero_smul] at hm
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (by
      obtain ⟨e1, e2⟩ := LinearIndependent.pair_iff.1 hlin _ _ hm
      linarith)
  · exact hne (Subtype.ext (mul_left_cancel₀ h0 (by rw [hmm] at h3; linarith)))

end Manifold3
