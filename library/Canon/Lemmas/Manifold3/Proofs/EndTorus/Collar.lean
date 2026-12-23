/-
A collar of the boundary of a compact manifold, seen from its interior.
-/
import Canon.Bridge.Proofs.Hyperbolic.TorusEnd
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# The end of the interior of a compact manifold

A collar of the boundary of a compact manifold is an open embedding of the product of the boundary
with the line in the interior.  Its upper parts are neighbourhoods of the boundary.

## Main results

* `Manifold3.EndTorus.exists_collar`
-/

open Function Set Topology TopManifold
open scoped unitInterval

noncomputable section

namespace Manifold3.EndTorus

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] {n : ℕ} [NeZero n]

/-- **The end of the interior of a compact manifold.**  A collar of the boundary, with the line as
its heights: each of its upper parts is a neighbourhood of the boundary, misses a given compact part
of the interior when it is high enough, and becomes with the boundary a product with the
interval. -/
theorem exists_collar (hM : IsTopologicalManifold n M) :
    ∃ c : boundary n M × ℝ → M, IsOpenEmbedding c ∧ (∀ q, c q ∉ boundary n M) ∧
      (∀ s, IsOpen (c '' {q | s < q.2} ∪ boundary n M)) ∧
      (∀ K, IsCompact K → Disjoint K (boundary n M) → ∃ s, Disjoint K (c '' {q | s < q.2})) ∧
      ∀ s, ∃ d : boundary n M × I → M, IsEmbedding d ∧ (∀ b, d (b, 0) = c (b, s)) ∧
        (∀ b, d (b, 1) = b) ∧ ∀ p, p.2 ≠ 0 → p.2 ≠ 1 → ∃ t, s < t ∧ d p = c (p.1, t) := by
  have := hM.t2Space
  have hBc : IsClosed (boundary n M) :=
    isClosed_boundary_of_forall_exists_chart hM.exists_halfSpace_chart
  have : CompactSpace (boundary n M) := isCompact_iff_compactSpace.1 hBc.isCompact
  obtain ⟨k, hk, hk0, hkb, hko⟩ := exists_boundaryCollar hM
  let ι : Ico (0 : ℝ) 1 → I := inclusion Ico_subset_Icc_self
  let c₀ : boundary n M × Ico (0 : ℝ) 1 → M := fun p => k (p.1, ι p.2)
  have hc₀ : IsOpenEmbedding c₀ := by
    refine ⟨hk.isEmbedding.comp (IsEmbedding.id.prodMap (IsEmbedding.inclusion _)), ?_⟩
    convert hko using 1
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, p.2.2.2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨p.2, p.2.2.1, hp⟩), rfl⟩
  have hlog : ∀ r : I, 0 < (r : ℝ) → ∀ hr : (r : ℝ) < 1,
      ι (collarHeight (Real.log ((r : ℝ)⁻¹ - 1))) = r := fun r h0 h1 =>
    congrArg ι (collarHeight_log (r := ⟨r, h0.le, h1⟩) h0)
  refine ⟨fun q => c₀ (q.1, collarHeight q.2), hc₀.comp (IsOpenEmbedding.id.prodMap
    isOpenEmbedding_collarHeight), fun q hq => (collarHeight_pos q.2).ne' (congrArg Subtype.val
      (hkb _ _ hq)), fun s => ?_, fun K hK hKb => ?_, fun s => ?_⟩
  · convert hc₀.isOpenMap {p | (p.2 : ℝ) < collarHeight s}
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const) using 1
    refine Subset.antisymm ?_ ?_
    · rintro y (⟨q, hq, rfl⟩ | hy)
      · exact ⟨_, not_le.1 fun h => (not_le.2 hq) (collarHeight_le_iff.1 h), rfl⟩
      · exact ⟨(⟨y, hy⟩, ⟨0, le_rfl, one_pos⟩), collarHeight_pos s, hk0 _⟩
    · rintro _ ⟨⟨b, r⟩, hr, rfl⟩
      rcases r.2.1.eq_or_lt with h0 | h0
      · exact Or.inr ((hk0 b).symm ▸ b.2 |> fun h => by
          rwa [show c₀ (b, r) = k (b, 0) from congrArg (fun x => k (b, x)) (Subtype.ext h0.symm)])
      · refine Or.inl ⟨(b, Real.log ((r : ℝ)⁻¹ - 1)), ?_,
          congrArg (fun x => c₀ (b, x)) (collarHeight_log h0)⟩
        by_contra h
        have := collarHeight_le_iff.2 (not_lt.1 h)
        rw [collarHeight_log h0] at this
        exact (not_le.2 hr) this
  · obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ p, k p ∈ K → r ≤ (p.2 : ℝ) := by
      rcases (k ⁻¹' K).eq_empty_or_nonempty with he | hne
      · exact ⟨1 / 2, by norm_num, by norm_num, fun p hp => (he.subset hp).elim⟩
      · obtain ⟨p, hp, hmin⟩ := (hk.isCompact_preimage hK).exists_isMinOn hne
          (continuous_subtype_val.comp continuous_snd).continuousOn
        refine ⟨min p.2 (1 / 2), lt_min (p.2.2.1.lt_of_ne fun h => disjoint_left.1 hKb hp ?_)
          (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
          fun q hq => (min_le_left _ _).trans (hmin hq)⟩
        rw [show p = (p.1, 0) from Prod.ext rfl (Subtype.ext h.symm), hk0]
        exact p.1.2
    refine ⟨Real.log (r⁻¹ - 1), disjoint_left.2 ?_⟩
    rintro _ hy ⟨q, hq, rfl⟩
    have h1 := hr _ hy
    have h2 := collarHeight_log (r := ⟨r, hr0.le, hr1⟩) hr0
    have h3 : (collarHeight (Real.log (r⁻¹ - 1)) : ℝ) ≤ collarHeight q.2 := by
      rw [show collarHeight (Real.log (r⁻¹ - 1)) = _ from h2]
      exact h1
    exact (not_le.2 hq) (collarHeight_le_iff.1 h3)
  · let h : I → I := fun u => ⟨(1 - u) * collarHeight s, mul_nonneg (sub_nonneg.2 u.2.2)
      (collarHeight s).2.1, mul_le_one₀ (by linarith [u.2.1]) (collarHeight s).2.1
        (collarHeight s).2.2.le⟩
    have hh : Continuous h := by fun_prop
    have hhi : Injective h := fun u v huv => by
      have := mul_right_cancel₀ (collarHeight_pos s).ne' (congrArg Subtype.val huv)
      exact Subtype.ext (by linarith)
    refine ⟨fun p => k (p.1, h p.2), (Continuous.isClosedEmbedding
      (hk.continuous.comp (by fun_prop)) fun p q hpq => ?_).isEmbedding, fun b => ?_, fun b => ?_,
      fun p h0 h1 => ?_⟩
    · have h2 : (p.1, h p.2) = (q.1, h q.2) := hk.injective hpq
      exact Prod.ext (Prod.ext_iff.1 h2).1 (hhi (Prod.ext_iff.1 h2).2)
    · exact congrArg (fun x => k (b, x)) (Subtype.ext (by simp [h, ι]))
    · exact (congrArg (fun x => k (b, x)) (Subtype.ext (by simp [h]))).trans (hk0 b)
    · have hp1 : (p.2 : ℝ) < 1 := p.2.2.2.lt_of_ne fun h => h1 (Subtype.ext h)
      have hp0 : 0 < (p.2 : ℝ) := p.2.2.1.lt_of_ne fun h => h0 (Subtype.ext h.symm)
      have hr0 : 0 < (h p.2 : ℝ) := mul_pos (sub_pos.2 hp1) (collarHeight_pos s)
      have hrs : (h p.2 : ℝ) < collarHeight s :=
        mul_lt_of_lt_one_left (collarHeight_pos s) (by linarith)
      have hr1 : (h p.2 : ℝ) < 1 := hrs.trans (collarHeight s).2.2
      refine ⟨Real.log ((h p.2 : ℝ)⁻¹ - 1), not_le.1 fun hle => ?_,
        congrArg (fun x => k (p.1, x)) (hlog _ hr0 hr1).symm⟩
      have h2 := collarHeight_log (r := ⟨h p.2, hr0.le, hr1⟩) hr0
      have h3 := collarHeight_le_iff.2 hle
      rw [show collarHeight (Real.log ((h p.2 : ℝ)⁻¹ - 1)) = _ from h2] at h3
      exact (not_le.2 hrs) h3

end Manifold3.EndTorus
