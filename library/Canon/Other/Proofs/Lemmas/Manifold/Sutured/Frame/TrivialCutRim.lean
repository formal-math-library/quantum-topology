import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.LevelSurface
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective.Compressing
import Canon.Other.Proofs.Lemmas.Manifold.Surface.EmbeddedDiscMap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.TrivialCutBall

/-!
# Essential circles beside a cut along a trivial rim

When a cut splits off a ball, the edge of the side retracts onto the cut edge away from the ball:
the band of the handle and the ball's part of the edge go to the other cap. So a circle of the cut
edge away from the ball and the handle that bounds no disc there bounds none in the edge.

## Main results

* `Canon.Chartwise.IsHandleCut.not_boundsDiscIn_of_splitBall`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h h₁ : N → ℝ}
  {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ s : ℝ}

/-- A circle of the cut edge away from a split ball and from the handle that bounds no disc there
bounds none in the edge. -/
theorem IsHandleCut.not_boundsDiscIn_of_splitBall (hc : IsHandleCut h e τ h₁)
    (he : IsMeridianChart h e) (hh : IsCompactSide h) (hh₁ : IsCompactSide h₁)
    (hs : s = 1 ∨ s = -1) {K : Set N} (hKc : IsClosed K)
    (hK'c : IsClosed ({x | 0 ≤ h₁ x} \ K)) (hcap : capMap e τ s '' closedBall 0 1 ⊆ K)
    (hcap' : Disjoint (capMap e τ (-s) '' closedBall 0 1) K) {γ : Set N}
    (hγ : γ ⊆ {x | h₁ x = 0} \ (K ∪ e '' handleRegion τ))
    (hno : ¬ BoundsDiscIn {x | h₁ x = 0} γ) : ¬ BoundsDiscIn {x | h x = 0} γ := by
  classical
  intro hd
  obtain ⟨q, hq, hqz, hqs⟩ := hd.exists_discMap
  have hτ := hc.pos
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hs1' : |(-s)| = 1 := by rw [abs_neg, hs1]
  have hss : s * s = 1 := by rw [← abs_mul_abs_self, hs1, one_mul]
  set H := e '' handleRegion τ
  set E := {x | h x = 0}
  set v : N → ℂ := fun x => ((τ - s * (e.symm x).2) / (2 * τ)) • (e.symm x).1
  let r : N → N := fun x =>
    if x ∈ H then capMap e τ (-s) (v x) else if x ∈ K then capMap e τ (-s) 0 else x
  have hHE : ∀ x ∈ H, h x = 0 → ∃ u t, e (u, t) = x ∧ (u, t) ∈ handleRegion τ ∧ ‖u‖ = 1 ∧
      v x = ((τ - s * t) / (2 * τ)) • u := by
    rintro _ ⟨⟨u, t⟩, hp, rfl⟩ h0
    refine ⟨u, t, rfl, hp, (he.eq_zero_iff _ (hc.handleRegion_subset hp)).1 h0, ?_⟩
    simp only [v, e.left_inv (hc.handleRegion_subset hp)]
  have hvmem : ∀ x ∈ H ∩ E, v x ∈ closedBall (0 : ℂ) 1 := fun x ⟨hx, h0⟩ => by
    obtain ⟨u, t, -, hp, hu, hv⟩ := hHE x hx h0
    rw [hv, mem_closedBall_zero_iff, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_div,
      abs_of_pos (show (0 : ℝ) < 2 * τ by linarith), div_le_one (by linarith)]
    have h1 := abs_le.1 (((abs_mul s t).trans (by rw [hs1, one_mul])).trans_le hp.2.1)
    rw [abs_le]
    constructor <;> linarith
  -- on the ball and on the rest the map is a constant and the identity
  have hin : ∀ x ∈ H, 0 ≤ h₁ x → h x = 0 →
      (x ∈ K ∧ v x = 0) ∨ (x ∉ K ∧ capMap e τ (-s) (v x) = x) := fun x hx h1 h0 => by
    obtain ⟨u, t, rfl, hp, hu, hv⟩ := hHE x hx h0
    rw [hv]
    rcases hc.mem_cap_of_mem_handleRegion hs hp h1 with hm | hm
    · refine .inl ⟨hcap hm, ?_⟩
      obtain ⟨w, hw, hwe⟩ := hm
      have h2 := e.injOn (hc.slab_subset
        (mem_slab_of_height hτ (mem_closedBall_zero_iff.1 hw) hs1.le))
          (hc.handleRegion_subset hp) hwe
      have h3 : w = u := congrArg Prod.fst h2
      have h4 : s * handleHeight τ w = t := congrArg Prod.snd h2
      rw [← h4, h3, handleHeight_of_norm_eq hu, ← mul_assoc, hss]
      simp
    · refine .inr ⟨disjoint_left.1 hcap' hm, ?_⟩
      obtain ⟨w, hw, hwe⟩ := hm
      have h2 := e.injOn (hc.slab_subset
        (mem_slab_of_height hτ (mem_closedBall_zero_iff.1 hw) hs1'.le)) (hc.handleRegion_subset hp)
        hwe
      have h3 : w = u := congrArg Prod.fst h2
      have h4 : -s * handleHeight τ w = t := congrArg Prod.snd h2
      have hc1 : (τ - s * t) / (2 * τ) = 1 := by
        rw [← h4, h3, handleHeight_of_norm_eq hu, div_eq_one_iff_eq (by linarith)]
        linear_combination τ * hss
      rw [hc1, one_smul, ← congrArg (capMap (e : ℂ × ℝ → N) τ (-s)) h3, hwe]
  set R := {x | h₁ x = 0} ∩ ({x | 0 ≤ h₁ x} \ K) ∩ E
  have hR : ∀ x ∈ R, r x = x := fun x ⟨⟨h0, _, hxK⟩, hxE⟩ => by
    by_cases hxH : x ∈ H
    · simp only [r, if_pos hxH]
      exact ((hin x hxH (le_of_eq (Eq.symm h0)) hxE).resolve_left fun h' => hxK h'.1).2
    · simp only [r, if_neg hxH, if_neg hxK]
  have hcover : ∀ x ∈ E, x ∈ H ∩ E ∪ K ∩ E ∪ R := fun x hx => by
    by_cases hxH : x ∈ H
    · exact .inl (.inl ⟨hxH, hx⟩)
    have h0 : h₁ x = 0 := (hc.sign_iff_of_notMem he hxH).2.2 hx
    by_cases hxK : x ∈ K
    · exact .inl (.inr ⟨hxK, hx⟩)
    · exact .inr ⟨⟨h0, h0.ge, hxK⟩, hx⟩
  have hEc : IsClosed E := isClosed_eq hh.contMDiff.continuous continuous_const
  have hHc : IsClosed H := hc.isClosed_image_handleRegion
  have hcapc := (isDiscMap_capMap hτ hc.slab_subset hs1').continuousOn
  have hK₁ : ∀ x ∈ H, x ∈ K ∩ E → 0 ≤ h₁ x → r x = capMap e τ (-s) 0 := fun x hxH hx h1 => by
    simp only [r, if_pos hxH]
    rw [((hin x hxH h1 hx.2).resolve_right fun h' => h'.1 hx.1).2]
  have hrH : ContinuousOn r (H ∩ E) := by
    have hsym : ContinuousOn e.symm H := e.continuousOn_symm.mono fun x ⟨p, hp, hpx⟩ =>
      hpx ▸ e.map_source (hc.handleRegion_subset hp)
    have hv : ContinuousOn v H :=
      ((continuousOn_const.sub (continuousOn_const.mul hsym.snd)).div_const _).smul hsym.fst
    exact (hcapc.comp (hv.mono inter_subset_left) hvmem).congr fun x hx => if_pos hx.1
  have hrR : ContinuousOn r R := continuousOn_id.congr hR
  have hsub : ∀ x ∈ K ∩ E, x ∈ H ∨ r x = capMap e τ (-s) 0 := fun x hx =>
    (em (x ∈ H)).imp_right fun hxH => by simp only [r, if_neg hxH, if_pos hx.1]
  have hr : ContinuousOn r E := by
    set K₁ := K ∩ {x | 0 ≤ h₁ x} ∩ E
    have hrK : ContinuousOn r K₁ := continuousOn_const.congr fun x ⟨⟨hxK, h1⟩, hxE⟩ =>
      (hsub x ⟨hxK, hxE⟩).elim (fun hxH => hK₁ x hxH ⟨hxK, hxE⟩ h1) id
    have hKc₁ : IsClosed K₁ :=
      (hKc.inter (isClosed_le continuous_const hh₁.contMDiff.continuous)).inter hEc
    have hRc : IsClosed R :=
      ((isClosed_eq hh₁.contMDiff.continuous continuous_const).inter hK'c).inter hEc
    refine (((hrH.union_of_isClosed hrK (hHc.inter hEc) hKc₁).union_of_isClosed hrR
      ((hHc.inter hEc).union hKc₁) hRc)).mono fun x hx => ?_
    rcases hcover x hx with (h' | h') | h'
    · exact .inl (.inl h')
    · by_cases hxH : x ∈ H
      · exact .inl (.inl ⟨hxH, hx⟩)
      · exact .inl (.inr ⟨⟨h'.1, ((hc.sign_iff_of_notMem he hxH).2.2 hx).ge⟩, hx⟩)
    · exact .inr h'
  have hrmap : ∀ x ∈ E, h₁ (r x) = 0 := fun x hx => by
    by_cases hxH : x ∈ H
    · simp only [r, if_pos hxH]
      exact hc.apply_capMap hs1' (mem_closedBall_zero_iff.1 (hvmem x ⟨hxH, hx⟩))
    by_cases hxK : x ∈ K
    · simp only [r, if_neg hxH, if_pos hxK]
      exact hc.apply_capMap hs1' (by simp)
    · simp only [r, if_neg hxH, if_neg hxK]
      exact (hc.sign_iff_of_notMem he hxH).2.2 hx
  have hfix : ∀ z ∈ sphere (0 : ℂ) 1, r (q z) = q z := fun z hz => by
    have hx := hγ (hqs.subset (mem_image_of_mem q hz))
    refine hR _ ⟨⟨hx.1, le_of_eq (Eq.symm hx.1), fun h' => hx.2 (.inl h')⟩,
      hqz (sphere_subset_closedBall hz)⟩
  let F : ℂ → {x | h₁ x = 0} := fun z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then ⟨r (q z), hrmap _ (hqz hz)⟩
    else ⟨r (q 0), hrmap _ (hqz (mem_closedBall_self zero_le_one))⟩
  have hF : ∀ z ∈ closedBall (0 : ℂ) 1, (F z : N) = r (q z) := fun z hz => by
    simp only [F, dif_pos hz]
  have hFs : ∀ z ∈ sphere (0 : ℂ) 1, (F z : N) = q z := fun z hz =>
    (hF z (sphere_subset_closedBall hz)).trans (hfix z hz)
  obtain ⟨g, hg, -, hgr⟩ := boundsDiscIn_univ_of_injOn_sphere
    (isTopologicalManifoldWithBoundary_zeros hh₁.contMDiff hh₁.regular hh₁.isCompact_zeros)
    (F := F) (IsInducing.subtypeVal.continuousOn_iff.2 ((hr.comp hq.continuousOn hqz).congr hF))
    fun a ha b hb hab => hq.injOn (sphere_subset_closedBall ha) (sphere_subset_closedBall hb)
      (by rw [← hFs a ha, hab, hFs b hb])
  refine hno ⟨Subtype.val ∘ g, IsEmbedding.subtypeVal.comp hg,
    range_subset_iff.2 fun p => (g p).2, ?_⟩
  rw [image_comp, hgr, image_image, ← hqs]
  exact image_congr hFs

end Canon.Chartwise
