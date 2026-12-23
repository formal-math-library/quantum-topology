import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.PruneMap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ScaffoldCut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.TrivialCutBall
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.TrivialCutRim
import Canon.Other.Proofs.Lemmas.Topology.BandMerge
import Canon.Other.Proofs.Lemmas.Topology.ClosedUnionConnected

/-!
# A scaffold passed back along a cut with trivial rim

When the rim of a cut bounds a disc in the edge and spheres bound balls in the cut side, the cut
splits off a ball. A scaffold of the cut side then gives one of the side: the cores and the sheet
in the ball are dropped, the disc of the cut is not added, and the region beside the other cap
absorbs the ball.

## Main results

* `Canon.Sutured.Scaffold.exists_of_trivialCut`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h h₁ : N → ℝ}
  {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ s : ℝ}

omit [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- A connected set covered by two disjoint closed sets that meets the first lies in it. -/
private theorem subset_of_closed_cover [TopologicalSpace N] {P Q T : Set N} (hP : IsClosed P)
    (hQ : IsClosed Q) (hT : IsPreconnected T) (hcov : T ⊆ P ∪ Q) (hd : T ∩ (P ∩ Q) = ∅)
    (hne : (T ∩ P).Nonempty) : T ⊆ P := fun x hx => (hcov hx).elim id fun hxQ =>
  absurd (isPreconnected_closed_iff.1 hT P Q hP hQ hcov hne ⟨x, hx, hxQ⟩)
    (not_nonempty_iff_eq_empty.2 hd)

omit [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- With a ball split off, filling in the handle merges the inside of the ball into the region
beside the other cap, and the regions stay simply connected. -/
private theorem simplyConnectedSpace_component_of_splitBall (he : Chartwise.IsMeridianChart h e)
    (hc : Chartwise.IsHandleCut h e τ h₁) (hs : s = 1 ∨ s = -1) {K : Set N}
    (hK : K ⊆ {x | 0 ≤ h₁ x}) (hKc : IsClosed K) (hK'c : IsClosed ({x | 0 ≤ h₁ x} \ K))
    (hKsc : IsSimplyConnected (K ∩ {x | 0 < h₁ x}))
    (hcap : Chartwise.capMap e τ s '' closedBall 0 1 ⊆ K)
    (hcap' : Disjoint (Chartwise.capMap e τ (-s) '' closedBall 0 1) K) {B : Set N}
    (hB : IsClosed B) (hBd : Disjoint B (K ∪ e '' Chartwise.handleRegion τ))
    (hopen : IsOpen {x | 0 < h x})
    (hsc : ∀ y ∈ {x | 0 < h₁ x} \ B, y ∉ K →
      SimplyConnectedSpace (connectedComponentIn ({x | 0 < h₁ x} \ B) y)) :
    ∀ x ∈ {x | 0 < h x} \ B,
      SimplyConnectedSpace (connectedComponentIn ({x | 0 < h x} \ B) x) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have hτ := hc.pos
  set H := e '' Chartwise.handleRegion τ
  set D := e '' (closedBall (0 : ℂ) 1 ×ˢ {(0 : ℝ)})
  have hDsub : closedBall (0 : ℂ) 1 ×ˢ {(0 : ℝ)} ⊆ Chartwise.handleRegion τ :=
    fun p ⟨hp1, hp2⟩ => by
    rw [show p = (p.1, (0 : ℝ)) from Prod.ext rfl hp2]
    exact Chartwise.mem_handleRegion_zero hτ (mem_closedBall_zero_iff.1 hp1)
  have hDcl : IsClosed D := (((isCompact_closedBall (0 : ℂ) 1).prod
    isCompact_singleton).image_of_continuousOn
      (e.continuousOn.mono (hDsub.trans hc.handleRegion_subset))).isClosed
  -- all regions of the cut side are simply connected
  set V := {x | 0 < h₁ x} \ B
  have hV : ∀ y ∈ V, SimplyConnectedSpace (connectedComponentIn V y) := fun y hy => by
    by_cases hyK : y ∈ K
    swap
    · exact hsc y hy hyK
    have hsub : connectedComponentIn V y ⊆ K := by
      refine subset_of_closed_cover hKc hK'c isPreconnected_connectedComponentIn
        (fun z hz => (em (z ∈ K)).imp id fun hzK =>
          ⟨(show 0 < h₁ z from (connectedComponentIn_subset _ _ hz).1).le, hzK⟩) ?_
        ⟨y, mem_connectedComponentIn hy, hyK⟩
      exact eq_empty_iff_forall_notMem.2 fun z hz => hz.2.2.2 hz.2.1
    rw [show connectedComponentIn V y = K ∩ {x | 0 < h₁ x} from
      Subset.antisymm (fun z hz => ⟨hsub hz, (connectedComponentIn_subset _ _ hz).1⟩)
        (hKsc.isPathConnected.isConnected.isPreconnected.subset_connectedComponentIn ⟨hyK, hy.1⟩
          fun z hz => ⟨hz.2, fun hzB => disjoint_left.1 hBd hzB (.inl hz.1)⟩)]
    exact hKsc
  obtain ⟨Θ⟩ := hc.nonempty_homeomorph_pos_diff he hB (hBd.mono_right subset_union_right)
  set U := {x | 0 < h x} \ (B ∪ D)
  have hUsc : ∀ y ∈ U, IsSimplyConnected (connectedComponentIn U y) := fun y hy =>
    simplyConnectedSpace_component_of_homeomorph Θ hV hy
  -- a thin band about the disc
  have hsrcB : closedBall (0 : ℂ) 1 ×ˢ {(0 : ℝ)} ⊆ e.source ∩ e ⁻¹' Bᶜ := fun p hp =>
    ⟨hc.handleRegion_subset (hDsub hp),
      fun hpB => disjoint_left.1 hBd hpB (.inr (mem_image_of_mem e (hDsub hp)))⟩
  obtain ⟨τ₀, hτ₀, hτ₀sub⟩ := Chartwise.exists_slab_subset
    (e.isOpen_inter_preimage hB.isOpen_compl) hsrcB
  obtain ⟨ε, hε, hεH⟩ : ∃ ε > (0 : ℝ), ∀ t : ℝ, |t| < ε → Chartwise.handleModel τ (0, t) < 0 := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), Chartwise.handleModel τ (0, t) < 0 :=
      ((Chartwise.contDiff_handleModel τ).continuous.comp
        (continuous_const.prodMk continuous_id)).continuousAt.eventually_lt_const
        (Chartwise.handleModel_neg 0)
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨ε, hε, fun t ht => hb (by simpa using ht)⟩
  set δ := min τ₀ (min ε τ)
  have hδ : 0 < δ := lt_min hτ₀ (lt_min hε hτ)
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hss : s * s = 1 := by rw [← abs_mul_abs_self, hs1, one_mul]
  have habs : ∀ t : ℝ, |s * t| = |t| := fun t => by rw [abs_mul, hs1, one_mul]
  set J₁ := {t : ℝ | s * t ∈ Ioo 0 δ}
  set J₂ := {t : ℝ | -s * t ∈ Ioo 0 δ}
  set S := ball (0 : ℂ) 1 ×ˢ Ioo (-δ) δ
  have hJ : ∀ a : ℝ, Convex ℝ {t : ℝ | a * t ∈ Ioo 0 δ} := fun a =>
    (convex_Ioo 0 δ).is_linear_preimage ⟨fun t u => mul_add a t u, fun c t => mul_left_comm a c t⟩
  have hJS : ∀ t, t ∈ J₁ ∪ J₂ → t ∈ Ioo (-δ) δ ∧ t ≠ 0 := fun t ht => by
    have h1 : |s * t| < δ ∧ t ≠ 0 := by
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨(abs_of_pos h1).trans_lt h2, fun h0 => by simp [h0] at h1⟩
      · exact ⟨by rw [← abs_neg, ← neg_mul, abs_of_pos h1]; exact h2,
          fun h0 => by simp [h0] at h1⟩
    rw [habs] at h1
    exact ⟨abs_lt.1 h1.1, h1.2⟩
  have hSsl : S ⊆ e.source ∩ e ⁻¹' Bᶜ := fun p ⟨hp1, hp2⟩ => hτ₀sub τ₀ le_rfl
    ⟨mem_closedBall_zero_iff.2 ((mem_ball_zero_iff.1 hp1).le.trans (by linarith)),
      abs_le.1 ((abs_lt.2 hp2).le.trans (min_le_left _ _))⟩
  have hSe : S ⊆ e.source := hSsl.trans inter_subset_left
  set W := e '' S
  have hW : IsOpen W :=
    e.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_Ioo) hSe
  have hWpos : W ⊆ {x | 0 < h x} \ B := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(he.pos_iff p (hSe hp)).2 (mem_ball_zero_iff.1 hp.1), (hSsl hp).2⟩
  have hcapW : W ∩ U = e '' (ball 0 1 ×ˢ J₁) ∪ e '' (ball 0 1 ×ˢ J₂) := by
    ext x
    constructor
    · rintro ⟨⟨⟨w, t⟩, hp, rfl⟩, hxU⟩
      have ht : t ≠ 0 := fun h0 =>
        hxU.2 (.inr ⟨(w, t), ⟨ball_subset_closedBall hp.1, h0⟩, rfl⟩)
      have h1 : |s * t| < δ := (habs t).trans_lt (abs_lt.2 hp.2)
      rcases lt_or_gt_of_ne (show s * t ≠ 0 from
        mul_ne_zero (fun h0 => by simp [h0] at hs1) ht) with hst | hst
      · refine .inr ⟨(w, t), ⟨hp.1, ?_, ?_⟩, rfl⟩
        · show 0 < -s * t
          linarith
        · show -s * t < δ
          linarith [(abs_lt.1 h1).1]
      · exact .inl ⟨(w, t), ⟨hp.1, hst, (abs_lt.1 h1).2⟩, rfl⟩
    · rw [← image_union, ← prod_union]
      rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
      have hp : p ∈ S := ⟨hp1, (hJS _ hp2).1⟩
      refine ⟨mem_image_of_mem e hp, (hWpos (mem_image_of_mem e hp)).1, ?_⟩
      rintro (hpB | ⟨q, hq, hqp⟩)
      · exact (hSsl hp).2 hpB
      · exact (hJS _ hp2).2 ((congrArg Prod.snd (e.injOn (hc.handleRegion_subset (hDsub hq))
          (hSe hp) hqp)).symm.trans hq.2)
  have hWsc : IsSimplyConnected W := by
    let g : S → N := fun p => e p.1
    have hg : IsEmbedding g :=
      e.isOpenEmbedding_restrict.isEmbedding.comp (IsEmbedding.inclusion hSe)
    have : ContractibleSpace S :=
      ((convex_ball (0 : ℂ) 1).prod (convex_Ioo (-δ) δ)).contractibleSpace
      ⟨((0 : ℂ), (0 : ℝ)), mem_ball_self one_pos, by linarith, hδ⟩
    have hr : range g = W := by
      rw [show g = e ∘ Subtype.val from rfl, range_comp, Subtype.range_coe]
    exact ((Homeomorph.setCongr hr).symm.trans
      hg.toHomeomorph.symm).toHomotopyEquiv.simplyConnectedSpace
  have hne₀ : ∀ a : ℝ, a * a = 1 → a * (a * (δ / 2)) ∈ Ioo 0 δ := fun a ha => by
    rw [← mul_assoc, ha, one_mul]
    exact ⟨half_pos hδ, half_lt_self hδ⟩
  have hJsub : ∀ a : ℝ, a = s ∨ a = -s → {t : ℝ | a * t ∈ Ioo 0 δ} ⊆ Ioo (-δ) δ :=
    fun a ha t ht => by
    rcases ha with rfl | rfl
    exacts [(hJS t (.inl ht)).1, (hJS t (.inr ht)).1]
  have hpc : ∀ a : ℝ, a * a = 1 → (a = s ∨ a = -s) →
      IsPathConnected (e '' (ball (0 : ℂ) 1 ×ˢ {t : ℝ | a * t ∈ Ioo 0 δ})) := fun a ha ha' =>
    (((convex_ball (0 : ℂ) 1).prod (hJ a)).isPathConnected
      ⟨(0, a * (δ / 2)), mem_ball_self one_pos, hne₀ a ha⟩).image'
        (e.continuousOn.mono fun p hp => hSe ⟨hp.1, hJsub a ha' hp.2⟩)
  set w₁ := e ((0 : ℂ), s * (δ / 2))
  set w₂ := e ((0 : ℂ), -s * (δ / 2))
  have hw₁ : w₁ ∈ e '' (ball (0 : ℂ) 1 ×ˢ J₁) :=
    mem_image_of_mem e ⟨mem_ball_self one_pos, hne₀ s hss⟩
  have hw₂ : w₂ ∈ e '' (ball (0 : ℂ) 1 ×ˢ J₂) :=
    mem_image_of_mem e ⟨mem_ball_self one_pos, hne₀ (-s) (by rw [neg_mul_neg, hss])⟩
  -- the two halves lie in different regions
  set P := K ∪ e '' (Chartwise.handleRegion τ ∩ {p | 0 ≤ s * p.2})
  set Q := ({x | 0 ≤ h₁ x} \ K) ∪ e '' (Chartwise.handleRegion τ ∩ {p | s * p.2 ≤ 0})
  have hhalf : ∀ G : Set (ℂ × ℝ), IsClosed G → IsClosed (e '' (Chartwise.handleRegion τ ∩ G)) :=
    fun G hG => (((Chartwise.isCompact_handleRegion τ).inter_right hG).image_of_continuousOn
      (e.continuousOn.mono (inter_subset_left.trans hc.handleRegion_subset))).isClosed
  have hP : IsClosed P := hKc.union (hhalf _ (isClosed_le continuous_const (by fun_prop)))
  have hQ : IsClosed Q := hK'c.union (hhalf _ (isClosed_le (by fun_prop) continuous_const))
  have hPQ : ∀ x ∈ U, x ∈ P → x ∉ Q := by
    intro x hxU hxP hxQ
    have hon : ∀ {σ : ℝ} {w : ℂ} {p : ℂ × ℝ}, |σ| = 1 → w ∈ closedBall (0 : ℂ) 1 →
        p ∈ Chartwise.handleRegion τ → Chartwise.capMap (e : ℂ × ℝ → N) τ σ w = e p →
        ∃ r > 0, p.2 = σ * r := fun {σ w p} hσ hw hp hwp =>
      ⟨_, (Chartwise.handleHeight_mem hτ (mem_closedBall_zero_iff.1 hw)).1,
        (congrArg Prod.snd (e.injOn (hc.slab_subset (Chartwise.mem_slab_of_height hτ
          (mem_closedBall_zero_iff.1 hw) hσ.le)) (hc.handleRegion_subset hp) hwp)).symm⟩
    rcases hxP with hxK | ⟨p, ⟨hp, hp0⟩, rfl⟩
    · rcases hxQ with hxK' | ⟨p, ⟨hp, hp0⟩, rfl⟩
      · exact hxK'.2 hxK
      rcases hc.mem_cap_of_mem_handleRegion hs hp (hK hxK) with ⟨w, hw, hwp⟩ | hm
      · obtain ⟨r, hr, hpr⟩ := hon hs1 hw hp hwp
        have : s * p.2 ≤ 0 := hp0
        rw [hpr, ← mul_assoc, hss, one_mul] at this
        linarith
      · exact disjoint_left.1 hcap' hm hxK
    · rcases hxQ with hxK' | ⟨q, ⟨hq, hq0⟩, hqp⟩
      · rcases hc.mem_cap_of_mem_handleRegion hs hp hxK'.1 with hm | ⟨w, hw, hwp⟩
        · exact hxK'.2 (hcap hm)
        obtain ⟨r, hr, hpr⟩ := hon (by rw [abs_neg, hs1]) hw hp hwp
        have : 0 ≤ s * p.2 := hp0
        rw [hpr, ← mul_assoc, mul_neg, hss] at this
        linarith
      · have hpq := e.injOn (hc.handleRegion_subset hq) (hc.handleRegion_subset hp) hqp
        subst hpq
        have h0 : s * q.2 = 0 := le_antisymm hq0 hp0
        have h2 : q.2 = 0 := by
          rcases mul_eq_zero.1 h0 with h' | h'
          · simp [h'] at hs1
          · exact h'
        exact hxU.2 (.inr ⟨q, ⟨mem_closedBall_zero_iff.2 hp.1, h2⟩, rfl⟩)
  have hcov : U ⊆ P ∪ Q := fun x hx => by
    by_cases hxH : x ∈ H
    · obtain ⟨p, hp, rfl⟩ := hxH
      exact (le_total 0 (s * p.2)).imp (fun h' => .inr (mem_image_of_mem e ⟨hp, h'⟩))
        fun h' => .inr (mem_image_of_mem e ⟨hp, h'⟩)
    · have h0 : 0 ≤ h₁ x := ((hc.sign_iff_of_notMem he hxH).1.2 hx.1).le
      exact (em (x ∈ K)).imp .inl fun h' => .inl ⟨h0, h'⟩
  have hhr : ∀ a : ℝ, |a| = 1 → ((0 : ℂ), a * (δ / 2)) ∈ Chartwise.handleRegion τ := fun a ha => by
    have hle : |a * (δ / 2)| < δ := by
      rw [abs_mul, ha, one_mul, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    exact ⟨by simp, hle.le.trans ((min_le_right _ _).trans (min_le_right _ _)),
      (hεH _ (hle.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le⟩
  have hne : connectedComponentIn U w₁ ≠ connectedComponentIn U w₂ := fun heq => by
    have hw₁U : w₁ ∈ U := (hcapW.superset (.inl hw₁)).2
    have hw₂U : w₂ ∈ U := (hcapW.superset (.inr hw₂)).2
    have hsubP : connectedComponentIn U w₁ ⊆ P := by
      refine subset_of_closed_cover hP hQ isPreconnected_connectedComponentIn
        ((connectedComponentIn_subset _ _).trans hcov) ?_ ⟨w₁, mem_connectedComponentIn hw₁U,
          .inr (mem_image_of_mem e ⟨hhr s hs1, ?_⟩)⟩
      · exact eq_empty_iff_forall_notMem.2 fun z hz =>
          hPQ z (connectedComponentIn_subset _ _ hz.1) hz.2.1 hz.2.2
      · show 0 ≤ s * (s * (δ / 2))
        rw [← mul_assoc, hss, one_mul]
        exact (half_pos hδ).le
    refine hPQ w₂ hw₂U (hsubP (heq ▸ mem_connectedComponentIn hw₂U))
      (.inr (mem_image_of_mem e ⟨hhr (-s) (by rw [abs_neg, hs1]), ?_⟩))
    show s * (-s * (δ / 2)) ≤ 0
    rw [← mul_assoc, mul_neg, hss]
    linarith
  have hU : IsOpen U := hopen.sdiff (hB.union hDcl)
  have hfill : U ∪ W = {x | 0 < h x} \ B := by
    refine Subset.antisymm (union_subset (fun x hx => ⟨hx.1, fun h' => hx.2 (.inl h')⟩) hWpos)
      fun x hx => ?_
    by_cases hxD : x ∈ D
    · obtain ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩ := hxD
      obtain rfl : t = 0 := ht
      exact .inr (mem_image_of_mem e ⟨mem_ball_zero_iff.2 ((he.pos_iff _
        (hc.handleRegion_subset (hDsub ⟨hw, rfl⟩))).1 hx.1), neg_lt_zero.2 hδ, hδ⟩)
    · exact .inl ⟨hx.1, fun h' => h'.elim hx.2 hxD⟩
  intro x hx
  rw [← hfill] at hx ⊢
  exact isSimplyConnected_component_union_band hU hW hcapW hWsc (hpc s hss (.inl rfl))
    (hpc (-s) (by rw [neg_mul_neg, hss]) (.inr rfl)) hw₁ hw₂ hne hUsc hx

namespace Scaffold

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- The part of a core in the side is connected. -/
private theorem isPreconnected_core_side (S : Scaffold h₁) (hh₁ : Chartwise.IsCompactSide h₁)
    (i : Fin S.card) : IsPreconnected {x | 0 ≤ h₁ x ∧ 0 ≤ S.core i x} := by
  obtain ⟨E⟩ := S.mouth i
  have hmouth : IsPreconnected {x | h₁ x = 0 ∧ 0 ≤ S.core i x} := by
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall (0 : ℂ) 1).isPreconnected
    have : PreconnectedSpace {x | h₁ x = 0 ∧ 0 ≤ S.core i x} :=
      E.symm.surjective.denseRange.preconnectedSpace E.symm.continuous
    exact isPreconnected_iff_preconnectedSpace.2 this
  have hk : IsClosed {x | 0 ≤ S.core i x} :=
    isClosed_le continuous_const (S.contMDiff_core i).continuous
  refine isPreconnected_of_union_of_inter (B := {x | h₁ x ≤ 0 ∧ 0 ≤ S.core i x})
    ((isClosed_le continuous_const hh₁.contMDiff.continuous).inter hk)
    ((isClosed_le hh₁.contMDiff.continuous continuous_const).inter hk) ?_ ?_
  · convert (S.isStage i).isConnected.2 using 1
    ext x
    exact ⟨fun h => h.elim (·.2) (·.2), fun h =>
      (le_total 0 (h₁ x)).imp (fun h' => ⟨h', h⟩) fun h' => ⟨h', h⟩⟩
  · convert hmouth using 1
    ext x
    exact ⟨fun h => ⟨le_antisymm h.2.1 h.1.1, h.1.2⟩, fun h => ⟨⟨h.1.ge, h.2⟩, h.1.le, h.2⟩⟩

/-- A scaffold of a cut side whose cores and sheet miss the handle of a cut with trivial rim gives
one of the side, with some of the cores, when spheres bound balls in the cut side. -/
theorem exists_of_trivialCut (S : Scaffold h₁) (hh : Chartwise.IsCompactSide h)
    (hh₁ : Chartwise.IsCompactSide h₁) (hb : Chartwise.SpheresBoundBalls {x | 0 < h₁ x})
    (he : Chartwise.IsMeridianChart h e) (hc : Chartwise.IsHandleCut h e τ h₁)
    (hrim : BoundsDiscIn {x | h x = 0} ((fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1))
    (hcores : ∀ i, ∀ x ∈ e '' Chartwise.handleRegion τ, S.core i x < 0)
    (hsheet : Disjoint S.sheet (e '' Chartwise.handleRegion τ)) :
    ∃ S' : Scaffold h, ∀ i, ∃ j, S'.core i = S.core j := by
  classical
  obtain ⟨s, hs, K, hK, hKc, hK'c, hKsc, hcap, hcap'⟩ := hc.exists_splitBall hh hh₁ hb he hrim
  set H := e '' Chartwise.handleRegion τ
  set K' := {x | 0 ≤ h₁ x} \ K
  have hpos : ∀ x ∉ H, 0 < h₁ x ↔ 0 < h x := fun x hx => (hc.sign_iff_of_notMem he hx).1
  have hzero : ∀ x ∉ H, h₁ x = 0 ↔ h x = 0 := fun x hx => (hc.sign_iff_of_notMem he hx).2
  have hnn : ∀ x ∉ H, 0 ≤ h₁ x ↔ 0 ≤ h x := fun x hx => by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, hpos x hx, hzero x hx, @eq_comm _ (0 : ℝ)]
  have hcore : ∀ {i x}, 0 ≤ S.core i x → x ∉ H := fun hk hx => (hcores _ _ hx).not_ge hk
  have hcont : ∀ i, Continuous (S.core i) := fun i => (S.contMDiff_core i).continuous
  have hinK : ∀ T : Set N, IsPreconnected T → T ⊆ {x | 0 ≤ h₁ x} → (T ∩ K).Nonempty → T ⊆ K :=
    fun T hT hTs hne => subset_of_closed_cover hKc hK'c hT
      (fun z hz => (em (z ∈ K)).imp id fun h' => ⟨hTs hz, h'⟩)
      (eq_empty_iff_forall_notMem.2 fun z hz => hz.2.2.2 hz.2.1) hne
  have hinK' : ∀ T : Set N, IsPreconnected T → T ⊆ {x | 0 ≤ h₁ x} → (T ∩ K').Nonempty →
      T ⊆ K' := fun T hT hTs ⟨z, hz, hz'⟩ y hy =>
    ⟨hTs hy, fun hyK => hz'.2 (hinK T hT hTs ⟨y, hy, hyK⟩ hz)⟩
  -- the cores off the ball
  let I := {i : Fin S.card // Disjoint {x | 0 ≤ h₁ x ∧ 0 ≤ S.core i x} K}
  let σ : Fin (Fintype.card I) → Fin S.card := fun i => ((Fintype.equivFin I).symm i).1
  have hσ : Injective σ := Subtype.val_injective.comp (Fintype.equivFin I).symm.injective
  have hσK : ∀ {i x}, 0 ≤ S.core (σ i) x → x ∉ K := fun {i x} hk hx =>
    disjoint_left.1 ((Fintype.equivFin I).symm i).2 ⟨hK hx, hk⟩ hx
  have hrest : ∀ x ∈ K', ∀ j, 0 ≤ S.core j x → ∃ i, σ i = j := fun x hx j hk => by
    by_cases hj : Disjoint {x | 0 ≤ h₁ x ∧ 0 ≤ S.core j x} K
    · exact ⟨Fintype.equivFin I ⟨j, hj⟩, by simp [σ]⟩
    · obtain ⟨y, hy, hyK⟩ := not_disjoint_iff.1 hj
      exact absurd (hinK _ (S.isPreconnected_core_side hh₁ j) (fun z hz => hz.1) ⟨y, hy, hyK⟩
        ⟨hx.1, hk⟩) hx.2
  set A := S.sheet ∩ K' ∪ ⋃ i, {x | 0 ≤ S.core (σ i) x}
  have hcl : IsClosed {x | ∀ i, S.core i x ≤ 0} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (hcont i) continuous_const
  have hold : IsClosed S.sheet := IsClosed.inter
    ((isClosed_le continuous_const hh₁.contMDiff.continuous).inter hcl)
    (isClosed_singleton.preimage S.contMDiff.continuous)
  have hA : IsClosed A := (hold.inter hK'c).union
    (isClosed_iUnion_of_finite fun i => isClosed_le continuous_const (hcont (σ i)))
  have hAd : Disjoint A (K ∪ H) := by
    refine disjoint_left.2 fun x hx => ?_
    rintro (hxK | hxH)
    · rcases hx with hx | hx
      · exact hx.2.2 hxK
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact hσK hi hxK
    · rcases hx with hx | hx
      · exact disjoint_left.1 hsheet hx.1 hxH
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact hcore hi hxH
  set core' : Fin (Fintype.card I) → N → ℝ := fun i => S.core (σ i)
  set Sn := offCoresOf h core'
  have hSn : IsClosed Sn := by
    refine (isClosed_le continuous_const hh.contMDiff.continuous).inter ?_
    show IsClosed {x | ∀ i, core' i x ≤ 0}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (hcont (σ i)) continuous_const
  have hoff : ∀ x ∈ Sn, x ∉ K ∪ H → x ∈ K' ∧ x ∈ offCoresOf h₁ S.core := fun x hx hxP => by
    have h' : x ∈ K' := ⟨(hnn x fun hm => hxP (.inr hm)).2 hx.1, fun hm => hxP (.inl hm)⟩
    refine ⟨h', h'.1, fun j => not_lt.1 fun hj => ?_⟩
    obtain ⟨i, rfl⟩ := hrest x h' j hj.le
    exact (hx.2 i).not_gt hj
  obtain ⟨ψ, hψs, hψ⟩ := exists_circleMap_eq_one_iff S.contMDiff (A := A) hSn hA
    (hKc.union hc.isClosed_image_handleRegion) hAd
    (fun x hx hxP => S.norm_eq_one x (hoff x hx hxP).2)
    fun x hx hxP h1 => .inl ⟨⟨(hoff x hx hxP).2, h1⟩, (hoff x hx hxP).1⟩
  have hAK : ∀ x ∈ A, x ∉ K ∪ H := fun x hx => disjoint_left.1 hAd hx
  have hsub : S.sheet ∩ K' ⊆ Sn := fun x hx =>
    ⟨(hnn x (disjoint_left.1 hsheet hx.1)).1 hx.2.1, fun i => hx.1.1.2 (σ i)⟩
  have hsheetEq : sheetOf h core' ψ = S.sheet ∩ K' := Set.ext fun x =>
    ⟨fun hx => by
      obtain ⟨h1, hxA⟩ := (hψ x hx.1).2.1.1 hx.2
      exact ⟨⟨(hoff x hx.1 (hAK x hxA)).2, h1⟩, (hoff x hx.1 (hAK x hxA)).1⟩,
    fun hx => ⟨hsub hx, (hψ x (hsub hx)).2.1.2 ⟨hx.1.2, .inl hx⟩⟩⟩
  have hH : ∀ x ∈ S.sheet ∩ K', x ∉ H := fun x hx => disjoint_left.1 hsheet hx.1
  have hnear : ∀ x ∈ S.sheet ∩ K', (fun y => (ψ y).im) =ᶠ[𝓝 x] fun y => (S.disc y).im :=
    fun x hx => ((hψ x (hsub hx)).2.2 (.inl hx)).mono fun y hy => congrArg Complex.im hy
  have hcomp : ∀ x ∈ S.sheet ∩ K', connectedComponentIn (sheetOf h core' ψ) x =
      connectedComponentIn S.sheet x ∧ connectedComponentIn S.sheet x ⊆ K' := fun x hx => by
    have hsub' : connectedComponentIn S.sheet x ⊆ K' :=
      hinK' _ isPreconnected_connectedComponentIn
        (fun y hy => (connectedComponentIn_subset _ _ hy).1.1)
        ⟨x, mem_connectedComponentIn hx.1, hx.2⟩
    rw [hsheetEq]
    exact ⟨Subset.antisymm (connectedComponentIn_mono x inter_subset_left)
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx.1)
        (subset_inter (connectedComponentIn_subset _ _) hsub')), hsub'⟩
  have him₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (S.disc y).im :=
    Complex.imCLM.contMDiff.comp S.contMDiff
  have hcoll : ∀ i x, 0 < h x → core' i x = 0 → ψ x = S.disc x := fun i x h0 hk =>
    ((hψ x ⟨h0.le, fun j => by
      rcases eq_or_ne j i with rfl | hne
      · exact hk.le
      · exact (not_le.1 fun hj => disjoint_left.1 (S.disjoint (hσ.ne hne)) hj hk.ge).le⟩).2.2
      (.inr (mem_iUnion.2 ⟨i, hk.ge⟩))).eq_of_nhds
  have hreg : regionsOf h core' ψ = {x | 0 < h x} \ A := by
    ext x
    constructor
    · rintro ⟨h0, hk, h1⟩
      refine ⟨h0, fun hxA => ?_⟩
      rcases hxA with hx | hx
      · exact h1 ((hψ x ⟨h0.le, fun i => (hk i).le⟩).2.1.2 ⟨hx.1.2, .inl hx⟩)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact (hk i).not_ge hi
    · rintro ⟨h0, hn⟩
      have hk : ∀ i, core' i x < 0 := fun i =>
        not_le.1 fun hi => hn (.inr (mem_iUnion.2 ⟨i, hi⟩))
      exact ⟨h0, hk, fun h1 => hn
        ((hψ x ⟨(show 0 < h x from h0).le, fun i => (hk i).le⟩).2.1.1 h1).2⟩
  set V := {x | 0 < h₁ x} \ A
  set R₁ := regionsOf h₁ S.core S.disc
  have hVR : ∀ x ∈ K', x ∈ V ↔ x ∈ R₁ := fun x hx => by
    constructor
    · rintro ⟨h0, hn⟩
      have hk : ∀ j, S.core j x < 0 := fun j => not_le.1 fun hj => by
        obtain ⟨i, rfl⟩ := hrest x hx j hj
        exact hn (.inr (mem_iUnion.2 ⟨i, hj⟩))
      exact ⟨h0, hk, fun h1 =>
        hn (.inl ⟨⟨⟨(show 0 < h₁ x from h0).le, fun j => (hk j).le⟩, h1⟩, hx⟩)⟩
    · rintro ⟨h0, hk, h1⟩
      refine ⟨h0, ?_⟩
      rintro (hs' | hk')
      exacts [h1 hs'.1.2, (mem_iUnion.1 hk').elim fun i hi => (hk (σ i)).not_ge hi]
  have hVsc : ∀ y ∈ V, y ∉ K → SimplyConnectedSpace (connectedComponentIn V y) :=
    fun y hy hyK => by
    have hy' : y ∈ K' := ⟨(show 0 < h₁ y from hy.1).le, hyK⟩
    have h₁V : connectedComponentIn V y ⊆ K' := hinK' _ isPreconnected_connectedComponentIn
      (fun z hz => (show 0 < h₁ z from (connectedComponentIn_subset _ _ hz).1).le)
      ⟨y, mem_connectedComponentIn hy, hy'⟩
    have h₁R : connectedComponentIn R₁ y ⊆ K' := hinK' _ isPreconnected_connectedComponentIn
      (fun z hz => (show 0 < h₁ z from (connectedComponentIn_subset _ _ hz).1).le)
      ⟨y, mem_connectedComponentIn ((hVR y hy').1 hy), hy'⟩
    rw [show connectedComponentIn V y = connectedComponentIn R₁ y from Subset.antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hy)
        fun z hz => (hVR z (h₁V hz)).1 (connectedComponentIn_subset _ _ hz))
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn ((hVR y hy').1 hy))
        fun z hz => (hVR z (h₁R hz)).2 (connectedComponentIn_subset _ _ hz))]
    exact S.simplyConnected y ((hVR y hy').1 hy)
  refine ⟨{
    card := Fintype.card I
    core := core'
    disc := ψ
    isStage := fun i => S.isStage (σ i)
    disjoint := fun i j hij => S.disjoint (hσ.ne hij)
    core_transverse := fun i x h0 hk => surjective_mfderiv_of_handleCut hh hh₁ he hc
      (S.contMDiff_core (σ i)) (hcore hk.ge) h0
      (S.core_transverse (σ i) x ((hzero x (hcore hk.ge)).2 h0) hk)
    mouth := fun i => by
      obtain ⟨f⟩ := S.mouth (σ i)
      refine ⟨(Homeomorph.setCongr ?_).trans f⟩
      ext x
      exact ⟨fun hx => ⟨(hzero x (hcore hx.2)).2 hx.1, hx.2⟩,
        fun hx => ⟨(hzero x (hcore hx.2)).1 hx.1, hx.2⟩⟩
    finger := fun i => exists_finger_of_handleCut he hc (hcores (σ i)) (S.finger (σ i))
    discsRetreat := fun i => by
      have hset : {x | 0 ≤ h x ∧ 0 ≤ core' i x} = {x | 0 ≤ h₁ x ∧ 0 ≤ S.core (σ i) x} :=
        Set.ext fun x => and_congr_left fun hk => (hnn x (hcore hk)).symm
      rw [hset]
      exact (hc.discsRetreat_side he hh hh₁).trans (S.discsRetreat (σ i)) fun x hx => hx.1
    contMDiff := hψs
    norm_eq_one := fun x hx => (hψ x hx).1
    regular := fun x hx => by
      rw [(hnear x (hsheetEq.subset hx)).mfderiv_eq]
      exact S.regular x (hsheetEq.subset hx).1
    transverse_edge := fun x hx h0 => by
      have h' := hsheetEq.subset hx
      rw [((EventuallyEq.refl (𝓝 x) h).prodMk (hnear x h')).mfderiv_eq]
      exact surjective_mfderiv_of_handleCut hh hh₁ he hc him₁ (hH x h') h0
        (S.transverse_edge x h'.1 ((hzero x (hH x h')).2 h0))
    transverse_core := fun i x hx hk => by
      have h' := hsheetEq.subset hx
      rw [((EventuallyEq.refl (𝓝 x) (core' i)).prodMk (hnear x h')).mfderiv_eq]
      exact S.transverse_core (σ i) x h'.1 hk
    transverse_mouth := fun i x hx h0 hk => by
      have h' := hsheetEq.subset hx
      rw [((EventuallyEq.refl (𝓝 x) h).prodMk ((EventuallyEq.refl (𝓝 x) (core' i)).prodMk
        (hnear x h'))).mfderiv_eq]
      exact surjective_mfderiv_of_handleCut hh hh₁ he hc
        ((S.contMDiff_core (σ i)).prodMk_space him₁) (hH x h') h0
        (S.transverse_mouth (σ i) x h'.1 ((hzero x (hH x h')).2 h0) hk)
    isDisc := fun x hx => by
      rw [(hcomp x (hsheetEq.subset hx)).1]
      exact S.isDisc x (hsheetEq.subset hx).1
    simplyConnected := fun x hx => by
      rw [hreg] at hx ⊢
      exact simplyConnectedSpace_component_of_splitBall he hc hs hK hKc hK'c hKsc hcap hcap' hA
        hAd hh.isOpen_pos hVsc x hx
    isPreconnected_collar := fun i => by
      have heq : {x | 0 < h x ∧ core' i x = 0 ∧ ψ x ≠ 1} =
          {x | 0 < h₁ x ∧ S.core (σ i) x = 0 ∧ S.disc x ≠ 1} := by
        ext x
        refine ⟨fun ⟨h0, hk, h1⟩ => ⟨(hpos x (hcore hk.ge)).2 h0, hk, hcoll i x h0 hk ▸ h1⟩,
          fun ⟨h0, hk, h1⟩ => ?_⟩
        have h0' := (hpos x (hcore hk.ge)).1 h0
        exact ⟨h0', hk, (hcoll i x h0' hk).symm ▸ h1⟩
      exact heq ▸ S.isPreconnected_collar (σ i)
    isPreconnected_bottom := fun x hx => by
      have h' := hsheetEq.subset hx
      rw [(hcomp x h').1]
      convert S.isPreconnected_bottom x h'.1 using 1
      ext y
      refine and_congr_right fun hy => ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨j, hj⟩ => ?_⟩
      obtain ⟨i, rfl⟩ := hrest y ((hcomp x h').2 hy) j (le_of_eq (Eq.symm hj))
      exact ⟨i, hj⟩
    essential := fun x hx hfree => by
      have h' := hsheetEq.subset hx
      rw [(hcomp x h').1] at hfree ⊢
      have hyH : ∀ y ∈ connectedComponentIn S.sheet x, y ∉ H := fun y hy =>
        disjoint_left.1 hsheet (connectedComponentIn_subset _ _ hy)
      obtain ⟨⟨f, hf⟩, hno⟩ := S.essential x h'.1 fun j => disjoint_left.2 fun y hy hk => by
        obtain ⟨i, rfl⟩ := hrest y ((hcomp x h').2 hy) j (le_of_eq (Eq.symm hk))
        exact disjoint_left.1 (hfree i) hy hk
      refine ⟨⟨f, fun z => (hzero _ (hyH _ (f z).2)).symm.trans (hf z)⟩, ?_⟩
      have hrim' : connectedComponentIn S.sheet x ∩ {y | h y = 0} =
          connectedComponentIn S.sheet x ∩ {y | h₁ y = 0} :=
        Set.ext fun y => and_congr_right fun hy => (hzero y (hyH y hy)).symm
      rw [hrim']
      exact hc.not_boundsDiscIn_of_splitBall he hh hh₁ hs hKc hK'c hcap hcap'
        (fun y hy => ⟨hy.2, fun hm => hm.elim ((hcomp x h').2 hy.1).2 (hyH y hy.1)⟩) hno },
    fun i => ⟨σ i, rfl⟩⟩

end Scaffold

end Canon.Sutured
