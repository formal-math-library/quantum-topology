import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerCopyPart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerPattern

/-!
# The sutures of the collar of a cornered cut on the lines of the window

Between the seams a line of the window is in the sutures of the collar where it is an old suture,
and elsewhere has one end in them. So the sutures over a circle of the rim are one component, and
from each other point over it a piece of its line leads to a seam and misses them.

Original definition: the collar in the level argument for the genus bound in zero surgery.

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsThin.line_mem_sutures_iff`
* `Canon.Sutured.CutCollar.Bounds.IsThin.connectedComponentIn_sutures`
* `Canon.Sutured.CutCollar.Bounds.IsThin.exists_disjoint_segment`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar.Bounds.IsThin

open Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {C : CutCollar P φ} {B : C.Bounds} {c ε : ℝ} (hB : B.IsThin c ε)
include hB

omit hB in
/-- The sutures of the collar are in its edge and in the old one. -/
theorem collar_sutures_subset {y : N} (hy : y ∈ (P.cornerCut φ c ε true).sutures) :
    y ∈ (P.cornerCut φ c ε true).edge ∧ P.height y = 0 :=
  hy.elim (fun h => ⟨Or.inl ⟨h.1.1, h.2⟩, h.1.1⟩) fun h => ⟨Or.inr h.1.2, h.1.1⟩

/-- The sutures of the collar on the lines of the window. -/
theorem line_mem_sutures_iff (hφ : P.IsSheet φ) (l : P.rim φ) {u : ℝ}
    (hu : |u| ≤ C.wall (ε / c)) :
    (C.line (l, u)).1 ∈ (P.cornerCut φ c ε true).sutures ↔
      P.sign l.1 = 0 ∨ |u| = C.wall (ε / c) ∧ u * P.sign l.1 ≤ 0 := by
  have hW := (C.wall_pos_lt (div_pos hB.width_pos hB.height_pos) hB.div_le_width).2
  have hval : (CutCollar.middle u).1 = u := CutCollar.middle_eq (by linarith)
  have hold : P.sign l.1 = 0 → (C.line (l, u)).1 ∈ (P.cornerCut φ c ε true).sutures := fun h =>
    Or.inl ⟨⟨(C.line (l, u)).2, (C.sign_window_eq_zero_iff l _).2 h⟩, (hB.line_mem_edge hφ l hu).2⟩
  by_cases hseam : |u| = C.wall (ε / c)
  · have hiff := hB.window_mem_sutures_iff hφ true l (s := CutCollar.middle u) (by rw [hval, hseam])
    rw [hval] at hiff
    simp only [cond_true, neg_one_mul, neg_nonneg] at hiff
    exact ⟨fun h => Or.inr ⟨hseam, hiff.1 h⟩, fun h => h.elim hold fun h' => hiff.2 h'.2⟩
  refine ⟨fun h => Or.inl ?_, fun h => h.elim hold fun h' => absurd h'.1 hseam⟩
  rcases Piece.cornerCut_sutures_cases h with h' | h'
  · exact (C.sign_window_eq_zero_iff l _).1 h'.1.2
  · obtain ⟨l', s, hs, hls⟩ := (hB.mem_seam_iff hφ).1 h'
    have h2 := congrArg Prod.snd (C.isOpenEmbedding_window.injective (Subtype.ext hls))
    simp only at h2
    rw [h2, hval] at hs
    exact absurd hs hseam

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] in
/-- The sutures of the collar over one circle of the rim are a component of its sutures. -/
theorem connectedComponentIn_sutures (hφ : P.IsSheet φ) {l₀ : P.rim φ} {u₀ : ℝ}
    (hu₀ : |u₀| ≤ C.wall (ε / c))
    (hx : (C.line (l₀, u₀)).1 ∈ (P.cornerCut φ c ε true).sutures) :
    connectedComponentIn (P.cornerCut φ c ε true).sutures (C.line (l₀, u₀)).1 =
      {y ∈ (P.cornerCut φ c ε true).sutures | ∃ l u, |u| ≤ C.wall (ε / c) ∧
        (C.line (l, u)).1 = y ∧ l.1 ∈ connectedComponentIn (P.rim φ) l₀.1} := by
  set W := C.wall (ε / c)
  have hW0 : 0 < W := (C.wall_pos_lt (div_pos hB.width_pos hB.height_pos) hB.div_le_width).1
  set S := (P.cornerCut φ c ε true).sutures
  set K := connectedComponentIn (P.rim φ) l₀.1
  have hK : IsPreconnected (Subtype.val ⁻¹' K : Set (P.rim φ)) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 (connectedComponentIn_subset _ _)]
    exact isPreconnected_connectedComponentIn
  have : CompactSpace (P.rim φ) := isCompact_iff_compactSpace.1 hφ.isCompact_rim
  set R₀ : Set (P.rim φ × ℝ) := {p | p.2 ∈ Icc (-W) W ∧
    (P.sign p.1.1 = 0 ∨ |p.2| = W ∧ p.2 * P.sign p.1.1 ≤ 0)}
  have hR₀ : IsClosed R₀ := by
    have hs : Continuous fun p : P.rim φ × ℝ => P.sign p.1.1 :=
      P.continuous_sign.comp (continuous_subtype_val.comp continuous_fst)
    exact (isClosed_Icc.preimage continuous_snd).inter ((isClosed_eq hs continuous_const).union
      ((isClosed_eq continuous_snd.abs continuous_const).inter
        (isClosed_le (continuous_snd.mul hs) continuous_const)))
  set R : Set (P.rim φ × ℝ) := {p | p.1.1 ∈ K ∧ p ∈ R₀}
  have himage : (fun p => (C.line p).1) '' R = {y ∈ S | ∃ l u, |u| ≤ W ∧
      (C.line (l, u)).1 = y ∧ l.1 ∈ K} := by
    ext y
    constructor
    · rintro ⟨⟨l, u⟩, ⟨hl, hu, h⟩, rfl⟩
      exact ⟨(hB.line_mem_sutures_iff hφ l (abs_le.2 hu)).2 h, l, u, abs_le.2 hu, rfl, hl⟩
    · rintro ⟨hy, l, u, hu, rfl, hl⟩
      exact ⟨(l, u), ⟨hl, abs_le.1 hu, (hB.line_mem_sutures_iff hφ l hu).1 hy⟩, rfl⟩
  have hRp : IsPreconnected R := by
    rw [isPreconnected_closed_iff]
    intro t t' ht ht' hcov ⟨a, haR, hat⟩ ⟨b, hbR, hbt⟩
    have hcpt : ∀ {t : Set (P.rim φ × ℝ)}, IsClosed t → IsClosed (Prod.fst '' (R₀ ∩ t)) :=
      fun {t} ht => (((isCompact_univ.prod isCompact_Icc).of_isClosed_subset (hR₀.inter ht)
        fun p hp => ⟨mem_univ _, hp.1.1⟩).image continuous_fst).isClosed
    -- each line meets the sutures
    have hmeet : ∀ l : P.rim φ, ∃ u, (l, u) ∈ R₀ := fun l => by
      rcases le_total (P.sign l.1) 0 with h | h
      · exact ⟨W, ⟨by linarith, le_rfl⟩, Or.inr
          ⟨abs_of_pos hW0, mul_nonpos_of_nonneg_of_nonpos hW0.le h⟩⟩
      · exact ⟨-W, ⟨le_rfl, by linarith⟩, Or.inr
          ⟨by rw [abs_neg, abs_of_pos hW0], mul_nonpos_of_nonpos_of_nonneg (by linarith) h⟩⟩
    obtain ⟨l, hl, ⟨p, ⟨hp, hpt⟩, rfl⟩, ⟨p', ⟨hp', hpt'⟩, hpl⟩⟩ :=
      isPreconnected_closed_iff.1 hK _ _ (hcpt ht) (hcpt ht') (fun l hl => by
        obtain ⟨u, hu⟩ := hmeet l
        exact (hcov (⟨hl, hu⟩ : (l, u) ∈ R)).imp (fun h => ⟨_, ⟨hu, h⟩, rfl⟩)
          fun h => ⟨_, ⟨hu, h⟩, rfl⟩)
        ⟨a.1, haR.1, a, ⟨haR.2, hat⟩, rfl⟩ ⟨b.1, hbR.1, b, ⟨hbR.2, hbt⟩, rfl⟩
    obtain ⟨l, u⟩ := p
    obtain ⟨l', u'⟩ := p'
    obtain rfl : l' = l := hpl
    have hseg : IsPreconnected ((fun v => (l', v)) '' uIcc u u') :=
      isPreconnected_uIcc.image _ (Continuous.prodMk_right l').continuousOn
    have hsegR : (fun v => (l', v)) '' uIcc u u' ⊆ R := by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨hl, uIcc_subset_Icc hp.1 hp'.1 hv, ?_⟩
      rcases hp.2 with h | ⟨h1, h2⟩
      · exact Or.inl h
      rcases hp'.2 with h | ⟨h1', h2'⟩
      · exact Or.inl h
      by_cases h0 : P.sign l'.1 = 0
      · exact Or.inl h0
      -- both are the suture end of the line
      have huu : u' = u := by
        refine ((abs_eq_abs).1 ((show |u'| = W from h1').trans
          (show |u| = W from h1).symm)).resolve_right fun h => ?_
        have hz : u * P.sign l'.1 = 0 := by
          have : u' * P.sign l'.1 ≤ 0 := h2'
          rw [h, neg_mul, neg_nonpos] at this
          exact le_antisymm h2 this
        rw [(mul_eq_zero.1 hz).resolve_right h0, abs_zero] at h1
        exact hW0.ne h1
      rw [huu, uIcc_self, mem_singleton_iff] at hv
      exact Or.inr ⟨hv ▸ h1, hv ▸ h2⟩
    obtain ⟨q, hq, hqt⟩ := isPreconnected_closed_iff.1 hseg t t' ht ht' (hsegR.trans hcov)
      ⟨_, ⟨u, left_mem_uIcc, rfl⟩, hpt⟩ ⟨_, ⟨u', right_mem_uIcc, rfl⟩, hpt'⟩
    exact ⟨q, hsegR hq, hqt⟩
  refine Subset.antisymm (fun y hy => ?_) ?_
  · have hyS := connectedComponentIn_subset _ _ hy
    obtain ⟨l, u, hu, rfl⟩ :=
      hB.exists_eq_line hφ (collar_sutures_subset hyS).1 (collar_sutures_subset hyS).2
    refine ⟨hyS, l, u, hu, rfl, ?_⟩
    set D := connectedComponentIn S (C.line (l₀, u₀)).1
    set w := fun p : P.rim φ × Ioo (-1 : ℝ) 1 => (C.window p).1
    have hDr : D ⊆ range w := fun z hz => by
      have h := collar_sutures_subset (connectedComponentIn_subset _ _ hz)
      obtain ⟨l', u', -, rfl⟩ := hB.exists_eq_line hφ h.1 h.2
      exact ⟨_, rfl⟩
    have hD : IsPreconnected (w ⁻¹' D) := by
      rw [← (IsInducing.subtypeVal.comp C.isOpenEmbedding_window.isInducing
        : IsInducing w).isPreconnected_image]
      show IsPreconnected (w '' (w ⁻¹' D))
      rw [image_preimage_eq_of_subset hDr]
      exact isPreconnected_connectedComponentIn
    exact (hD.image (fun p => p.1.1)
      (continuous_subtype_val.comp continuous_fst).continuousOn).subset_connectedComponentIn
      ⟨(l₀, CutCollar.middle u₀), mem_connectedComponentIn hx, rfl⟩
      (by rintro _ ⟨p, -, rfl⟩; exact p.1.2) ⟨(l, CutCollar.middle u), hy, rfl⟩
  · rw [← himage]
    refine (hRp.image (fun p => (C.line p).1)
      (continuous_subtype_val.comp C.continuous_line).continuousOn).subset_connectedComponentIn ?_
      (by rw [himage]; exact fun y hy => hy.1)
    rw [himage]
    exact ⟨hx, l₀, u₀, hu₀, rfl, mem_connectedComponentIn l₀.2⟩

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Between the walls, a segment of a line that ends at one seam and holds the other begins
there. -/
theorem eq_neg_of_neg_mem_uIcc {e : Bool} {u : ℝ} (hu : |u| ≤ C.wall (ε / c))
    (hv : -((bif e then 1 else -1) * C.wall (ε / c)) ∈
      uIcc u ((bif e then 1 else -1) * C.wall (ε / c))) :
    u = -((bif e then 1 else -1) * C.wall (ε / c)) := by
  have hW0 := (C.wall_pos_lt (div_pos hB.width_pos hB.height_pos) hB.div_le_width).1
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  rcases mem_uIcc.1 hv with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> cases e <;>
    simp only [cond_true, one_mul, cond_false, neg_one_mul, neg_neg] at h3 h4 ⊢ <;> linarith

omit [IsManifold (𝓡 3) ∞ N] in
/-- From a point between the seams off a suture component a piece of its line leads to a seam and
misses the component, to either seam when the circle of the rim is another. -/
theorem exists_disjoint_segment (hφ : P.IsSheet φ) {l₀ : P.rim φ} {u₀ : ℝ}
    (hu₀ : |u₀| ≤ C.wall (ε / c))
    (hx : (C.line (l₀, u₀)).1 ∈ (P.cornerCut φ c ε true).sutures)
    {l : P.rim φ} {u : ℝ} (hu : |u| ≤ C.wall (ε / c))
    (hy : (C.line (l, u)).1 ∉
      connectedComponentIn (P.cornerCut φ c ε true).sutures (C.line (l₀, u₀)).1) :
    ∃ e : Bool, ∀ b : Bool, (b = e ∨ l.1 ∉ connectedComponentIn (P.rim φ) l₀.1) →
      Disjoint ((fun v => (C.line (l, v)).1) '' uIcc u ((bif b then 1 else -1) * C.wall (ε / c)))
        (connectedComponentIn (P.cornerCut φ c ε true).sutures (C.line (l₀, u₀)).1) := by
  rw [hB.connectedComponentIn_sutures hφ hu₀ hx] at hy ⊢
  set W := C.wall (ε / c)
  set K := connectedComponentIn (P.rim φ) l₀.1
  have hW0 : 0 < W := (C.wall_pos_lt (div_pos hB.width_pos hB.height_pos) hB.div_le_width).1
  have hmem : ∀ {b : Bool} {v}, v ∈ uIcc u ((bif b then 1 else -1) * W) → |v| ≤ W := fun {b v} hv =>
    abs_le.2 (uIcc_subset_Icc (abs_le.1 hu) (abs_le.1 (hB.abs_side_mul_wall b).le) hv)
  have hK : ∀ {b : Bool}, l.1 ∉ K → Disjoint ((fun v => (C.line (l, v)).1) ''
      uIcc u ((bif b then 1 else -1) * W)) {y ∈ (P.cornerCut φ c ε true).sutures | ∃ l u,
        |u| ≤ W ∧ (C.line (l, u)).1 = y ∧ l.1 ∈ K} := fun {b} hl => disjoint_left.2 <| by
    rintro _ ⟨v, hv, rfl⟩ ⟨-, l', u', hu', he', hl'⟩
    exact hl ((hB.line_inj hu' (hmem hv) he').1 ▸ hl')
  by_cases hlK : l.1 ∈ K
  · have hy' : (C.line (l, u)).1 ∉ (P.cornerCut φ c ε true).sutures := fun h =>
      hy ⟨h, l, u, hu, rfl, hlK⟩
    rw [hB.line_mem_sutures_iff hφ l hu, not_or] at hy'
    obtain ⟨hl0, hend⟩ := hy'
    obtain ⟨e, he⟩ : ∃ e : Bool, 0 < (bif e then 1 else -1) * P.sign l.1 := by
      rcases lt_or_gt_of_ne hl0 with h | h
      exacts [⟨false, by simpa using h⟩, ⟨true, by simpa using h⟩]
    refine ⟨e, fun b hb => ?_⟩
    obtain rfl := hb.resolve_right (not_not.2 hlK)
    refine disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨hvS, -⟩
    obtain ⟨h1, h2⟩ := ((hB.line_mem_sutures_iff hφ l (hmem hv)).1 hvS).resolve_left hl0
    have hv' : v = -((bif b then 1 else -1) * W) := by
      rcases abs_eq_abs.1 (show |v| = |(bif b then 1 else -1) * W| by
        rw [h1, hB.abs_side_mul_wall]) with h | h
      · exfalso
        rw [h, mul_right_comm] at h2
        nlinarith [mul_pos he hW0]
      · exact h
    obtain rfl := hB.eq_neg_of_neg_mem_uIcc hu (hv' ▸ hv)
    exact hend ⟨by rw [abs_neg, hB.abs_side_mul_wall], by rwa [← hv']⟩
  · exact ⟨true, fun b _ => hK hlK⟩

end Canon.Sutured.CutCollar.Bounds.IsThin

end
