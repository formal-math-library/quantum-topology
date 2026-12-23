/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.GluePieces
import Canon.Lemmas.Skein.RibbonSurgery.PieceSystem
import Canon.Lemmas.Skein.RibbonSurgery.SurgeryTangle

/-!
# Gluing a matched system of cut bands to a tangle which crosses the wall straight

The closed bands and the rectangles of a matched system of bands cut along a wall
(`Skein.IsMatchedCutBandSystem`) are the pieces of a system of pieces
(`Skein.IsMatchedCutBandSystem.isPieceSystem`), which is swept out by a system of bands
(`Skein.RibbonSurgery.exists_isBandSystem_of_isPieceSystem`): the rectangles are joined at
their ends over the wall, to longer rectangles and to closed bands.  The new bands are a
parametrisation of a boundary tangle, and they meet the wall only in the old ends over the
wall, where they cross it straight: there a new band is, lengthwise, the collar of the segment
run through at constant speed.

## Main statements

* `Skein.IsCrossingAtB.comp_affine`: crossing a set is invariant under affine changes of the
  parameter.
* `Skein.IsMatchedCutBandSystem.exists_isTangleParam`: a matched system of bands cut along the
  wall is swept out by a tangle parametrisation which crosses the wall straight.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

namespace Skein

open KRel RibbonSurgery

/-! ### Crossings and changes of the parameter -/

/-- A curve which is, near the parameter `t₀`, the curve `γ` run through affinely with nonzero
speed from the parameter `t₁` crosses every set at `t₀` which `γ` crosses at `t₁`. -/
theorem IsCrossingAtB.comp_affine {S : Type*} [TopologicalSpace S] {C : Set S} {γ γ' : ℝ → S}
    {t₀ t₁ a : ℝ} (h : IsCrossingAtB C γ t₁) (ha : a ≠ 0)
    (heq : ∀ᶠ t in 𝓝 t₀, γ' t = γ (t₁ + a * (t - t₀))) : IsCrossingAtB C γ' t₀ := by
  obtain ⟨U, hU, φ, hφ, hC, hside⟩ := h
  have h0 : γ' t₀ = γ t₁ := by simpa using heq.self_of_nhds
  have hlt : ∀ᶠ t in 𝓝[<] t₀, γ' t = γ (t₁ + a * (t - t₀)) := heq.filter_mono nhdsWithin_le_nhds
  have hgt : ∀ᶠ t in 𝓝[>] t₀, γ' t = γ (t₁ + a * (t - t₀)) := heq.filter_mono nhdsWithin_le_nhds
  have hT : Tendsto (fun t : ℝ => t₁ + a * (t - t₀)) (𝓝 t₀) (𝓝 t₁) :=
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).tendsto'
      t₀ t₁ (by simp)
  refine ⟨U, h0 ▸ hU, φ, hφ, hC, ?_⟩
  rcases lt_or_gt_of_ne ha with ha' | ha'
  · -- negative speed: the two sides are exchanged
    have T1 : Tendsto (fun t : ℝ => t₁ + a * (t - t₀)) (𝓝[<] t₀) (𝓝[>] t₁) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hT.mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun t ht => by
          have : 0 < a * (t - t₀) := mul_pos_of_neg_of_neg ha' (sub_neg.2 ht)
          exact lt_add_of_pos_right t₁ this)
    have T2 : Tendsto (fun t : ℝ => t₁ + a * (t - t₀)) (𝓝[>] t₀) (𝓝[<] t₁) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hT.mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun t ht => by
          have : a * (t - t₀) < 0 := mul_neg_of_neg_of_pos ha' (sub_pos.2 ht)
          exact add_lt_of_neg_right t₁ this)
    rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨(T1.eventually h2).mp (hlt.mono fun t ht h => by rwa [ht]),
        (T2.eventually h1).mp (hgt.mono fun t ht h => by rwa [ht])⟩
    · exact Or.inl ⟨(T1.eventually h2).mp (hlt.mono fun t ht h => by rwa [ht]),
        (T2.eventually h1).mp (hgt.mono fun t ht h => by rwa [ht])⟩
  · have T1 : Tendsto (fun t : ℝ => t₁ + a * (t - t₀)) (𝓝[<] t₀) (𝓝[<] t₁) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hT.mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun t ht => by
          have : a * (t - t₀) < 0 := mul_neg_of_pos_of_neg ha' (sub_neg.2 ht)
          exact add_lt_of_neg_right t₁ this)
    have T2 : Tendsto (fun t : ℝ => t₁ + a * (t - t₀)) (𝓝[>] t₀) (𝓝[>] t₁) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hT.mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun t ht => by
          have : 0 < a * (t - t₀) := mul_pos ha' (sub_pos.2 ht)
          exact lt_add_of_pos_right t₁ this)
    rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(T1.eventually h1).mp (hlt.mono fun t ht h => by rwa [ht]),
        (T2.eventually h2).mp (hgt.mono fun t ht h => by rwa [ht])⟩
    · exact Or.inr ⟨(T1.eventually h1).mp (hlt.mono fun t ht h => by rwa [ht]),
        (T2.eventually h2).mp (hgt.mono fun t ht h => by rwa [ht])⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {W : Set S}

/-! ### The tangle of a matched system of cut bands -/

/-- A matched system of bands cut along the wall, whose boundary points over one
component of the boundary have distinct heights, is swept out by a parametrisation of a
boundary tangle which crosses the wall straight: the rectangles are joined at their ends over
the wall, to longer rectangles and to closed bands, and the new bands meet the wall exactly in
these ends, which are vertical segments run through upwards, across which the lengthwise curves
cross the wall. -/
theorem IsMatchedCutBandSystem.exists_isTangleParam (hW : IsWallCurve (𝓡∂ 2) W)
    {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {A : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsMatchedCutBandSystem W c A)
    (hbd : ∀ p ∈ bandSystemSet c A, ∀ q ∈ bandSystemSet c A,
      p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
      q ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
      connectedComponentIn ((𝓡∂ 2).boundary S) p.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) q.1 → p.2 = q.2 → p = q) :
    ∃ (n' m' : ℕ) (cl : Fin n' → ℝ × ℝ → S × ℝ) (a : Fin m' → ℝ × ℝ → S × ℝ),
      IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) cl a ∧
      bandSystemSet cl a = bandSystemSet c A ∧
      (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl i p).1 ∈ W →
        IsStraightCrossing W (cl i) p) ∧
      ∀ k, ∀ p ∈ bandRect, (a k p).1 ∈ W → IsStraightCrossing W (a k) p := by
  have hc := h.isCutBandSystem
  obtain ⟨π, hπ⟩ := h.exists_isEndMatching
  obtain ⟨n', m', cl, a, hB, hset, hwin, hends, -⟩ :=
    exists_isBandSystem_of_isPieceSystem (h.isPieceSystem hW hπ)
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h01 : ∀ e, fromEnd e 0 ∈ ({0, 1} : Set ℝ) := fun e => by cases e <;> simp
  have h01' : ∀ e, fromEnd e 0 ∈ Icc (0 : ℝ) 1 := fun e => fromEnd_mem_Icc e ⟨le_rfl, zero_le_one⟩
  -- the pieces sweep out the bands
  have hU : (⋃ p, gluePiece c A π p '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) =
      bandSystemSet c A := by
    ext z
    constructor
    · intro hz
      obtain ⟨p, q, hq, rfl⟩ := mem_iUnion.1 hz
      rcases p with i | k
      · exact Or.inl ⟨i, q.1, q.2, abs_le.2 hq.2, rfl⟩
      · exact Or.inr (mem_iUnion.2 ⟨k, q, hq, (gluePiece_inr_of_mem k hq.1).symm⟩)
    · rintro (⟨i, s, t, ht, rfl⟩ | hz)
      · refine mem_iUnion.2 ⟨Sum.inl i, (Int.fract s, t),
          ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, abs_le.1 ht⟩, ?_⟩
        have h1 := apply_add_int_of_periodic (hc.isBandFamily.2.1 i) ⌊s⌋ (Int.fract s) t
        rw [Int.fract_add_floor] at h1
        exact h1.symm
      · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hz
        exact mem_iUnion.2 ⟨Sum.inr k, q, hq, gluePiece_inr_of_mem k hq.1⟩
  have hset' : bandSystemSet cl a = bandSystemSet c A := hset.trans hU
  -- the ends of the new rectangles are ends off the wall of the old ones
  have hend : ∀ (j : Fin m') (t : ℝ), t ∈ ({0, 1} : Set ℝ) → ∃ (k : Fin m) (e : Bool),
      ∀ s ∈ Icc (-1 : ℝ) 1, a j (t, s) = A k (fromEnd e 0, s) := by
    intro j t ht
    obtain ⟨η, rfl⟩ : ∃ η : Bool, t = if η then 1 else 0 := by
      rcases ht with rfl | rfl
      · exact ⟨false, by simp⟩
      · exact ⟨true, by simp⟩
    obtain ⟨⟨p, β⟩, hmate, he⟩ := hends j η
    obtain ⟨k, rfl, -⟩ := glueMate_eq_none_iff.1 hmate
    refine ⟨k, β, fun s hs => ?_⟩
    rw [he s hs, endPos_one, gluePiece_inr_of_mem k (h01' β)]
  -- every point over the wall of the new bands is a straight crossing
  have hcross : ∀ (κ : Fin n' ⊕ Fin m') (τ σ : ℝ), τ ∈ coreDom (n := n') (m := m') κ →
      σ ∈ Icc (-1 : ℝ) 1 → (Sum.elim cl a κ (τ, σ)).1 ∈ W →
      IsStraightCrossing W (Sum.elim cl a κ) (τ, σ) := by
    intro κ τ σ hτ hσ hw
    have hmem : Sum.elim cl a κ (τ, σ) ∈ bandSystemSet cl a := elim_mem_bandSystemSet hτ hσ
    rw [hset] at hmem
    obtain ⟨q, ⟨x, t⟩, ⟨hx, ht⟩, hxe⟩ := mem_iUnion.1 hmem
    rcases q with i | k
    · rw [gluePiece_inl] at hxe
      exact absurd (hxe ▸ hw) (hc.notMem_wall i x t (abs_le.2 ht))
    rw [gluePiece_inr_of_mem k hx] at hxe
    obtain ⟨e, he, hwe⟩ := hc.exists_fromEnd_of_mem_wall (p := (x, t)) ⟨hx, ht⟩ (hxe ▸ hw)
    obtain rfl : x = fromEnd e 0 := he
    obtain ⟨κ', s₀, w, hw0, hwin'⟩ := hwin (Sum.inr k)
    obtain ⟨Q, -, hQe, hQc⟩ := hπ.exists_collar c (x := (k, e)) hwe
    have hmate : glueMate (n := n) W A π (Sum.inr k, e) ≠ none := by
      rw [glueMate_inr_of_mem hwe]
      simp
    -- the window of the piece, read from the end
    have hnear : ∀ y : ℝ, -(1 / 8) < y → y ≤ 1 →
        s₀ + w * fromEnd e y ∈ coreDom (n := n') (m := m') κ' ∧ ∀ s ∈ Icc (-1 : ℝ) 1,
          Sum.elim cl a κ' (s₀ + w * fromEnd e y, s) =
            gluePiece c A π (Sum.inr k) (fromEnd e y, s) := by
      intro y hy1 hy2
      cases e
      · refine hwin' y ?_ (Or.inl hy2)
        rcases le_or_gt 0 y with hy | hy
        · exact Or.inl hy
        · exact Or.inr ⟨hmate, hy1⟩
      · refine hwin' (1 - y) (Or.inl (by linarith)) ?_
        rcases le_or_gt 0 y with hy | hy
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨hmate, by linarith⟩
    obtain ⟨hτ₀, hτ₀e⟩ := hnear 0 (by norm_num) zero_le_one
    have hτ₀A : ∀ s ∈ Icc (-1 : ℝ) 1,
        Sum.elim cl a κ' (s₀ + w * fromEnd e 0, s) = A k (fromEnd e 0, s) := fun s hs => by
      rw [hτ₀e s hs, gluePiece_inr_of_mem k (h01' e)]
    obtain ⟨⟨rfl, hττ⟩, rfl⟩ := sameParam_of_elim_eq hB hτ₀ hτ ht hσ ((hτ₀A t ht).trans hxe)
    -- a straight crossing at the parameter of the window
    have hstr : IsStraightCrossing W (Sum.elim cl a κ') (s₀ + w * fromEnd e 0, t) := by
      refine ⟨fun s hs => ?_, ?_, ?_⟩
      · show (Sum.elim cl a κ' (s₀ + w * fromEnd e 0, s)).1 =
          (Sum.elim cl a κ' (s₀ + w * fromEnd e 0, t)).1
        rw [hτ₀A s hs, hτ₀A t ht, hc.fst_fromEnd_zero k e hs, hc.fst_fromEnd_zero k e ht]
      · exact (hc.strictMonoOn k (fromEnd e 0) (h01 e)).congr fun s hs => by
          show (A k (fromEnd e 0, s)).2 = (Sum.elim cl a κ' (s₀ + w * fromEnd e 0, s)).2
          rw [hτ₀A s hs]
      · show IsCrossingAtB W (fun t' => (Sum.elim cl a κ' (t', t)).1) (s₀ + w * fromEnd e 0)
        -- lengthwise the new band is the collar, run through at constant speed
        have key : ∀ a' : ℝ, a' ≠ 0 →
            (∀ t', s₀ + w * fromEnd e (-(a' * (t' - (s₀ + w * fromEnd e 0)))) = t') →
            IsCrossingAtB W (fun t' => (Sum.elim cl a κ' (t', t)).1)
              (s₀ + w * fromEnd e 0) := by
          intro a' ha' hpar
          refine (hQc t ht).comp_affine ha' ?_
          have hT : Tendsto (fun t' : ℝ => a' * (t' - (s₀ + w * fromEnd e 0)))
              (𝓝 (s₀ + w * fromEnd e 0)) (𝓝 0) :=
            (continuous_const.mul (continuous_id.sub continuous_const)).tendsto' _ _ (by simp)
          filter_upwards [hT.eventually (Ioo_mem_nhds (a := -(1 / 8 : ℝ)) (b := 1 / 8)
            (by norm_num) (by norm_num))] with t' ht'
          have hy1 : -(1 / 8 : ℝ) < -(a' * (t' - (s₀ + w * fromEnd e 0))) := by linarith [ht'.2]
          have hy2 : -(a' * (t' - (s₀ + w * fromEnd e 0))) < 1 / 8 := by linarith [ht'.1]
          have h1 := (hnear _ hy1 (hy2.le.trans (by norm_num))).2 t ht
          rw [hpar t'] at h1
          rw [h1, (hQe _ ⟨hy1.le, hy2.le⟩ t ht).1, neg_neg, zero_add]
        cases e
        · refine key (-(1 / w)) (neg_ne_zero.2 (one_div_ne_zero hw0)) fun t' => ?_
          simp only [fromEnd_false]
          field_simp
          ring
        · refine key (1 / w) (one_div_ne_zero hw0) fun t' => ?_
          simp only [fromEnd_true]
          field_simp
          ring
    -- the parameter of the point differs from it by a period
    rcases hττ with rfl | ⟨hleft, z, rfl⟩
    · exact hstr
    · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hleft
      have hper : ∀ s t, cl i (s + z, t) = cl i (s, t) :=
        apply_add_int_of_periodic (hB.1.2.1 i) z
      obtain ⟨h1, h2, h3⟩ := hstr
      refine ⟨fun s hs => ?_, ?_, ?_⟩
      · show (cl i (s₀ + w * fromEnd e 0 + z, s)).1 = (cl i (s₀ + w * fromEnd e 0 + z, t)).1
        rw [hper, hper]
        exact h1 s hs
      · exact h2.congr fun s _ => by
          show (cl i (s₀ + w * fromEnd e 0, s)).2 = (cl i (s₀ + w * fromEnd e 0 + z, s)).2
          rw [hper]
      · refine h3.comp_affine one_ne_zero (Eventually.of_forall fun t' => ?_)
        show (cl i (t', t)).1 = (cl i (s₀ + w * fromEnd e 0 +
          1 * (t' - (s₀ + w * fromEnd e 0 + z)), t)).1
        rw [← hper (s₀ + w * fromEnd e 0 + 1 * (t' - (s₀ + w * fromEnd e 0 + z))) t]
        congr 3
        ring
  refine ⟨n', m', cl, a, ⟨hB, fun j t ht s hs => ?_, fun j t ht => ?_, ?_⟩, hset',
    fun i p hp hw => hcross (Sum.inl i) p.1 p.2 (mem_univ _) hp hw,
    fun k p hp hw => hcross (Sum.inr k) p.1 p.2 hp.1 hp.2 hw⟩
  · obtain ⟨k, e, hA⟩ := hend j t ht
    have ht01 : t ∈ Icc (0 : ℝ) 1 := by
      rcases ht with rfl | rfl
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
    exact ⟨TangleStack.mem_boundary_prod_real_iff.1
      ((hB.2.2.2.2.1 j (t, s) ⟨ht01, hs⟩).2 ht), by
        rw [hA s hs, hA 0 h0, hc.fst_fromEnd_zero k e hs]⟩
  · obtain ⟨k, e, hA⟩ := hend j t ht
    exact (hc.strictMonoOn k (fromEnd e 0) (h01 e)).congr fun s hs => by
      show (A k (fromEnd e 0, s)).2 = (a j (t, s)).2
      rw [hA s hs]
  · rw [hset']
    exact hbd

end Skein
