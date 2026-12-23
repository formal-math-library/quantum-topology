import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.EdgeTopology
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.CollarExistence
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Leaf

/-!
# A connected rim across the sutures

The closure of a leaf meets the rim in an open and closed set off the sutures. So there are no
leaves along a connected rim that meets the sutures.

## Main results

* `Canon.Sutured.Piece.IsSheet.hasNoBadLeaf_of_sutures`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- A sheet whose rim is connected and meets the sutures has no bad leaf, as it has no leaf. -/
theorem IsSheet.hasNoBadLeaf_of_sutures (hφ : P.IsSheet φ) (hR : IsPreconnected (P.rim φ))
    (hs : (P.rim φ ∩ P.sutures).Nonempty) : P.HasNoBadLeaf φ := by
  rintro L ⟨x₀, hL, hLd, hne⟩
  obtain ⟨C⟩ := hφ.nonempty_cutCollar
  -- the part of the edge in which the leaf lies
  obtain ⟨e, he, hsub, hmax⟩ : ∃ e : ℝ, e ≠ 0 ∧
      L ⊆ {y | y ∈ P.edge ∧ 0 ≤ e * P.sign y} \ P.rim φ ∧
      ∀ S ⊆ {y | y ∈ P.edge ∧ 0 ≤ e * P.sign y} \ P.rim φ, IsPreconnected S →
        (S ∩ L).Nonempty → S ⊆ L := by
    rcases hL with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · refine ⟨1, one_ne_zero, (connectedComponentIn_subset _ _).trans fun y hy =>
        ⟨⟨hy.1.1, by simpa using hy.1.2⟩, hy.2⟩, fun S hS hSp ⟨y, hyS, hyL⟩ => ?_⟩
      rw [connectedComponentIn_eq hyL]
      exact hSp.subset_connectedComponentIn hyS fun z hz =>
        ⟨⟨(hS hz).1.1, by simpa using (hS hz).1.2⟩, (hS hz).2⟩
    · refine ⟨-1, by norm_num, (connectedComponentIn_subset _ _).trans fun y hy =>
        ⟨⟨hy.1.1, by simpa using hy.1.2⟩, hy.2⟩, fun S hS hSp ⟨y, hyS, hyL⟩ => ?_⟩
      rw [connectedComponentIn_eq hyL]
      exact hSp.subset_connectedComponentIn hyS fun z hz =>
        ⟨⟨(hS hz).1.1, by simpa using (hS hz).1.2⟩, (hS hz).2⟩
  have hge : ∀ y ∈ closure L, 0 ≤ e * P.sign y := fun y hy =>
    closure_minimal (fun z hz => (hsub hz).1.2)
      (isClosed_le continuous_const (continuous_const.mul P.continuous_sign)) hy
  set T : Set (P.rim φ) := {l | l.1 ∈ closure L}
  have hwc := C.isOpenEmbedding_window.continuous
  have := P.hasPlaneCharts_edge.locallyPathConnectedSpace
  have := C.isOpenEmbedding_window.locallyConnectedSpace
  -- along a short arc of the rim the leaf holds one side
  have hT : IsOpen T := by
    refine isOpen_iff_mem_nhds.2 fun l hl => ?_
    have hpos : 0 < e * P.sign l.1 := (hge _ hl).lt_of_ne fun h0 => disjoint_left.1 hLd hl
      ⟨l.2.1, (mul_eq_zero.1 h0.symm).resolve_left he⟩
    set O : Set ((P.rim φ) × Ioo (-1 : ℝ) 1) := {q | 0 < e * P.sign (C.window q).1}
    have hO : IsOpen O := isOpen_lt continuous_const
      (continuous_const.mul (P.continuous_sign.comp (continuous_subtype_val.comp hwc)))
    let z₀ : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num⟩
    have hlO : (l, z₀) ∈ O := by
      show 0 < e * P.sign (C.window (l, z₀)).1
      rwa [C.window_zero]
    obtain ⟨V, J₀, hV, hJ₀, hlV, hz₀, hVJ⟩ := isOpen_prod_iff.1 hO l z₀ hlO
    obtain ⟨r, hr, hrJ⟩ := Metric.isOpen_iff.1 hJ₀ z₀ hz₀
    -- the arc
    have hbox : IsOpen (V ×ˢ ball z₀ r) := hV.prod isOpen_ball
    have hlb : (l, z₀) ∈ V ×ˢ ball z₀ r := ⟨hlV, mem_ball_self hr⟩
    set W := connectedComponentIn (V ×ˢ ball z₀ r) (l, z₀)
    have hW : IsOpen W := hbox.connectedComponentIn
    set J : Set (P.rim φ) := Prod.fst '' W
    have hJ : IsOpen J := isOpenMap_fst W hW
    have hJV : J ⊆ V := image_subset_iff.2 fun q hq => (connectedComponentIn_subset _ _ hq).1
    have hJc : IsPreconnected J :=
      isPreconnected_connectedComponentIn.image _ continuous_fst.continuousOn
    have hlJ : l ∈ J := ⟨_, mem_connectedComponentIn hlb, rfl⟩
    -- a point of the leaf over the arc
    obtain ⟨A, hA, hAe⟩ := isOpen_induced_iff.1
      (C.isOpenEmbedding_window.isOpenMap _ (hJ.prod (isOpen_ball (x := z₀) (ε := r))))
    have hlA : l.1 ∈ A := by
      have : C.window (l, z₀) ∈ Subtype.val ⁻¹' A := hAe.ge ⟨_, ⟨hlJ, mem_ball_self hr⟩, rfl⟩
      rwa [mem_preimage, C.window_zero] at this
    obtain ⟨y, hyA, hyL⟩ := _root_.mem_closure_iff.1 hl A hA hlA
    obtain ⟨⟨m, s⟩, hms, hmy⟩ :=
      hAe.le (show (⟨y, (hsub hyL).1.1⟩ : P.edge) ∈ Subtype.val ⁻¹' A from hyA)
    have hmL : (C.window (m, s)).1 ∈ L := by rwa [hmy]
    have hs0 : s.1 ≠ 0 := fun h0 => (hsub hmL).2 (by
      rw [show s = z₀ from Subtype.ext h0, C.window_zero]; exact m.2)
    -- its side
    set H : Set (Ioo (-1 : ℝ) 1) := {t | 0 < s.1 * t.1} ∩ ball z₀ r
    have hHc : IsPreconnected H := by
      refine IsInducing.subtypeVal.isPreconnected_image.1
        (OrdConnected.isPreconnected ⟨?_⟩)
      rintro _ ⟨a, ⟨ha, har⟩, rfl⟩ _ ⟨b, ⟨hb, hbr⟩, rfl⟩ t ht
      refine ⟨⟨t, ⟨a.2.1.trans_le ht.1, ht.2.trans_lt b.2.2⟩⟩, ⟨?_, ?_⟩, rfl⟩
      · show 0 < s.1 * t
        rcases mul_pos_iff.1 (show 0 < s.1 * a.1 from ha) with ⟨h1, h2⟩ | ⟨h1, -⟩
        · exact mul_pos h1 (h2.trans_le ht.1)
        · exact mul_pos_of_neg_of_neg h1
            (ht.2.trans_lt (neg_of_mul_pos_right (show 0 < s.1 * b.1 from hb) h1.le))
      · rw [mem_ball, Subtype.dist_eq, Real.dist_eq] at har hbr ⊢
        simp only [z₀, sub_zero] at har hbr ⊢
        exact abs_lt.2 ⟨(abs_lt.1 har).1.trans_le ht.1, ht.2.trans_lt (abs_lt.1 hbr).2⟩
    have hJH : (fun q => (C.window q).1) '' (J ×ˢ H) ⊆ L := by
      refine hmax _ ?_ ((hJc.prod hHc).image _ (continuous_subtype_val.comp hwc).continuousOn)
        ⟨_, ⟨(m, s), ⟨hms.1, mul_self_pos.2 hs0, hms.2⟩, rfl⟩, hmL⟩
      rintro _ ⟨q, ⟨hqJ, hqH, hqr⟩, rfl⟩
      refine ⟨⟨(C.window q).2, le_of_lt (hVJ (show q ∈ V ×ˢ J₀ from ⟨hJV hqJ, hrJ hqr⟩))⟩,
        fun h1 => ?_⟩
      have h2 := C.im_window q.1 q.2
      rw [h1.2, Complex.one_im] at h2
      have hq0 : q.2.1 = 0 := by simpa [C.width_pos.ne'] using h2.symm
      rw [mem_ofPred_eq, hq0, mul_zero] at hqH
      exact lt_irrefl _ hqH
    -- so all of the arc is in the closure
    refine mem_of_superset (hJ.mem_nhds hlJ) fun k hk => ?_
    let f : ℝ → Ioo (-1 : ℝ) 1 := fun t => ⟨min (max t 0) 1 * s.1, by
      have h1 : 0 ≤ min (max t 0) 1 := le_min (le_max_right _ _) zero_le_one
      have h2 : min (max t 0) 1 ≤ 1 := min_le_right _ _
      constructor <;> nlinarith [s.2.1, s.2.2]⟩
    have hf : Continuous fun t => (C.window (k, f t)).1 := continuous_subtype_val.comp
      (hwc.comp (continuous_const.prodMk
        (((continuous_id.max continuous_const).min continuous_const).mul
          continuous_const |>.subtype_mk _)))
    have hf0 : (C.window (k, f 0)).1 = k.1 := by
      rw [show f 0 = z₀ from Subtype.ext (by simp [f, z₀]), C.window_zero]
    refine mem_closure_of_tendsto ((hf0 ▸ hf.tendsto 0).mono_left nhdsWithin_le_nhds)
      (show ∀ᶠ t in 𝓝[>] (0 : ℝ), (C.window (k, f t)).1 ∈ L from ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hm0 : 0 < min (max t 0) 1 := lt_min (lt_max_of_lt_left ht) one_pos
    refine hJH ⟨(k, f t), ⟨hk, ?_, ?_⟩, rfl⟩
    · show 0 < s.1 * (min (max t 0) 1 * s.1)
      rw [mul_left_comm]
      exact mul_pos hm0 (mul_self_pos.2 hs0)
    · have hsr := hms.2
      simp only [mem_ball, Subtype.dist_eq, Real.dist_eq, f, z₀, sub_zero] at hsr ⊢
      rw [abs_mul, abs_of_pos hm0]
      exact (mul_le_of_le_one_left (abs_nonneg _) (min_le_right _ _)).trans_lt hsr
  have hTc : IsClosed T := isClosed_closure.preimage continuous_subtype_val
  obtain ⟨y, hyL, hyR⟩ := hne
  obtain ⟨x, hxR, hxs⟩ := hs
  have := isPreconnected_iff_preconnectedSpace.1 hR
  have hall : T = univ := IsClopen.eq_univ ⟨hTc, hT⟩ ⟨⟨y, hyR⟩, hyL⟩
  exact absurd hxs (disjoint_left.1 hLd (hall.ge (mem_univ (⟨x, hxR⟩ : P.rim φ))))

end Canon.Sutured.Piece

end
