import Canon.Other.Proofs.Lemmas.Knot.Virtual.BigonPush
import Canon.Other.Proofs.Lemmas.Knot.Virtual.ClearPiece

/-!
# A second move made by an isotopy

A second move that takes two arrows away from the Gauss diagram of a cellular link is made by an
isotopy: the two crossings bound a bigon, whose upper side slides across it to the far side of the
lower one, beside it, and crosses nothing any more.

## Main result

* `Canon.GaussDiagram.IsGaussDiagramOf.exists_isotopic_of_secondMove`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon

namespace GaussDiagram

variable {G : GaussDiagram} {S : ClosedOrientedManifold 2} {L : SurfaceLink S}
  {v : Fin G.numArrows × Bool → Fin L.numComponents × ℝ}

/-- The place of the end that follows another end is reached from it by an edge free of double
points that is shorter than a turn. -/
theorem FollowsParameters.exists_edge (hF : G.FollowsParameters v)
    (hdouble : ∀ p, L.IsDoublePoint p ↔ ∃ x, SameParam (v x) p)
    {x y : Fin G.numArrows × Bool} (hxy : G.next x = y) (hne : x ≠ y) :
    ∃ g, 0 < g ∧ g < 1 ∧ SameParam (v y) ((v x).1, (v x).2 + g) ∧
      ∀ u ∈ Ioo 0 g, ¬L.IsDoublePoint ((v x).1, (v x).2 + u) := by
  subst hxy
  obtain ⟨k, hk⟩ := exists_add_circleGap (v x).2 (v (G.next x)).2
  have hsame : SameParam (v (G.next x)) ((v x).1, (v x).2 + circleGap (v x).2 (v (G.next x)).2) :=
    ⟨hF.next_component x, k, hk⟩
  refine ⟨_, circleGap_pos _ _, (circleGap_le_one _ _).lt_of_ne fun h1 => ?_, hsame,
    fun u hu hd => ?_⟩
  · refine hne (hF.eq_of_sameParam _ _ ?_)
    refine SameParam.trans ?_ hsame.symm
    rw [h1]
    exact ⟨rfl, 1, by simp⟩
  · obtain ⟨z, hz, m, hm⟩ := (hdouble _).1 hd
    have := hF.next_le x z hz
    rw [circleGap_eq (a := (v x).2) (b := (v z).2) (d := u) hu.1
      (by linarith [hu.2, circleGap_le_one (v x).2 (v (G.next x)).2]) ⟨m, hm⟩] at this
    linarith [hu.2]

/-- A second move that reduces the diagram of a cellular link is an isotopy of the link. -/
theorem IsGaussDiagramOf.exists_isotopic_of_secondMove {G H : GaussDiagram}
    {S : ClosedOrientedManifold 2} {M : SurfaceLink S} (hG : G.IsGaussDiagramOf M)
    (hc : M.IsCellular) (h : G.IsSecondMove H) :
    ∃ M', M.IsIsotopic M' ∧ H.IsGaussDiagramOf M' := by
  obtain ⟨hL, v, hF, hdouble, harr⟩ := isGaussDiagramOf_iff_followsParameters.1 hG
  obtain ⟨x₀, x₁, hne, hpos, hT, hHd, hE⟩ : ∃ x₀ x₁, x₀ ≠ x₁ ∧
      G.isPositive x₀ ≠ G.isPositive x₁ ∧ G.next (x₀, true) = (x₁, true) ∧
      G.AreAdjacent (x₀, false) (x₁, false) ∧ G.IsErasure H {x₀, x₁} := by
    obtain ⟨a, a', hne, hpos, hT | hT, hHd, hE⟩ := h
    · exact ⟨a, a', hne, hpos, hT, hHd, hE⟩
    · exact ⟨a', a, hne.symm, hpos.symm, hT, hHd.symm, by rwa [Finset.pair_comm]⟩
  set i := (v (x₀, true)).1
  set a₀ := (v (x₀, true)).2
  set j := (v (x₀, false)).1
  set b₀ := (v (x₀, false)).2
  obtain ⟨g, hg, hg1, hα₁, hnoα⟩ := hF.exists_edge hdouble hT (by simp [hne])
  obtain ⟨δ, ℓ, hδ, hℓ, hℓ1, hβ₁, hnoβ⟩ : ∃ δ ℓ : ℝ, (δ = 1 ∨ δ = -1) ∧ 0 < ℓ ∧ ℓ ≤ 1 ∧
      SameParam (v (x₁, false)) (j, b₀ + δ * ℓ) ∧
      ∀ u ∈ Ioo 0 ℓ, ¬M.IsDoublePoint (j, b₀ + δ * u) := by
    rcases hHd with h | h
    · obtain ⟨ℓ, hℓ, hℓ1, hs, hno⟩ := hF.exists_edge hdouble h (by simp [hne])
      exact ⟨1, ℓ, .inl rfl, hℓ, hℓ1.le, by rwa [one_mul],
        fun u hu => by rw [one_mul]; exact hno u hu⟩
    · obtain ⟨ℓ, hℓ, hℓ1, ⟨hj, k, hk⟩, hno⟩ := hF.exists_edge hdouble h (by simp [Ne.symm hne])
      simp only at hj hk
      refine ⟨-1, ℓ, .inr rfl, hℓ, hℓ1.le, ⟨hj.symm, -k, ?_⟩, fun u hu hd => ?_⟩
      · push_cast
        simp only [b₀]
        linarith
      · refine hno (ℓ - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ (M.isDoublePoint_congr ?_ hd)
        exact ⟨hj, k, by simp only [b₀]; linarith⟩
  have heq₀ := (harr x₀).1
  have heq₁ : M.shadow j (b₀ + δ * ℓ) = M.shadow i (a₀ + g) :=
    (M.shadow_eq_of_sameParam hβ₁).symm.trans
      ((harr x₁).1.symm.trans (M.shadow_eq_of_sameParam hα₁))
  have hsep : ∀ {x y}, SameParam (v x) (v y) → x = y := fun {x y} => hF.eq_of_sameParam x y
  have hne₀ : ¬SameParam (j, b₀) (i, a₀) := fun h => by simpa using hsep h
  have hne₁ : ¬SameParam (j, b₀ + δ * ℓ) (i, a₀ + g) := fun h => by
    simpa using hsep (hβ₁.trans (h.trans hα₁.symm))
  have hdist : M.shadow i a₀ ≠ M.shadow i (a₀ + g) := fun he => by
    rcases hL.sameParam_or_of_shadow_eq (p := v (x₀, true)) (q := v (x₀, false)) heq₀
        (fun h => hne₀ h.symm) (x := (i, a₀ + g)) he.symm with h | h
    · exact hne (congrArg Prod.fst (hsep (hα₁.trans h))).symm
    · exact Bool.false_ne_true (congrArg Prod.snd (hsep (hα₁.trans h))).symm
  have hswap : ∀ {p q : Fin M.numComponents × ℝ}, M.shadow q.1 q.2 = M.shadow p.1 p.2 →
      ¬SameParam q p → (IsPositiveFrame (S.orientation.orient (M.shadow q.1 q.2))
        (planeFrame (M.shadowVelocity q.1 q.2) (M.shadowVelocity p.1 p.2)) ↔
      ¬IsPositiveFrame (S.orientation.orient (M.shadow p.1 p.2))
        (planeFrame (M.shadowVelocity p.1 p.2) (M.shadowVelocity q.1 q.2))) := fun {p q} he hn => by
    obtain ⟨ψ, R, hψ⟩ := hL.exists_isCrossingMap he hn
    rw [← hψ.isPositiveMapAt_iff, ← hψ.swap.isPositiveMapAt_iff]
    exact iff_not_comm.1 (not_iff.1 hψ.isPositiveMapAt_swap).symm
  obtain ⟨c, r, hstrip, hbigon⟩ := hL.exists_isBigonStrip hc hg hg1.le hℓ hℓ1 hδ heq₀.symm heq₁
    hne₀ hne₁ hdist hnoα hnoβ (by
      rw [hswap heq₀.symm hne₀, ← (harr x₀).2.2,
        hswap (p := (i, a₀ + g)) (q := (j, b₀ + δ * ℓ)) heq₁ hne₁, not_not,
        ← M.shadow_eq_of_sameParam hα₁, ← M.shadowVelocity_eq_of_sameParam hα₁,
        ← M.shadowVelocity_eq_of_sameParam hβ₁, ← (harr x₁).2.2]
      revert hpos
      cases G.isPositive x₀ <;> cases G.isPositive x₁ <;> simp)
  -- the windows
  obtain ⟨η, hη, hηr, hηg⟩ : ∃ η, 0 < η ∧ 3 * η < r ∧ g + 6 * η < 1 :=
    ⟨min (r / 4) ((1 - g) / 8), lt_min (by linarith [hstrip.pos]) (by linarith),
      by linarith [min_le_left (r / 4) ((1 - g) / 8), hstrip.pos],
      by linarith [min_le_right (r / 4) ((1 - g) / 8)]⟩
  have hclear : ∀ t ∈ Icc (a₀ - 3 * η) (a₀ + g + 3 * η), M.IsDoublePoint (i, t) →
      t = a₀ ∨ t = a₀ + g := fun t ht hd => by
    by_contra! hne'
    rcases lt_or_gt_of_ne hne'.1 with h | h
    · refine hstrip.not_isDoublePoint_left (v := t - a₀) (by linarith) ?_
        (by rwa [add_sub_cancel])
      rw [abs_of_neg (by linarith)]
      linarith [ht.1]
    rcases lt_or_gt_of_ne hne'.2 with h' | h'
    · exact hnoα (t - a₀) ⟨by linarith, by linarith⟩ (by rwa [add_sub_cancel])
    · refine hstrip.not_isDoublePoint_right (v := a₀ + g - t) (by linarith) ?_
        (by rwa [sub_sub_cancel])
      rw [abs_of_neg (by linarith)]
      linarith [ht.2]
  have hnotint : ∀ {x y : ℝ}, x < y → y < x + 1 → ¬SameParam (i, x) (i, y) := by
    rintro x y h₁ h₂ ⟨-, k, hk⟩
    have h0 : (0 : ℝ) < k := by linarith [show y = x + k from hk]
    have h1 : (k : ℝ) < 1 := by linarith [show y = x + k from hk]
    norm_cast at h0 h1
    omega
  -- the new piece
  obtain ⟨z, hz, hza, hzb, hzC, hzinj, hzd⟩ :=
    exists_bigonPath hℓ hη (le_add_of_nonneg_right hg.le : a₀ ≤ a₀ + g)
  have hsub : Icc 0 ℓ ×ˢ Icc (-η) 0 ⊆ edgeRect ℓ r := fun w hw =>
    mem_edgeRect.2 ⟨⟨by linarith [hw.1.1, hstrip.pos], by linarith [hw.1.2, hstrip.pos]⟩,
      by linarith [hw.2.1], by linarith [hw.2.2, hstrip.pos]⟩
  have hzC' : MapsTo z (Icc (a₀ - η) (a₀ + g + η)) (Icc 0 ℓ ×ˢ Icc (-η) 0) := fun t ht =>
    ⟨(hzC ht).1, Ico_subset_Icc_self (hzC ht).2⟩
  have hmd : ∀ t ∈ Icc (a₀ - η) (a₀ + g + η), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ c (z t) :=
    fun t ht => hstrip.smoothOn.contMDiffAt
      ((isOpen_edgeRect ℓ r).mem_nhds (hsub (hzC' ht)))
  obtain ⟨P', hP', hper, hout, hgerm⟩ := exists_periodic_piece (Q := c ∘ z)
    (M.contMDiff_shadow i) (fun t => by simpa using M.shadow_add_int i t 1)
    (a := a₀ - η) (b := a₀ + g + η) (by linarith) (by linarith)
    (fun t ht => (hmd t ht).comp t hz.contMDiff.contMDiffAt)
    (by
      filter_upwards [hza, ball_mem_nhds (a₀ - η) hη] with t ht hb
      rw [mem_ball, Real.dist_eq] at hb
      rw [comp_apply, ht, hstrip.left _ (abs_lt.2
        ⟨by linarith [(abs_lt.1 hb).1], by linarith [(abs_lt.1 hb).2, hstrip.pos]⟩), add_sub_cancel])
    (by
      filter_upwards [hzb, ball_mem_nhds (a₀ + g + η) hη] with t ht hb
      rw [mem_ball, Real.dist_eq] at hb
      rw [comp_apply, ht, hstrip.right _ (abs_lt.2
        ⟨by linarith [(abs_lt.1 hb).2], by linarith [(abs_lt.1 hb).1, hstrip.pos]⟩), sub_sub_cancel])
  -- the homotopy avoids the ramps
  set W : Set S.carrier := {y | ∀ u ∈ Icc (a₀ - 3 * η) (a₀ - 2 * η) ∪
    Icc (a₀ + g + 2 * η) (a₀ + g + 3 * η), M.shadow i u ≠ y}
  have hWc : M.shadowImageᶜ ⊆ W := fun y hy u _ he => hy (he ▸ mem_iUnion.2 ⟨i, u, rfl⟩)
  have hWin : ∀ w ∈ Icc 0 ℓ ×ˢ Icc (-η) 0, c w ∈ W := by
    rintro w hw u (hu | hu) he
    · have hv : |u - a₀| < r := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2, hstrip.pos]⟩
      have hmem : ((0, u - a₀) : ℝ × ℝ) ∈ edgeRect ℓ r :=
        mem_edgeRect.2 ⟨⟨by linarith [hstrip.pos], by linarith [hstrip.pos]⟩, abs_lt.1 hv⟩
      have := hstrip.injOn hmem (hsub hw)
        (by rw [hstrip.left _ hv, add_sub_cancel, he])
      linarith [congrArg Prod.snd this, hu.2, hw.2.1]
    · have hv : |a₀ + g - u| < r := abs_lt.2 ⟨by linarith [hu.2], by linarith [hu.1, hstrip.pos]⟩
      have hmem : ((ℓ, a₀ + g - u) : ℝ × ℝ) ∈ edgeRect ℓ r :=
        mem_edgeRect.2 ⟨⟨by linarith [hstrip.pos], by linarith [hstrip.pos]⟩, abs_lt.1 hv⟩
      have := hstrip.injOn hmem (hsub hw)
        (by rw [hstrip.right _ hv, sub_sub_cancel, he])
      linarith [congrArg Prod.snd this, hu.1, hw.2.1]
  have hWα : ∀ t ∈ Icc (a₀ - η) (a₀ + g + η), M.shadow i t ∈ W := by
    intro t ht u hu he
    have hu' : u ∈ Icc (a₀ - 3 * η) (a₀ + g + 3 * η) := by
      rcases hu with h | h <;> constructor <;> linarith [h.1, h.2]
    have hd : M.IsDoublePoint (i, u) := M.isDoublePoint_of_shadow_eq (q := (i, t)) he.symm <| by
      rcases hu with h | h
      · exact fun hs => hnotint (by linarith [h.2, ht.1]) (by linarith [h.1, ht.2]) hs.symm
      · exact hnotint (by linarith [h.1, ht.2]) (by linarith [h.2, ht.1])
    rcases hclear u hu' hd with rfl | rfl <;> rcases hu with h | h <;> linarith [h.1, h.2]
  obtain ⟨K, hK, hKW, hK01, hKe⟩ := (hstrip.intervalHomotopic_push hg hη hηr hWin
    (hbigon W hWc (fun u hu => hWα _ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      fun u hu => hWin _ ⟨hu, by constructor <;> linarith⟩)
    hWα hz.continuous.continuousOn hzC' (by rw [hza.self_of_nhds, sub_sub_cancel_left])
    (by rw [hzb.self_of_nhds, sub_add_cancel_left]))
  have hP'z : ∀ t ∈ Icc (a₀ - η) (a₀ + g + η), P' t = c (z t) := fun t ht =>
    (hgerm t ht).eq_of_nhds
  refine exists_isotopic_of_clearPiece hL hF hdouble harr hE i (A := a₀ - 3 * η)
    (a' := a₀ - 2 * η) (a := a₀ - η) (b := a₀ + g + η) (b' := a₀ + g + 2 * η)
    (B := a₀ + g + 3 * η) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) true (fun t ht hd => ?_) (fun t ht q he hout' => ?_)
    (fun x hx y hy hxy he => ?_) (fun x => ⟨fun hx => ?_, ?_⟩) hP' hper hout
    (fun t ht => ?_) (fun t ht q hq => ?_) K hK (fun p hp u hu => hKW hp u hu)
    (fun t ht => (hK01 t ht).1) (fun t ht => (hK01 t ht).2.trans (hP'z t ht).symm)
    (fun s hs => (hKe s hs).1) (fun s hs => (hKe s hs).2)
  · rcases hclear t ht hd with rfl | rfl <;> constructor <;> linarith
  · have ht' : t ∈ Icc (a₀ - 3 * η) (a₀ + g + 3 * η) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hnot : ¬SameParam q (i, t) := fun ⟨h₁, k, hk⟩ => hout' h₁ k (hk ▸ ht')
    have hheight : ∀ {p p' : Fin M.numComponents × ℝ}, SameParam p p' →
        M.height p.1 p.2 = M.height p'.1 p'.2 := fun {p p'} h => by
      obtain ⟨h₁, k, hk⟩ := h
      rw [hk, ← h₁, M.height_add_int]
    rcases hclear t ht' (M.isDoublePoint_of_shadow_eq he.symm hnot) with rfl | rfl
    · rcases hL.sameParam_or_of_shadow_eq (p := v (x₀, true)) (q := v (x₀, false)) heq₀
          (fun h => hne₀ h.symm) (x := q) he.symm with h | h
      · exact absurd h hnot
      · rw [hheight h]
        exact (harr x₀).2.1
    · rcases hL.sameParam_or_of_shadow_eq (p := v (x₁, true)) (q := v (x₁, false)) (harr x₁).1
          (fun h => by simpa using hsep h) (x := q)
          (he.symm.trans (M.shadow_eq_of_sameParam hα₁).symm) with h | h
      · exact absurd (h.trans hα₁) hnot
      · rw [hheight h, ← hheight hα₁]
        exact (harr x₁).2.1
  · exfalso
    have hns : ¬SameParam (i, x) (i, y) := hnotint hxy (by linarith [hx.1, hy.2])
    rcases hclear x ⟨by linarith [hx.1], by linarith [hx.2]⟩
        (M.isDoublePoint_of_shadow_eq he.symm fun h => hns h.symm) with rfl | rfl <;>
      rcases hclear y ⟨by linarith [hy.1], by linarith [hy.2]⟩
        (M.isDoublePoint_of_shadow_eq he hns) with rfl | rfl
    exacts [hxy.false, hdist he, by linarith, hxy.false]
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨true, rfl, 0, by simp only [Int.cast_zero, add_zero]; constructor <;> linarith⟩
    · rw [Finset.mem_singleton.1 hx]
      obtain ⟨hc₁, k, hk⟩ := hα₁
      exact ⟨true, hc₁, k, by rw [← show a₀ + g = _ from hk]; constructor <;> linarith⟩
  · rintro ⟨β, hi, k, hk⟩
    have hs : SameParam (v (x, β)) (i, (v (x, β)).2 + k) := ⟨hi, k, rfl⟩
    rcases hclear _ ⟨by linarith [hk.1], by linarith [hk.2]⟩ ((hdouble _).2 ⟨_, hs⟩) with e | e <;>
      rw [e] at hs
    · exact Finset.mem_insert.2 (.inl (congrArg Prod.fst (hsep (y := (x₀, true)) hs)))
    · exact Finset.mem_insert.2 (.inr (Finset.mem_singleton.2
        (congrArg Prod.fst (hsep (hs.trans hα₁.symm)))))
  · have hvel : (curveVelocity (𝓡 2) P' t : EuclideanSpace ℝ (Fin 2)) =
        differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) c (z t) (deriv z t) := by
      refine Eq.trans ?_ (curveVelocity_comp_plane ((hmd t ht).mdifferentiableAt (by simp))
        ((hz.differentiable (by simp) t).hasDerivAt))
      simp only [curveVelocity, (hgerm t ht).mfderiv_eq]
      rfl
    rw [hvel]
    exact fun h0 => (hzd t ht).1 ((hstrip.bijective _ (hsub (hzC' ht))).injective
      (h0.trans (map_zero _).symm))
  · by_cases hin : q.1 = i ∧ ∃ k : ℤ, q.2 + k ∈ Icc (a₀ - η) (a₀ + g + η)
    · obtain ⟨hi, k, hk⟩ := hin
      rw [hi, update_self, ← show P' (q.2 + k) = P' q.2 by simpa using (hper.int_mul k) q.2,
        hP'z _ hk, hP'z t ht] at hq
      exact ⟨hi, k, (hzinj hk ht (hstrip.injOn (hsub (hzC' hk)) (hsub (hzC' ht)) hq)).symm⟩
    have hold : Function.update M.shadow i P' q.1 q.2 = M.shadow q.1 q.2 := by
      by_cases hi : q.1 = i
      · set k := -⌊q.2 - (a₀ + g + η)⌋
        have hk : q.2 + k ∈ Ico (a₀ + g + η) (a₀ + g + η + 1) := by
          simp only [k, Int.cast_neg]
          constructor <;> linarith [Int.floor_le (q.2 - (a₀ + g + η)),
            Int.lt_floor_add_one (q.2 - (a₀ + g + η))]
        have hle : q.2 + k ≤ a₀ - η + 1 := by
          by_contra! hgt
          exact hin ⟨hi, k - 1, by push_cast; linarith, by push_cast; linarith [hk.2]⟩
        rw [hi, update_self, ← show P' (q.2 + k) = P' q.2 by simpa using (hper.int_mul k) q.2,
          hout _ ⟨hk.1, hle⟩, M.shadow_add_int]
      · rw [update_of_ne hi]
    rw [hold, hP'z t ht] at hq
    obtain ⟨-, hz2⟩ := hzC ht
    rcases hstrip.eq_shadow _ (hsub (hzC' ht)) q hq with ⟨e, -⟩ | ⟨-, h₁, k, hk⟩ |
      ⟨-, h₁, k, hk⟩
    · exact absurd e hz2.2.ne
    · refine absurd ⟨h₁, k, ?_⟩ hin
      rw [← show a₀ + (z t).2 = q.2 + k from hk]
      exact ⟨by linarith [hz2.1], by linarith [hz2.2]⟩
    · refine absurd ⟨h₁, k, ?_⟩ hin
      rw [← show a₀ + g - (z t).2 = q.2 + k from hk]
      exact ⟨by linarith [hz2.2], by linarith [hz2.1]⟩

end GaussDiagram

end Canon

end
