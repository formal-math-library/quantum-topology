/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Tangle.BoardInvariance
import Canon.Lemmas.Tangle.LevelCut
import Canon.Lemmas.Tangle.TrackedExtension

/-!
# Motions of tangles whose projections stay immersed

The isotopies of the plane and the second and third Reidemeister moves of a tangle diagram are the
motions of the tangle during which its projection stays an immersion.  Such a motion of a tangle can
be carried out in every tangle that contains it.

## Main definitions

* `TangleB.MovesIn`: points with directions that move in a part of space without a cusp.

## Main results

* `TangleB.IsSmoothFamily.movesIn`: the members of a family of tangles.
* `TangleB.MovesIn.exists_family`: a tangle whose points move in its box belongs to a family.
-/

open Set Function
open scoped ContDiff Topology

namespace TangleB

variable {a c : ℕ} {W W' : Set (ℝ × ℝ × ℝ)} {X Y Z : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}

/-- The projection of a tangle is immersed exactly when no direction of the tangle is parallel to
the `y`-axis. -/
theorem isProjImmersed_iff_forall_orientedCarrier {T : TangleB a c} :
    T.IsProjImmersed ↔ ∀ q ∈ T.orientedCarrier, proj q.2 ≠ 0 := by
  refine ⟨fun h => ?_, fun h j hj => h j (T.jets_subset_orientedCarrier hj)⟩
  have key (p v : ℝ × ℝ × ℝ) (k : ℝ) (hk : 0 < k) (hj : (p, v) ∈ T.jets) : proj (k • v) ≠ 0 := by
    have := (proj_ne_zero_iff _).1 (h _ hj)
    exact (proj_ne_zero_iff _).2 (this.imp (mul_ne_zero hk.ne') (mul_ne_zero hk.ne'))
  rintro q (⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩)
  · exact key _ _ k hk (Or.inl ⟨i, t, ht, rfl⟩)
  · exact key _ _ k hk (Or.inr ⟨j, t, rfl⟩)

/-- The points with directions `X` **move to `Y` in the part `W` of space without a cusp**: an
ambient isotopy, the identity outside a compact part of `W`, carries `X` to `Y`, and no stage turns
a direction of `X` parallel to the `y`-axis. -/
def MovesIn (W : Set (ℝ × ℝ × ℝ)) (X Y : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) : Prop :=
  ∃ (K : Set (ℝ × ℝ × ℝ)) (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), IsCompact K ∧ K ⊆ W ∧
    IsotopyExtension.IsAmbientIsotopyRel ∅ H ∧ (∀ u, ∀ x ∉ K, H u x = x) ∧
    pushPair (H 1) '' X = Y ∧ ∀ u, ∀ q ∈ X, proj (pushPair (H u) q).2 ≠ 0

/-- A map that is the identity near a point fixes the directions there. -/
theorem pushPair_of_notMem {K : Set (ℝ × ℝ × ℝ)} (hK : IsClosed K)
    {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : ∀ x ∉ K, f x = x) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hq : q.1 ∉ K) : pushPair f q = q := by
  have h : f =ᶠ[𝓝 q.1] id := Filter.mem_of_superset (hK.isOpen_compl.mem_nhds hq) hf
  exact Prod.ext h.eq_of_nhds (by simp [pushPair, h.fderiv_eq])

namespace MovesIn

/-- The points may move in a larger part of space. -/
theorem mono (h : MovesIn W X Y) (hW : W ⊆ W') : MovesIn W' X Y := by
  obtain ⟨K, H, hK, hKW, h⟩ := h
  exact ⟨K, H, hK, hKW.trans hW, h⟩

/-- Points at rest outside `W` may be added. -/
theorem union (h : MovesIn W X Y) (hZ : ∀ q ∈ Z, q.1 ∉ W ∧ proj q.2 ≠ 0) :
    MovesIn W (X ∪ Z) (Y ∪ Z) := by
  obtain ⟨K, H, hK, hKW, hH, hHK, rfl, hX⟩ := h
  have key (u : ℝ) (q) (hq : q ∈ Z) : pushPair (H u) q = q :=
    pushPair_of_notMem hK.isClosed (hHK u) fun h => (hZ q hq).1 (hKW h)
  refine ⟨K, H, hK, hKW, hH, hHK, ?_, fun u => ?_⟩
  · rw [image_union, image_congr (key 1), image_id']
  · rintro q (hq | hq)
    · exact hX u q hq
    · rw [key u q hq]
      exact (hZ q hq).2

/-- The motion may take place somewhere else. -/
theorem add (h : MovesIn W X Y) (v : ℝ × ℝ × ℝ) :
    MovesIn ((· - v) ⁻¹' W) ((fun q => (q.1 + v, q.2)) '' X) ((fun q => (q.1 + v, q.2)) '' Y) := by
  obtain ⟨K, H, hK, hKW, hH, hHK, rfl, hX⟩ := h
  have key (u : ℝ) (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
      pushPair (fun x => H u (x - v) + v) (q.1 + v, q.2) =
        ((pushPair (H u) q).1 + v, (pushPair (H u) q).2) := by
    simp [pushPair, fderiv_add_const, fderiv_comp_sub]
  refine ⟨(· - v) ⁻¹' K, fun u x => H u (x - v) + v, ?_, preimage_mono hKW, hH.conj_add v,
    fun u x hx => by simp [hHK u (x - v) hx], ?_, ?_⟩
  · have := hK.image (continuous_add_const v)
    convert this using 1
    ext x
    exact ⟨fun h => ⟨x - v, h, by simp⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
  · rw [image_image, image_image]
    exact image_congr fun q _ => key 1 q
  · rintro u _ ⟨q, hq, rfl⟩
    rw [key]
    exact hX u q hq

/-- Motions may follow each other. -/
theorem trans (h : MovesIn W X Y) (h' : MovesIn W Y Z) : MovesIn W X Z := by
  obtain ⟨K, H, hK, hKW, hH, hHK, rfl, hX⟩ := h
  obtain ⟨K', H', hK', hKW', hH', hHK', rfl, hY⟩ := h'
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h0 : H 0 = id := funext hH.2.1
  have h0' : H' 0 = id := funext hH'.2.1
  have hd (u : ℝ) : Differentiable ℝ (H u) :=
    (hH.1.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hd' (u : ℝ) : Differentiable ℝ (H' u) :=
    (hH'.1.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have key (u v : ℝ) (q) :
      pushPair (fun x => H' u (H v x)) q = pushPair (H' u) (pushPair (H v) q) := by
    simp only [pushPair]
    rw [fderiv_fun_comp q.1 (hd' u _) (hd v _)]
    rfl
  refine ⟨K ∪ K',
    fun u x => H' (Real.smoothTransition (2 * u - 1)) (H (Real.smoothTransition (2 * u)) x),
    hK.union hK', union_subset hKW hKW',
    (hH.comp_time (φ := fun u => Real.smoothTransition (2 * u)) (hσ.comp (by fun_prop))
      (by simpa using hH.2.1)).comp (hH'.comp_time (φ := fun u => Real.smoothTransition (2 * u - 1))
        (hσ.comp (by fun_prop)) (by simp [Real.smoothTransition.zero_of_nonpos, h0'])),
    fun u x hx => ?_, ?_, fun u q hq => ?_⟩
  · rw [mem_union, not_or] at hx
    simp only [hHK _ x hx.1, hHK' _ x hx.2]
  · rw [image_image]
    refine image_congr fun q _ => ?_
    rw [key, Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num)]
  · rw [key]
    rcases le_total u (1 / 2) with hu | hu
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 * u - 1 ≤ 0), h0']
      simpa [pushPair] using hX (Real.smoothTransition (2 * u)) q hq
    · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * u)]
      exact hY _ _ (mem_image_of_mem _ hq)

end MovesIn

/-- The members of a collared family of tangles with fixed end points and immersed projections move
to each other in the box. -/
theorem IsSmoothFamily.movesIn {F : ℝ → TangleB a c} (hF : IsSmoothFamily F) (hE : HasFixedEnds F)
    {η ζ : ℝ} (hcol : IsCollared F η ζ) (hi : ∀ u ∈ Icc (0 : ℝ) 1, (F u).IsProjImmersed) :
    MovesIn (openBox (F 0).width (F 0).height) (F 0).orientedCarrier (F 1).orientedCarrier := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hcol
  obtain ⟨H, ρ, hρ, hH, hoff, h1, hs⟩ := exists_isAmbientIsotopyRel_through_members
    (F := fun u => F (Real.smoothTransition u)) (hF.comp Real.smoothTransition.contDiff)
    (hE.comp _) (fun u hu => by simp only [Real.smoothTransition.zero_of_nonpos hu,
      Real.smoothTransition.zero_of_nonpos le_rfl])
    (fun u hu => by simp only [Real.smoothTransition.one_of_one_le hu,
      Real.smoothTransition.one_of_one_le le_rfl])
    ⟨c1, c2, c3, fun u => c4 _, fun u => c5 _, fun u => c6 _, fun u => c7 _⟩
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one] at hoff h1 hs
  refine ⟨Icc ρ ((F 0).width - ρ) ×ˢ (Icc (-1 + ρ) (1 - ρ) ×ˢ Icc ρ ((F 0).height - ρ)), H,
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc), ?_, hH, fun u x hx => hoff u x fun h =>
      hx ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2.1, Ioo_subset_Icc_self h.2.2⟩, h1,
    fun u q hq => ?_⟩
  · rintro x ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨s, hs⟩ := hs u
    exact isProjImmersed_iff_forall_orientedCarrier.1
      (hi _ ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩) _
      (hs ▸ mem_image_of_mem _ hq)

/-- **A tangle whose points move in its box without a cusp** belongs to a collared family of tangles
with fixed end points and immersed projections. -/
theorem MovesIn.exists_family {T : TangleB a c} (hv : T.HasVerticalEnds)
    (h : MovesIn W T.orientedCarrier Y) (hW : W ⊆ openBox T.width T.height) :
    ∃ (F : ℝ → TangleB a c) (η ζ : ℝ), IsSmoothFamily F ∧ HasFixedEnds F ∧ IsCollared F η ζ ∧
      (∀ u, (F u).IsProjImmersed ∧ (F u).width = T.width ∧ (F u).height = T.height) ∧
      (F 0).orientedCarrier = T.orientedCarrier ∧ (F 1).orientedCarrier = Y := by
  obtain ⟨K, H, hK, hKW, hH, hHK, rfl, hX⟩ := h
  have hB : IsotopyExtension.IsAmbientIsotopyRel (closedBox T.width T.height) H :=
    hH.of_fixed_off hHK (by rw [interior_closedBox]; exact hKW.trans hW)
  have hT : IsSmoothFamily fun _ : ℝ => T := ⟨fun _ => rfl, fun _ => rfl,
    fun i => (T.arc_contDiff i).comp contDiff_snd, fun j => (T.circle_contDiff j).comp contDiff_snd⟩
  obtain ⟨G, -, -, hG0, -, η, ζ, c1, c2, c3, c4, c5, -, c7⟩ :=
    exists_isCollared_family hT (fun _ _ => ⟨rfl, rfl⟩) hv hv
  replace c4 := c4 0
  replace c5 := c5 0
  replace c7 := c7 0
  rw [hG0 0 le_rfl] at c4 c5 c7
  -- the arcs do not move near their ends
  have hend : ∀ e : ℝ, e = 0 ∨ e = 1 → ∃ ε > 0, ∀ t, |t - e| ≤ ε → ∀ i, T.arc i t ∉ K := by
    intro e he
    have h : ∀ᶠ t in 𝓝 e, ∀ i, T.arc i t ∉ K := by
      refine Filter.eventually_all.2 fun i =>
        (T.arc_contDiff i).continuous.continuousAt (hK.isClosed.isOpen_compl.mem_nhds fun h => ?_)
      have hb := hW (hKW h)
      have hl : T.arc i e ∈ endLines T.width T.height := by
        rcases he with rfl | rfl
        · exact T.arc_zero_mem i
        · exact T.arc_one_mem i
      rcases hl.2.2.2 with h0 | h0
      · exact hb.2.2.2.2.1.ne' h0
      · exact hb.2.2.2.2.2.ne h0
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨ε / 2, half_pos hε, fun t ht => h (by rw [Real.dist_eq]; linarith)⟩
  obtain ⟨ε₀, hε₀, h₀⟩ := hend 0 (Or.inl rfl)
  obtain ⟨ε₁, hε₁, h₁⟩ := hend 1 (Or.inr rfl)
  set η' := min η (min ε₀ ε₁) with hη'
  have hη'0 : 0 < η' := lt_min c1 (lt_min hε₀ hε₁)
  have hη'1 : η' ≤ η := min_le_left _ _
  have hη'2 : η' ≤ ε₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hη'3 : η' ≤ ε₁ := (min_le_right _ _).trans (min_le_right _ _)
  -- the other points keep a distance from the faces
  have hf : Continuous fun x : ℝ × ℝ × ℝ => min x.2.2 (T.height - x.2.2) := by fun_prop
  obtain ⟨δ, hδ, hKδ⟩ := hK.exists_forall_le' (a := 0) hf.continuousOn fun x hx =>
    lt_min (hW (hKW hx)).2.2.2.2.1 (sub_pos.2 (hW (hKW hx)).2.2.2.2.2)
  obtain ⟨δ', hδ', hTδ⟩ := (isCompact_iUnion fun i => (isCompact_Icc (a := η') (b := 1 - η')).image
    (T.arc_contDiff i).continuous).exists_forall_le' (a := 0) hf.continuousOn fun x hx => by
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
      have hb := T.arc_mem_openBox i t ⟨hη'0.trans_le ht.1, by linarith [ht.2]⟩
      exact lt_min hb.2.2.2.2.1 (sub_pos.2 hb.2.2.2.2.2)
  have hstay (u : ℝ) (x : ℝ × ℝ × ℝ) (ζ' : ℝ) (hζ : ζ' ≤ δ)
      (hx : ζ' ≤ min x.2.2 (T.height - x.2.2)) :
      ζ' ≤ (H u x).2.2 ∧ (H u x).2.2 ≤ T.height - ζ' := by
    suffices h : ζ' ≤ min (H u x).2.2 (T.height - (H u x).2.2) from
      ⟨h.trans (min_le_left _ _), by linarith [h.trans (min_le_right _ _)]⟩
    by_cases h : H u x ∈ K
    · exact hζ.trans (hKδ _ h)
    · rwa [hH.eq_self_of_apply_notMem hHK u h]
  have hfr (u : ℝ) (i) : H u (T.arc i 0) = T.arc i 0 ∧ H u (T.arc i 1) = T.arc i 1 :=
    ⟨hHK u _ (h₀ 0 (by simpa using hε₀.le) i), hHK u _ (h₁ 1 (by simpa using hε₁.le) i)⟩
  refine ⟨fun u => T.stageImage H hB u, η', min (min δ δ') ζ, ⟨fun _ => rfl, fun _ => rfl,
    fun i => hH.1.comp (contDiff_fst.prodMk ((T.arc_contDiff i).comp contDiff_snd)),
    fun j => hH.1.comp (contDiff_fst.prodMk ((T.circle_contDiff j).comp contDiff_snd))⟩,
    fun u i => ⟨(hfr u i).1.trans (hfr 0 i).1.symm, (hfr u i).2.trans (hfr 0 i).2.symm⟩,
    ⟨hη'0, hη'1.trans_lt c2, lt_min (lt_min hδ hδ') c3, fun u i t ht => ?_, fun u i t ht => ?_,
      fun u i t ht => ?_, fun u j t => ?_⟩, fun u => ⟨?_, rfl, rfl⟩, ?_, ?_⟩
  · show (H u (T.arc i t)).1 = (H u (T.arc i 0)).1 ∧ (H u (T.arc i t)).2.1 = 0
    rw [(hfr u i).1, hHK u _ (h₀ t (by rw [sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]) i)]
    exact c4 i t ⟨ht.1, ht.2.trans hη'1⟩
  · show (H u (T.arc i t)).1 = (H u (T.arc i 1)).1 ∧ (H u (T.arc i t)).2.1 = 0
    rw [(hfr u i).2, hHK u _ (h₁ t (by
      rw [abs_sub_comm, abs_of_nonneg] <;> linarith [ht.1, ht.2]) i)]
    exact c5 i t ⟨by linarith [ht.1], ht.2⟩
  · exact hstay u _ _ ((min_le_left _ _).trans (min_le_left _ _))
      (((min_le_left _ _).trans (min_le_right _ _)).trans
        (hTδ _ (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)))
  · exact hstay u _ _ ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (le_min (c7 j t).1 (by linarith [(c7 j t).2])))
  · rw [isProjImmersed_iff_forall_orientedCarrier, orientedCarrier_stageImage]
    rintro _ ⟨q, hq, rfl⟩
    exact hX u q hq
  · rw [orientedCarrier_stageImage, show H 0 = id from funext hH.2.1]
    simp
  · exact orientedCarrier_stageImage T H hB 1

end TangleB
