import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Ends

/-!
# The near side of an arc of the screen

An arc of the screen is on copies where it is in the boxes, so one that leaves them passes one copy
and ends in its box and outside. Off the arc its disc is the far side and one connected near side.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.eq_of_screenArc_eq`
* `Canon.Sutured.Frame.Slides.IsSlid.exists_near_side`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable [T2Space N] [IsManifold (𝓡 3) ∞ N]
variable {O : Set N} {P : Piece N}
  {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {φ' : N → ℂ} {b b' : S.Index} {m m' : ℝ}

namespace Frame.Slides.IsSlid

variable (h : S.IsSlid F₂ G σ ψ φ')
include h

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A copy of a top arc has an end on the edge in its box, before the segment at `t = 5/2`. -/
theorem exists_end (hm : m ∈ S.slopes b) :
    ∃ t < 5 / 2, (t, 0) ∈ slidStrip (S.shape b) m ∧
      (slidRay (S.shift b) m (t, 0)).1.re = S.reach b ∧
      S.point b m (t, 0) ∈ S.screenArc F₂ φ' b m ∩ P.edge ∩ S.boxes := by
  have he := S.isSlideChart b
  obtain ⟨hr, har, -⟩ := he.top_edge
  obtain ⟨⟨t, x⟩, hq, hy, ha⟩ := he.exists_mem_topArc hm (y := S.reach b)
    ⟨by linarith [(he.slopes m hm).1], le_rfl⟩
  obtain rfl : x = 0 := ha.trans har
  refine ⟨t, not_le.1 fun h52 => ?_, hq, hy, ⟨h.topArc_mem_screenArc hm hq (by rw [hy, har]),
    (S.height_point_nonneg hm hq).2.2 rfl⟩,
    mem_iUnion.2 ⟨b, mem_image_of_mem _ (he.slidRay_mem hm hq).1⟩⟩
  linarith [(S.re_slidRay_of_two_le hm (show (2 : ℝ) ≤ t by linarith) 0).1]

/-- An arc of the screen that leaves the boxes meets the edge in the end of its copy and the point
outside. -/
theorem screenArc_inter_edge_eq (hm : m ∈ S.slopes b) {t : ℝ}
    (ht : S.point b m (t, 0) ∈ S.screenArc F₂ φ' b m ∩ P.edge ∩ S.boxes) {x : N}
    (hx : x ∈ (S.screenArc F₂ φ' b m ∩ P.edge) \ S.boxes) :
    S.screenArc F₂ φ' b m ∩ P.edge = {S.point b m (t, 0), x} := by
  refine (Set.eq_of_subset_of_ncard_le (insert_subset ht.1 (singleton_subset_iff.2 hx.1)) ?_
    (finite_of_ncard_ne_zero (by rw [h.ncard_screenArc_inter_edge hm]; norm_num))).symm
  rw [h.ncard_screenArc_inter_edge hm, ncard_pair fun heq => hx.2 (by rw [← heq]; exact ht.2)]

/-- An arc of the screen that leaves the boxes passes one copy. -/
theorem eq_of_screenArc_eq (hm : m ∈ S.slopes b) {x : N}
    (hx : x ∈ (S.screenArc F₂ φ' b m ∩ P.edge) \ S.boxes) (hm' : m' ∈ S.slopes b')
    (heq : S.screenArc F₂ φ' b' m' = S.screenArc F₂ φ' b m) : b' = b ∧ m' = m := by
  obtain ⟨t, -, hst, -, ht⟩ := h.exists_end hm
  obtain ⟨t', -, hst', -, ht'⟩ := h.exists_end hm'
  have hmem : S.point b' m' (t', 0) ∈ S.screenArc F₂ φ' b m ∩ P.edge := heq ▸ ht'.1
  rw [h.screenArc_inter_edge_eq hm ht hx] at hmem
  rcases hmem with he | he
  · exact ⟨(eq_of_point_eq hm' hst' hm hst he).1, (eq_of_point_eq hm' hst' hm hst he).2.1⟩
  · exact absurd ((mem_singleton_iff.1 he) ▸ ht'.2) hx.2

/-- Near an arc of the screen the sheet afterwards is that arc on the discs. -/
theorem eventually_mem_screenArc (hm : m ∈ S.slopes b) {z : N}
    (hz : z ∈ S.screenArc F₂ φ' b m) :
    ∀ᶠ y in 𝓝 z, y ∈ discSet P F₂.core F₂.disc → φ' y = 1 → y ∈ S.screenArc F₂ φ' b m := by
  have hD := h.disc_mem_discs hm
  obtain ⟨hst, ha⟩ := S.top_mem_slidStrip hm
  obtain ⟨H, -, hH0, hHev, -⟩ := h.isTransversal.exists_sideFun h.isSheet hD
    (show S.point b m (5 / 2, S.top b) ∈ _ ∩ φ' ⁻¹' {1} from
      ⟨h.point_mem_disc hm hst, (h.topArc_mem_screen hm hst ha).1⟩)
  rw [h.connectedComponentIn_top_eq_screenArc hm] at hH0 hHev
  filter_upwards [eventually_nhdsWithin_iff.1 (hHev z hz),
    F₂.eventually_mem_of_mem_discs hD (h.screenArc_subset hm hz)] with y hy hyD hyd hy1
  exact (hH0 y (hyD hyd)).1 (by rw [hy (hyD hyd), hy1]; rfl)

variable (hret : S.NoReturn)
include hret

/-- An arc of the screen lies on the copies where it is in a box. -/
theorem exists_copy_of_mem_screenArc (hm : m ∈ S.slopes b) {b' : S.Index} {p : ℂ × ℝ}
    (hp : p ∈ slideBox (S.len b')) (hK : S.chart b' p ∈ S.screenArc F₂ φ' b m) :
    ∃ m' ∈ S.slopes b', (p.1.im, p.2) ∈ slidStrip (S.shape b') m' ∧
      S.point b' m' (p.1.im, p.2) = S.chart b' p ∧
      p.2 = S.arc b' (slidRay (S.shift b') m' (p.1.im, p.2)).1.re ∧
      S.screenArc F₂ φ' b' m' = S.screenArc F₂ φ' b m := by
  obtain ⟨hzd, hz1⟩ := connectedComponentIn_subset _ _ hK
  obtain ⟨m', hm', hst, heq⟩ :=
    h.exists_eq_point hp (((S.isSlideChart b').nonneg_iff hp).1 hzd.1.1) hzd
  have hpt : S.point b' m' (p.1.im, p.2) = S.chart b' p := congrArg (S.chart b') heq
  rw [← hpt] at hK hz1
  have ha : p.2 = S.arc b' (slidRay (S.shift b') m' (p.1.im, p.2)).1.re := by
    rcases lt_trichotomy p.2 (S.arc b' (slidRay (S.shift b') m' (p.1.im, p.2)).1.re) with
      ha | ha | ha
    · exact absurd (mem_iUnion.2 ⟨b, mem_iUnion₂.2 ⟨m, hm, hK⟩⟩)
        (h.point_notMem_screen hret hm' hst ha).1
    · exact ha
    · exact absurd hz1 (h.ne_one_of_lt hm' hst ha)
  exact ⟨m', hm', hst, hpt, ha, (connectedComponentIn_eq (h.topArc_mem_screenArc hm' hst ha)).trans
    (connectedComponentIn_eq hK).symm⟩

/-- Off an arc of the screen its disc is the far side and a connected side that holds the strip
beyond the copy. -/
theorem exists_near_side (hm : m ∈ S.slopes b) :
    let D := connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b))
    ∃ Z, IsPreconnected Z ∧ Z ⊆ D \ S.screenArc F₂ φ' b m ∧ Disjoint Z (S.farSide F₂ φ' b m) ∧
      D \ S.screenArc F₂ φ' b m ⊆ S.farSide F₂ φ' b m ∪ Z ∧ S.point b m (2, 3 / 4) ∈ Z := by
  intro D
  set K := S.screenArc F₂ φ' b m
  set Y := S.farSide F₂ φ' b m
  have he := S.isSlideChart b
  have hD := h.disc_mem_discs hm
  have htop := S.top_mem_Ioo b
  obtain ⟨hst, ha⟩ := S.top_mem_slidStrip hm
  obtain ⟨H, -, hH0, -, hside⟩ := h.isTransversal.exists_sideFun h.isSheet hD
    (show S.point b m (5 / 2, S.top b) ∈ D ∩ φ' ⁻¹' {1} from
      ⟨h.point_mem_disc hm hst, (h.topArc_mem_screen hm hst ha).1⟩)
  rw [h.connectedComponentIn_top_eq_screenArc hm] at hH0
  set u := S.point b m (2, 3 / 4)
  have huq : ((2 : ℝ), (3 / 4 : ℝ)) ∈ slidStrip (S.shape b) m :=
    ⟨⟨by linarith [(he.norm_ray_mem (m := m)).2.1], by norm_num⟩, by norm_num, by norm_num⟩
  have hua : S.arc b (slidRay (S.shift b) m (2, 3 / 4)).1.re < 3 / 4 := by
    linarith [he.top_arc_le (slidRay (S.shift b) m (2, 3 / 4)).1.re, htop.2]
  obtain ⟨W, hW, hWs, -, hWa, -⟩ := h.exists_preconnected_beyond hm
  have huY : u ∉ Y := fun huY => (h.disjoint_farSide_of_beyond hret hm hW hWs hWa).le_bot
    ⟨hWa (mem_image_of_mem _ ⟨huq, hua⟩), huY⟩
  have huD : u ∈ D := h.point_mem_disc hm huq
  have hu0 : H u ≠ 0 := fun h0 => h.ne_one_of_lt hm huq hua
    (connectedComponentIn_subset _ _ ((hH0 u huD).1 h0)).2
  set Z := {z ∈ D | 0 < H u * H z}
  set Z' := {z ∈ D | 0 < -H u * H z}
  have hoff : ∀ s, {z ∈ D | 0 < s * H z} ⊆ D \ K := fun s z hz => ⟨hz.1, fun hzK => by
    have := hz.2
    rw [(hH0 z hz.1).2 hzK, mul_zero] at this
    exact lt_irrefl _ this⟩
  have hZ : IsPreconnected Z := hside _ hu0
  have huZ : u ∈ Z := ⟨huD, mul_self_pos.2 hu0⟩
  have hdisc : ∀ s, {z ∈ D | 0 < s * H z} ⊆ discSet P F₂.core F₂.disc \ K := fun s z hz =>
    ⟨F₂.subset_discSet hD hz.1, (hoff s hz).2⟩
  have hdisj : Disjoint Z Y := disjoint_left.2 fun w hwZ hwY => huY <| by
    rw [show Y = connectedComponentIn (discSet P F₂.core F₂.disc \ K) w from
      connectedComponentIn_eq hwY]
    exact hZ.subset_connectedComponentIn hwZ (hdisc _) huZ
  have hst₀ : ((5 / 2 : ℝ), (0 : ℝ)) ∈ slidStrip (S.shape b) m :=
    S.mem_slidStrip ⟨le_rfl, zero_le_one⟩
  have hcY : S.point b m (5 / 2, 0) ∈ Y := (h.point_notMem_screen hret hm hst₀
    (by rw [(S.re_slidRay_of_two_le hm (by norm_num) 0).2]; exact htop.1)).2
  have hcD := h.point_mem_disc hm hst₀
  have hc : S.point b m (5 / 2, 0) ∈ Z' := ⟨hcD, by
    rcases lt_trichotomy (H u * H (S.point b m (5 / 2, 0))) 0 with h1 | h1 | h1
    · linarith
    · exact absurd ((hH0 _ hcD).1 ((mul_eq_zero.1 h1).resolve_left hu0))
        (connectedComponentIn_subset _ _ hcY).2
    · exact absurd hcY (disjoint_left.1 hdisj ⟨hcD, h1⟩)⟩
  refine ⟨Z, hZ, hoff _, hdisj, fun z hz => ?_, huZ⟩
  rcases lt_trichotomy (H u * H z) 0 with h1 | h1 | h1
  · exact .inl ((hside _ (neg_ne_zero.2 hu0)).subset_connectedComponentIn hc (hdisc _)
      ⟨hz.1, by linarith⟩)
  · exact absurd ((hH0 z hz.1).1 ((mul_eq_zero.1 h1).resolve_left hu0)) hz.2
  · exact .inr ⟨hz.1, h1⟩

end Frame.Slides.IsSlid

end Canon.Sutured

end
