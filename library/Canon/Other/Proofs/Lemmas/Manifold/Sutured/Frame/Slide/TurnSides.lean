import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.ArcSides
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.LevelArcs

/-!
# The first turn of the levels

Take the levels of a crossed core from the top down to the first gap at which the sign of the climb
turns. After the slides the arcs of the levels on both sides of that gap are seen from its piece
with one sign. So the piece reaches no core and no other gap, and a crossing where it is seen with
the other sign has beyond it neither a core nor a segment.

## Main definitions

* `Canon.Sutured.Frame.Slides.IsFirstTurn`, `Canon.Sutured.Frame.Slides.segments`

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.exists_levelFun`
* `Canon.Sutured.Frame.Slides.IsSlid.gap_of_mem_piece`
* `Canon.Sutured.Frame.Slides.IsSlid.piece_core_free`
* `Canon.Sutured.Frame.Slides.IsSlid.exists_free_side`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame.Slides

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}
  {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {φ' : N → ℂ} {b : S.Index} {m n x₀ hi l : ℝ}
  {s : ℝ → ℝ}

/-- The gap at `x₀` below the level `hi` is the first from the top at which the levels turn. -/
structure IsFirstTurn (S : F.Slides φ) (b : S.Index) (s : ℝ → ℝ) (x₀ hi : ℝ) : Prop where
  mem : hi ∈ S.levels b
  pos : 0 < x₀
  lt : x₀ < hi
  gap : ∀ l ∈ S.levels b, l ∉ Ico x₀ hi
  climb : ∀ l ∈ S.levels b, hi ≤ l → 0 < s l * s hi
  turn : ∀ l ∈ S.levels b, l < hi → (∀ k ∈ S.levels b, k < hi → k ≤ l) → s l * s hi < 0

/-- The segments at `t = 5/2` of the rays of a core. -/
def segments (S : F.Slides φ) (b : S.Index) : Set N :=
  ⋃ n ∈ S.slopes b, (fun y => S.point b n (5 / 2, y)) '' Icc 0 1

/-- The point of the gap is on the segment. -/
theorem IsFirstTurn.mem_Icc (ht : S.IsFirstTurn b s x₀ hi) : x₀ ∈ Icc (0 : ℝ) 1 :=
  ⟨ht.pos.le, by linarith [ht.lt, (S.level_mem_Ioc ht.mem).2, (S.top_mem_Ioo b).2]⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A function that vanishes on `A` only keeps its sign on a connected set off `A`. -/
private theorem mul_pos_of_isPreconnected {H : N → ℝ} {D A C : Set N} (hH : ContinuousOn H D)
    (h0 : ∀ z ∈ D, H z = 0 → z ∈ A) (hC : IsPreconnected C) (hCD : C ⊆ D) (hCA : Disjoint C A)
    {c : ℝ} {z w : N} (hz : z ∈ C) (hw : w ∈ C) (hpos : 0 < c * H z) : 0 < c * H w := by
  by_contra hle
  obtain ⟨q, hq, hq0⟩ := hC.intermediate_value hw hz ((continuousOn_const.mul hH).mono hCD)
    ⟨not_lt.1 hle, hpos.le⟩
  exact hCA.le_bot ⟨hq, h0 q (hCD hq)
    ((mul_eq_zero.1 hq0).resolve_left fun hc => by simp [hc] at hpos)⟩

/-- On a disc the arcs of the sheet are those of all discs. -/
private theorem component_inter_disc {D Z : Set N} (hD : D ∈ F₂.discs) {a : N}
    (ha : a ∈ D ∩ Z) :
    connectedComponentIn (D ∩ Z) a = connectedComponentIn (discSet P F₂.core F₂.disc ∩ Z) a :=
  (connectedComponentIn_mono _ (inter_subset_inter_left _ (F₂.subset_discSet hD))).antisymm <|
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (show a ∈ discSet P F₂.core F₂.disc ∩ Z from
        ⟨F₂.subset_discSet hD ha.1, ha.2⟩))
      fun _ hz => ⟨(F₂.eq_of_mem_discs hD ha.1).le
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn (show a ∈ discSet P F₂.core F₂.disc ∩ Z from
            ⟨F₂.subset_discSet hD ha.1, ha.2⟩))
          (fun _ hw => (connectedComponentIn_subset _ _ hw).1) hz),
        (connectedComponentIn_subset _ _ hz).2⟩

namespace IsSlid

variable (h : S.IsSlid F₂ G σ ψ φ')
include h

/-- A strip that meets the disc of another strip has that disc. -/
private theorem discs_eq (hm : m ∈ S.slopes b) (hn : n ∈ S.slopes b) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1)
    (hmem : S.point b n (5 / 2, y) ∈
      connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b))) :
    connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b n (5 / 2, S.top b)) =
      connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b)) :=
  (F₂.eq_of_mem_discs (h.disc_mem_discs hn) (h.point_mem_disc hn (S.mem_slidStrip hy))).symm.trans
    (F₂.eq_of_mem_discs (h.disc_mem_discs hm) hmem)

/-- The tops of two segments in one disc and the cores there are connected off the sheet. -/
private theorem exists_preconnected_tops (hm : m ∈ S.slopes b) (hn : n ∈ S.slopes b)
    (hD : connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b n (5 / 2, S.top b)) =
      connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b))) :
    ∃ W, IsPreconnected W ∧
      W ⊆ connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b)) \
        φ' ⁻¹' {1} ∧
      connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b)) ∩
        {y | ∃ i, F₂.core i y = 0} ⊆ W ∧
      S.point b m (5 / 2, 1) ∈ W ∧ S.point b n (5 / 2, 1) ∈ W := by
  obtain ⟨W, hW, hWs, hWb, hWa, y, hyW, j, -, hy⟩ := h.exists_preconnected_beyond hm
  obtain ⟨W', hW', hWs', hWb', hWa', -⟩ := h.exists_preconnected_beyond hn
  rw [hD] at hWs' hWb'
  have htop := S.top_mem_Ioo b
  have h1 : ∀ {k}, k ∈ S.slopes b → ((5 / 2 : ℝ), (1 : ℝ)) ∈
      {q ∈ slidStrip (S.shape b) k | S.arc b (slidRay (S.shift b) k q).1.re < q.2} := fun hk =>
    ⟨S.mem_slidStrip ⟨zero_le_one, le_rfl⟩, by
      rw [(S.re_slidRay_of_two_le hk (by norm_num) _).2]
      linarith [htop.2]⟩
  exact ⟨W ∪ W', IsPreconnected.union y hyW (hWb' ⟨(hWs hyW).1, j, hy⟩) hW hW',
    union_subset hWs hWs', hWb.trans subset_union_left,
    .inl (hWa (mem_image_of_mem _ (h1 hm))), .inr (hWa' (mem_image_of_mem _ (h1 hn)))⟩

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- Where a segment is on the sheet afterwards there is a level. -/
private theorem mem_levels_of_eq_one (hn : n ∈ S.slopes b) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (h1 : φ' (S.point b n (5 / 2, y)) = 1) : y ∈ S.levels b :=
  (S.mem_levels_of_two_le hn (S.mem_slidStrip hy) (by norm_num)).1
    (h.eq_one_of_eq_one (h.point_mem hn (S.mem_slidStrip hy)) h1)

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- A piece at a point of a segment lies in the disc of its strip. -/
private theorem piece_subset (hm : m ∈ S.slopes b) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    connectedComponentIn (discSet P F₂.core F₂.disc \ φ' ⁻¹' {1}) (S.point b m (5 / 2, y)) ⊆
      connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b)) :=
  (connectedComponentIn_mono _ sdiff_subset).trans
    (F₂.eq_of_mem_discs (h.disc_mem_discs hm) (h.point_mem_disc hm (S.mem_slidStrip hy))).le

variable (hplanar : ∀ b, ∀ z ∈ S.baseSquare b, φ z = 1 →
    (connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty)
  (hret : S.NoReturn)
  (hs : ∀ p ∈ slideBox (S.len b), p.1.re ≤ 1 → p.2 ∈ S.levels b →
    0 < s p.2 * deriv (fun x => (φ (S.chart b (p.1, x))).im) p.2)
include hplanar hret hs

/-- The function of the arc of a level has the sign of the climb on the segments of its disc,
except below the level on those that the arc crosses. -/
theorem exists_levelFun (hm : m ∈ S.slopes b) (hl : l ∈ S.levels b) :
    let D := connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b))
    ∃ H : N → ℝ,
      ContinuousOn H D ∧ (∀ z ∈ D, H z = 0 ↔ z ∈ S.levelArc F₂ φ' b m l) ∧
      (∀ z ∈ S.levelArc F₂ φ' b m l, ∀ᶠ y in 𝓝[D] z, H y = (φ' y).im) ∧
      ∀ n ∈ S.slopes b, ∀ y ∈ Icc (0 : ℝ) 1, S.point b n (5 / 2, y) ∈ D →
        (S.point b n (5 / 2, l) ∈ S.levelArc F₂ φ' b m l → y ≠ l →
          0 < s l * ((y - l) * H (S.point b n (5 / 2, y)))) ∧
        (S.point b n (5 / 2, l) ∉ S.levelArc F₂ φ' b m l →
          0 < s l * H (S.point b n (5 / 2, y))) := by
  intro D
  have hD := h.disc_mem_discs hm
  have hlI : l ∈ Icc (0 : ℝ) 1 := (S.level_mem_slidStrip (m := m) hl).2
  have htop := S.top_mem_Ioo b
  obtain ⟨hl0, hltop⟩ := S.level_mem_Ioc hl
  set A := S.levelArc F₂ φ' b m l
  have hAs : A ⊆ discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1} := connectedComponentIn_subset _ _
  have hpA : S.point b m (5 / 2, l) ∈ A := h.point_mem_levelArc (hplanar b) hm hl
  have ha : S.point b m (5 / 2, l) ∈ D ∩ φ' ⁻¹' {1} :=
    ⟨h.point_mem_disc hm (S.mem_slidStrip hlI), (hAs hpA).2⟩
  obtain ⟨H, hH, hzero, hgerm, -⟩ := h.isTransversal.exists_sideFun h.isSheet hD ha
  rw [component_inter_disc hD ha] at hzero hgerm
  have h0 : ∀ z ∈ D, H z = 0 → z ∈ A := fun z hz => (hzero z hz).1
  refine ⟨H, hH, hzero, hgerm, ?_⟩
  have hD' : ∀ n ∈ S.slopes b, ∀ y ∈ Icc (0 : ℝ) 1, S.point b n (5 / 2, y) ∈ D →
      ∀ x ∈ Icc (0 : ℝ) 1, S.point b n (5 / 2, x) ∈ D := fun n hn y hy hmem x hx =>
    (h.discs_eq hm hn hy hmem).le (h.point_mem_disc hn (S.mem_slidStrip hx))
  have hmeet : ∀ n ∈ S.slopes b, ∀ x ∈ Icc (0 : ℝ) 1, S.point b n (5 / 2, x) ∈ A → x = l :=
    fun n hn x hx hxA => (h.eq_of_point_mem_levelArc hplanar hret hm hl hn hx hxA).2
  have hcont : ∀ n ∈ S.slopes b, ContinuousOn (fun x => S.point b n (5 / 2, x)) (Icc (0 : ℝ) 1) :=
    fun n hn => (S.continuousOn_point hn).comp (by fun_prop) fun x hx => S.mem_slidStrip hx
  -- on a crossed segment
  have hcross : ∀ n ∈ S.slopes b, (∀ x ∈ Icc (0 : ℝ) 1, S.point b n (5 / 2, x) ∈ D) →
      S.point b n (5 / 2, l) ∈ A → ∀ y ∈ Icc (0 : ℝ) 1, y ≠ l →
        0 < s l * ((y - l) * H (S.point b n (5 / 2, y))) := fun n hn hnD hnA => by
    have hev : ∀ᶠ x in 𝓝[≠] l, x ∈ Icc (0 : ℝ) 1 →
        0 < s l * ((x - l) * H (S.point b n (5 / 2, x))) := by
      have hev' : ∀ᶠ x in 𝓝[≠] l, x ∈ Icc (0 : ℝ) 1 →
          H (S.point b n (5 / 2, x)) = (φ' (S.point b n (5 / 2, x))).im :=
        (eventually_nhdsWithin_iff.1 ((tendsto_nhdsWithin_iff.2 ⟨hcont n hn l hlI,
          eventually_nhdsWithin_of_forall hnD⟩).eventually (hgerm _ hnA))).filter_mono
            nhdsWithin_le_nhds
      filter_upwards [h.eventually_climb hs hn hlI (hAs hnA).2, hev'] with x hx hx' hxI
      rw [hx' hxI]
      exact hx hxI
    intro y hy hyl
    have hoff : ∀ J ⊆ Icc (0 : ℝ) 1, l ∉ J →
        Disjoint ((fun x => S.point b n (5 / 2, x)) '' J) A := fun J hJ hlJ =>
      disjoint_left.2 fun z hz hzA => by
        obtain ⟨x, hx, rfl⟩ := hz
        exact hlJ (hmeet n hn x (hJ hx) hzA ▸ hx)
    rcases hyl.lt_or_gt with hlt | hgt
    · obtain ⟨u, hu, hu'⟩ := ((hev.filter_mono (nhdsLT_le_nhdsNE l)).and
        (Ioo_mem_nhdsLT hl0)).exists
      have hJ : Ico 0 l ⊆ Icc (0 : ℝ) 1 := fun x hx => ⟨hx.1, by linarith [hx.2, hlI.2]⟩
      have := mul_pos_of_isPreconnected (c := -s l) hH h0
        (isPreconnected_Ico.image _ ((hcont n hn).mono hJ))
        (image_subset_iff.2 fun x hx => hnD x (hJ hx)) (hoff _ hJ fun hx => lt_irrefl l hx.2)
        (mem_image_of_mem _ (show u ∈ Ico 0 l from ⟨hu'.1.le, hu'.2⟩))
        (mem_image_of_mem _ (show y ∈ Ico 0 l from ⟨hy.1, hlt⟩))
        (by nlinarith [hu (hJ ⟨hu'.1.le, hu'.2⟩), sub_pos.2 hu'.2])
      nlinarith [mul_pos this (sub_pos.2 hlt)]
    · obtain ⟨u, hu, hu'⟩ := ((hev.filter_mono (nhdsGT_le_nhdsNE l)).and
        (Ioo_mem_nhdsGT (show l < 1 by linarith [htop.2]))).exists
      have hJ : Ioc l 1 ⊆ Icc (0 : ℝ) 1 := fun x hx => ⟨by linarith [hx.1], hx.2⟩
      have := mul_pos_of_isPreconnected (c := s l) hH h0
        (isPreconnected_Ioc.image _ ((hcont n hn).mono hJ))
        (image_subset_iff.2 fun x hx => hnD x (hJ hx)) (hoff _ hJ fun hx => lt_irrefl l hx.1)
        (mem_image_of_mem _ (show u ∈ Ioc l 1 from ⟨hu'.1, hu'.2.le⟩))
        (mem_image_of_mem _ (show y ∈ Ioc l 1 from ⟨hgt, hy.2⟩))
        (by nlinarith [hu (hJ ⟨hu'.1, hu'.2.le⟩), sub_pos.2 hu'.1])
      nlinarith [mul_pos this (sub_pos.2 hgt)]
  intro n hn y hy hmem
  refine ⟨fun hnA hyl => hcross n hn (hD' n hn y hy hmem) hnA y hy hyl, fun hnA => ?_⟩
  -- a segment that is not crossed has the sign of the top of one that is
  obtain ⟨W, hW, hWs, -, hmW, hnW⟩ :=
    h.exists_preconnected_tops hm hn (h.discs_eq hm hn hy hmem)
  have h1m : 0 < s l * H (S.point b m (5 / 2, 1)) := by
    have h1 := hcross m hm (fun x hx => h.point_mem_disc hm (S.mem_slidStrip hx)) hpA 1
      ⟨zero_le_one, le_rfl⟩ (by linarith [htop.2])
    nlinarith [h1, show 0 < 1 - l by linarith [htop.2]]
  have h1n := mul_pos_of_isPreconnected hH h0 hW (fun z hz => (hWs hz).1)
    (disjoint_left.2 fun z hz hzA => (hWs hz).2 (hAs hzA).2) hmW hnW h1m
  exact mul_pos_of_isPreconnected hH h0 (isPreconnected_Icc.image _ (hcont n hn))
    (image_subset_iff.2 (hD' n hn y hy hmem))
    (disjoint_left.2 fun z hz hzA => by
      obtain ⟨x, hx, rfl⟩ := hz
      exact hnA (hmeet n hn x hx hzA ▸ hzA))
    (mem_image_of_mem _ (right_mem_Icc.2 (zero_le_one (α := ℝ)))) (mem_image_of_mem _ hy) h1n

/-- The piece of the gap meets the segments in that gap only. -/
theorem gap_of_mem_piece (ht : S.IsFirstTurn b s x₀ hi) (hm : m ∈ S.slopes b)
    (hn : n ∈ S.slopes b) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hmem : S.point b n (5 / 2, y) ∈ connectedComponentIn
      (discSet P F₂.core F₂.disc \ φ' ⁻¹' {1}) (S.point b m (5 / 2, x₀))) :
    y < hi ∧ ∀ k ∈ S.levels b, k < hi → k < y := by
  set C := connectedComponentIn (discSet P F₂.core F₂.disc \ φ' ⁻¹' {1}) (S.point b m (5 / 2, x₀))
  have hCs : C ⊆ discSet P F₂.core F₂.disc \ φ' ⁻¹' {1} := connectedComponentIn_subset _ _
  have hCD := h.piece_subset hm ht.mem_Icc (φ' := φ')
  have hxC : S.point b m (5 / 2, x₀) ∈ C :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hmem⟩)
  have hoff : ∀ k x, Disjoint C (S.levelArc F₂ φ' b k x) := fun k x =>
    disjoint_left.2 fun z hz hzA => (hCs hz).2 (connectedComponentIn_subset _ _ hzA).2
  constructor
  · obtain ⟨H, hH, hzero, -, hsign⟩ := h.exists_levelFun hplanar hret hs hm ht.mem
    have hx := (hsign m hm x₀ ht.mem_Icc (hCD hxC)).1 (h.point_mem_levelArc (hplanar b) hm ht.mem)
      ht.lt.ne
    have hy' := mul_pos_of_isPreconnected (c := -s hi) hH (fun z hz => (hzero z hz).1)
      isPreconnected_connectedComponentIn hCD (hoff m hi) hxC hmem
      (by nlinarith [hx, sub_pos.2 ht.lt])
    obtain ⟨hA, hA'⟩ := hsign n hn y hy (hCD hmem)
    by_cases hnA : S.point b n (5 / 2, hi) ∈ S.levelArc F₂ φ' b m hi
    · have hne : y ≠ hi := fun he => (hoff m hi).le_bot ⟨hmem, he ▸ hnA⟩
      by_contra hle
      nlinarith [hA hnA hne, mul_nonneg hy'.le (sub_nonneg.2 (not_lt.1 hle))]
    · linarith [hA' hnA]
  · intro k hk hkhi
    obtain ⟨lo, hlo, hmax⟩ := ((S.levels b).filter (· < hi)).exists_max_image id
      ⟨k, Finset.mem_filter.2 ⟨hk, hkhi⟩⟩
    obtain ⟨hlo, hlohi⟩ := Finset.mem_filter.1 hlo
    have hmax' : ∀ j ∈ S.levels b, j < hi → j ≤ lo := fun j hj hj' =>
      hmax j (Finset.mem_filter.2 ⟨hj, hj'⟩)
    refine (hmax' k hk hkhi).trans_lt ?_
    have hlox : lo < x₀ := not_le.1 fun hle => ht.gap lo hlo ⟨hle, hlohi⟩
    obtain ⟨H, hH, hzero, -, hsign⟩ := h.exists_levelFun hplanar hret hs hn hlo
    rw [h.discs_eq hm hn hy (hCD hmem)] at hH hzero hsign
    have hpA := h.point_mem_levelArc (hplanar b) hn hlo
    by_contra hle
    have hne : y ≠ lo := fun he => (hoff n lo).le_bot ⟨hmem, he.symm ▸ hpA⟩
    have hy' := (hsign n hn y hy (hCD hmem)).1 hpA hne
    have hx' := mul_pos_of_isPreconnected (c := -s lo) hH (fun z hz => (hzero z hz).1)
      isPreconnected_connectedComponentIn hCD (hoff n lo) hmem hxC
      (by nlinarith [hy', sub_nonneg.2 (not_lt.1 hle)])
    obtain ⟨hA, hA'⟩ := hsign m hm x₀ ht.mem_Icc (hCD hxC)
    by_cases hmA : S.point b m (5 / 2, lo) ∈ S.levelArc F₂ φ' b n lo
    · nlinarith [hA hmA hlox.ne', mul_pos hx' (sub_pos.2 hlox)]
    · linarith [hA' hmA]

/-- The piece of the gap reaches no core. -/
theorem piece_core_free (ht : S.IsFirstTurn b s x₀ hi) (hm : m ∈ S.slopes b) (i : Fin F₂.card) :
    Disjoint (connectedComponentIn (discSet P F₂.core F₂.disc \ φ' ⁻¹' {1})
      (S.point b m (5 / 2, x₀))) {y | F₂.core i y = 0} := by
  refine disjoint_left.2 fun w hwC hw => ?_
  obtain ⟨W, hW, hWs, hWb, hmW, -⟩ := h.exists_preconnected_tops hm hm rfl
  set C := connectedComponentIn (discSet P F₂.core F₂.disc \ φ' ⁻¹' {1}) (S.point b m (5 / 2, x₀))
  have hwW := hWb ⟨h.piece_subset hm ht.mem_Icc hwC, i, hw⟩
  have hWC : W ⊆ C := by
    rw [show C = _ from connectedComponentIn_eq hwC]
    exact hW.subset_connectedComponentIn hwW fun z hz =>
      ⟨F₂.subset_discSet (h.disc_mem_discs hm) (hWs hz).1, (hWs hz).2⟩
  linarith [(h.gap_of_mem_piece hplanar hret hs ht hm hm (y := 1) ⟨zero_le_one, le_rfl⟩
    (hWC hmW)).1, (S.level_mem_Ioc ht.mem).2, (S.top_mem_Ioo b).2]

/-- A crossing at which the piece of the gap is seen against `s hi` has beyond it neither a core
nor a segment, and is seen from there with the other sign. -/
theorem exists_free_side (ht : S.IsFirstTurn b s x₀ hi) (hm : m ∈ S.slopes b) {a : N}
    (ha : a ∈ closure (connectedComponentIn (discSet P F₂.core F₂.disc \ φ' ⁻¹' {1})
      (S.point b m (5 / 2, x₀)))) (ha1 : φ' a = 1)
    (hfr : ∃ᶠ u in 𝓝 a, u ∈ connectedComponentIn (discSet P F₂.core F₂.disc \ φ' ⁻¹' {1})
      (S.point b m (5 / 2, x₀)) ∧ 0 ≤ s hi * (φ' u).im) :
    let A := connectedComponentIn (discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1}) a
    Disjoint A (S.segments b) ∧ ∃ x ∈ discSet P F₂.core F₂.disc \ A,
      let X := connectedComponentIn (discSet P F₂.core F₂.disc \ A) x
      a ∈ closure X ∧ (∀ᶠ y in 𝓝 a, y ∈ X → s hi * (φ' y).im < 0) ∧
      (∀ i, Disjoint X {y | F₂.core i y = 0}) ∧
      ∀ c, ∀ k ∈ S.slopes c, ∀ y ∈ Icc (0 : ℝ) 1, S.point c k (5 / 2, y) ∉ X := by
  intro A
  set C := connectedComponentIn (discSet P F₂.core F₂.disc \ φ' ⁻¹' {1}) (S.point b m (5 / 2, x₀))
  set D := connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b))
  have hD : D ∈ F₂.discs := h.disc_mem_discs hm
  have hDs := F₂.subset_discSet hD
  have hCs : C ⊆ discSet P F₂.core F₂.disc \ φ' ⁻¹' {1} := connectedComponentIn_subset _ _
  have hxC : S.point b m (5 / 2, x₀) ∈ C :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 (closure_nonempty_iff.1 ⟨a, ha⟩))
  have hCD : C ⊆ D := h.piece_subset hm ht.mem_Icc
  have haD : a ∈ D := (F₂.isCompact_of_mem_discs hD).isClosed.closure_subset_iff.2 hCD ha
  have hAs : A ⊆ discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1} := connectedComponentIn_subset _ _
  have haA : a ∈ A := mem_connectedComponentIn ⟨hDs haD, ha1⟩
  have hAD : A ⊆ D := (isPreconnected_connectedComponentIn.subset_connectedComponentIn haA
    fun z hz => (hAs hz).1).trans (F₂.eq_of_mem_discs hD haD).le
  have hshi : s hi ≠ 0 := fun h0 => by
    have := ht.climb hi ht.mem le_rfl
    simp [h0] at this
  -- the piece is on the side of `s hi` of each arc through `a`
  have hnear : ∀ {H : N → ℝ} {B : Set N}, ContinuousOn H D → (∀ z ∈ D, H z = 0 → z ∈ B) →
      B ⊆ φ' ⁻¹' {1} → (∀ᶠ y in 𝓝[D] a, H y = (φ' y).im) →
      0 < s hi * H (S.point b m (5 / 2, x₀)) := fun {H B} hH h0 hB hg => by
    obtain ⟨u, ⟨huC, hu⟩, hu'⟩ := (hfr.and_eventually (eventually_nhdsWithin_iff.1 hg)).exists
    refine mul_pos_of_isPreconnected hH h0 isPreconnected_connectedComponentIn hCD
      (disjoint_left.2 fun z hz hzB => (hCs hz).2 (hB hzB)) huC hxC ?_
    rw [← hu' (hCD huC)] at hu
    exact hu.lt_of_ne' (mul_ne_zero hshi fun h0' => (hCs huC).2 (hB (h0 u (hCD huC) h0')))
  have hseg : Disjoint A (S.segments b) := disjoint_left.2 fun z hzA hzs => by
    obtain ⟨k, hk, y, hy, rfl⟩ := mem_iUnion₂.1 hzs
    have hyl := h.mem_levels_of_eq_one hk hy (hAs hzA).2
    -- an arc that passes `a` or, with all of `A`, is apart from it
    have hmove : ∀ {H : N → ℝ} {B : Set N}, ContinuousOn H D → (∀ z ∈ D, H z = 0 → z ∈ B) →
        B ⊆ φ' ⁻¹' {1} → Disjoint A B → ∀ {c : ℝ}, 0 < c * H (S.point b m (5 / 2, x₀)) →
        0 < c * H (S.point b k (5 / 2, y)) := fun {H B} hH h0 hB hAB {c} hc => by
      have hU : IsPreconnected (insert a C) := isPreconnected_connectedComponentIn.subset_closure
        (subset_insert a C) (insert_subset ha subset_closure)
      have hCB : Disjoint (insert a C) B := disjoint_left.2 fun z hz hzB => hz.elim
        (fun he => hAB.le_bot ⟨haA, he ▸ hzB⟩) fun hz => (hCs hz).2 (hB hzB)
      exact mul_pos_of_isPreconnected hH h0 isPreconnected_connectedComponentIn hAD hAB haA hzA
        (mul_pos_of_isPreconnected hH h0 hU (insert_subset haD hCD) hCB (mem_insert_of_mem a hxC)
          (mem_insert a C) hc)
    have hor : ∀ {j x : ℝ}, a ∈ S.levelArc F₂ φ' b j x ∨ Disjoint A (S.levelArc F₂ φ' b j x) :=
      fun {j x} => or_iff_not_imp_right.2 fun hAB => by
        obtain ⟨w, hwA, hwB⟩ := not_disjoint_iff.1 hAB
        rw [show A = _ from connectedComponentIn_eq hwA, ← connectedComponentIn_eq hwB] at haA
        exact haA
    have hdisc := h.discs_eq hm hk hy (hAD hzA)
    rcases le_or_gt hi y with hge | hlt
    · obtain ⟨H, hH, hzero, hgerm, hsign⟩ := h.exists_levelFun hplanar hret hs hm ht.mem
      have h0 : ∀ z ∈ D, H z = 0 → z ∈ S.levelArc F₂ φ' b m hi := fun z hz => (hzero z hz).1
      have hB : S.levelArc F₂ φ' b m hi ⊆ φ' ⁻¹' {1} := fun z hz =>
        (connectedComponentIn_subset _ _ hz).2
      have hx := (hsign m hm x₀ ht.mem_Icc (hCD hxC)).1
        (h.point_mem_levelArc (hplanar b) hm ht.mem) ht.lt.ne
      rcases hor (j := m) (x := hi) with haB | hAB
      · nlinarith [hnear hH h0 hB (hgerm a haB), hx, sub_pos.2 ht.lt]
      · have hy' := hmove hH h0 hB hAB (c := -s hi) (by nlinarith [hx, sub_pos.2 ht.lt])
        obtain ⟨hA, hA'⟩ := hsign k hk y hy (hAD hzA)
        by_cases hkB : S.point b k (5 / 2, hi) ∈ S.levelArc F₂ φ' b m hi
        · have hne : y ≠ hi := fun he => hAB.le_bot ⟨hzA, he.symm ▸ hkB⟩
          nlinarith [hA hkB hne, mul_nonneg hy'.le (sub_nonneg.2 hge)]
        · linarith [hA' hkB]
    · obtain ⟨lo, hlo, hmax⟩ := ((S.levels b).filter (· < hi)).exists_max_image id
        ⟨y, Finset.mem_filter.2 ⟨hyl, hlt⟩⟩
      obtain ⟨hlo, hlohi⟩ := Finset.mem_filter.1 hlo
      have hmax' : ∀ j ∈ S.levels b, j < hi → j ≤ lo := fun j hj hj' =>
        hmax j (Finset.mem_filter.2 ⟨hj, hj'⟩)
      have hlox : lo < x₀ := not_le.1 fun hle => ht.gap lo hlo ⟨hle, hlohi⟩
      obtain ⟨H, hH, hzero, hgerm, hsign⟩ := h.exists_levelFun hplanar hret hs hk hlo
      rw [hdisc] at hH hzero hgerm hsign
      have h0 : ∀ z ∈ D, H z = 0 → z ∈ S.levelArc F₂ φ' b k lo := fun z hz => (hzero z hz).1
      have hB : S.levelArc F₂ φ' b k lo ⊆ φ' ⁻¹' {1} := fun z hz =>
        (connectedComponentIn_subset _ _ hz).2
      have hpB := h.point_mem_levelArc (hplanar b) hk hlo
      have hx : 0 < s lo * H (S.point b m (5 / 2, x₀)) := by
        obtain ⟨hA, hA'⟩ := hsign m hm x₀ ht.mem_Icc (hCD hxC)
        by_cases hmB : S.point b m (5 / 2, lo) ∈ S.levelArc F₂ φ' b k lo
        · nlinarith [hA hmB hlox.ne', sub_pos.2 hlox]
        · exact hA' hmB
      rcases hor (j := k) (x := lo) with haB | hAB
      · nlinarith [mul_pos hx (hnear hH h0 hB (hgerm a haB)), ht.turn lo hlo hlohi hmax',
          sq_nonneg (H (S.point b m (5 / 2, x₀)))]
      · have hne : y ≠ lo := fun he => hAB.le_bot ⟨hzA, he.symm ▸ hpB⟩
        nlinarith [(hsign k hk y hy (hAD hzA)).1 hpB hne, hmove hH h0 hB hAB hx,
          hmax' y hyl hlt]
  refine ⟨hseg, ?_⟩
  -- the side of the other sign
  obtain ⟨H, hH, hzero, hgerm, -⟩ := h.isTransversal.exists_sideFun h.isSheet hD
    (show a ∈ D ∩ φ' ⁻¹' {1} from ⟨haD, ha1⟩)
  rw [component_inter_disc hD ⟨haD, ha1⟩] at hzero hgerm
  have h0 : ∀ z ∈ D, H z = 0 → z ∈ A := fun z hz => (hzero z hz).1
  have hg := eventually_nhdsWithin_iff.1 (hgerm a haA)
  obtain ⟨T, hT, hTsub, hTev, hTfr⟩ := F₂.exists_preconnected_side h.isSheet hD
    h.isTransversal.off_cores (fun z hz => h.isTransversal.transverse z (hDs hz))
    (fun z hz => h.isTransversal.transverse_edge z (hDs hz)) haD ha1 (neg_ne_zero.2 hshi)
  obtain ⟨x, ⟨hxD, hxs⟩, hxT, hxg⟩ := (hTfr.and_eventually (hTev.and hg)).exists
  have hTA : T ⊆ discSet P F₂.core F₂.disc \ A := fun z hz => ⟨hDs (hTsub hz).1, fun hzA => by
    have := (hTsub hz).2
    simp [show φ' z = 1 from (hAs hzA).2] at this⟩
  refine ⟨x, hTA (hxT hxD hxs), ?_⟩
  intro X
  have hXs : X ⊆ discSet P F₂.core F₂.disc \ A := connectedComponentIn_subset _ _
  have hXD : X ⊆ D :=
    (connectedComponentIn_mono _ sdiff_subset).trans (F₂.eq_of_mem_discs hD hxD).le
  have hTX : T ⊆ X := hT.subset_connectedComponentIn (hxT hxD hxs) hTA
  have hXneg : ∀ z ∈ X, 0 < -s hi * H z := fun z hz =>
    mul_pos_of_isPreconnected hH h0 isPreconnected_connectedComponentIn hXD
      (disjoint_left.2 fun w hw hwA => (hXs hw).2 hwA) (hTX (hxT hxD hxs)) hz
      (by rw [hxg hxD]; exact hxs)
  refine ⟨mem_closure_iff_frequently.2 ((hTfr.and_eventually hTev).mono fun z hz =>
      hTX (hz.2 hz.1.1 hz.1.2)), hg.mono fun z hz hzX => ?_, ?_⟩
  · have := hXneg z hzX
    rw [hz (hXD hzX)] at this
    linarith
  have hxpos : 0 < s hi * H (S.point b m (5 / 2, x₀)) :=
    hnear hH h0 (fun z hz => (hAs hz).2) (hgerm a haA)
  have hcont : ∀ k ∈ S.slopes b, ContinuousOn (fun x => S.point b k (5 / 2, x)) (Icc (0 : ℝ) 1) :=
    fun k hk => (S.continuousOn_point hk).comp (by fun_prop) fun x hx => S.mem_slidStrip hx
  have hsegoff : ∀ k ∈ S.slopes b,
      Disjoint ((fun x => S.point b k (5 / 2, x)) '' Icc (0 : ℝ) 1) A :=
    fun k hk => disjoint_left.2 fun z hz hzA => hseg.le_bot ⟨hzA, mem_iUnion₂.2 ⟨k, hk, hz⟩⟩
  have htop : 0 < s hi * H (S.point b m (5 / 2, 1)) :=
    mul_pos_of_isPreconnected hH h0 (isPreconnected_Icc.image _ (hcont m hm))
      (image_subset_iff.2 fun y hy => h.point_mem_disc hm (S.mem_slidStrip hy)) (hsegoff m hm)
      (mem_image_of_mem _ ht.mem_Icc)
      (mem_image_of_mem _ (right_mem_Icc.2 (zero_le_one (α := ℝ)))) hxpos
  refine ⟨fun i => disjoint_left.2 fun z hz hzi => ?_, fun c k hk y hy hmem => ?_⟩
  · obtain ⟨W, hW, hWs, hWb, hmW, -⟩ := h.exists_preconnected_tops hm hm rfl
    have := mul_pos_of_isPreconnected hH h0 hW (fun w hw => (hWs hw).1)
      (disjoint_left.2 fun w hw hwA => (hWs hw).2 (hAs hwA).2) hmW
      (hWb ⟨hXD hz, i, hzi⟩) htop
    linarith [hXneg z hz]
  · obtain rfl : c = b := h.eq_of_mem_disc hm hk (S.mem_slidStrip hy) (hXD hmem)
    have hdisc := h.discs_eq hm hk hy (hXD hmem)
    obtain ⟨W, hW, hWs, -, hmW, hkW⟩ := h.exists_preconnected_tops hm hk hdisc
    have hk1 := mul_pos_of_isPreconnected hH h0 hW (fun w hw => (hWs hw).1)
      (disjoint_left.2 fun w hw hwA => (hWs hw).2 (hAs hwA).2) hmW hkW htop
    have := mul_pos_of_isPreconnected hH h0 (isPreconnected_Icc.image _ (hcont k hk))
      (image_subset_iff.2 fun x hx => hdisc.le (h.point_mem_disc hk (S.mem_slidStrip hx)))
      (hsegoff k hk) (mem_image_of_mem _ (right_mem_Icc.2 (zero_le_one (α := ℝ))))
      (mem_image_of_mem _ hy) hk1
    linarith [hXneg _ hmem]

end IsSlid

end Canon.Sutured.Frame.Slides

end
