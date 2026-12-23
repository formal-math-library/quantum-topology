import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.BaseRay
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Unswapped
import Canon.Other.Proofs.Lemmas.Topology.ClosedUnionConnected

/-!
# Witnesses outside the inner strips

The translations fix the far sides of the arcs of the screen outside the parts of the strips
before `t = 2`. There the arcs of the screen are the old top arcs, and a far side is under the old
top arc: the translations carry the part above it to the side of the core. So a witness after the
slide that stays out of those parts is one from before.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.mem_topArc_of_mem_screenArc`
* `Canon.Sutured.Frame.Slides.IsSlid.map_above_notMem_farSide`
* `Canon.Sutured.Frame.Slides.IsSlid.hasWitness_of_outside`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable [T2Space N] [IsManifold (𝓡 3) ∞ N]
variable {O : Set N} {P : Piece N}
  {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {φ' : N → ℂ} {b : S.Index} {m : ℝ}

namespace Frame.Slides

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- From the time two on a strip is the ray from before. -/
private theorem point_eq_ray {t : ℝ} (ht : 2 ≤ t) (x : ℝ) :
    S.point b m (t, x) = S.chart b (slidRay 0 m (t, x)) := by
  rw [point, slidRay_of_two_le ht, slidRay_of_two_le ht]

namespace IsSlid

variable (h : S.IsSlid F₂ G σ ψ φ')
include h

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A point of the discs that is on no strip before the time two is fixed. -/
private theorem eq_self_of_two_le {z : N} (hz : z ∈ discSet P F₂.core F₂.disc)
    (hzt : ∀ b', ∀ m' ∈ S.slopes b', ∀ q ∈ slidStrip (S.shape b') m',
      S.point b' m' q = z → 2 ≤ q.1) :
    G z = z := by
  by_cases hb : z ∈ S.boxes
  swap
  · exact (h.eq_of_notMem_boxes hb).1
  obtain ⟨b', p, hp, rfl⟩ := mem_iUnion.1 hb
  obtain ⟨m', hm', hst, heq⟩ :=
    h.exists_eq_point hp (((S.isSlideChart b').nonneg_iff hp).1 hz.1.1) hz
  have ht : 2 ≤ p.1.im := hzt b' m' hm' _ hst (congrArg (S.chart b') heq)
  exact (h.chart_map b' p hp).2.1 (.inl (ht.trans (le_abs_self _)))

variable (hret : S.NoReturn)
include hret

/-- An arc of the screen is the old top arc outside the parts of the strips before the time
two. -/
theorem mem_topArc_of_mem_screenArc (hm : m ∈ S.slopes b) {z : N}
    (hz : z ∈ S.screenArc F₂ φ' b m)
    (hzt : ∀ b', ∀ m' ∈ S.slopes b', ∀ q ∈ slidStrip (S.shape b') m',
      S.point b' m' q = z → 2 ≤ q.1) :
    z ∈ S.topArc b m := by
  set K := S.screenArc F₂ φ' b m
  have hKd : K ⊆ discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1} := connectedComponentIn_subset _ _
  obtain ⟨hst₀, ha₀⟩ := S.top_mem_slidStrip hm
  have hpK := h.topArc_mem_screenArc hm hst₀ ha₀
  obtain ⟨α, hα⟩ : ∃ α : Icc (0 : ℝ) 1 ≃ₜ K,
      ∀ t, P.height (α t) = 0 ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1 :=
    h.isTransversal.exists_arc_param h.isSheet (hKd hpK).1 (hKd hpK).2
  set i := α.symm ⟨z, hz⟩
  set j := α.symm ⟨_, hpK⟩
  have hi : (α i : N) = z := by simp [i]
  have hj : (α j : N) = S.point b m (5 / 2, S.top b) := by simp [j]
  have hemb : IsEmbedding fun k => (α k : N) := IsEmbedding.subtypeVal.comp α.isEmbedding
  -- the part between the two points has no point of a strip before the time two
  have hfix : ∀ k ∈ uIcc j i, G (α k : N) = α k := by
    intro k hk
    by_cases hkb : (α k : N) ∈ S.boxes
    swap
    · exact (h.eq_of_notMem_boxes hkb).1
    obtain ⟨b', p, hp, hpk⟩ := mem_iUnion.1 hkb
    obtain ⟨m', hm', hst, hpt, ha, hK⟩ :=
      h.exists_copy_of_mem_screenArc hret hm hp (hpk ▸ (α k).2)
    rcases le_or_gt 2 p.1.im with ht | ht
    · rw [← hpk]
      exact (h.chart_map b' p hp).2.1 (.inl (ht.trans (le_abs_self _)))
    exfalso
    have he := S.isSlideChart b'
    set re : ℝ × ℝ → ℝ := fun v => (slidRay (S.shift b') m' v).1.re
    have hre : Continuous re := Complex.continuous_re.comp
      (continuous_fst.comp (continuous_slidRay he.contDiff_profile.continuous m'))
    have htwo : ∀ x, re (2, x) = -m' * 2 := fun x => by
      simp only [re, slidRay_of_two_le le_rfl]
    set y₀ := re (p.1.im, p.2)
    have hy₀ : -m' * 2 < y₀ := htwo p.2 ▸ he.re_slidRay_lt hm' ht
    -- the end of the copy beyond the point
    set T := {v ∈ slidStrip (S.shape b') m' | v.2 = S.arc b' (re v)}
    set C := T ∩ {v | y₀ ≤ re v}
    have hCt : ∀ v ∈ C, v.1 < 2 := fun v hv => by
      by_contra! hle
      have hv' : re v = -m' * v.1 := by
        show (slidRay (S.shift b') m' (v.1, v.2)).1.re = _
        rw [slidRay_of_two_le hle]
      have := hv.2
      simp only [mem_ofPred_eq, hv'] at this
      nlinarith [(he.slopes m' hm').1]
    have hC : IsPreconnected C := by
      have hT : IsClosed T := ((isCompact_slidStrip _ _).inter_right (isClosed_eq continuous_snd
        (he.contDiff_top.continuous.comp hre))).isClosed
      refine isPreconnected_of_union_of_inter (B := T ∩ {v | re v ≤ y₀})
        (hT.inter (isClosed_le continuous_const hre)) (hT.inter (isClosed_le hre continuous_const))
        ?_ ?_
      · rw [← inter_union_distrib_left,
          eq_univ_of_forall (s := {v | y₀ ≤ re v} ∪ {v | re v ≤ y₀}) fun v => le_total y₀ (re v),
          inter_univ]
        exact he.isPreconnected_topArc hm'
      · refine Subsingleton.isPreconnected ?_
        rintro ⟨t, x⟩ ⟨⟨⟨-, hx⟩, hle⟩, ⟨-, hge⟩⟩ ⟨t', x'⟩ ⟨⟨⟨-, hx'⟩, hle'⟩, ⟨-, hge'⟩⟩
        have hy : re (t, x) = re (t', x') :=
          (le_antisymm hge hle).trans (le_antisymm hle' hge')
        obtain rfl : x = x' := hx.trans ((congrArg (S.arc b') hy).trans hx'.symm)
        rcases lt_trichotomy t t' with hlt | rfl | hlt
        · exact absurd hy (he.re_slidRay_lt hm' hlt).ne'
        · rfl
        · exact absurd hy (he.re_slidRay_lt hm' hlt).ne
    have hCK : S.point b' m' '' C ⊆ K := image_subset_iff.2 fun v hv =>
      hK.le (h.topArc_mem_screenArc hm' hv.1.1 hv.1.2)
    set E := (fun l => (α l : N)) ⁻¹' (S.point b' m' '' C)
    have hE : E.OrdConnected := by
      refine IsPreconnected.ordConnected (hemb.isInducing.isPreconnected_image.1 ?_)
      rw [image_preimage_eq_of_subset fun y hy => ⟨α.symm ⟨y, hCK hy⟩, by simp⟩]
      exact hC.image _ ((S.continuousOn_point hm').mono fun v hv => hv.1.1)
    have hkE : k ∈ E := ⟨(p.1.im, p.2), ⟨⟨hst, ha⟩, show y₀ ≤ y₀ from le_rfl⟩, hpt.trans hpk⟩
    -- so one of the two points is on it
    have hnot : j ∉ E ∧ i ∉ E := by
      refine ⟨fun ⟨v, hv, hvj⟩ => ?_, fun ⟨v, hv, hvi⟩ =>
        (hzt b' m' hm' v hv.1.1 (hvi.trans hi)).not_gt (hCt v hv)⟩
      have := congrArg Prod.fst (eq_of_point_eq hm' hv.1.1 hm hst₀ (hvj.trans hj)).2.2
      linarith [hCt v hv]
    obtain ⟨v, hv, hvre, hva⟩ := he.exists_mem_topArc hm' (y := S.reach b')
      ⟨by linarith [(he.slopes m' hm').1, he.top_edge.1], le_rfl⟩
    have hvC : v ∈ C := ⟨⟨hv, by rw [hva, ← hvre]⟩, show y₀ ≤ re v from
      (he.le_of_mem_topArc hst ha).trans hvre.ge⟩
    obtain ⟨e, he'⟩ : ∃ e, (α e : N) = S.point b' m' v :=
      ⟨α.symm ⟨_, hCK (mem_image_of_mem _ hvC)⟩, by simp⟩
    have heE : e ∈ E := ⟨v, hvC, he'.symm⟩
    rcases (hα e).1 (by
      rw [he']; exact (S.height_point_nonneg hm' hv).2.2 (hva.trans he.top_edge.2.1))
      with he0 | he1
    · have hmin : min j i ∈ E := hE.out heE hkE
        ⟨Subtype.coe_le_coe.1 (he0.le.trans (min j i).2.1), hk.1⟩
      rcases min_choice j i with hc | hc <;> rw [hc] at hmin
      exacts [hnot.1 hmin, hnot.2 hmin]
    · have hmax : max j i ∈ E := hE.out hkE heE
        ⟨hk.2, Subtype.coe_le_coe.1 ((max j i).2.2.trans he1.ge)⟩
      rcases max_choice j i with hc | hc <;> rw [hc] at hmax
      exacts [hnot.1 hmax, hnot.2 hmax]
  -- so it is in one arc from before
  have hsub : (fun k => (α k : N)) '' uIcc j i ⊆ discSet P F.core F.disc ∩ φ ⁻¹' {1} := by
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨hd, h1⟩ := hKd (α k).2
    exact ⟨(h.mem_discSet_iff_of_fixed (hfix k hk)).1 hd, h.eq_one_of_eq_one hd h1⟩
  have hjoin := (isPreconnected_uIcc.image _ hemb.continuous.continuousOn
    ).subset_connectedComponentIn ⟨j, left_mem_uIcc, hj⟩ hsub ⟨i, right_mem_uIcc, hi⟩
  have he := S.isSlideChart b
  obtain ⟨-, ht₁, -⟩ := he.norm_ray_mem (m := m)
  rw [topArc_eq_component, connectedComponentIn_eq (he.ray_mem_component hm he.top_mem.1
    (t := 2) (t' := 5 / 2) ⟨by linarith, by norm_num⟩ ⟨by linarith, by norm_num⟩)]
  rwa [S.point_eq_ray (by norm_num)] at hjoin

/-- The translations carry nothing above an old top arc to the far side of its arc of the
screen. -/
theorem map_above_notMem_farSide (hm : m ∈ S.slopes b) {w : N}
    (hw : w ∈ connectedComponentIn (connectedComponentIn (discSet P F.core F.disc)
        (S.chart b ((-2 * m : ℝ) + 2 * Complex.I, S.top b)) \ S.topArc b m)
      (S.chart b ((-2 * m : ℝ) + 2 * Complex.I, 3 / 4))) :
    G w ∉ S.farSide F₂ φ' b m := by
  simp only [chart_two] at hw
  have he := S.isSlideChart b
  obtain ⟨-, ht₁, -⟩ := he.norm_ray_mem (m := m)
  have htop := S.top_mem_Ioo b
  set K := S.screenArc F₂ φ' b m
  set A₀ := S.topArc b m
  set D := connectedComponentIn (discSet P F.core F.disc) (S.chart b (slidRay 0 m (2, S.top b)))
  set D₂ := connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b))
  have hD₂ := h.disc_mem_discs hm
  have hD₂s := F₂.subset_discSet hD₂
  set u := S.point b m (2, 3 / 4)
  have huq : ((2 : ℝ), (3 / 4 : ℝ)) ∈ slidStrip (S.shape b) m :=
    ⟨⟨by linarith, by norm_num⟩, by norm_num, by norm_num⟩
  have hua : S.arc b (slidRay (S.shift b) m (2, 3 / 4)).1.re < 3 / 4 := by
    linarith [he.top_arc_le (slidRay (S.shift b) m (2, 3 / 4)).1.re, htop.2]
  set C := connectedComponentIn (D₂ \ K) u
  -- the far sides at the copies that the arc passes miss the part at the core
  have hu : u ∈ D₂ \ K ∧ ∀ b', ∀ m' ∈ S.slopes b', S.screenArc F₂ φ' b' m' = K →
      u ∉ S.farSide F₂ φ' b' m' := by
    obtain ⟨W, hW, hWs, hW0, hWa, -⟩ := h.exists_preconnected_beyond hm
    have huW : u ∈ W := hWa (mem_image_of_mem _ ⟨huq, hua⟩)
    refine ⟨⟨(hWs huW).1, fun huK => (hWs huW).2 (connectedComponentIn_subset _ _ huK).2⟩,
      fun b' m' hm' hK huY => ?_⟩
    obtain ⟨W', hW', hWs', -, hWa', y, hy, k, -, hk⟩ := h.exists_preconnected_beyond hm'
    have hDD : connectedComponentIn (discSet P F₂.core F₂.disc)
        (S.point b' m' (5 / 2, S.top b')) = D₂ := (F₂.eq_of_mem_discs hD₂ (h.screenArc_subset hm
      (hK.le (h.topArc_mem_screenArc hm' (S.top_mem_slidStrip hm').1
        (S.top_mem_slidStrip hm').2))))
    rw [hDD] at hWs'
    refine (h.disjoint_farSide_of_beyond hret hm'
      (hW.union y (hW0 ⟨(hWs' hy).1, k, hk⟩) hy hW') ?_
      (hWa'.trans subset_union_right)).le_bot ⟨.inl huW, huY⟩
    rw [hDD]
    exact union_subset hWs hWs'
  have hKc : IsClosed K := h.isClosed_screenArc hm
  have hz₀st : ((2 : ℝ), S.top b) ∈ slidStrip (S.shape b) m :=
    ⟨⟨by linarith, by norm_num⟩, htop.1.le, by linarith [htop.2]⟩
  have hGD : ∀ y ∈ D, G y ∈ D₂ := fun y hy => by
    show G y ∈ connectedComponentIn _ _
    rw [← F₂.eq_of_mem_discs hD₂ (h.point_mem_disc hm hz₀st)]
    refine (isPreconnected_connectedComponentIn.image _
      G.continuous.continuousOn).subset_connectedComponentIn
      ⟨_, mem_connectedComponentIn (he.ray_mem_discSet hm hz₀st), h.map_ray hm hz₀st⟩ ?_
      (mem_image_of_mem _ hy)
    rintro _ ⟨v, hv, rfl⟩
    exact h.discSet_eq.ge ⟨v, connectedComponentIn_subset _ _ hv, rfl⟩
  -- the top segments of the rays there are in the old top arc
  have hseg : ∀ b', ∀ m' ∈ S.slopes b', S.screenArc F₂ φ' b' m' = K →
      ∀ t ∈ Icc ‖S.shape b' ⟨-m', 1⟩‖⁻¹ 3, S.chart b' (slidRay 0 m' (t, S.top b')) ∈ A₀ := by
    intro b' m' hm' hK t ht
    obtain ⟨hst, ha⟩ := S.top_mem_slidStrip hm'
    have hA := h.mem_topArc_of_mem_screenArc hret hm
      (hK.le (h.topArc_mem_screenArc hm' hst ha)) fun b'' m'' hm'' q hq heq => by
        have := congrArg Prod.fst (eq_of_point_eq hm'' hq hm' hst heq).2.2
        linarith
    rw [S.point_eq_ray (by norm_num)] at hA
    show S.chart b' _ ∈ S.topArc b m
    rw [topArc_eq_component] at hA ⊢
    rw [connectedComponentIn_eq hA]
    exact (S.isSlideChart b').ray_mem_component hm' (S.isSlideChart b').top_mem.1
      ⟨hst.1.1, hst.1.2⟩ ht
  set low := {y | ∃ b', ∃ m' ∈ S.slopes b', S.screenArc F₂ φ' b' m' = K ∧
    ∃ q ∈ slidStrip (S.shape b') m', q.2 < S.top b' ∧ y = S.chart b' (slidRay 0 m' q)}
  -- off the top arc it is locally constant to be above the rays and to go to the part at the core
  have hloc : ∀ y ∈ D \ A₀, ∀ᶠ v in 𝓝[D \ A₀] y,
      (v ∉ low ∧ G v ∈ C ↔ y ∉ low ∧ G y ∈ C) := by
    rintro y ⟨hyD, hyA⟩
    have hcomp : G y ∉ K → ∀ᶠ v in 𝓝[D \ A₀] y, G v ∈ C ↔ G y ∈ C := fun hyK => by
      filter_upwards [nhdsWithin_le_nhds (G.continuous.continuousAt.tendsto.eventually
        (Frame.eventually_mem_component_iff hD₂ hKc (y := u) ⟨hGD y hyD, hyK⟩)),
        self_mem_nhdsWithin] with v hv hvD using hv (hGD v hvD.1)
    by_cases hlow : y ∈ low
    · obtain ⟨b', m', hm', hK, q, hq, hqx, rfl⟩ := hlow
      have hfalse : ¬ (S.chart b' (slidRay 0 m' q) ∉ low ∧ G (S.chart b' (slidRay 0 m' q)) ∈ C) :=
        fun hy' => hy'.1 ⟨b', m', hm', hK, q, hq, hqx, rfl⟩
      have hx1 : q.2 < 1 := by linarith [(S.top_mem_Ioo b').2]
      rcases hq.1.2.lt_or_eq with ht | ht
      · have hev := h.eventually_eq_point hm' hq ht hx1
          ((isOpen_lt continuous_snd continuous_const).mem_nhds hqx)
        rw [← h.map_ray hm' hq] at hev
        filter_upwards [nhdsWithin_le_nhds (G.continuous.continuousAt.tendsto.eventually hev),
          self_mem_nhdsWithin] with v hv hvD
        obtain ⟨q', ⟨hq', hq'x⟩, heq⟩ := hv (hD₂s (hGD v hvD.1))
        exact iff_of_false (fun hv' => hv'.1 ⟨b', m', hm', hK, q', hq', hq'x,
          G.injective (heq.trans (h.map_ray hm' hq').symm)⟩) hfalse
      · have hY := (h.point_notMem_screen hret hm' hq (by
          rw [show q = (q.1, q.2) from rfl,
            (S.re_slidRay_of_two_le hm' (by linarith) q.2).2]
          exact hqx)).2
        rw [← h.map_ray hm' hq] at hY
        have hYK := connectedComponentIn_subset _ _ hY
        rw [hK] at hYK
        have hGC : G (S.chart b' (slidRay 0 m' q)) ∉ C := fun hC => hu.2 b' m' hm' hK <| by
          rw [show S.farSide F₂ φ' b' m' = connectedComponentIn (discSet P F₂.core F₂.disc \
            S.screenArc F₂ φ' b' m') _ from connectedComponentIn_eq hY, hK]
          exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hC
            ((connectedComponentIn_subset _ _).trans (sdiff_subset_sdiff_left hD₂s))
            (mem_connectedComponentIn hu.1)
        filter_upwards [hcomp hYK.2] with v hv
        exact iff_of_false (fun hv' => hGC (hv.1 hv'.2)) hfalse
    have hrays : ∀ᶠ v in 𝓝 y, v ∉ low := by
      have hone : ∀ b', ∀ m' ∈ S.slopes b', ∀ᶠ v in 𝓝 y, S.screenArc F₂ φ' b' m' = K →
          ∀ q ∈ slidStrip (S.shape b') m', q.2 < S.top b' → v ≠ S.chart b' (slidRay 0 m' q) := by
        intro b' m' hm'
        by_cases hK : S.screenArc F₂ φ' b' m' = K
        swap
        · exact .of_forall fun _ hK' => absurd hK' hK
        have hc : IsClosed ((fun q => S.chart b' (slidRay 0 m' q)) ''
            (slidStrip (S.shape b') m' ∩ {q | q.2 ≤ S.top b'})) :=
          (((isCompact_slidStrip _ _).inter_right (isClosed_le continuous_snd continuous_const)
            ).image_of_continuousOn ((S.chart b').continuousOn.comp
              (continuous_slidRay continuous_zero m').continuousOn fun q hq =>
                (S.isSlideChart b').box_subset
                  ((S.isSlideChart b').ray_mem hm' hq.1).1)).isClosed
        filter_upwards [hc.isOpen_compl.mem_nhds (show y ∉ _ from by
          rintro ⟨q, ⟨hq, hqx⟩, rfl⟩
          rcases (show q.2 ≤ S.top b' from hqx).lt_or_eq with hlt | heq
          · exact hlow ⟨b', m', hm', hK, q, hq, hlt, rfl⟩
          · refine hyA ?_
            show S.chart b' (slidRay 0 m' (q.1, q.2)) ∈ A₀
            rw [heq]
            exact hseg b' m' hm' hK q.1 hq.1)] with v hv _ q hq hqx hvq
        exact hv ⟨q, ⟨hq, hqx.le⟩, hvq.symm⟩
      filter_upwards [eventually_all.2 fun b' => (eventually_all_finset _).2 (hone b')] with v hv
      rintro ⟨b', m', hm', hK, q, hq, hqx, hvq⟩
      exact hv b' m' hm' hK q hq hqx hvq
    have hyK : G y ∉ K := fun hyK => by
      by_cases hb : G y ∈ S.boxes
      · obtain ⟨b', p, hp, hpy⟩ := mem_iUnion.1 hb
        obtain ⟨m', hm', hst, hpt, ha, hK⟩ :=
          h.exists_copy_of_mem_screenArc hret hm hp (hpy ▸ hyK)
        have hy : y = S.chart b' (slidRay 0 m' (p.1.im, p.2)) :=
          G.injective ((hpy.symm.trans hpt.symm).trans (h.map_ray hm' hst).symm)
        rcases (ha.le.trans ((S.isSlideChart b').top_arc_le _)).lt_or_eq with hlt | heq
        · exact hlow ⟨b', m', hm', hK, _, hst, hlt, hy⟩
        · refine hyA ?_
          rw [hy, heq]
          exact hseg b' m' hm' hK _ hst.1
      · have hGy : G y = y := G.injective (h.eq_of_notMem_boxes hb).1
        rw [hGy] at hyK hb
        exact hyA (h.mem_topArc_of_mem_screenArc hret hm hyK fun b' m' hm' q hq heq =>
          absurd (show S.point b' m' q ∈ S.boxes from mem_iUnion.2 ⟨b', mem_image_of_mem _
            ((S.isSlideChart b').slidRay_mem hm' hq).1⟩) (heq.symm ▸ hb))
    filter_upwards [hcomp hyK, nhdsWithin_le_nhds hrays] with v hv hvl
    simp [hvl, hlow, hv]
  set u₀ := S.chart b (slidRay 0 m (2, 3 / 4))
  set X := connectedComponentIn (D \ A₀) u₀
  have hX : X ⊆ D \ A₀ := connectedComponentIn_subset _ _
  have hu₀ : u₀ ∉ low ∧ G u₀ ∈ C := by
    have hGu : G u₀ = u := h.map_ray hm huq
    refine ⟨?_, hGu ▸ mem_connectedComponentIn hu.1⟩
    rintro ⟨b', m', hm', -, q, hq, hqx, heq⟩
    obtain ⟨hbb, -, hqq⟩ := eq_of_point_eq hm huq hm' hq
      (hGu.symm.trans ((congrArg G heq).trans (h.map_ray hm' hq)))
    subst hbb hqq
    simp only at hqx
    linarith [htop.2]
  have hu₀X : u₀ ∈ X := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨w, hw⟩)
  have hGw : G w ∈ C := ((isPreconnected_connectedComponentIn.induction₂'
    (fun v v' => v ∉ low ∧ G v ∈ C ↔ v' ∉ low ∧ G v' ∈ C)
    (fun v hv => ((hloc v (hX hv)).filter_mono (nhdsWithin_mono _ hX)).mono
      fun v' hv' => ⟨hv'.symm, hv'⟩)
    (fun _ _ _ _ _ _ => Iff.trans) hu₀X hw).1 hu₀).2
  refine fun hwY => hu.2 b m hm rfl ?_
  rw [show S.farSide F₂ φ' b m = connectedComponentIn (discSet P F₂.core F₂.disc \ K) (G w) from
    connectedComponentIn_eq hwY]
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hGw
    ((connectedComponentIn_subset _ _).trans (sdiff_subset_sdiff_left hD₂s))
    (mem_connectedComponentIn hu.1)

/-- A witness outside the parts of the strips before the time two is one from before the
slide, if the arcs before and those in the copies of the squares of the bases come to the edge or
to cores. -/
theorem hasWitness_of_outside [SigmaCompactSpace N] (hφ : P.IsSheet φ)
    (hplanar : ∀ b, ∀ z ∈ S.baseSquare b, φ z = 1 →
      (connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty)
    (harcs : ∀ x ∈ discSet P F.core F.disc, φ x = 1 →
      (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x ∩
        {y | P.height y = 0 ∨ ∃ i, F.core i y = 0}).Nonempty)
    (hm : m ∈ S.slopes b) {V : Set N} (hV : P.IsTwoSided φ' (S.screenArc F₂ φ' b m) V)
    (hVd : V ⊆ S.farSide F₂ φ' b m ∪ S.screenArc F₂ φ' b m)
    (hVo : ∀ b', ∀ m' ∈ S.slopes b', ∀ q ∈ slidStrip (S.shape b') m', S.point b' m' q ∈ V →
      2 ≤ q.1)
    {x : ℝ} (hx : x ∈ Ico 0 (S.top b)) (hlev : ∀ l ∈ S.levels b, l < S.top b → l < x)
    (hxV : S.point b m (5 / 2, x) ∈ V) :
    S.HasWitness φ (S.belowTop b m ∪ S.topArc b m) (S.topArc b m) b m := by
  have he := S.isSlideChart b
  obtain ⟨-, ht₁, -⟩ := he.norm_ray_mem (m := m)
  have htop := S.top_mem_Ioo b
  have hV₂ : V ⊆ discSet P F₂.core F₂.disc := fun z hz =>
    (hVd hz).elim (fun hY => (connectedComponentIn_subset _ _ hY).1)
      fun hK => (connectedComponentIn_subset _ _ hK).1
  have hout : ∀ z ∈ V, ∀ b', ∀ m' ∈ S.slopes b', ∀ q ∈ slidStrip (S.shape b') m',
      S.point b' m' q = z → 2 ≤ q.1 :=
    fun z hz b' m' hm' q hq heq => hVo b' m' hm' q hq (heq.symm ▸ hz)
  have hfix : ∀ z ∈ V, G z = z := fun z hz => h.eq_self_of_two_le (hV₂ hz) (hout z hz)
  set D := connectedComponentIn (discSet P F.core F.disc) (S.chart b (slidRay 0 m (2, S.top b)))
  have hVD : V ⊆ D := by
    have hxst : ((5 / 2 : ℝ), x) ∈ slidStrip (S.shape b) m :=
      S.mem_slidStrip ⟨hx.1, by linarith [hx.2, htop.2]⟩
    have hray : S.chart b (slidRay 0 m (5 / 2, x)) ∈ D :=
      ((isPreconnected_Icc.prod isPreconnected_Icc).image _ ((S.chart b).continuousOn.comp
        (continuous_slidRay continuous_zero m).continuousOn fun q hq =>
          he.box_subset (he.ray_mem hm hq).1)).subset_connectedComponentIn
        ⟨(2, S.top b), ⟨⟨by linarith, by norm_num⟩, htop.1.le, by linarith [htop.2]⟩, rfl⟩
        (image_subset_iff.2 fun q hq => he.ray_mem_discSet hm hq) ⟨_, hxst, rfl⟩
    rw [show D = connectedComponentIn (discSet P F.core F.disc) (S.point b m (5 / 2, x)) from
      (connectedComponentIn_eq hray).trans (by rw [S.point_eq_ray (by norm_num)])]
    exact hV.isPreconnected.subset_connectedComponentIn hxV
      fun z hz => (h.mem_discSet_iff_of_fixed (hfix z hz)).1 (hV₂ hz)
  have hT : ∀ z ∈ V, z ∈ S.screenArc F₂ φ' b m → z ∈ S.topArc b m := fun z hz hK =>
    h.mem_topArc_of_mem_screenArc hret hm hK (hout z hz)
  have hone : ∀ z ∈ V, (φ' z = 1 ↔ φ z = 1) := fun z hz =>
    ⟨h.eq_one_of_eq_one (hV₂ hz), h.eq_one_of_arcs hφ hplanar harcs (hV₂ hz)⟩
  have hgerm : ∀ z ∈ V, φ' z = 1 → φ' =ᶠ[𝓝 z] φ := fun z hz h1 =>
    h.eventuallyEq z ⟨(hV₂ hz).1.1, h1⟩ (.inl (hV₂ hz))
  have hoff : V \ φ' ⁻¹' {1} = V \ φ ⁻¹' {1} :=
    Set.ext fun z => and_congr_right fun hz => not_congr (hone z hz)
  refine ⟨V, fun z hz => ?_, ⟨hV.isCompact, hV.isPreconnected, fun z hz h1 => ?_,
    fun w hw hw1 τ hτ => ?_⟩, x, hx, hlev, hxV⟩
  · by_cases hzT : z ∈ S.topArc b m
    · exact .inr hzT
    left
    simp only [belowTop, chart_two, Set.mem_sdiff, mem_union, not_or]
    refine ⟨hVD hz, hzT, fun hzX => ?_⟩
    have hzY := (hVd hz).resolve_right fun hK => hzT (hT z hz hK)
    exact h.map_above_notMem_farSide hret hm (by simpa only [chart_two] using hzX)
      ((hfix z hz).symm ▸ hzY)
  · have h1' := (hone z hz).2 h1
    obtain ⟨hh, hs⟩ := hV.sides z hz h1'
    refine ⟨hh, hs.imp (hT z hz) fun hs s hs' => ?_⟩
    exact ((hs s hs').and_eventually (hgerm z hz h1')).mono fun y hy =>
      ⟨hy.1.1, hy.2 ▸ hy.1.2⟩
  · rw [← hoff]
    refine (hV.seen w hw (fun h1 => hw1 ((hone w hw).1 h1)) τ hτ).imp id ?_
    rintro ⟨z, hz, hz1, hfr⟩
    exact ⟨z, hz, (hone z hz).1 hz1, (hfr.and_eventually (hgerm z hz hz1)).mono fun y hy =>
      ⟨hy.1.1, hy.2 ▸ hy.1.2⟩⟩

end IsSlid

end Frame.Slides

end Canon.Sutured

end
