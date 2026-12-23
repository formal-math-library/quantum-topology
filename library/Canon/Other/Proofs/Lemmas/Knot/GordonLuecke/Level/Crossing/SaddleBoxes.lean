import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Crossing.ArcEnds
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Crossing.DoubleSaddle
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.GenericPair.Compact
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.GenericPair.RegularChart
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.GenericPair.SaddleChart
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.GenericPair.Window

/-!
# Boxes about the tangencies of a crossing

A crossing over a pair of a window has its two tangencies inside the complement of the open tube
of radius one half, and over the nearby pairs there are no tangencies away from them. If both are
saddles, small boxes about them make the two heights on that complement a fibre through two
saddles. Small neighbourhoods of a centre are missed by the components of the nearby fibres from
the frontier.

## Main results

* `Canon.GordonLuecke.SurgeryPair.IsCrossing.eventually_tangency_mem`
* `Canon.GordonLuecke.SurgeryPair.IsCrossing.exists_doubleSaddle`
* `Canon.GordonLuecke.SurgeryPair.HasCentreChart.exists_nhds_disjoint_component`
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke

variable {S : SurgeryPair}

/-- The tangencies over a window are inside the complement of the open tube. -/
theorem LevelWindow.mem_interior_outside (W : LevelWindow S) {x : SphereThree}
    (ht : x ∈ S.tangencies) (hx : S.heights x ∈ W.pairs) : x ∈ interior S.outside := by
  set K := S.tube '' (univ ×ˢ closedBall (0 : ℂ) (1 / 2))
  have hK : IsClosed K := ((isCompact_univ.prod (isCompact_closedBall _ _)).image
    S.seifert.1.isOpenEmbedding.continuous).isClosed
  refine interior_maximal (compl_subset_compl.2 (image_mono
    (prod_mono subset_rfl ball_subset_closedBall))) hK.isOpen_compl ?_
  rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
  exact S.tube_notMem_tangencies W.knot_interval W.dual_interval
    (fun h => ht.1 (SurgeryPair.tube_mem_coreCircle_iff.2 h))
    ((mem_closedBall_zero_iff.1 hw).trans (by norm_num)) hx ht

namespace SurgeryPair

variable {p : ℝ × ℝ} {x y : SphereThree} {ψ χ : ℝ → ℝ} {δ : ℝ}

/-- Over the pairs near a crossing in a window the tangencies are near one of its two, with pairs
on its graph. -/
theorem IsCrossing.eventually_tangency_mem (h : S.IsCrossing p x y ψ χ δ) (W : LevelWindow S)
    (hp : closedBall p δ ⊆ W.pairs) {Ox Oy : Set SphereThree} (hx : Ox ∈ 𝓝 x) (hy : Oy ∈ 𝓝 y) :
    ∀ᶠ q in 𝓝 p, ∀ z ∈ S.tangencies, S.heights z = q →
      z ∈ Ox ∧ q.2 = ψ q.1 ∨ z ∈ Oy ∧ q.2 = χ q.1 := by
  have hC : IsCompact (S.tangencies ∩ S.heights ⁻¹' closedBall p δ) :=
    isCompact_tangencies_inter isClosed_closedBall
      (fun r hr => by
        have := W.knot_interval.subset (Ioo_subset_Icc_self (hp hr).1)
        nlinarith [this.1, this.2])
      one_pos fun z w hw hw1 hq =>
        S.tube_notMem_tangencies W.knot_interval W.dual_interval hw hw1 (hp hq)
  set Vx := interior (Ox ∩ {z | z ∈ S.tangencies → (S.heights z).2 = ψ (S.heights z).1})
  set Vy := interior (Oy ∩ {z | z ∈ S.tangencies → (S.heights z).2 = χ (S.heights z).1})
  have hK : IsClosed (S.heights '' ((S.tangencies ∩ S.heights ⁻¹' closedBall p δ) \ (Vx ∪ Vy))) :=
    ((hC.diff (isOpen_interior.union isOpen_interior)).image_of_continuousOn
      (S.contMDiffOn_heights.continuousOn.mono fun z hz => hz.1.1.1)).isClosed
  have hne : p ∉ S.heights '' ((S.tangencies ∩ S.heights ⁻¹' closedBall p δ) \ (Vx ∪ Vy)) := by
    rintro ⟨z, ⟨⟨hz, -⟩, hV⟩, hzp⟩
    rcases h.eq_or_eq z hz hzp with rfl | rfl
    · exact hV (.inl (mem_interior_iff_mem_nhds.2 (inter_mem hx h.eventually_x)))
    · exact hV (.inr (mem_interior_iff_mem_nhds.2 (inter_mem hy h.eventually_y)))
  filter_upwards [hK.isOpen_compl.mem_nhds hne, closedBall_mem_nhds p h.pos]
    with q hq hqball z hz hzq
  subst hzq
  by_cases hV : z ∈ Vx ∪ Vy
  · rcases hV with hV | hV
    · exact .inl ⟨(interior_subset hV).1, (interior_subset hV).2 hz⟩
    · exact .inr ⟨(interior_subset hV).1, (interior_subset hV).2 hz⟩
  · exact absurd ⟨z, ⟨⟨hz, hqball⟩, hV⟩, rfl⟩ hq

/-- Boxes about the saddles of a crossing in a window make the two heights outside the open tube
a fibre through two saddles. -/
theorem IsCrossing.exists_doubleSaddle (h : S.IsCrossing p x y ψ χ δ) (W : LevelWindow S)
    (hp : closedBall p δ ⊆ W.pairs) (hx : S.HasSaddleCharts p ψ x)
    (hy : S.HasSaddleCharts p χ y) :
    ∃ J : DoubleSaddle SphereThree, J.map = S.heights ∧ J.value = p ∧ J.domain = S.outside ∧
      (∀ u, J.fold false u = ψ (p.1 + u) - p.2) ∧ (∀ u, J.fold true u = χ (p.1 + u) - p.2) ∧
      x ∈ J.openBox false ∧ y ∈ J.openBox true := by
  have hpW : p ∈ W.pairs := hp (mem_closedBall_self h.pos.le)
  obtain ⟨ex, hxs, hx0, -, hex⟩ := hx 1 one_ne_zero
  obtain ⟨ey, hys, hy0, -, hey⟩ := hy (-1) (by norm_num)
  obtain ⟨Ox, Oy, hOx, hOy, hxO, hyO, hdisj⟩ := t2_separation h.ne
  have hxI : x ∈ interior S.outside :=
    W.mem_interior_outside h.mem_x (h.heights_x ▸ hpW)
  have hyI : y ∈ interior S.outside :=
    W.mem_interior_outside h.mem_y (h.heights_y ▸ hpW)
  set fx := ex.restrOpen (Ox ∩ interior S.outside) (hOx.inter isOpen_interior)
  set fy := ey.restrOpen (Oy ∩ interior S.outside) (hOy.inter isOpen_interior)
  have hxs' : x ∈ fx.source := ⟨hxs, hxO, hxI⟩
  have hys' : y ∈ fy.source := ⟨hys, hyO, hyI⟩
  obtain ⟨r, hr, hrt⟩ := nhds_basis_closedBall.mem_iff.1 <| inter_mem
    (fx.open_target.mem_nhds (show (0 : ℝ × ℝ × ℝ) ∈ fx.target from hx0 ▸ fx.map_source hxs'))
    (fy.open_target.mem_nhds (show (0 : ℝ × ℝ × ℝ) ∈ fy.target from hy0 ▸ fy.map_source hys'))
  let J : DoubleSaddle SphereThree :=
    { map := S.heights
      value := p
      domain := S.outside
      chart := fun c => bif c then fy else fx
      fold := fun c u => (bif c then χ (p.1 + u) else ψ (p.1 + u)) - p.2
      radius := r
      isCompact_domain := isCompact_outside
      continuousOn_map :=
        S.contMDiffOn_heights.continuousOn.mono fun _ hz => notMem_core_of_mem_outside hz
      fold_zero := fun c => by cases c <;> simp [h.rising_self, h.falling_self]
      radius_pos := hr
      cube_subset := fun c t ht => by
        cases c
        exacts [(hrt ht).1, (hrt ht).2]
      map_chart := fun c t ht => by
        cases c
        · refine (hex _ (fx.map_target ht).1).trans ?_
          rw [show ex (fx.symm t) = t from fx.right_inv ht]
          simp [saddleSign]
        · refine (hey _ (fy.map_target ht).1).trans ?_
          rw [show ey (fy.symm t) = t from fy.right_inv ht]
          simp [saddleSign]
      box_subset := fun c => by
        rintro _ ⟨t, ht, rfl⟩
        cases c
        exacts [(fx.map_target (hrt ht).1).2.2, (fy.map_target (hrt ht).2).2.2]
      disjoint_box := by
        refine hdisj.mono ?_ ?_ <;> rintro _ ⟨t, ht, rfl⟩
        exacts [(fx.map_target (hrt ht).1).2.1, (fy.map_target (hrt ht).2).2.1]
      interior_chart := fun z hz hzp hbox => by
        have hzc := notMem_core_of_mem_outside (interior_subset hz)
        have ht : z ∉ S.tangencies := fun ht => by
          rcases h.eq_or_eq z ht hzp with rfl | rfl
          · exact hbox false ⟨0, mem_ball_self hr, by
              rw [← hx0]; exact fx.left_inv hxs'⟩
          · exact hbox true ⟨0, mem_ball_self hr, by
              rw [← hy0]; exact fy.left_inv hys'⟩
        obtain ⟨e, hze, -, he⟩ := exists_chart_of_notMem_tangencies hzc ht
        exact ⟨e, hze, he⟩
      frontier_chart := fun z hz hzp => by
        obtain ⟨z, w, hw, rfl⟩ := mem_frontier_outside_iff.1 hz
        have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; norm_num)
        obtain ⟨e, hze, he, hdom⟩ := exists_chart_torus W.knot_interval W.dual_interval hw0
          (by rw [hw]; norm_num)
          (S.tube_notMem_tangencies W.knot_interval W.dual_interval hw0 (by rw [hw]; norm_num)
            (hzp ▸ hpW))
          (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hzp ▸ hpW))
        rw [hw] at hdom
        exact ⟨e, hze, he, hdom⟩ }
  exact ⟨J, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl,
    ⟨0, mem_ball_self hr, by rw [← hx0]; exact fx.left_inv hxs'⟩,
    ⟨0, mem_ball_self hr, by rw [← hy0]; exact fy.left_inv hys'⟩⟩

/-- The components of the fibres near the fibre of a centre from the frontier outside the open
tube stay away from the centre. -/
theorem HasCentreChart.exists_nhds_disjoint_component {z : SphereThree}
    (hc : S.HasCentreChart p ψ z) (hψ : ψ p.1 = p.2) (hz : z ∈ interior S.outside) :
    ∃ O ∈ 𝓝 z, ∃ V ∈ 𝓝 p, ∀ T ⊆ V, ∀ e ∈ frontier S.outside,
      Disjoint (connectedComponentIn (S.outside ∩ S.heights ⁻¹' T) e) O := by
  obtain ⟨s, hs, e, hzs, hz0, hcore, he⟩ := hc
  set f := e.restrOpen (interior S.outside) isOpen_interior
  have hzf : z ∈ f.source := ⟨hzs, hz⟩
  obtain ⟨r, hr, hrt⟩ := nhds_basis_closedBall.mem_iff.1
    (f.open_target.mem_nhds (show (0 : ℝ × ℝ × ℝ) ∈ f.target from hz0 ▸ f.map_source hzf))
  set B := f.symm '' ball 0 r
  set K := f.symm '' closedBall 0 r
  have hBo : IsOpen B :=
    f.isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans hrt)
  have hKc : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
    (f.continuousOn_symm.mono hrt)).isClosed
  have hrim : IsClosed (S.heights '' (f.symm '' sphere 0 r)) := by
    refine (((isCompact_sphere _ _).image_of_continuousOn (f.continuousOn_symm.mono
      (sphere_subset_closedBall.trans hrt))).image_of_continuousOn
        (S.contMDiffOn_heights.continuousOn.mono ?_)).isClosed
    rintro _ ⟨t, ht, rfl⟩
    exact hcore (f.map_target (hrt (sphere_subset_closedBall ht))).1
  have hp' : p ∉ S.heights '' (f.symm '' sphere 0 r) := by
    rintro ⟨_, ⟨t, ht, rfl⟩, hq⟩
    have htT := hrt (sphere_subset_closedBall ht)
    rw [he _ (f.map_target htT).1, show e (f.symm t) = t from f.right_inv htT, Prod.ext_iff] at hq
    obtain ⟨h1, h2⟩ := hq
    have hu : t.1 = 0 := by simpa using h1
    have h2' : t.2.1 ^ 2 + t.2.2 ^ 2 = 0 := by simpa [hu, hψ, hs] using h2
    obtain ⟨h3, h4⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h2'
    rw [show t = 0 from Prod.ext hu (Prod.ext (sq_eq_zero_iff.1 h3) (sq_eq_zero_iff.1 h4)),
      mem_sphere, dist_self] at ht
    exact hr.ne ht
  refine ⟨B, hBo.mem_nhds ⟨0, mem_ball_self hr, by rw [← hz0]; exact f.left_inv hzf⟩, _,
    hrim.isOpen_compl.mem_nhds hp', fun T hT a ha => ?_⟩
  by_cases haF : a ∈ S.outside ∩ S.heights ⁻¹' T
  swap
  · simp [connectedComponentIn_eq_empty haF]
  have haK : a ∉ K := by
    rintro ⟨t, ht, rfl⟩
    exact ha.2 (f.map_target (hrt ht)).2
  have hsub : connectedComponentIn (S.outside ∩ S.heights ⁻¹' T) a ⊆ B ∪ Kᶜ := fun w hw => by
    by_contra h
    obtain ⟨hwB, hwK⟩ := not_or.1 h
    obtain ⟨t, ht, rfl⟩ := not_not.1 hwK
    rcases (mem_closedBall_zero_iff.1 ht).lt_or_eq with h1 | h1
    · exact hwB ⟨t, mem_ball_zero_iff.2 h1, rfl⟩
    · exact hT (connectedComponentIn_subset _ _ hw).2
        ⟨_, ⟨t, mem_sphere_zero_iff_norm.2 h1, rfl⟩, rfl⟩
  exact (disjoint_compl_left_iff_subset.2 (image_mono ball_subset_closedBall)).mono_left
    (isPreconnected_connectedComponentIn.subset_right_of_subset_union hBo hKc.isOpen_compl
      (disjoint_compl_right_iff_subset.2 (image_mono ball_subset_closedBall)) hsub
      ⟨a, mem_connectedComponentIn haF, haK⟩)

end SurgeryPair

end Canon.GordonLuecke

end
