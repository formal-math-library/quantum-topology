/-
Two crossing circles, one of which separates and is crossed once in each part.
-/
import Canon.Lemmas.Surface.BigonRungs

/-!
# A separating pair of circles

Let two simple closed curves of a surface meet twice, let the second separate, and let the first
run through each part without separating it. Then they cross at both points and have no bigon.

## Main results

* `Surface.transverse_of_separating`
* `Surface.not_hasBigon_of_separating`
-/

open Set Function Filter Topology Metric Port

namespace Surface

open MarkedSurface Manifold3.SeifertIsotopy

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- **Two common points of a separating pair are crossings.** -/
theorem transverse_of_separating {D : Set S} (hD : ∀ x ∈ D, PlanarAt D x {w | w.im = 0})
    {y : ℝ → S} (hy : Continuous y) (hper : Periodic y 1) (hinj : InjOn y (Ico 0 1))
    (hm : ∀ x ∈ range y, PlanarAt (range y) x {w | w.im = 0}) (hsep : ¬IsPreconnected Dᶜ)
    (hmeet : ∀ x ∈ Dᶜ, (connectedComponentIn Dᶜ x ∩ range y).Nonempty)
    (htwo : (range y ∩ D).ncard = 2) : Transverse ∅ D (range y) := by
  refine ⟨fun p hp _ => ?_, fun p _ h => absurd h (notMem_empty p)⟩
  have hfin : (range y ∩ D).Finite := finite_of_ncard_pos (by omega)
  rcases crossing_or_exists_fewer hD hm (inter_comm D (range y) ▸ hfin) isClosed_empty hp
      (notMem_empty p) with h | ⟨⟨c, hpc, hc0, hct, hcD, hcm⟩, -⟩
  · exact h
  exfalso
  -- the half disc above lies in one part
  set A := c.symm '' (ball (0 : ℂ) 1 ∩ {z | 0 < z.im})
  have hA : IsPreconnected A := ((convex_ball _ _).inter
    (convex_halfSpace_im_gt 0)).isPreconnected.image _
      (c.symm.continuousOn.mono fun z hz => hct (ball_subset_closedBall hz.1))
  have hAD : A ⊆ Dᶜ := by
    rintro _ ⟨z, ⟨hz, hz0⟩, rfl⟩ h
    have := (hcD _ (c.map_target (hct (ball_subset_closedBall hz)))).1 h
    rw [c.right_inv (hct (ball_subset_closedBall hz))] at this
    exact (show 0 < z.im from hz0).ne' this
  have hhalf : (Complex.I / 2) ∈ ball (0 : ℂ) 1 ∩ {z | 0 < z.im} := ⟨by simp; norm_num, by simp⟩
  set C := connectedComponentIn Dᶜ (c.symm (Complex.I / 2))
  have hAC : A ⊆ C := hA.subset_connectedComponentIn (mem_image_of_mem _ hhalf) hAD
  -- both branches at the point run into it
  have hT : {u ∈ Ico (0 : ℝ) 1 | y u ∈ D}.Finite := Finite.of_finite_image
    (hfin.subset (by rintro _ ⟨u, hu, rfl⟩; exact ⟨mem_range_self u, hu.2⟩))
    (hinj.mono fun u hu => hu.1)
  obtain ⟨u₀, hu₀⟩ := hp.2
  obtain ⟨n, ν, hn, hνm, hνn, -, hνI, hcard, hνD, hνoff⟩ :=
    exists_cut_times hper hT ⟨u₀, hu₀.symm ▸ hp.1⟩
  have hn2 : n = 2 := by
    rw [← hcard, ← htwo, ← (hinj.mono fun u hu => hu.1).ncard_image]
    congr 1
    ext x
    refine ⟨fun ⟨u, hu, hux⟩ => hux ▸ ⟨mem_range_self u, hu.2⟩, fun ⟨⟨u, hux⟩, hxD⟩ => ?_⟩
    have hfr : y (Int.fract u) = y u := by
      have := hper.sub_int_mul_eq ⌊u⌋ (x := u)
      rwa [mul_one, Int.self_sub_floor] at this
    exact ⟨Int.fract u, ⟨⟨Int.fract_nonneg u, Int.fract_lt_one u⟩, by rwa [hfr, hux]⟩,
      hfr.trans hux⟩
  obtain ⟨k, m, hm2, hum⟩ := exists_interval_of_cuts hn hνn u₀
  have hyp : y (ν m) = p := by
    rcases hum.1.eq_or_lt with h | h
    · rw [h, ← hu₀]
      simpa using hper.sub_int_mul_eq k (x := u₀)
    · refine absurd hp.1 (hu₀ ▸ fun h' => hνoff m _ ⟨h, hum.2⟩ ?_)
      rwa [show y (u₀ - k) = y u₀ by simpa using hper.sub_int_mul_eq k (x := u₀)]
  have hev : ∀ᶠ u in 𝓝 (ν m), y u ∈ c.source ∧ c (y u) ∈ ball (0 : ℂ) 1 :=
    (hy.tendsto _).eventually <| (c.continuousOn.isOpen_inter_preimage c.open_source
      isOpen_ball).mem_nhds (show y (ν m) ∈ c.source ∩ c ⁻¹' ball 0 1 by
        rw [hyp]; exact ⟨hpc, by simp [hc0]⟩)
  have hint : ∀ j, ∀ v ∈ Ioo (ν j) (ν (j + 1)), ∀ u ∈ Ioo (ν j) (ν (j + 1)), y u ∈ c.source →
      c (y u) ∈ ball (0 : ℂ) 1 → y v ∈ C := fun j v hv u hu hus hub => by
    have huC : y u ∈ C := hAC ⟨c (y u), ⟨hub, lt_of_le_of_ne
      (hcm _ (mem_range_self u) hus (ball_subset_closedBall hub))
      fun h => hνoff j u hu ((hcD _ hus).2 h.symm)⟩, c.left_inv hus⟩
    rw [show C = connectedComponentIn Dᶜ (y u) from connectedComponentIn_eq huC]
    exact (isPreconnected_Ioo.image y hy.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem y hu) (by rintro _ ⟨w, hw, rfl⟩; exact hνoff j w hw) (mem_image_of_mem y hv)
  have hlt : ∀ j, ν j < ν (j + 1) := fun j => hνm (Nat.lt_succ_self j)
  have hright : ∀ v ∈ Ioo (ν m) (ν (m + 1)), y v ∈ C := fun v hv => by
    obtain ⟨u, hu, hu'⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (hlt m))).exists
    exact hint m v hv u hu' hu.1 hu.2
  have hleft : ∀ v ∈ Ioo (ν (m + 1)) (ν (m + 1 + 1)), y v ∈ C := fun v hv => by
    have h2 : ν (m + 1 + 1) = ν m + 1 := by rw [← hνn m, hn2]
    obtain ⟨u, hu, hu'⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT (show ν (m + 1) - 1 < ν m by linarith [hlt (m + 1)]))).exists
    refine hint (m + 1) v hv (u + 1) ⟨by linarith [hu'.1], by linarith [hu'.2]⟩ ?_ ?_ <;>
      rw [hper]
    exacts [hu.1, hu.2]
  have hall : ∀ x ∈ range y, x ∉ D → x ∈ C := by
    rintro _ ⟨u, rfl⟩ hxD
    have h2 : ν (m + 1 + 1) = ν m + 1 := by rw [← hνn m, hn2]
    set w := u - ⌊u - ν m⌋
    have hyw : y w = y u := by simpa [w] using hper.sub_int_mul_eq ⌊u - ν m⌋ (x := u)
    have h1 := Int.floor_le (u - ν m)
    have h3 := Int.lt_floor_add_one (u - ν m)
    have hne : ∀ j, w ≠ ν j := fun j h => hxD (hyw ▸ h ▸ hνD j)
    rw [← hyw]
    rcases lt_or_gt_of_ne (hne (m + 1)) with h | h
    · exact hright w ⟨lt_of_le_of_ne (by simp only [w]; linarith) (Ne.symm (hne m)), h⟩
    · exact hleft w ⟨h, by rw [h2]; simp only [w]; linarith⟩
  refine hsep ?_
  convert isPreconnected_connectedComponentIn (x := c.symm (Complex.I / 2)) (F := Dᶜ)
  refine Subset.antisymm (fun x hx => ?_) (connectedComponentIn_subset _ _)
  obtain ⟨z, hzx, hzy⟩ := hmeet x hx
  have hzD := connectedComponentIn_subset _ _ hzx
  rw [connectedComponentIn_eq (hall z hzy hzD), ← connectedComponentIn_eq hzx]
  exact mem_connectedComponentIn hx

/-- **A separating pair has no bigon.** -/
theorem not_hasBigon_of_separating (hS : HasPlaneCharts S) {m D F : Set S} (hDc : IsClosed D)
    (hm : ∀ x ∈ m, PlanarAt m x {w | w.im = 0})
    (hcomp : ∀ x ∈ Dᶜ, IsPreconnected (connectedComponentIn Dᶜ x \ m)) :
    ¬HasBigon F m D := by
  rintro ⟨d, hdc, hdi, -, hup, hlo, hin, hrim⟩
  have hd : IsDiscMap d := ⟨hdc, hdi⟩
  have := hS.locallyPathConnectedSpace
  set W := d '' ball 0 1
  have hW : IsOpen W := hd.isOpen_image_ball hS
  set x := d Complex.I
  have hIn : ‖Complex.I‖ = 1 := Complex.norm_I
  have hxD : x ∈ Dᶜ := fun h => hrim Complex.I hIn (by simp) ⟨hup _ hIn (by simp), h⟩
  have hxW : x ∈ closure W := hd.mem_closure_image_ball hIn.le
  set C := connectedComponentIn Dᶜ x
  have hC : IsOpen C := hDc.isOpen_compl.connectedComponentIn
  have hWpre : IsPreconnected W :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image _ (hdc.mono ball_subset_closedBall)
  have hWC : W ⊆ C := (subset_insert x W).trans <| (hWpre.subset_closure (subset_insert x W)
    (insert_subset hxW subset_closure)).subset_connectedComponentIn (mem_insert x W)
      (insert_subset hxD (by rintro _ ⟨z, hz, rfl⟩; exact fun h => hin z hz (Or.inr h)))
  -- the part without the first curve is inside
  have hsub : C \ m ⊆ W := by
    refine (hcomp x hxD).subset_left_of_subset_union hW isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) ?_ ⟨d 0, ⟨hWC ⟨0, by simp, rfl⟩,
        fun h => hin 0 (by simp) (Or.inl h)⟩, 0, by simp, rfl⟩
    rintro z ⟨hzC, hzm⟩
    by_contra h
    rw [mem_union, mem_compl_iff, not_or, not_not] at h
    obtain ⟨w, hw, rfl⟩ := frontier_image_ball_subset hS hd
      (by rw [hW.frontier_eq]; exact ⟨h.2, h.1⟩)
    rw [mem_sphere_zero_iff_norm] at hw
    rcases le_total 0 w.im with h' | h'
    exacts [hzm (hup w hw h'), connectedComponentIn_subset _ _ hzC (hlo w hw h')]
  obtain ⟨z, hzC, hz⟩ := mem_closure_iff.1
    (show x ∈ closure (closure W)ᶜ by
      rw [closure_compl, closure_image_ball_of_isDiscMap hd]; exact hd.notMem_interior hS hIn)
    C hC (mem_connectedComponentIn hxD)
  set O := C ∩ (closure W)ᶜ
  have hOm : O ⊆ m := fun w hw => by_contra fun h => hw.2 (subset_closure (hsub ⟨hw.1, h⟩))
  obtain ⟨c, hzc, -, hcm⟩ := hm z (hOm ⟨hzC, hz⟩)
  rw [image_inter_source_eq_iff] at hcm
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (c.isOpen_image_of_subset_source
    (c.open_source.inter (hC.inter isClosed_closure.isOpen_compl)) inter_subset_left) (c z)
    ⟨z, ⟨hzc, hzC, hz⟩, rfl⟩
  obtain ⟨w, ⟨hwc, hwO⟩, hwz⟩ := hball (show c z + ((δ / 2 : ℝ) : ℂ) * Complex.I ∈ ball (c z) δ by
    simp [abs_of_pos hδ]; linarith)
  have h1 : (c w).im = 0 := (hcm w hwc).1 (hOm hwO)
  have h2 : (c z).im = 0 := (hcm z hzc).1 (hOm ⟨hzC, hz⟩)
  rw [hwz] at h1
  simp [h2] at h1
  linarith

end Surface
