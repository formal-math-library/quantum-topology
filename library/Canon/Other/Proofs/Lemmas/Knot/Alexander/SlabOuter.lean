import Canon.Other.Proofs.Lemmas.Knot.Alexander.SlabCircle

/-!
# The outer circle of a piece within a slab

Exactly one of the circles bordering a piece within a slab has the region of the piece inside its
disc; the other discs are disjoint from each other and lie inside that one. The shear can be chosen
to make the outer circle the unit circle.

## Main definitions

* `Canon.Alexander.Slicing.SlabShear.Around`

## Main results

* `Canon.Alexander.Slicing.SlabShear.exists_around`
* `Canon.Alexander.Slicing.SlabShear.exists_centred`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.Alexander.Slicing.SlabShear

variable {S : Set (ℂ × ℝ)} {D : Slicing S} {T : Set (ℂ × ℝ)} (P : D.SlabShear T)
  {j k m O : Fin D.numCircles}

/-- The region lies in the disc of the circle's image. -/
def Around (j : Fin D.numCircles) : Prop := P.region ⊆ P.image j '' ball 0 1

/-- A point just off the circle on the side of a model lies in the region. -/
lemma exists_side_point {s ι κ : ℝ} (hs : s = 1 ∨ s = -1)
    (h : P.IsModel j s ι κ) {t : ℝ} (ht : 0 < t) (htκ : t ≤ κ) (ht1 : t < 1) {y : ℂ}
    (hy : ‖y‖ = 1) : ‖(1 + s * t) • y‖ = 1 + s * t ∧ P.image j ((1 + s * t) • y) ∈ P.region := by
  have hpos : 0 < 1 + s * t := by rcases hs with rfl | rfl <;> linarith
  have hn : ‖(1 + s * t) • y‖ = 1 + s * t := by
    rw [norm_smul, hy, mul_one, Real.norm_of_nonneg hpos.le]
  refine ⟨hn, h.side_subset _ ?_ ?_⟩
  · rw [hn]
    rcases hs with rfl | rfl <;> linarith
  · rw [hn, add_sub_cancel_left, abs_mul, show |s| = 1 by rcases hs with rfl | rfl <;> simp,
      one_mul, abs_of_pos ht]
    exact htκ

/-- The side of a model is inward exactly when the region lies in the disc. -/
lemma around_iff (hj : D.Borders T j) {s ι κ : ℝ} (hs : s = 1 ∨ s = -1) (hκ : 0 < κ)
    (h : P.IsModel j s ι κ) : P.Around j ↔ s = -1 := by
  obtain ⟨hn, hmem⟩ := P.exists_side_point hs h (t := min κ (1 / 2))
    (lt_min hκ (by norm_num)) (min_le_left _ _) ((min_le_right _ _).trans_lt (by norm_num))
    (y := (1 : ℂ)) norm_one
  have hmin : 0 < min κ (1 / 2) := lt_min hκ (by norm_num)
  refine ⟨fun ha => ?_, fun he => ?_⟩
  · obtain ⟨w, hw, e⟩ := ha hmem
    rw [(P.image j).injective e, mem_ball_zero_iff, hn] at hw
    rcases hs with rfl | rfl
    · linarith
    · rfl
  · refine (subset_disc_or_compl (P.image j) P.isConnected_region.isPreconnected
      (P.disjoint_region hj)).resolve_right fun hc => ?_
    obtain ⟨w, hw, e⟩ := hc hmem
    rw [(P.image j).injective e, mem_compl_iff, mem_closedBall_zero_iff, hn, he] at hw
    linarith

/-- The bordering circles are in the closure of the region. -/
lemma circle_subset_closure (hj : D.Borders T j) :
    P.image j '' sphere 0 1 ⊆ closure P.region := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨s, ι, hs, -, -, hev⟩ := P.exists_model hj one_pos
  obtain ⟨κ, hκ, hκ0 : 0 < κ⟩ := (hev.and self_mem_nhdsWithin).exists
  have hc : Continuous fun t : ℝ => P.image j ((1 + s * t) • y) :=
    (P.image j).continuous.comp ((continuous_const.add (continuous_const.mul continuous_id)).smul
      continuous_const)
  refine mem_closure_of_tendsto (f := fun t : ℝ => P.image j ((1 + s * t) • y))
    (b := 𝓝[>] 0) ((hc.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hκ0 one_pos)] with t ht
  exact (P.exists_side_point hs hκ ht.1 (ht.2.le.trans (min_le_left _ _))
    (ht.2.trans_le (min_le_right _ _)) (mem_sphere_zero_iff_norm.1 hy)).2

/-- Some circle has the region inside: the one through a point furthest to the right. -/
theorem exists_around : ∃ j, D.Borders T j ∧ P.Around j := by
  obtain ⟨hcpt, hcl⟩ := P.closure_region
  obtain ⟨x, hx, hmax⟩ := hcpt.exists_isMaxOn P.isConnected_region.nonempty.closure
    Complex.continuous_re.continuousOn
  have hmax' : ∀ z ∈ closure P.region, z.re ≤ x.re := fun z hz => hmax hz
  rcases hcl x hx with hW | ⟨j, hj, y, hy, rfl⟩
  · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 P.isOpen_region x hW
    have := hmax' (x + ((ε / 2 : ℝ) : ℂ)) (subset_closure (hb (by simp [abs_of_pos hε, hε])))
    simp at this
    linarith
  refine ⟨j, hj, ?_⟩
  obtain ⟨s, ι, hs, -, -, hev⟩ := P.exists_model hj one_pos
  obtain ⟨κ, hκ, hκ0 : 0 < κ⟩ := (hev.and self_mem_nhdsWithin).exists
  rw [P.around_iff hj hs hκ0 hκ]
  refine hs.resolve_left fun hs1 => ?_
  subst hs1
  -- right of the furthest point there are only points of the disc, which has none
  have hy1 := mem_sphere_zero_iff_norm.1 hy
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1
    ((P.image j).symm.continuous.continuousAt (x := P.image j y)
      |>.preimage_mem_nhds (by rw [(P.image j).symm_apply_apply]; exact ball_mem_nhds y hκ0))
  set x' : ℂ := P.image j y + ((ε / 2 : ℝ) : ℂ) with hx'
  have hre : (P.image j y).re < x'.re := by simp [hx', hε]
  set w := (P.image j).symm x'
  have hwx : P.image j w = x' := (P.image j).apply_symm_apply x'
  have hwy : dist w y < κ := hb (by simp [hx', abs_of_pos hε, hε])
  have hw1 : ‖w‖ ≤ 1 := by
    by_contra hn
    have hlt : |‖w‖ - 1| ≤ κ := by
      rw [← hy1]
      exact (abs_norm_sub_norm_le w y).trans (by rw [← dist_eq_norm]; exact hwy.le)
    have := hmax' x' (hwx ▸ subset_closure (hκ.side_subset w (by linarith [not_le.1 hn]) hlt))
    linarith
  have hdisc : IsCompact (P.image j '' closedBall 0 1) :=
    (isCompact_closedBall _ _).image (P.image j).continuous
  obtain ⟨_, ⟨v, hv, rfl⟩, hzmax⟩ := hdisc.exists_isMaxOn
    ⟨x', w, mem_closedBall_zero_iff.2 hw1, hwx⟩ Complex.continuous_re.continuousOn
  have hzle : x'.re ≤ (P.image j v).re := hzmax ⟨w, mem_closedBall_zero_iff.2 hw1, hwx⟩
  rw [mem_closedBall_zero_iff] at hv
  rcases hv.lt_or_eq with h | h
  · obtain ⟨δ, hδ, hδb⟩ := Metric.isOpen_iff.1
      ((P.image j).toHomeomorph.isOpenMap _ isOpen_ball) (P.image j v)
      ⟨v, mem_ball_zero_iff.2 h, rfl⟩
    have h2 : (P.image j v + ((δ / 2 : ℝ) : ℂ)).re ≤ (P.image j v).re :=
      hzmax (image_mono ball_subset_closedBall (hδb (by simp [abs_of_pos hδ, hδ])))
    simp at h2
    linarith
  · have := hmax' _ (P.circle_subset_closure hj ⟨v, mem_sphere_zero_iff_norm.2 h, rfl⟩)
    linarith

variable {P}

/-- The other circles are inside the outer one. -/
lemma sphere_subset_ball (hO : D.Borders T O) (ha : P.Around O) (hk : D.Borders T k)
    (hne : k ≠ O) : P.image k '' sphere 0 1 ⊆ P.image O '' ball 0 1 := by
  intro x hx
  have hsub : closure P.region ⊆ P.image O '' closedBall 0 1 :=
    closure_minimal (ha.trans (image_mono ball_subset_closedBall))
      ((isCompact_closedBall _ _).image (P.image O).continuous).isClosed
  obtain ⟨w, hw, rfl⟩ := hsub (P.circle_subset_closure hk hx)
  refine ⟨w, ?_, rfl⟩
  rw [mem_closedBall_zero_iff] at hw
  rcases hw.lt_or_eq with h | h
  · exact mem_ball_zero_iff.2 h
  · exact absurd ⟨w, mem_sphere_zero_iff_norm.2 h, rfl⟩
      (disjoint_left.1 (P.disjoint_image hk hO hne) hx)

/-- The outer circle is unique. -/
lemma around_unique (hO : D.Borders T O) (ha : P.Around O) (hk : D.Borders T k)
    (hne : k ≠ O) : ¬ P.Around k := fun hk' =>
  not_subset_disc_both (sphere_subset_ball hO ha hk hne) (sphere_subset_ball hk hk' hO hne.symm)

/-- The region is outside the other discs. -/
lemma disjoint_region_disc (hO : D.Borders T O) (ha : P.Around O) (hk : D.Borders T k)
    (hne : k ≠ O) : Disjoint P.region (P.image k '' closedBall 0 1) := by
  have h := (subset_disc_or_compl (P.image k) P.isConnected_region.isPreconnected
    (P.disjoint_region hk)).resolve_left (around_unique hO ha hk hne)
  exact ((disjoint_image_iff (P.image k).injective).2 disjoint_compl_left).mono_left h

/-- The other discs are disjoint. -/
lemma disjoint_inner_discs (hO : D.Borders T O) (ha : P.Around O) (hk : D.Borders T k)
    (hm : D.Borders T m) (hkO : k ≠ O) (hmO : m ≠ O) (hkm : k ≠ m) :
    Disjoint (P.image k '' closedBall 0 1) (P.image m '' closedBall 0 1) := by
  have key : ∀ {k m}, D.Borders T k → D.Borders T m → m ≠ O →
      ¬ P.image k '' sphere 0 1 ⊆ P.image m '' ball 0 1 := fun {k m} hk hm hmO h => by
    obtain ⟨_, hx, hxd⟩ : ∃ x, x ∈ closure P.region ∧ x ∈ P.image m '' ball 0 1 :=
      ⟨P.image k 1, P.circle_subset_closure hk ⟨1, by simp, rfl⟩, h ⟨1, by simp, rfl⟩⟩
    obtain ⟨z, hz1, hz2⟩ :=
      mem_closure_iff.1 hx _ ((P.image m).toHomeomorph.isOpenMap _ isOpen_ball) hxd
    exact disjoint_left.1 (disjoint_region_disc hO ha hm hmO) hz2
      (image_mono ball_subset_closedBall hz1)
  exact disjoint_closedDisc (P.disjoint_image hk hm hkm) (key hm hk hkO) (key hk hm hmO)

/-- An inner circle in the level of the outer one is inside it on the surface. -/
lemma inside_outer (hO : D.Borders T O) (ha : P.Around O) (hk : D.Borders T k) (hne : k ≠ O)
    (hl : D.circleLevel k = D.circleLevel O) : D.Inside k O := by
  refine ⟨hl, ?_⟩
  have h : D.height k = D.height O := by rw [height, hl, height]
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨w, hw, e⟩ := sphere_subset_ball hO ha hk hne ⟨y, hy, rfl⟩
  refine ⟨w, hw, (P.plane (D.height O)).injective ?_⟩
  have e' : P.plane (D.height O) (D.chart O w) = P.plane (D.height k) (D.chart k y) := e
  rw [h] at e'
  exact e'

variable (P)

/-- The shear followed by a horizontal diffeomorphism that makes a circle the unit circle. -/
def recentre (O : Fin D.numCircles) : D.SlabShear T :=
  let ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
    { toEquiv := (P.image O).symm.toEquiv.prodCongr (Equiv.refl ℝ)
      contMDiff_toFun := (((P.image O).symm.contDiff.comp contDiff_fst).prodMk
        contDiff_snd).contMDiff
      contMDiff_invFun := (((P.image O).contDiff.comp contDiff_fst).prodMk
        contDiff_snd).contMDiff }
  { P with
    shear := P.shear.trans ψ
    shear_snd := fun p => P.shear_snd p
    injOn := fun a ha b hb h => P.injOn ha hb ((P.image O).symm.injective h)
    tangent := fun x hx hxs v hu hf => by
      refine P.tangent x hx hxs v hu ?_
      set f := fun p => (P.shear p).1
      have hfd : DifferentiableAt ℝ f x :=
        (contDiff_fst.comp P.shear.contDiff).differentiable (by simp) x
      have hs : HasFDerivAt (P.image O).symm (fderiv ℝ (P.image O).symm (f x)) (f x) :=
        ((P.image O).symm.contDiff.differentiable (by simp) _).hasFDerivAt
      have hg : HasFDerivAt (fun p => ((P.shear.trans ψ) p).1)
          ((fderiv ℝ (P.image O).symm (f x)).comp (fderiv ℝ f x)) x := hs.comp x hfd.hasFDerivAt
      rw [hg.fderiv, ContinuousLinearMap.comp_apply] at hf
      have hid : (fderiv ℝ (P.image O) ((P.image O).symm (f x))).comp
          (fderiv ℝ (P.image O).symm (f x)) = ContinuousLinearMap.id ℝ ℂ :=
        (((P.image O).contDiff.differentiable (by simp) _).hasFDerivAt.comp _ hs).unique
          ((hasFDerivAt_id _).congr_of_eventuallyEq
            (Eventually.of_forall (P.image O).apply_symm_apply))
      have := DFunLike.congr_fun hid (fderiv ℝ f x v)
      rw [ContinuousLinearMap.comp_apply, hf, map_zero] at this
      exact this.symm }

/-- A piece without circles has a shear making a circle of it the unit circle, with the region
inside. -/
theorem exists_centred (P : D.SlabShear T) :
    ∃ (P' : D.SlabShear T) (O : Fin D.numCircles),
    D.Borders T O ∧ (∀ y, P'.image O y = y) ∧ P'.region ⊆ ball 0 1 := by
  obtain ⟨O, hO, ha⟩ := P.exists_around
  refine ⟨P.recentre O, O, hO, fun y => (P.image O).symm_apply_apply y, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨w, hw, e⟩ := ha ⟨p, hp, rfl⟩
  show (P.image O).symm (P.shear p).1 ∈ ball 0 1
  rw [← show P.image O w = (P.shear p).1 from e, (P.image O).symm_apply_apply]
  exact hw

end Canon.Alexander.Slicing.SlabShear

end
