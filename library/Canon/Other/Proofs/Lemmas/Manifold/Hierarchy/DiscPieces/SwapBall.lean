import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.LevelSurface
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.SideDisc
import Canon.Other.Proofs.Lemmas.Manifold.LocalExtremum
import Canon.Other.Proofs.Lemmas.Manifold.Surface.EmbeddedDiscMap

/-!
# The ball behind a cap

After a disc cut of a surface in a 3-manifold, the disc of the surface beside the slab and the cap
on its side form a sphere; it bounds a ball that holds no other point of the cut surface, on the
positive side, and so meets the middle of the slab in the cap alone.

## Main results

* `Canon.Chartwise.isOpen_closedBall_image_union_neg`
* `Canon.Chartwise.IsHandleCut.exists_capBall`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A copy of the sphere in a surface is open in it. -/
theorem isOpen_of_homeomorph_sphere {X : Type*} [TopologicalSpace X] (hX : HasPlaneCharts X)
    {S : Set X} (φ : S ≃ₜ sphere (0 : E3) 1) : IsOpen S := by
  have h := isOpen_image_of_planeCharts hasPlaneCharts_sphere hX isOpen_univ
    (f := fun y => ((φ.symm y : S) : X))
    (continuous_subtype_val.comp φ.symm.continuous).continuousOn
    (Subtype.val_injective.comp φ.symm.injective).injOn
  rwa [image_univ, show (fun y => ((φ.symm y : S) : X)) = Subtype.val ∘ φ.symm from rfl, range_comp,
    φ.symm.range_coe, image_univ, Subtype.range_coe] at h

namespace Chartwise

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace E3 N]

omit [T2Space N] in
/-- When a regular function is positive on an open ball, zero on its sphere and its other zeros
are away from the closed ball, the closed ball and the negative set form an open set. -/
theorem isOpen_closedBall_image_union_neg {k : N → ℝ} (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hreg : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0) {Φ : OpenPartialHomeomorph N E3}
    (hΦ : Φ.target = univ) {T : Set N} (hT : IsClosed T)
    (hpos : ∀ y ∈ ball (0 : E3) 1, 0 < k (Φ.symm y))
    (hzero : ∀ x, k x = 0 ↔ x ∈ T ∨ x ∈ Φ.symm '' sphere 0 1)
    (hdisj : Disjoint T (Φ.symm '' closedBall 0 1)) :
    IsOpen (Φ.symm '' closedBall 0 1 ∪ {x | k x < 0}) := by
  have hc : Continuous Φ.symm := by
    simpa [hΦ, ← continuousOn_univ] using Φ.continuousOn_symm
  have hopen : ∀ U : Set E3, IsOpen U → IsOpen (Φ.symm '' U) := fun U hU =>
    Φ.isOpen_image_symm_of_subset_target hU (by simp [hΦ])
  have hneg : IsOpen {x | k x < 0} := isOpen_lt hk.continuous continuous_const
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro x (⟨a, ha, rfl⟩ | hx)
  swap
  · exact ⟨_, subset_union_right, hneg, hx⟩
  rcases (mem_closedBall_zero_iff.1 ha).lt_or_eq with ha1 | ha1
  · exact ⟨_, (image_mono ball_subset_closedBall).trans subset_union_left, hopen _ isOpen_ball,
      mem_image_of_mem _ (mem_ball_zero_iff.2 ha1)⟩
  -- near a point of the sphere
  have haT : Φ.symm a ∉ T := fun h => disjoint_left.1 hdisj h (mem_image_of_mem _ ha)
  let g : E3 × ℝ → E3 := fun p => p.2 • ‖a + p.1‖⁻¹ • (a + p.1)
  let c : E3 × ℝ → N := fun p => Φ.symm (g p)
  have hadd : Continuous fun p : E3 × ℝ => a + p.1 := continuous_const.add continuous_fst
  have hg : ∀ p : E3 × ℝ, ‖a + p.1‖ ≠ 0 → ContinuousAt g p := fun p hp =>
    continuous_snd.continuousAt.smul ((hadd.norm.continuousAt.inv₀ hp).smul hadd.continuousAt)
  have hca : ContinuousAt c (0, 1) := hc.continuousAt.comp (hg _ (by simp [ha1]))
  have hev : ∀ᶠ p in 𝓝 ((0 : E3), (1 : ℝ)), c p ∉ T :=
    hca.eventually_mem (hT.isOpen_compl.mem_nhds (by simpa [c, g, ha1] using haT))
  obtain ⟨r, hr, hrT⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set r' := min r (1 / 2)
  have hr' : 0 < r' := lt_min hr one_half_pos
  set D : Set (E3 × ℝ) := ball 0 r' ×ˢ Ioo 1 (1 + r')
  have hD : ∀ p ∈ D, c p ∉ T ∧ c p ∉ Φ.symm '' closedBall 0 1 := fun p hp => by
    have h1 := mem_ball_zero_iff.1 hp.1
    refine ⟨hrT p (mem_ball.2 ?_), ?_⟩
    · rw [Prod.dist_eq]
      refine max_lt (by rw [dist_zero_right]; exact h1.trans_le (min_le_left _ _)) ?_
      rw [Real.dist_eq, abs_of_pos (by linarith [hp.2.1])]
      linarith [hp.2.2, min_le_left r (1 / 2)]
    · rintro ⟨y, hy, hye⟩
      have := Φ.symm.injOn (show y ∈ Φ.symm.source by simp [hΦ])
        (show p.2 • ‖a + p.1‖⁻¹ • (a + p.1) ∈ Φ.symm.source by simp [hΦ]) hye
      have hne : ‖a + p.1‖ ≠ 0 := fun h => by
        have := norm_sub_norm_le a (-p.1)
        rw [sub_neg_eq_add, norm_neg, h, ha1] at this
        linarith [min_le_right r (1 / 2)]
      rw [mem_closedBall_zero_iff, this, norm_smul, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hne, mul_one, Real.norm_of_nonneg (by linarith [hp.2.1])] at hy
      linarith [hp.2.1]
  have hne : ∀ p ∈ D, k (c p) ≠ 0 := fun p hp h0 => ((hzero _).1 h0).elim (hD p hp).1
    fun h => (hD p hp).2 (image_mono sphere_subset_closedBall h)
  have hcD : ContinuousOn (fun p => k (c p)) D := by
    refine hk.continuous.comp_continuousOn (hc.comp_continuousOn
      (continuousOn_of_forall_continuousAt fun p hp => hg p fun h => ?_))
    have := norm_sub_norm_le a (-p.1)
    rw [sub_neg_eq_add, norm_neg, h, ha1] at this
    linarith [mem_ball_zero_iff.1 hp.1, min_le_right r (1 / 2)]
  have hDc : IsPreconnected D := (convex_ball _ _).isPreconnected.prod isPreconnected_Ioo
  -- points outside the closed ball near `a` are in the connected part
  have hmem : ∀ y ∈ ball a r', 1 < ‖y‖ → (y - a, ‖y‖) ∈ D ∧ c (y - a, ‖y‖) = Φ.symm y :=
    fun y hy h1 => by
    have h2 : ‖y - a‖ < r' := by rwa [← dist_eq_norm]
    refine ⟨⟨mem_ball_zero_iff.2 h2, h1, ?_⟩, ?_⟩
    · linarith [norm_sub_norm_le y a]
    · simp [c, g, smul_smul, mul_inv_cancel₀ (show ‖y‖ ≠ 0 by linarith)]
  -- one of them is negative
  have hmin : ¬ IsLocalMin k (Φ.symm a) := fun h => hreg _
    ((hzero _).2 (.inr (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 ha1))))
    h.mfderiv_eq_zero
  have hU : Φ.symm '' ball a r' ∈ 𝓝 (Φ.symm a) :=
    (hopen _ isOpen_ball).mem_nhds (mem_image_of_mem _ (mem_ball_self hr'))
  have hka : k (Φ.symm a) = 0 :=
    (hzero _).2 (.inr (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 ha1)))
  obtain ⟨y, hy, hyn⟩ : ∃ y ∈ ball a r', k (Φ.symm y) < 0 := by
    by_contra! h
    refine hmin (mem_of_superset hU ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact hka.trans_le (h y hy)
  have hy1 : 1 < ‖y‖ := lt_of_not_ge fun h => by
    rcases h.lt_or_eq with h | h
    · exact hyn.not_gt (hpos y (mem_ball_zero_iff.2 h))
    · exact hyn.ne ((hzero _).2 (.inr (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 h))))
  refine ⟨_, ?_, hopen (ball a r') isOpen_ball,
    mem_image_of_mem _ (mem_ball_self hr')⟩
  rintro _ ⟨v, hv, rfl⟩
  by_cases hv1 : ‖v‖ ≤ 1
  · exact .inl (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hv1))
  refine .inr (show k (Φ.symm v) < 0 from ?_)
  obtain ⟨hpD, hpe⟩ := hmem v hv (not_le.1 hv1)
  obtain ⟨hqD, hqe⟩ := hmem y hy hy1
  rw [← hpe]
  rw [← hqe] at hyn
  by_contra hp
  obtain ⟨w, hw, hw0⟩ := hDc.intermediate_value hqD hpD hcD ⟨hyn.le, not_lt.1 hp⟩
  exact hne w hw hw0

variable [IsManifold (𝓡 3) ∞ N] {O : Set N} {f k : N → ℝ}
  {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ s : ℝ} {q : ℂ → N}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The zeros of the cut function in the slab lie on the caps. -/
theorem IsHandleCut.mem_caps_of_eq_zero (hc : IsHandleCut f e τ k) (hs : s = 1 ∨ s = -1)
    {p : ℂ × ℝ} (hp : p ∈ slab τ) (h0 : k (e p) = 0) :
    e p ∈ capMap e τ s '' closedBall 0 1 ∪ capMap e τ (-s) '' closedBall 0 1 := by
  have hm := (hc.eq_zero_iff_chart p (hc.slab_subset hp)).1 h0
  have hw : ‖p.1‖ ≤ 1 := by
    have h := handleModel_le τ p
    rw [hm] at h
    nlinarith [norm_nonneg p.1]
  have ht := (handleModel_eq_zero_iff hc.pos hw (abs_le.2 hp.2)).1 hm
  have hH := (handleHeight_mem hc.pos hw).1
  have key : ∀ σ : ℝ, p.2 = σ * handleHeight τ p.1 → e p ∈ capMap e τ σ '' closedBall 0 1 :=
    fun σ h => ⟨p.1, mem_closedBall_zero_iff.2 hw, congrArg e (Prod.ext rfl h.symm)⟩
  rcases (abs_eq hH.le).1 ht with h | h <;> rcases hs with rfl | rfl
  exacts [.inl (key 1 (by simp [h])), .inr (key _ (by simp [h])), .inr (key (-1) (by simp [h])),
    .inl (key _ (by simp [h]))]

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The caps lie in the zeros of the cut function. -/
theorem IsHandleCut.apply_capMap (hc : IsHandleCut f e τ k) (hs : |s| = 1) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : k (capMap e τ s w) = 0 := by
  have hp := mem_slab_of_height hc.pos hw hs.le
  refine (hc.eq_zero_iff_chart _ (hc.slab_subset hp)).2
    ((handleModel_eq_zero_iff hc.pos hw (abs_le.2 hp.2)).2 ?_)
  rw [abs_mul, hs, one_mul, abs_of_pos (handleHeight_mem hc.pos hw).1]

/-- The disc beside the slab and the cap bound a ball on the positive side of the cut, which holds
no other zero of the cut function and meets the middle in the cap alone. -/
theorem IsHandleCut.exists_capBall (hB : SpheresBoundBalls O) (hc : IsHandleCut f e τ k)
    (he : IsMeridianChart f e) (hz : {x | f x = 0} ⊆ O) (hX : HasPlaneCharts {x // f x = 0})
    (hcell : ∀ x, f x = 0 → ∀ j : E3 → N, ContinuousOn j (closedBall 0 1) →
      InjOn j (closedBall 0 1) → MapsTo j (closedBall 0 1) O →
      ¬ connectedComponentIn {y | f y = 0} x ⊆ j '' closedBall 0 1)
    (hsrc : slab (2 * τ) ⊆ e.source) (heO : e.target ⊆ O) (hs : s = 1 ∨ s = -1)
    (hq : IsDiscMap q) (hqz : MapsTo q (closedBall 0 1) {x | f x = 0})
    (hrim : q '' sphere 0 1 = (fun u => e (u, s * τ)) '' sphere 0 1)
    (hside : ∀ u : ℂ, ∀ t : ℝ, ‖u‖ = 1 → |t| ≤ 2 * τ →
      (e (u, t) ∈ q '' closedBall 0 1 ↔ τ ≤ s * t)) :
    ∃ Φ : OpenPartialHomeomorph N E3, Φ.target = univ ∧ Φ.symm '' closedBall 0 1 ⊆ O ∧
      Φ.symm '' sphere 0 1 = q '' closedBall 0 1 ∪ capMap e τ s '' closedBall 0 1 ∧
      (∀ y ∈ ball (0 : E3) 1, 0 < k (Φ.symm y)) ∧
      IsClosed ({x | k x = 0} \ Φ.symm '' sphere 0 1) ∧
      middleMap e τ '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩ Φ.symm '' closedBall 0 1 ⊆
        capMap e τ s '' closedBall 0 1 := by
  classical
  have hτ := hc.pos
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hss : s * s = 1 := by rw [← abs_mul_abs_self, hs1, one_mul]
  have hcap := isDiscMap_capMap hτ hc.slab_subset hs1
  have hf0 : ∀ p ∈ slab τ, f (e p) = 0 → ‖p.1‖ = 1 := fun p hp h =>
    (he.eq_zero_iff p (hc.slab_subset hp)).1 h
  -- the disc lies in the zeros of the cut function
  have hqk : ∀ x ∈ q '' closedBall 0 1, k x = 0 := by
    rintro x hx
    have h0 : f x = 0 := by
      obtain ⟨z, hz, rfl⟩ := hx
      exact hqz hz
    by_cases hxs : x ∈ e '' slab τ
    swap
    · exact (hc.eq_zero_iff x hxs).2 h0
    obtain ⟨⟨u, t⟩, hp, rfl⟩ := hxs
    have hu : ‖u‖ = 1 := hf0 _ hp h0
    have ht := (hside u t hu ((abs_le.2 hp.2).trans (by linarith))).1 hx
    have h1 : |t| = τ := (abs_le.2 hp.2).antisymm <| ht.trans <|
      (le_abs_self _).trans_eq (by rw [abs_mul, hs1, one_mul])
    refine (hc.eq_zero_iff_chart _ (hc.slab_subset hp)).2 ?_
    rw [handleModel_of_le hτ h1.ge, hu]
    norm_num
  set Z := q '' closedBall 0 1 ∪ capMap e τ s '' closedBall 0 1
  have hZk : Z ⊆ {x | k x = 0} := by
    rintro x (hx | ⟨w, hw, rfl⟩)
    exacts [hqk x hx, hc.apply_capMap hs1 (mem_closedBall_zero_iff.1 hw)]
  -- they form a sphere
  have hint : ∀ w ∈ closedBall (0 : ℂ) 1, capMap e τ s w ∈ q '' closedBall 0 1 → ‖w‖ = 1 :=
    fun w hw ⟨z, hz, h⟩ => hf0 _ (mem_slab_of_height hτ (mem_closedBall_zero_iff.1 hw) hs1.le)
      (show f (capMap e τ s w) = 0 from h ▸ hqz hz)
  obtain ⟨φ⟩ : Nonempty (Z ≃ₜ sphere (0 : E3) 1) := by
    obtain ⟨φ⟩ := hcap.nonempty_homeomorph_sphere_union hq
      (by rw [capMap_image_sphere, hrim]) hint
    exact ⟨(Homeomorph.setCongr (union_comm _ _)).trans φ⟩
  -- open in the zeros of the cut function, so the zero set of it on an open set
  have hXk : HasPlaneCharts {x // k x = 0} := hasPlaneCharts_of_manifoldInterior_eq_univ
    (compl_empty_iff.1 (manifoldBoundary_zeros_eq_empty hc.contMDiff hc.regular))
  have hop : IsOpen (Subtype.val ⁻¹' Z : Set {x // k x = 0}) := isOpen_of_homeomorph_sphere hXk
    (({ toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, hZk x.2⟩, x.2⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop } : (Subtype.val ⁻¹' Z : Set {x // k x = 0}) ≃ₜ Z).trans φ)
  obtain ⟨U, hU, hUZ⟩ := isOpen_induced_iff.1 hop
  have hset : {x | x ∈ U ∧ k x = 0} = Z := by
    ext x
    exact ⟨fun hx => (Set.ext_iff.1 hUZ ⟨x, hx.2⟩).1 hx.1,
      fun hx => ⟨(Set.ext_iff.1 hUZ ⟨x, hZk hx⟩).2 hx, hZk hx⟩⟩
  have hT : IsClosed ({x | k x = 0} \ Z) := by
    rw [show {x | k x = 0} \ Z = {x | k x = 0} \ U from Set.ext fun x =>
      ⟨fun hx => ⟨hx.1, fun h => hx.2 (hset ▸ ⟨h, hx.1⟩)⟩,
        fun hx => ⟨hx.1, fun h => hx.2 (hset.symm ▸ h : x ∈ {x | x ∈ U ∧ k x = 0}).1⟩⟩]
    exact (isClosed_eq hc.contMDiff.continuous continuous_const).sdiff hU
  have hZO : Z ⊆ O := by
    rintro x (⟨z, hz', rfl⟩ | ⟨w, hw, rfl⟩)
    · exact hz (hqz hz')
    · exact heO (e.map_source
        (hc.slab_subset (mem_slab_of_height hτ (mem_closedBall_zero_iff.1 hw) hs1.le)))
  obtain ⟨Φ, hΦ₁, hΦ₂, hΦ, hsph, hBO⟩ := hB U k hU hc.contMDiff.contMDiffOn
    (fun x _ => hc.regular x) (hset ▸ hZO) ⟨(Homeomorph.setCongr hset).trans φ⟩
  rw [hset] at hsph
  refine ⟨Φ, hΦ, hBO, hsph.symm, ?_⟩
  rw [← hsph]
  set B := Φ.symm '' closedBall 0 1
  set Bo := Φ.symm '' ball 0 1
  have hΦc : Continuous Φ.symm := by simpa [hΦ, ← continuousOn_univ] using Φ.continuousOn_symm
  have hΦi : Injective Φ.symm := fun a b h =>
    Φ.symm.injOn (show a ∈ Φ.symm.source by simp [hΦ]) (show b ∈ Φ.symm.source by simp [hΦ]) h
  have hBo : IsOpen Bo := Φ.isOpen_image_symm_of_subset_target isOpen_ball (by simp [hΦ])
  have hBc : IsClosed B := ((isCompact_closedBall _ _).image hΦc).isClosed
  have hBB : B = Bo ∪ Z := by rw [hsph, ← image_union, ball_union_sphere]
  have hBoZ : ∀ {x}, x ∈ Bo → x ∉ Z := by
    rintro x ⟨a, ha, rfl⟩ hx
    obtain ⟨b, hb, hab⟩ := hsph.subset hx
    exact (mem_ball_zero_iff.1 ha).ne (hΦi hab ▸ mem_sphere_zero_iff_norm.1 hb)
  have hcellB : ∀ x, f x = 0 → ¬ connectedComponentIn {y | f y = 0} x ⊆ B := fun x hx =>
    hcell x hx Φ.symm hΦc.continuousOn hΦi.injOn (mapsTo_iff_image_subset.2 hBO)
  -- the middle without the cap on the side of the disc
  set J : Set ℝ := {u | s * u ∈ Ico (-1) 1}
  set M := middleMap e τ '' (closedBall (0 : ℂ) 1 ×ˢ J)
  have hJ : J ⊆ Icc (-1) 1 := fun u hu => by
    obtain ⟨h1, h2⟩ := hu
    rcases hs with rfl | rfl <;> constructor <;> linarith
  have hMpre : IsPreconnected M := by
    refine ((convex_closedBall (0 : ℂ) 1).isPreconnected.prod ?_).image _
      ((middleMap_spec hτ hc.slab_subset).1.mono (prod_mono subset_rfl hJ))
    exact (convex_Ico (-1 : ℝ) 1).linear_preimage (LinearMap.mul ℝ ℝ s) |>.isPreconnected
  have hMZ : ∀ x ∈ M, x ∉ Z := by
    rintro _ ⟨⟨w, u⟩, ⟨hw, hu⟩, rfl⟩ hx
    have hw' := mem_closedBall_zero_iff.1 hw
    have hp := mem_slab_of_height hτ hw' (abs_le.2 (hJ hu))
    rcases hx with hx | ⟨v, hv, hve⟩
    · have h1 : ‖w‖ = 1 := by
        obtain ⟨z, hz', hze⟩ := hx
        exact hf0 _ hp (show f (middleMap e τ (w, u)) = 0 from hze ▸ hqz hz')
      have h2 := (hside w _ h1 ((abs_le.2 hp.2).trans (by linarith))).1 hx
      rw [handleHeight_of_norm_eq h1] at h2
      nlinarith [hu.2]
    · have h' := Prod.ext_iff.1 (e.injOn (hc.slab_subset
        (mem_slab_of_height hτ (mem_closedBall_zero_iff.1 hv) hs1.le)) (hc.slab_subset hp) hve)
      have h2 : s * handleHeight τ v = u * handleHeight τ w := h'.2
      rw [show v = w from h'.1] at h2
      have h3 := mul_right_cancel₀ (handleHeight_mem hτ hw').1.ne' h2
      rw [← h3, Set.mem_ofPred_eq, hss] at hu
      exact lt_irrefl _ hu.2
  -- it misses the ball
  have hMB : Disjoint M B := by
    rw [disjoint_left]
    intro x hxM hxB
    have hxo : x ∈ Bo := ((hBB ▸ hxB : x ∈ Bo ∪ Z)).resolve_right (hMZ x hxM)
    have hMo : M ⊆ Bo := hMpre.subset_left_of_subset_union hBo hBc.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall))
      (fun y hy => (em (y ∈ B)).imp (fun h => ((hBB ▸ h : y ∈ Bo ∪ Z)).resolve_right (hMZ y hy)) id)
      ⟨x, hxM, hxo⟩
    -- the band lies in the ball
    have hband : ∀ u : ℂ, ∀ t : ℝ, ‖u‖ = 1 → |t| ≤ τ → e (u, t) ∈ B := fun u t hu ht => by
      by_cases h : s * t < τ
      · refine image_mono ball_subset_closedBall (hMo ⟨(u, t / τ), ⟨by simp [hu], ?_⟩, ?_⟩)
        · show s * (t / τ) ∈ Ico (-1 : ℝ) 1
          rw [← mul_div_assoc, mem_Ico, le_div_iff₀ hτ, div_lt_one hτ]
          have hst : |s * t| ≤ τ := by rw [abs_mul, hs1, one_mul]; exact ht
          exact ⟨by linarith [neg_abs_le (s * t)], h⟩
        · simp [middleMap, handleHeight_of_norm_eq hu, div_mul_cancel₀ t hτ.ne']
      · rw [hBB]
        exact .inr (.inl ((hside u t hu (ht.trans (by linarith))).2 (not_lt.1 h)))
    -- so the component of the band's middle circle does
    set G : Set N := {y | ∀ᶠ y' in 𝓝 y, f y' = 0 → y' ∈ B}
    have hG : ∀ y, f y = 0 → y ∈ B → y ∈ G := by
      intro y hy hyB
      rcases (hBB ▸ hyB : y ∈ Bo ∪ Z) with h | h
      · exact eventually_of_mem (hBo.mem_nhds h) fun y' hy' _ =>
          image_mono ball_subset_closedBall hy'
      have hyq : y ∈ q '' closedBall 0 1 := by
        rcases h with h | ⟨w, hw, rfl⟩
        · exact h
        have hw1 := hf0 _ (mem_slab_of_height hτ (mem_closedBall_zero_iff.1 hw) hs1.le) hy
        rw [show capMap e τ s w = e (w, s * τ) by
          simp [capMap, handleHeight_of_norm_eq hw1]]
        refine (hside w _ hw1 ?_).2 (by rw [← mul_assoc, hss, one_mul])
        rw [abs_mul, hs1, abs_of_pos hτ]
        linarith
      obtain ⟨z, hz', rfl⟩ := hyq
      by_cases hz1 : ‖z‖ = 1
      · -- a point of the rim
        obtain ⟨v, hv, hve⟩ := hrim.subset ⟨z, mem_sphere_zero_iff_norm.2 hz1, rfl⟩
        have hv1 := mem_sphere_zero_iff_norm.1 hv
        have hvs : (v, s * τ) ∈ e.source := hsrc ⟨mem_closedBall_zero_iff.2 (by linarith),
          by rcases hs with rfl | rfl <;> constructor <;> linarith⟩
        have hne : IsOpen (e '' (e.source ∩ {p | |p.2 - s * τ| < τ})) :=
          e.isOpen_image_of_subset_source
            (e.open_source.inter (isOpen_lt (by fun_prop) continuous_const)) inter_subset_left
        refine eventually_of_mem (hne.mem_nhds ⟨(v, s * τ), ⟨hvs, by simp [hτ]⟩, hve⟩) ?_
        rintro _ ⟨⟨u, t⟩, ⟨hus, ht⟩, rfl⟩ h0
        have hu := (he.eq_zero_iff _ hus).1 h0
        have ht' : |t - s * τ| < τ := ht
        obtain ⟨ht1, ht2⟩ := abs_lt.1 ht'
        by_cases htτ : τ ≤ s * t
        · rw [hBB]
          exact .inr (.inl ((hside u t hu (abs_le.2
            (by rcases hs with rfl | rfl <;> constructor <;> linarith))).2 htτ))
        · exact hband u t hu (abs_le.2 (by rcases hs with rfl | rfl <;> constructor <;> linarith))
      · -- an inner point of the disc
        let Q : ℂ → {x // f x = 0} := fun w => if hw : w ∈ closedBall (0 : ℂ) 1
          then ⟨q w, hqz hw⟩ else ⟨q z, hy⟩
        have hQ : ∀ w ∈ closedBall (0 : ℂ) 1, (Q w : N) = q w := fun w hw => by
          simp only [Q, dif_pos hw]
        have hQd : IsDiscMap Q :=
          ⟨Topology.IsInducing.subtypeVal.continuousOn_iff.2 (hq.continuousOn.congr hQ),
            fun a ha b hb h => hq.injOn ha hb (by rw [← hQ a ha, h, hQ b hb])⟩
        obtain ⟨V, hV, hVQ⟩ := isOpen_induced_iff.1 (hQd.isOpen_image_ball hX)
        have hyV : q z ∈ V := by
          have := (Set.ext_iff.1 hVQ (Q z)).2 (mem_image_of_mem Q (mem_ball_zero_iff.2
            ((mem_closedBall_zero_iff.1 hz').lt_of_ne hz1)))
          rwa [mem_preimage, hQ z hz'] at this
        refine eventually_of_mem (hV.mem_nhds hyV) fun y' hy' h0 => ?_
        obtain ⟨w, hw, hwe⟩ := (Set.ext_iff.1 hVQ ⟨y', h0⟩).1 hy'
        rw [hBB]
        exact .inr (.inl ⟨w, ball_subset_closedBall hw,
          (hQ w (ball_subset_closedBall hw)).symm.trans (congrArg Subtype.val hwe)⟩)
    have h1 : f (e ((1 : ℂ), (0 : ℝ))) = 0 := (he.eq_zero_iff _ (hsrc
      ⟨mem_closedBall_zero_iff.2 (by simp; linarith), by constructor <;> linarith⟩)).2 (by simp)
    refine hcellB _ h1 fun y hy => by_contra fun hyB => ?_
    have hsub : ∀ y' ∈ connectedComponentIn {y | f y = 0} (e ((1 : ℂ), (0 : ℝ))), f y' = 0 :=
      connectedComponentIn_subset _ _
    obtain ⟨y', hy', hy'G, hy'B⟩ := isPreconnected_connectedComponentIn G Bᶜ
      isOpen_setOfPred_eventually_nhds hBc.isOpen_compl
      (fun y' hy' => (em (y' ∈ B)).imp (hG y' (hsub y' hy')) id)
      ⟨_, mem_connectedComponentIn h1, hG _ h1 (hband 1 0 (by simp) (by simp [hτ.le]))⟩
      ⟨y, hy, hyB⟩
    exact hy'B (hy'G.self_of_nhds (hsub y' hy'))
  -- the other zeros do too
  have hTB : ∀ x ∈ Bo, k x ≠ 0 := by
    intro x hxo hx
    set W := ({x | k x = 0} \ Z) ∩ B
    have hWs : ∀ y ∈ W, y ∉ e '' slab τ := by
      rintro _ hy ⟨p, hp, rfl⟩
      rcases hc.mem_caps_of_eq_zero hs hp hy.1.1 with h | ⟨w, hw, hwe⟩
      · exact hy.1.2 (.inr h)
      refine disjoint_left.1 hMB (hwe ▸ ⟨(w, -s), ⟨hw, ?_⟩, rfl⟩) hy.2
      show s * -s ∈ Ico (-1 : ℝ) 1
      simp [hss]
    have hxW : x ∈ W := ⟨⟨hx, hBoZ hxo⟩, image_mono ball_subset_closedBall hxo⟩
    have hx0 : f x = 0 := (hc.eq_zero_iff x (hWs x hxW)).1 hx
    have hUo : IsOpen (Bo ∩ (e '' slab τ)ᶜ) := hBo.inter
      ((isCompact_slab τ).image_of_continuousOn
        (e.continuousOn.mono hc.slab_subset)).isClosed.isOpen_compl
    refine hcellB x hx0 fun y hy => by_contra fun hyB => ?_
    have hsub : ∀ y' ∈ connectedComponentIn {y | f y = 0} x, f y' = 0 :=
      connectedComponentIn_subset _ _
    obtain ⟨y', hy', hy'U, hy'W⟩ := isPreconnected_connectedComponentIn (Bo ∩ (e '' slab τ)ᶜ) Wᶜ
      hUo (hT.inter hBc).isOpen_compl
      (fun y' _ => (em (y' ∈ W)).imp (fun h =>
        ⟨((hBB ▸ h.2 : y' ∈ Bo ∪ Z)).resolve_right h.1.2, hWs y' h⟩) id)
      ⟨x, mem_connectedComponentIn hx0, hxo, hWs x hxW⟩ ⟨y, hy, fun h => hyB h.2⟩
    exact hy'W ⟨⟨(hc.eq_zero_iff y' hy'U.2).2 (hsub y' hy'),
      hBoZ hy'U.1⟩, image_mono ball_subset_closedBall hy'U.1⟩
  -- the side of the ball
  refine ⟨?_, hT, ?_⟩
  · set V := e '' (e.source ∩ {p | ‖p.1‖ < 1})
    have hV : IsOpen V := e.isOpen_image_of_subset_source
      (e.open_source.inter (isOpen_lt (by fun_prop) continuous_const)) inter_subset_left
    have hzc : capMap e τ s 0 ∈ closure Bo := by
      obtain ⟨a, ha, hae⟩ := hsph.subset
        (show capMap e τ s 0 ∈ Z from .inr ⟨0, mem_closedBall_self zero_le_one, rfl⟩)
      rw [← hae]
      exact image_closure_subset_closure_image hΦc ⟨a, by
        rw [closure_ball _ one_ne_zero]
        exact sphere_subset_closedBall ha, rfl⟩
    obtain ⟨x, hxV, hxo⟩ := mem_closure_iff.1 hzc V hV
      ⟨_, ⟨hc.slab_subset (mem_slab_of_height hτ (by simp) hs1.le), by simp⟩, rfl⟩
    obtain ⟨p, ⟨hps, hp1 : ‖p.1‖ < 1⟩, rfl⟩ := hxV
    have hxpos : 0 < k (e p) := by
      refine (hc.pos_iff_chart p hps).2 (lt_of_le_of_ne ?_ fun h => hTB _ hxo
        ((hc.eq_zero_iff_chart p hps).2 h.symm))
      refine (handleModel_nonneg_iff hτ hp1.le).2 (not_lt.1 fun h => ?_)
      have hH := (handleHeight_mem hτ hp1.le).1
      obtain ⟨h1, h2⟩ := abs_lt.1 h
      refine disjoint_left.1 hMB ⟨(p.1, p.2 / handleHeight τ p.1),
        ⟨mem_closedBall_zero_iff.2 hp1.le, ?_⟩, ?_⟩ (image_mono ball_subset_closedBall hxo)
      · show s * (p.2 / handleHeight τ p.1) ∈ Ico (-1 : ℝ) 1
        rw [← mul_div_assoc, mem_Ico, le_div_iff₀ hH, div_lt_one hH]
        rcases hs with rfl | rfl <;> constructor <;> linarith
      · simp [middleMap, div_mul_cancel₀ _ hH.ne']
    intro y hy
    by_contra hle
    obtain ⟨a, ha, hae⟩ := hxo
    rw [← hae] at hxpos
    obtain ⟨b, hb, hb0⟩ := (convex_ball (0 : E3) 1).isPreconnected.intermediate_value hy ha
      (hc.contMDiff.continuous.comp hΦc).continuousOn ⟨not_lt.1 hle, hxpos.le⟩
    exact hTB _ (mem_image_of_mem _ hb) hb0
  · rintro x ⟨⟨⟨w, u⟩, ⟨hw, hu⟩, rfl⟩, hxB⟩
    by_cases h : s * u < 1
    · refine absurd hxB (disjoint_left.1 hMB ⟨(w, u), ⟨hw, ?_, h⟩, rfl⟩)
      rcases hs with rfl | rfl <;> linarith [hu.1, hu.2]
    · refine ⟨w, hw, ?_⟩
      rw [show u = s by rcases hs with rfl | rfl <;> linarith [hu.1, hu.2]]
      rfl

end Chartwise

end Canon
