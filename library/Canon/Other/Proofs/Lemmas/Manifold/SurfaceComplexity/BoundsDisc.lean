import Canon.Other.Proofs.Lemmas.Manifold.JordanDisc

/-!
# A wall with a plane on one side bounds a disc

If the part of a space on one side of a collared circle is a plane in which the collar runs off
to infinity, then the circle bounds an embedded disc.
-/

noncomputable section

open Complex Set Filter Metric Topology Bornology Function

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- A collared circle with an open plane on its positive side, in which the collar is contained in
no compact set, bounds a disc in that side and the circle. -/
theorem boundsDiscIn_wall_of_plane [T2Space X] {e : Circle × ℝ → X} (he : IsOpenEmbedding e)
    {W : Set X} (hwall : ∀ u, e (u, 0) ∉ W) (hpos : ∀ u s, 0 < s → e (u, s) ∈ W) (h : W ≃ₜ ℂ)
    (hout : ∀ K : Set X, K ⊆ W → IsCompact K → ∃ u s, 0 < s ∧ s < 1 ∧ e (u, s) ∉ K) :
    BoundsDiscIn (W ∪ e '' (univ ×ˢ {0})) (e '' (univ ×ˢ {0})) := by
  let γ : Circle → ℂ := fun u => h ⟨e (u, 1), hpos u 1 one_pos⟩
  have hγ : Continuous γ := h.continuous.comp
    ((he.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _)
  have hγi : Injective γ := fun u v huv =>
    congrArg Prod.fst (he.injective (congrArg Subtype.val (h.injective huv)))
  obtain ⟨F, hFc, hFi, hFS, hΩo, hΩb, -, hfr⟩ := exists_jordan_disc hγ hγi
  set Ω := F '' ball 0 1 with hΩ
  have hcl : closure Ω = F '' closedBall 0 1 := by
    rw [closure_eq_self_union_frontier, hfr, ← hFS, hΩ, ← image_union, ball_union_sphere]
  let S₀ : Set ℂ := range fun z : Circle × Ioo (0 : ℝ) 1 => h ⟨e (z.1, z.2), hpos z.1 z.2 z.2.2.1⟩
  have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  have : PreconnectedSpace Circle :=
    (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
  have hS₀c : IsPreconnected S₀ := isPreconnected_range (h.continuous.comp ((he.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _))
  have hS₀γ : ∀ x ∈ S₀, x ∉ range γ := by
    rintro _ ⟨⟨u, s⟩, rfl⟩ ⟨v, hv⟩
    exact s.2.2.ne (congrArg Prod.snd (he.injective (congrArg Subtype.val (h.injective hv.symm))))
  have houtside : S₀ ⊆ (closure Ω)ᶜ := by
    have hK : IsCompact (closure Ω) := hΩb.isCompact_closure
    obtain ⟨u, s, hs₀, hs₁, hs⟩ := hout (Subtype.val '' (h.symm '' closure Ω))
      (fun _ ⟨y, _, hy⟩ => hy ▸ y.2) ((hK.image h.symm.continuous).image continuous_subtype_val)
    refine hS₀c.subset_left_of_subset_union isClosed_closure.isOpen_compl hΩo
      (disjoint_compl_left.mono_right subset_closure) (fun x hx => ?_)
      ⟨_, ⟨(u, ⟨s, hs₀, hs₁⟩), rfl⟩, fun hc => hs ⟨_, ⟨_, hc, h.symm_apply_apply _⟩, rfl⟩⟩
    by_cases hxc : x ∈ closure Ω
    · rw [closure_eq_self_union_frontier, hfr] at hxc
      exact Or.inr (hxc.resolve_right (hS₀γ x hx))
    · exact Or.inl hxc
  -- the parametrisation of the rim
  have hmem : ∀ u : Circle, (u : ℂ) ∈ sphere (0 : ℂ) 1 := fun u =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)
  let η := (hγ.isClosedEmbedding hγi).isEmbedding.toHomeomorph
  let k : Circle → Circle := fun u => η.symm ⟨F u, hFS ▸ mem_image_of_mem F (hmem u)⟩
  have hk : Continuous k := η.symm.continuous.comp
    ((hFc.comp_continuous continuous_subtype_val fun u =>
      sphere_subset_closedBall (hmem u)).subtype_mk _)
  have hkγ : ∀ u, γ (k u) = F u := fun u => congrArg Subtype.val (η.apply_symm_apply _)
  have hki : Injective k := fun u v huv => Subtype.ext (hFi (sphere_subset_closedBall (hmem u))
    (sphere_subset_closedBall (hmem v)) (by rw [← hkγ, ← hkγ, huv]))
  have hks : Surjective k := surjective_of_injective_circle hk hki
  let dir : ℂ → Circle := fun v => Circle.exp (arg v)
  have hdir : ∀ v : ℂ, v ≠ 0 → (dir v : ℂ) = v / ‖v‖ := fun v hv => by
    rw [eq_div_iff (by simpa using hv)]
    rw [mul_comm]
    exact norm_mul_exp_arg_mul_I v
  let A : ℂ → X := fun v => h.symm (F v)
  let B : ℂ → X := fun v => e (k (dir v), 2 - ‖v‖)
  classical
  let G : ℂ → X := fun v => if ‖v‖ ≤ 1 then A v else B v
  have hAB : ∀ v : ℂ, ‖v‖ = 1 → A v = B v := fun v hv => by
    have hv0 : v ≠ 0 := fun h0 => by simp [h0] at hv
    have hd : (dir v : ℂ) = v := by simp [hdir v hv0, hv]
    have hγk : γ (k (dir v)) = F v := by rw [hkγ, hd]
    show (h.symm (F v) : X) = e (k (dir v), 2 - ‖v‖)
    rw [← hγk, h.symm_apply_apply, hv]
    norm_num
  have hdc : ContinuousOn dir {v : ℂ | v ≠ 0} := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (Topology.IsEmbedding.subtypeVal.continuous_iff).2 ?_
    have : Continuous fun v : {v : ℂ | v ≠ 0} => (v : ℂ) / ‖(v : ℂ)‖ :=
      continuous_subtype_val.div (by fun_prop) fun v => by
        simp only [ne_eq, Complex.ofReal_eq_zero, norm_eq_zero]
        exact v.2
    exact this.congr fun v => (hdir v v.2).symm
  have hGc : ContinuousOn G (closedBall 0 2) := by
    refine ContinuousOn.if (fun v hv => hAB v ?_) ?_ ?_
    · exact (frontier_le_subset_eq continuous_norm continuous_const hv.2 :)
    · refine (continuous_subtype_val.comp h.symm.continuous).comp_continuousOn
        (hFc.mono fun v hv => ?_)
      rw [closure_eq_iff_isClosed.2 (isClosed_le continuous_norm continuous_const)] at hv
      exact mem_closedBall_zero_iff.2 hv.2
    · have hcl1 : closure {v : ℂ | ¬‖v‖ ≤ 1} ⊆ {v : ℂ | 1 ≤ ‖v‖} :=
        closure_minimal (fun v hv => (not_le.1 hv).le)
            (isClosed_le continuous_const continuous_norm)
      refine he.continuous.comp_continuousOn ((hk.comp_continuousOn (hdc.mono ?_)).prodMk
        (by fun_prop))
      intro v hv h0
      have h1 : (1 : ℝ) ≤ ‖v‖ := hcl1 hv.2
      norm_num [h0] at h1
  have hGB : ∀ v : ℂ, 1 < ‖v‖ → G v = B v := fun v hv => if_neg (not_le.2 hv)
  have hcross : ∀ v w : ℂ, ‖v‖ ≤ 1 → 1 < ‖w‖ → ‖w‖ ≤ 2 → A v ≠ B w := by
    intro v w hv hw hw2 heq
    rcases hw2.lt_or_eq with hlt | hw2
    · refine houtside ⟨(k (dir w), ⟨2 - ‖w‖, by linarith, by linarith⟩), rfl⟩ ?_
      rw [hcl]
      refine ⟨v, mem_closedBall_zero_iff.2 hv, ?_⟩
      have : (h.symm (F v) : W) = ⟨e (k (dir w), 2 - ‖w‖), hpos _ _ (by linarith)⟩ :=
        Subtype.ext heq
      exact (h.apply_symm_apply (F v)).symm.trans (congrArg h this)
    · refine hwall (k (dir w)) ?_
      have h0 : B w = e (k (dir w), 0) := by simp [B, hw2]
      rw [← h0, ← heq]
      exact (h.symm (F v)).2
  have hGi : InjOn G (closedBall 0 2) := by
    intro v hv w hw hvw
    rw [mem_closedBall_zero_iff] at hv hw
    by_cases hv1 : ‖v‖ ≤ 1 <;> by_cases hw1 : ‖w‖ ≤ 1
    · rw [show G v = A v from if_pos hv1, show G w = A w from if_pos hw1] at hvw
      exact hFi (mem_closedBall_zero_iff.2 hv1) (mem_closedBall_zero_iff.2 hw1)
        (h.symm.injective (Subtype.ext hvw))
    · rw [show G v = A v from if_pos hv1, hGB w (not_le.1 hw1)] at hvw
      exact absurd hvw (hcross v w hv1 (not_le.1 hw1) hw)
    · rw [show G w = A w from if_pos hw1, hGB v (not_le.1 hv1)] at hvw
      exact absurd hvw.symm (hcross w v hw1 (not_le.1 hv1) hv)
    · rw [hGB v (not_le.1 hv1), hGB w (not_le.1 hw1)] at hvw
      have h2 := he.injective hvw
      rw [Prod.mk.injEq] at h2
      have hn : ‖v‖ = ‖w‖ := by linarith [h2.2]
      have hd := congrArg (fun u : Circle => (u : ℂ)) (hki h2.1)
      have hv0 : v ≠ 0 := fun h0 => hv1 (by simp [h0])
      have hw0 : w ≠ 0 := fun h0 => hw1 (by simp [h0])
      simp only [hdir v hv0, hdir w hw0, hn] at hd
      exact (div_left_inj' (by simpa using hw0)).1 hd
  have hsub : MapsTo (fun v : ℂ => 2 * v) (closedBall 0 1) (closedBall 0 2) := fun v hv => by
    rw [mem_closedBall_zero_iff] at hv ⊢
    simpa using hv
  have hmaps : MapsTo (fun v : ℂ => G (2 * v)) (closedBall 0 1) (W ∪ e '' (univ ×ˢ {0})) :=
    fun v hv => by
    have hn := mem_closedBall_zero_iff.1 (hsub hv)
    show G (2 * v) ∈ _
    by_cases h1 : ‖2 * v‖ ≤ 1
    · rw [show G (2 * v) = A (2 * v) from if_pos h1]
      exact .inl (h.symm (F (2 * v))).2
    · rw [hGB _ (not_le.1 h1)]
      rcases hn.lt_or_eq with hlt | heq
      · exact .inl (hpos _ _ (by linarith))
      · exact .inr ⟨(k (dir (2 * v)), 2 - ‖2 * v‖),
          ⟨mem_univ _, show (2 : ℝ) - ‖2 * v‖ = 0 by rw [heq, sub_self]⟩, rfl⟩
  convert boundsDiscIn_image_sphere_of_mapsTo (G := fun v => G (2 * v))
    (hGc.comp (by fun_prop) hsub)
    (fun v hv w hw hvw => mul_left_cancel₀ (two_ne_zero) (hGi (hsub hv) (hsub hw) hvw)) hmaps
    using 1
  ext x
  constructor
  · rintro ⟨⟨u, s⟩, ⟨-, hs⟩, rfl⟩
    obtain rfl : s = 0 := hs
    obtain ⟨w, rfl⟩ := hks u
    refine ⟨w, hmem w, ?_⟩
    have hn : ‖(2 : ℂ) * w‖ = 2 := by simp [Circle.norm_coe]
    show G (2 * (w : ℂ)) = _
    rw [hGB _ (by rw [hn]; norm_num)]
    show e (k (dir _), _) = _
    have hd : dir (2 * (w : ℂ)) = w := Subtype.ext (by
      rw [hdir _ (mul_ne_zero two_ne_zero (Circle.coe_ne_zero w)), hn]
      simp)
    rw [hd, hn, sub_self]
  · rintro ⟨v, hv, rfl⟩
    have hn : ‖(2 : ℂ) * v‖ = 2 := by simp [mem_sphere_zero_iff_norm.1 hv]
    refine ⟨(k (dir (2 * v)), 0), ⟨mem_univ _, rfl⟩, ?_⟩
    show _ = G (2 * v)
    rw [hGB _ (by rw [hn]; norm_num)]
    show _ = e (k (dir (2 * v)), _)
    rw [hn, sub_self]

end Canon
