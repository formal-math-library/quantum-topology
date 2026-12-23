/-
Smooth closed curves dual to the strips of a page.
-/
import Canon.Lemmas.Complex.DiscMoebiusMap
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.DualLoops

/-!
# Smooth loops dual to a strip

Strips that cut a page into a disc have smooth closed curves dual to them: the curve of a strip
passes it along its middle and runs back in the disc.  A Möbius transformation of the disc makes the
two ends of this arc opposite, so that the two legs of the dual loop make a smooth curve.

## Main definitions

* `RefinedNotions.OpenBookClass.IsPageLoop π L F i γ`: the curve `γ` is dual to the strip `F i`.

## Main results

* `RefinedNotions.OpenBookClass.exists_isPageLoop`: the curves exist.
-/

open Set Function Filter Metric Topology FarFloer.Contact FurtherProofs.ContactClass
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {κ : Type*}

/-- The curve `γ` is a smooth simple closed curve in the page of angle `π`.  For half of the time it
runs along the middle of the strip `F i`, for the other half in the page off the bands of height
`1 / 2`, and each point of the page off it reaches the binding. -/
structure IsPageLoop (π : M → ℂ) (L : Knot.Link (𝓡 3) M n) (F : κ → ℝ × ℝ → M) (i : κ)
    (γ : ℝ → M) : Prop where
  /-- The curve is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ
  /-- It is immersed. -/
  mfderiv_ne_zero : ∀ u, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ) ≠ 0
  /-- It is closed. -/
  periodic : Periodic γ 1
  /-- It is simple. -/
  eq_add_int : ∀ u v, γ u = γ v → ∃ k : ℤ, v = u + k
  /-- It lies in the page. -/
  mem_page : ∀ u, π (γ u) = -1 ∧ γ u ∉ L.carrier
  /-- It passes the strip along its middle. -/
  apply_strip : ∀ u ∈ Icc (1 / 4 : ℝ) (3 / 4), γ u = F i (1 / 2, 2 * u - 1)
  /-- It runs back off the bands. -/
  mem_disc : ∀ u ∈ Icc (3 / 4 : ℝ) (5 / 4), γ u ∈ (L.carrier ∪ {q | π q = -1}) \
    ⋃ k, F k '' (Icc 0 1 ×ˢ Ioo (-(1 / 2)) (1 / 2))
  /-- The rest of the page reaches the binding. -/
  exists_reaching : ∀ x, π x = -1 → x ∉ L.carrier → x ∉ range γ → ∃ C : Set M, IsPreconnected C ∧
    x ∈ C ∧ (C ∩ L.carrier).Nonempty ∧ C ⊆ (L.carrier ∪ {q | π q = -1}) \ range γ

variable {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}
  {F : κ → ℝ × ℝ → M} {δ : ℝ} {G : ℂ → M} {a : κ × Bool → ℂ} {h : κ × Bool → ℝ → M} {i : κ}

/-- A loop whose legs leave the centre in opposite directions is smooth there. -/
theorem loop_add_one (H : IsPageLegs π L F G a h) (ha : a (i, true) = -a (i, false)) {u : ℝ}
    (hu : |u| ≤ 1 / 8) : IsPageLegs.loop h i (u + 1) = IsPageLegs.loop h i u := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  rw [H.loop_eq_true i (by linarith), H.loop_eq_false i (by linarith),
    H.leg_start _ _ (by linarith), H.leg_start _ _ (by linarith), ha]
  congr 1
  rw [show 1 - (u + 1) = -u by ring, neg_sq, neg_div, smul_neg, neg_smul, neg_neg]

/-- The loop of a strip, run through again and again. -/
theorem loop_fract_eventuallyEq (H : IsPageLegs π L F G a h) (ha : a (i, true) = -a (i, false))
    (u : ℝ) : (fun v => IsPageLegs.loop h i (Int.fract v)) =ᶠ[𝓝 u]
      fun v => IsPageLegs.loop h i (v - ⌊u⌋) := by
  filter_upwards [Ioo_mem_nhds (show ⌊u⌋ - 1 / 8 < u by linarith [Int.floor_le u])
    (Int.lt_floor_add_one u)] with v hv
  rcases le_or_gt (⌊u⌋ : ℝ) v with h1 | h1
  · rw [← Int.self_sub_floor, Int.floor_eq_iff.2 ⟨h1, hv.2⟩]
  · have h2 : ⌊v⌋ = ⌊u⌋ - 1 := Int.floor_eq_iff.2 (by
      push_cast
      constructor <;> linarith [hv.1])
    rw [← Int.self_sub_floor, h2, ← loop_add_one H ha (u := v - ⌊u⌋) (abs_le.2 (by
      constructor <;> linarith [hv.1]))]
    congr 1
    push_cast
    ring

/-- The page reaches the binding off a single loop. -/
theorem exists_reaching_loop [T2Space M] [Finite κ] (H : IsPageLegs π L F G a h)
    (hF : IsStripSystem π T δ F) {x : M} (hx : π x = -1) (hxL : x ∉ L.carrier)
    (hxi : x ∉ IsPageLegs.loop h i '' Icc 0 1) :
    ∃ C : Set M, IsPreconnected C ∧ x ∈ C ∧ (C ∩ L.carrier).Nonempty ∧
      C ⊆ (L.carrier ∪ {q | π q = -1}) \ IsPageLegs.loop h i '' Icc 0 1 := by
  by_cases h0 : x ∈ ⋃ k, IsPageLegs.loop h k '' Icc 0 1
  · obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 h0
    obtain ⟨b, v, hv, h1, -⟩ := IsPageLegs.exists_loop_eq h k hu
    have hki : k ≠ i := fun h2 => hxi ⟨u, hu, by rw [h2]⟩
    rw [h1] at hxi hxL hx ⊢
    have hv0 : 0 < v := hv.1.lt_of_ne fun h2 => hxi ⟨0, ⟨le_rfl, zero_le_one⟩, by
      rw [H.loop_eq_false i (by norm_num), ← h2, H.leg_start _ 0 (by norm_num),
        H.leg_start _ 0 (by norm_num), zero_div, zero_smul, zero_smul]⟩
    have hhalf : h (k, b) (1 / 2) = F k (1 / 2, 0) := by
      cases b
      · rw [H.leg_false k _ (by norm_num)]
        norm_num
      · rw [H.leg_true k _ (by norm_num)]
        norm_num
    have hbox : ∀ s ∈ Icc (0 : ℝ) (1 / 2), (s, (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      fun s hs => ⟨⟨hs.1, hs.2.trans (by norm_num)⟩, by norm_num⟩
    refine ⟨h (k, b) '' Icc v (1 / 2) ∪ (fun s => F k (s, 0)) '' Icc 0 (1 / 2),
      IsPreconnected.union (F k (1 / 2, 0)) ⟨1 / 2, ⟨hv.2, le_rfl⟩, hhalf⟩
        ⟨1 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩
        (isPreconnected_Icc.image _ fun w hw => (H.leg_immersed (k, b) w
          (hw.2.trans_lt (by norm_num))).1.continuousAt.continuousWithinAt)
        (isPreconnected_Icc.image _ ((hF.continuousOn k).comp (by fun_prop) hbox)),
      Or.inl ⟨v, ⟨le_rfl, hv.2⟩, rfl⟩, ⟨F k (0, 0), Or.inr ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩,
        (strip_mem_binding_iff hF k (hbox 0 ⟨le_rfl, by norm_num⟩)).2 (Or.inl rfl)⟩, ?_⟩
    rintro _ (⟨w, hw, rfl⟩ | ⟨s, hs, rfl⟩)
    · refine ⟨Or.inr (H.leg_mem_page hF (k, b) (hw.2.trans (by norm_num))).1, ?_⟩
      rintro ⟨u', hu', he⟩
      obtain ⟨c, v', hv', h2, -⟩ := IsPageLegs.exists_loop_eq h i hu'
      exact hki (H.eq_of_leg_eq hF ⟨hv0.trans_le hw.1, hw.2⟩ hv' (he.symm.trans h2)).1
    · refine ⟨?_, ?_⟩
      · rcases hs.1.eq_or_lt with rfl | h2
        · exact Or.inl ((strip_mem_binding_iff hF k (hbox 0 hs)).2 (Or.inl rfl))
        · exact Or.inr (hF.mem_page k (s, 0) ⟨⟨h2, hs.2.trans_lt (by norm_num)⟩, by norm_num⟩).1
      · rintro ⟨u', hu', he⟩
        exact hki (H.eq_of_loop_eq_strip hF hu' (p := (s, 0)) ⟨(hbox s hs).1, by norm_num⟩ he).1
  · obtain ⟨C, h1, h2, h3, h4⟩ := H.exists_reaching hF hx hxL h0
    exact ⟨C, h1, h2, h3, h4.trans (sdiff_subset_sdiff_right (subset_iUnion_of_subset i
      Subset.rfl))⟩

/-- **A smooth loop from opposite legs.** -/
theorem isPageLoop_of_isPageLegs [IsManifold (𝓡 3) ∞ M] [T2Space M] [Finite κ]
    (H : IsPageLegs π L F G a h) (hF : IsStripSystem π T δ F) (ha : a (i, true) = -a (i, false)) :
    IsPageLoop π L F i fun u => IsPageLegs.loop h i (Int.fract u) := by
  have hD := H.isDualLoops hF
  have hr : range (fun u => IsPageLegs.loop h i (Int.fract u)) =
      IsPageLegs.loop h i '' Icc 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      exact ⟨_, ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      rcases hu.2.eq_or_lt with rfl | h1
      · exact ⟨0, (congrArg _ Int.fract_zero).trans ((hD.apply_zero i).trans (hD.apply_one i).symm)⟩
      · exact ⟨u, congrArg _ (Int.fract_eq_self.2 ⟨hu.1, h1⟩)⟩
  have hsm := fun u => loop_fract_eventuallyEq H ha u
  have himm := fun u => immersed_reparam (φ := fun v : ℝ => v - ⌊u⌋) (H.immersed_loop i (u - ⌊u⌋))
    (by fun_prop) ((hasDerivAt_id u).sub_const _) one_ne_zero
  refine ⟨fun u => (himm u).1.congr_of_eventuallyEq (hsm u), fun u => ?_, fun u => ?_,
    fun u v he => ?_, fun u => hD.mem_page i _, fun u hu => ?_, fun u hu => ?_,
    fun x hx hxL hxγ => ?_⟩
  · rw [(hsm u).mfderiv_eq]
    exact (himm u).2
  · simp only [Int.fract_add_one]
  · have h1 : Int.fract u = Int.fract v := by
      rcases (Int.fract_nonneg u).eq_or_lt with h1 | h1
      · rcases (Int.fract_nonneg v).eq_or_lt with h2 | h2
        · rw [← h1, ← h2]
        · exact (hD.eq_of_eq i i _ ⟨h2, Int.fract_lt_one v⟩ _ ⟨Int.fract_nonneg u,
            (Int.fract_lt_one u).le⟩ he.symm).2.symm
      · exact (hD.eq_of_eq i i _ ⟨h1, Int.fract_lt_one u⟩ _ ⟨Int.fract_nonneg v,
          (Int.fract_lt_one v).le⟩ he).2
    obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 h1.symm
    exact ⟨k, by linarith⟩
  · rw [Int.fract_eq_self.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩, H.loop_eq_false i hu.2,
      H.leg_false i u hu.1]
  · refine H.image_closedBall.le ?_
    rcases lt_or_ge u 1 with h1 | h1
    · rw [Int.fract_eq_self.2 ⟨by linarith [hu.1], h1⟩, H.loop_eq_true i (by linarith [hu.1]),
        H.leg_mem_iff hF _ ⟨by linarith, by linarith [hu.1]⟩]
      linarith [hu.1]
    · have h2 : Int.fract u = u - 1 := by
        have h3 : ⌊u⌋ = 1 := Int.floor_eq_iff.2 (by
          push_cast
          constructor <;> linarith [hu.2])
        rw [← Int.self_sub_floor, h3, Int.cast_one]
      rw [h2, H.loop_eq_false i (by linarith [hu.2]), H.leg_mem_iff hF _
        ⟨by linarith, by linarith [hu.2]⟩]
      linarith [hu.2]
  · rw [hr] at hxγ ⊢
    exact exists_reaching_loop H hF hx hxL hxγ

/-- **Smooth loops dual to the strips of a page exist.** -/
theorem exists_isPageLoop [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (hn : 0 < n)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {d : ℕ}
    {F : Fin d → ℝ × ℝ → M} (hF : IsStripSystem π T δ F) {Q : ℂ → M} {a : Fin d × Bool → ℝ → ℂ}
    (hQ : IsPageCut (⋃ i, range (L i)) π Q a fun i σ => F i ((σ + 1) / 2, 0)) (i : Fin d) :
    ∃ γ, IsPageLoop π L F i γ := by
  obtain ⟨h1, h2⟩ := hF.mem_page i (1 / 2, 3 / 4) (by norm_num)
  obtain ⟨G, hGc, hGi, hGK, hGb, hG, -⟩ := exists_pageDisc o hn hsm hπ hF hQ (η := 1 / 2)
    (by constructor <;> norm_num) h1 (by
      rintro (h3 | h3)
      · exact h2 h3
      · obtain ⟨k, p, hp, he⟩ := mem_iUnion.1 h3
        obtain ⟨-, rfl⟩ := hF.eq_of_apply_eq (i := k) (j := i)
          ⟨hp.1, le_trans (by norm_num) hp.2.1, hp.2.2.trans (by norm_num)⟩ (by norm_num) he
        norm_num at hp)
  -- the points of the circle that belong to the middles of the sides of the band
  have hz : ∀ s : ℝ, |s| = 1 / 2 → ∃ z ∈ closedBall (0 : ℂ) 1, G z = F i (1 / 2, s) ∧ ‖z‖ = 1 := by
    intro s hs
    have hs1 : s ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by rw [hs]; norm_num)
    obtain ⟨z, hz, he⟩ := hGK.ge ((strip_mem_sdiff_iff hF i (p := (1 / 2, s)) ⟨by norm_num, hs1⟩).2
      hs.ge)
    refine ⟨z, hz, he, (mem_closedBall_zero_iff.1 hz).eq_of_not_lt fun h => ?_⟩
    exact (hGb.le (mem_image_of_mem G (mem_ball_zero_iff.2 h))).2 (Or.inr (mem_iUnion.2
      ⟨i, (1 / 2, s), ⟨by norm_num, abs_le.1 hs.le⟩, he.symm⟩))
  obtain ⟨z₀, hz₀, hG₀, hn₀⟩ := hz (-(1 / 2)) (by norm_num [abs_of_pos])
  obtain ⟨z₁, hz₁, hG₁, hn₁⟩ := hz (1 / 2) (by norm_num [abs_of_pos])
  have hne : z₀ ≠ z₁ := fun h => by
    have h3 := (hF.eq_of_apply_eq (i := i) (j := i) (by norm_num) (by norm_num)
      (hG₀.symm.trans ((congrArg G h).trans hG₁))).2
    norm_num at h3
  obtain ⟨b, c, hb, hc, hm₀, hm₁⟩ := Complex.exists_discMoebius_pair hn₀ hn₁ hne
  -- the disc with these points at `1` and `-1`
  obtain ⟨hb', hc'⟩ := Complex.norm_neg_conj_mul_lt_one hb hc
  set m := Complex.discMoebius (-(conj c * b)) (conj c) with hm
  have hmK := Complex.bijOn_discMoebius_closedBall hb' hc'
  have hmb := Complex.bijOn_discMoebius_ball hb' hc'
  have hmd : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ m z ∧ deriv m z ≠ 0 := fun z hz => by
    have h3 := (Complex.differentiableOn_discMoebius hb' hc').differentiableAt
      (isOpen_ball.mem_nhds hz)
    refine ⟨h3, fun h4 => ?_⟩
    have h5 := ((Complex.differentiableOn_discMoebius hb hc).differentiableAt
      (isOpen_ball.mem_nhds (hmb.mapsTo hz))).hasDerivAt.comp z h3.hasDerivAt
    have h6 : Complex.discMoebius b c ∘ m =ᶠ[𝓝 z] id := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using
        Complex.discMoebius_apply_inv hb hc (mem_ball_zero_iff.1 hw).le
    have h7 := (h5.congr_of_eventuallyEq h6.symm).unique (hasDerivAt_id z)
    rw [h4, mul_zero] at h7
    exact zero_ne_one h7
  obtain ⟨a', h, H, he⟩ := exists_isPageLegs o hsm hπ hF (G := G ∘ m)
    (hGc.comp (Complex.continuousOn_discMoebius hb' hc') hmK.mapsTo)
    (hGi.comp hmK.injOn hmK.mapsTo) (by rw [image_comp, hmK.image_eq, hGK])
    (by rw [image_comp, hmb.image_eq, hGb]) fun z hz => by
      obtain ⟨h3, h4⟩ := hmd z hz
      obtain ⟨h5, h6⟩ := hG (m z) (hmb.mapsTo hz)
      have h7 : ContDiffAt ℝ ∞ m z := (((Complex.differentiableOn_discMoebius hb' hc').contDiffOn
        isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz)).restrict_scalars ℝ
      refine ⟨h5.comp z h7.contMDiffAt, ?_⟩
      have h8 := h3.hasDerivAt.hasFDerivAt.restrictScalars ℝ
      rw [((h5.mdifferentiableAt (by simp)).hasMFDerivAt.comp z h8.hasMFDerivAt).mfderiv]
      refine h6.comp ((injective_iff_map_eq_zero _).2 fun (w : ℂ) hw => ?_)
      exact (mul_eq_zero.1 (show w * deriv m z = 0 from hw)).resolve_right h4
  have ha : ∀ p (z : ℂ), z ∈ closedBall (0 : ℂ) 1 → G (m (a' p)) = G z →
      a' p = Complex.discMoebius b c z := fun p z hz h3 => by
    have h4 := hGi (hmK.mapsTo (mem_closedBall_zero_iff.2 (H.norm_eq p).le)) hz h3
    rw [← h4, Complex.discMoebius_apply_inv hb hc (H.norm_eq p).le]
  refine ⟨_, isPageLoop_of_isPageLegs (i := i) H hF ?_⟩
  rw [ha _ z₁ hz₁ ((he i).2.trans hG₁.symm), ha _ z₀ hz₀ ((he i).1.trans hG₀.symm), hm₀, hm₁]

end RefinedNotions.OpenBookClass
