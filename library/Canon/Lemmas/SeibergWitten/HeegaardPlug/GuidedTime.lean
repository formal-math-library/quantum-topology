/-
A time along the surface of a holomorphic disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeWinding
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GrowthRules
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineFunction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceCover

/-!
# A time along the surface of a disc

Near the surface of a holomorphic disc there is a function on the three-manifold that increases
along the field that follows the disc, at all times and at one rate, except near the short orbit and
the zeros. It is glued from the time in the pages and a function on the lines behind them.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.HasTimes`: there are functions that increase along a
  moving field, near a set.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.hasTimes`: the function for a disc.
-/

open Complex Filter HeegaardFloer Manifold Metric RibbonGraphB Set SymmetricProductSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B}

/-- Near the set `Z` and the short orbit there are functions that increase along the moving field
`G`, at all times and at one rate. Near the orbit and the zeros they may be constant. -/
def AlignedField.HasTimes (N : AlignedField F A H P ν ε δ μ B) (G : ℝ → ExactField o)
    (Z : Set M) : Prop :=
  ∀ O, (∀ j, O ∈ 𝓝 (N.handle j 0)) → ∀ r > 0, ∃ (f : M → ℝ) (C : Set M),
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧ (∀ j, ∀ᶠ y in 𝓝 (N.handle j 0), f y = f (N.handle j 0)) ∧
    IsCompact C ∧ Z ⊆ C ∧ (∀ y, F.winding y = 0 → y ∈ C) ∧
      ∀ x ∈ C, GrowsAt G (O ∪ {y | ‖F.winding y‖ < r}) f x

theorem AlignedField.HasTimes.mono {N : AlignedField F A H P ν ε δ μ B} {G : ℝ → ExactField o}
    {Z Z' : Set M} (h : N.HasTimes G Z) (hZ : Z' ⊆ Z) : N.HasTimes G Z' := fun O hO r hr => by
  obtain ⟨f, C, hf, hf0, hC, hZC, h1⟩ := h O hO r hr
  exact ⟨f, C, hf, hf0, hC, hZ.trans hZC, h1⟩

/-- The zeros of an aligned field lie in the handles. -/
theorem AlignedField.handle_zero_mem_handles (N : AlignedField F A H P ν ε δ μ B)
    (j : Fin g ⊕ Fin g) : N.handle j 0 ∈ F.handles := by
  rw [N.handle_zero j]
  obtain i | i := j
  · exact F.balls_subset i (.inl ((F.lower i).map_source
      (by simp [(F.isFlatZero_lower i).source_eq])))
  · exact F.balls_subset i (.inr ((F.upper i).map_source
      (by simp [(F.isFlatZero_upper i).source_eq])))

theorem spacePoint_zero : spacePoint (((0 : ℝ) : ℂ), 0) = 0 :=
  ofReal_zero ▸ isBoundedLinearMap_spacePoint.toIsLinearMap.map_zero

/-- The short orbit does not meet the axes of the handles. -/
private theorem winding_axis_ne_zero (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g)
    {r : ℝ} (hr : r ∈ Ico 0 B) : F.winding (N.handle j (spacePoint (r, 0))) ≠ 0 := by
  obtain rfl | hr0 := hr.1.eq_or_lt
  · obtain ⟨t, -, h2⟩ := F.winding_handles _ (N.handle_zero_mem_handles j)
    rw [spacePoint_zero, h2]
    exact exp_ne_zero _
  · obtain ⟨t, ht, h1⟩ := N.exists_page_eq_axis j r ⟨hr0, hr.2⟩
    rw [← h1, F.winding_page _ ht]
    exact exp_ne_zero _

/-- The times in the pages and along the lines behind them agree. -/
private theorem eventually_pageTime_eq (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ)
    {j : Fin g ⊕ Fin g} {p : ℂ × ℝ} (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) (hp0 : p.2 ≤ 0)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∀ᶠ y in 𝓝 p, pageTime F r (N.line j y) = zeroSign j * -(1 / 2 - ε + y.2) := by
  filter_upwards [(N.isLineStrip j).isOpen.mem_nhds hp, continuousAt_snd.eventually
    (gt_mem_nhds (show p.2 < μ / 16 by linarith [div_pos hμ (by norm_num : (0 : ℝ) < 16)]))]
    with y hy hy'
  have hδ := (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 ((abs_nonneg _).trans_lt hy.2)
  have h1 := hy.2.trans_le (mul_exp_max_le hδ.le hμ _)
  have h3 : y.2 ∈ Ioo (-δ) (μ / 16) := ⟨hy.1.1, hy'⟩
  rw [pageTime, N.norm_winding_line hμ hy, smoothStep_of_ge (by linarith [pow_pos hr 2])
    (by nlinarith), one_pow, one_mul, N.line_eq_page j y.1 y.2 h1 h3,
    F.page.left_inv (N.page_mem j y.1 y.2 h1 h3)]
  ring

/-- The time in the pages is smooth near them. -/
private theorem eventually_contMDiffAt_pageTime (hT : 6 < T) {r : ℝ} (hr : 0 < r) {t t' : ℝ}
    (ht : 1 < t) (ht' : t' < 2) {x : M} (hx : x ∈ F.slab t t') :
    ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (pageTime F r) y := by
  by_cases h0 : F.winding x = 0
  · filter_upwards [eventually_eventually_nhds.2 (eventually_pageTime_eq_zero hr h0)] with y hy
    exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hy.mono fun z hz => hz.2)
  obtain ⟨p, hp, -, rfl⟩ := F.exists_page_eq hT ht ht' hx h0
  filter_upwards [F.page.open_target.mem_nhds (F.page.map_source hp)] with y hy
  refine ((((contDiff_smoothStep _ _).comp (contDiff_norm_sq ℝ)).pow 2).contMDiff.comp
    F.contMDiff_winding y).mul (ContMDiffAt.sub ?_ contMDiffAt_const)
  exact contMDiffAt_snd.comp y (F.isSmoothChart_page.contMDiffOn_symm.contMDiffAt
    (F.page.open_target.mem_nhds hy))

/-- A function that is zero up to `a`, and the identity from `b` on. -/
private theorem exists_slow_start {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ ψ : ℝ → ℝ,
    ContDiff ℝ ∞ ψ ∧ (∀ x ≤ a, ψ x = 0) ∧ (∀ x, b ≤ x → ψ x = x) ∧ (∀ x, 0 ≤ deriv ψ x) ∧
      (∀ x < a, deriv ψ x = 0) ∧ ∀ x, deriv ψ x = 0 → x ≤ a := by
  set ψ : ℝ → ℝ := fun x => x * smoothStep a b x
  have h0 (x : ℝ) (hx : x ≤ a) : ψ x = 0 := mul_eq_zero_of_right x (smoothStep_of_le hab hx)
  have h1 (x : ℝ) : deriv ψ x = smoothStep a b x + x * deriv (smoothStep a b) x :=
    (((hasDerivAt_id x).mul ((contDiff_smoothStep a b).differentiable (by simp)
      x).hasDerivAt).congr_deriv (by simp)).deriv
  have h2 (x : ℝ) (hx : x < a) : deriv ψ x = 0 := by
    have h2 : ψ =ᶠ[𝓝 x] fun _ => 0 := (gt_mem_nhds hx).mono fun y hy => h0 y (le_of_lt hy)
    rw [h2.deriv_eq, deriv_const]
  have h3 (x : ℝ) (hx : a ≤ x) : smoothStep a b x ≤ deriv ψ x := by
    rw [h1]
    exact le_add_of_nonneg_right (mul_nonneg (ha.le.trans hx) (deriv_smoothStep_nonneg hab x))
  refine ⟨ψ, contDiff_id.mul (contDiff_smoothStep a b), h0, fun x hx => ?_, fun x => ?_, h2,
    fun x hx => not_lt.1 fun h => ?_⟩
  · exact (congrArg (x * ·) (smoothStep_of_ge hab hx)).trans (mul_one x)
  · exact (lt_or_ge x a).elim (fun h => (h2 x h).ge) fun h =>
      (smoothStep_nonneg _ _ _).trans (h3 x h)
  · exact ((Real.smoothTransition.pos_of_pos (div_pos (sub_pos.2 h) (sub_pos.2 hab))).trans_le
      (h3 x h.le)).ne' hx

/-- **A time along the surface of a disc**: there are functions that increase along the moving field
near the surface. -/
theorem AlignedField.IsGuided.hasTimes [CompactSpace M] [T2Space M] {K κ ℓ η : ℝ}
    {q : ℂ → SymmetricProductSpace S g} {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (h : N.IsGuided K κ ℓ η q G ξ V) (hT : 6 < T)
    (hA : IsClosed A) (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) (hℓ : 0 < ℓ) (hμ : 0 < μ)
    (hκ : 0 < κ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 2)) (hB : H.radius (d + 1) + 1 ≤ B) :
    N.HasTimes G {y | ∃ t, (t, y) ∈ N.surface q ξ} := by
  intro O hO r hr
  have hB1 : H.radius 1 < B := by
    linarith [H.strictMono_radius.monotone (show (1 : ℝ) ≤ d + 1 by linarith)]
  have hB0 : H.radius 0 < B := (H.strictMono_radius one_pos).trans hB1
  have hR : H.radius (1 / 2) < B := (H.strictMono_radius (by norm_num)).trans hB1
  have hRr {r : ℝ} (hr : r ∈ Icc 0 (H.radius (1 / 2))) : |r| < B := by
    rw [abs_of_nonneg hr.1]
    exact hr.2.trans_lt hR
  -- three compact sets
  obtain ⟨ρ, hρ, hD', hS⟩ := h.exists_mem_of_mem_surface hμ hℓ hκ hd hε hB1
  have hD (j : Fin g ⊕ Fin g) : N.nearLines η ρ j ⊆ lineDomain δ μ (-δ) (N.delay j) :=
    fun p hp => (hD' j p hp).1
  obtain ⟨t₁, t₂, ht₁, ht₂, ht, hSt⟩ : ∃ t₁ t₂, 1 + ε < t₁ ∧ t₂ < 2 - ε ∧ 3 / 2 ∈ Icc t₁ t₂ ∧
      F.slab (1 + ε + ρ) (2 - ε - ρ) ⊆ F.slab t₁ t₂ :=
    ⟨min (1 + ε + ρ) (3 / 2), max (2 - ε - ρ) (3 / 2), lt_min (by linarith) (by linarith [hε.2]),
      max_lt (by linarith) (by linarith [hε.2]), ⟨min_le_right _ _, le_max_right _ _⟩,
      biUnion_subset_biUnion_left (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))⟩
  set C₀ := F.slab t₁ t₂
  set C₁ := ⋃ j, N.line j '' N.nearLines η ρ j
  set C₂ := ⋃ j, (fun r : ℝ => N.handle j (spacePoint (r, 0))) '' Icc 0 (H.radius (1 / 2))
  have h0 : IsCompact C₀ := F.isCompact_slab _ _
  have h1 : IsCompact C₁ := isCompact_iUnion fun j => (N.isLineStrip j).isCompact_image
    H.period_ne_zero (continuous_const.mul ((contDiff_neckHeight H.contDiff_stretch).continuous.comp
      (continuous_id.max continuous_const))) (hD j)
  have h2 : IsCompact C₂ := N.isCompact_axes hR
  have h3 (x : M) (hx : x ∈ C₀) (h0 : F.winding x ≠ 0) : x ∉ A := by
    obtain ⟨p, hp, hp2, rfl⟩ := F.exists_page_eq hT (by linarith [hε.1]) (by linarith [hε.1]) hx h0
    exact (hF p hp ⟨ht₁.trans_le hp2.1, hp2.2.trans_lt ht₂⟩).1
  -- the function
  set r' := min r 1
  have hr' : 0 < r' := lt_min hr one_pos
  obtain ⟨s₀, hs₀, hsO⟩ : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, |s| < s₀ → ∀ j,
      O ∈ 𝓝 (N.handle j (spacePoint (s, 0))) := by
    have h4 (j : Fin g ⊕ Fin g) : ∀ᶠ s : ℝ in 𝓝 0, O ∈ 𝓝 (N.handle j (spacePoint (s, 0))) :=
      (N.continuousAt_axis j (hRr (left_mem_Icc.2 (H.radius_pos (by norm_num)).le))).eventually
        (eventually_mem_nhds_iff.2 (by simpa only [spacePoint_zero] using hO j))
    obtain ⟨s₀, hs₀, h5⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 h4)
    exact ⟨s₀, hs₀, fun s hs => h5 (by simpa using hs)⟩
  have hH0 := H.radius_pos le_rfl
  obtain ⟨ψ, hψ, hψ0, hψH, hψ1, hψ2, hψ3⟩ := exists_slow_start (a := (min s₀ (H.radius 0) / 2) ^ 2)
    (b := H.radius 0 ^ 2) (by positivity) (by
      refine pow_lt_pow_left₀ ?_ (by positivity) two_ne_zero
      linarith [min_le_right s₀ (H.radius 0)])
  obtain ⟨f₁, k, C, hf₁, hk, hkl, hka⟩ := N.exists_contMDiff_lines hμ hd hB1 hD h1.isClosed hψ hψH
    (1 / 2 - ε)
  obtain ⟨f, hf, hf1, hf2⟩ := exists_contMDiff_eventuallyEq_of_inter (I := 𝓡 3) h0.isClosed
    (h1.union h2).isClosed (f := pageTime F r') (g := f₁) (fun x hx =>
      eventually_contMDiffAt_pageTime hT hr' (by linarith [hε.1]) (by linarith [hε.1]) hx)
    (fun x _ => .of_forall hf₁) (fun x hx hx' => by
      obtain hx' | hx' := hx'
      · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx'
        have h5 := hD j hp
        have h6 : p.2 ≤ 0 := not_lt.1 fun h6 => h3 _ hx
          (norm_ne_zero_iff.1 ((N.norm_winding_line hμ h5).trans_ne one_ne_zero))
            (N.line_mem j p h5 h6)
        have h7 : -zeroSign j ≠ 0 := by obtain h7 | h7 := zeroSign_eq j <;> simp [h7]
        rw [EventuallyEq, ← ((N.isLineStrip j).isLocalDiffeomorphAt h7 h5).map_nhds_eq',
          eventually_map]
        filter_upwards [eventually_pageTime_eq N hμ h5 h6 hr' (min_le_right r 1), hkl j p hp,
          continuousAt_snd.eventually (gt_mem_nhds (show p.2 < μ / 16 by linarith))] with y h7 h8 h9
        rw [h7, h8, (hk j).2.2 _ (le_of_lt h9)]
      · obtain ⟨j, r, hr, rfl⟩ := mem_iUnion.1 hx'
        exact absurd (N.handle_subset j ((N.handle j).map_source (N.axis_mem_source j (hRr hr))))
          (h3 _ hx (winding_axis_ne_zero N j ⟨hr.1, hr.2.trans_lt hR⟩)))
  have h4 (x : M) (hx : x ∈ C₀ ∪ (C₁ ∪ C₂)) : GrowsAt G (O ∪ {y | ‖F.winding y‖ < r'}) f x := by
    obtain hx | hx | hx := hx
    · exact growsAt_page h hT hA hF hμ hε.1.le hB0 hf hr' ht₁ ht₂ hx (hf1 x hx) fun y hy => .inr hy
    · have h5 := hf2 x (.inl hx)
      obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
      refine growsAt_line h hμ hf (hk j).1 (hD j hp) ((hk j).2.1 _ (hD j hp).1.2) (hD' j p hp).2 ?_
      filter_upwards [((N.isLineStrip j).contMDiffAt p (hD j hp)).continuousAt.eventually h5,
        hkl j p hp] with y h6 h7 using h6.trans h7
    · have h5 := hf2 x (.inr hx)
      obtain ⟨j, r, hr, rfl⟩ := mem_iUnion.1 hx
      have h6 := N.axis_mem_source j (hRr hr)
      refine growsAt_axis (C := C j) h.frame_eq hμ (zeroSign_eq j) (N.isScaled j) hr.1
        ((N.isScaled j).source_eq ▸ h6) ?_ hψ hψ1 ((gt_mem_nhds (by positivity)).mono hψ2) ?_ hf ?_
      · obtain h7 | h7 := le_or_gt r (H.radius 0)
        · exact h.eventually_field_eq_axis hμ hB0 j ⟨hr.1, h7⟩
        obtain ⟨t, ht, h8, h9⟩ := N.exists_line_eq_axis (h.abs_im_edge_lt hμ hd j 0).1 hμ hd hB1 j
          ⟨h7, hr.2⟩
        exact h9 ▸ h.eventually_field_eq_line hμ h8 fun h10 => by linarith [ht.1, h10.2]
      · refine fun h7 => mem_of_superset (hsO r ?_ j) subset_union_left
        refine (abs_lt_of_sq_lt_sq ((hψ3 _ h7).trans_lt (pow_lt_pow_left₀ ?_ (by positivity)
          two_ne_zero)) hs₀.le)
        linarith [min_le_left s₀ (H.radius 0)]
      · filter_upwards [((N.handle j).continuousAt h6).eventually h5, hka j r hr] with y h7 h8
          using h7.trans h8
  refine ⟨f, _, hf, fun j => ?_, h0.union (h1.union h2), fun y ⟨t, hp⟩ => ?_, fun y hy => .inl ?_,
    fun x hx => (h4 x hx).mono (union_subset_union_right _ fun y hy =>
      lt_of_lt_of_le hy (min_le_left r 1))⟩
  · have h6 : (0 : ℝ) ∈ Icc 0 (H.radius (1 / 2)) := ⟨le_rfl, (H.radius_pos (by norm_num)).le⟩
    have h7 := N.axis_mem_source j (hRr h6)
    have h8 := hka j 0 h6
    have h9 := hf2 _ (.inr (mem_iUnion.2 ⟨j, 0, h6, rfl⟩))
    simp only [spacePoint_zero] at h7 h8 h9
    have h10 : ∀ᶠ p : EuclideanSpace ℝ (Fin 3) in 𝓝 0,
        p 0 ^ 2 + p 1 ^ 2 < (min s₀ (H.radius 0) / 2) ^ 2 :=
      ((by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0 ^ 2 + p 1 ^ 2).tendsto' 0 0
        (by simp)).eventually (gt_mem_nhds (by positivity))
    have h11 : ∀ᶠ p in 𝓝 0, f (N.handle j p) = zeroSign j * (0 - C j) := by
      filter_upwards [((N.handle j).continuousAt h7).eventually h9, h8, h10] with p h9 h8 h10
      rw [h9, h8, hψ0 _ (le_of_lt h10)]
    exact ((N.handle j).eventually_nhds _ h7).2
      (h11.mono fun p hp => hp.trans h11.self_of_nhds.symm)
  · obtain h6 | ⟨j, p', hp', h6⟩ | ⟨j, r, hr, h6⟩ := hS _ hp
    · exact .inl (hSt h6)
    · exact .inr (.inl (mem_iUnion.2 ⟨j, p', hp', h6⟩))
    · exact .inr (.inr (mem_iUnion.2 ⟨j, r, hr, h6⟩))
  · exact mem_biUnion ht ⟨0, le_rfl, by simp [hy]⟩

end SeibergWitten.HeegaardPlug
