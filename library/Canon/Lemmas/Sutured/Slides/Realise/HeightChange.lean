/-
New heights for the saddles below the middle level of a height flow.
-/
import Canon.Lemmas.FloerAnalysis.BP.PlaneSeparable
import Canon.Lemmas.Sutured.Slides.Realise.SaddleBand
import Canon.Lemmas.Sutured.Slides.SideRetraction
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Saddles at prescribed heights

When the circles of the saddles below the middle level are disjoint, the saddles can be given any
heights between the bottom and the level without changing the flow.  Along the orbits that cross
the level near the circle of a saddle, and along those that run into it, the height is composed
with an increasing map of the line; elsewhere it stays.  So where the height changes the orbits
nearby cross the level in any given open set around the circles, if they cross it.

## Main results

* `Sutured.Slides.IsSideFlow.eventually_crossing_mem`: where the orbits nearby cross the level.
* `Sutured.Slides.IsSideFlow.exists_height`: the height.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.Slides.IsSideFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
  {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}
  {S : Type*} [TopologicalSpace S] {d : ℕ} {ι : S → M} {c : Fin d → Circle → S} {a : Fin d → M}

omit [T2Space M] [CompactSpace M] in
/-- Different circles belong to different saddles. -/
theorem injective_zero (H : IsSideFlow ι c a v g Θ) : Injective a := fun i j hij => by
  by_contra hne
  have h1 : ι '' range (c i) = ι '' range (c j) := by rw [H.image_range i, H.image_range j, hij]
  obtain ⟨_, ⟨z', rfl⟩, hz'⟩ := h1.subset (mem_image_of_mem ι (mem_range_self (1 : Circle)))
  exact disjoint_left.1 (H.disjoint hne) ⟨1, (H.isEmbedding.injective hz').symm⟩ ⟨z', rfl⟩

/-- A point below the level whose orbit never gets there runs into one of the saddles. -/
theorem exists_tendsto_atTop (H : IsSideFlow ι c a v g Θ) {q : M} (h1 : -1 < g q) (h2 : g q ≤ 0)
    (hno : ¬∃ t, g (Θ t q) = 0) : ∃ i, Tendsto (fun t => Θ t q) atTop (𝓝 (a i)) := by
  have h := H.flow
  by_cases hv : v q = 0
  · obtain ⟨i, rfl⟩ := H.mem_range q hv h1 h2
    exact ⟨i, by simp [h.flow_of_eq_zero hv]⟩
  have hfin : {p | -v p = 0 ∧ -g p ∈ Icc 0 (-g q)}.Finite := (finite_range a).subset fun p hp =>
    H.mem_range p (neg_eq_zero.1 hp.1) (by linarith [hp.2.2]) (by linarith [hp.2.1])
  rcases h.neg.exists_time_or_tendsto_atBot (c := 0) (neg_ne_zero.2 hv) (by linarith) hfin with
    ⟨t, ht⟩ | ⟨p, hp, hpg, hlim⟩
  · exact absurd ⟨-t, neg_eq_zero.1 ht⟩ hno
  · obtain ⟨i, rfl⟩ := H.mem_range p (neg_eq_zero.1 hp) (by linarith [hpg.2]) (by linarith [hpg.1])
    exact ⟨i, by simpa [comp_def] using hlim.comp tendsto_neg_atTop_atBot⟩

/-- Near an orbit that runs into a saddle the orbits run into it too or cross the level near its
circle. -/
theorem eventually_tendsto_or_levelPoint_mem (H : IsSideFlow ι c a v g Θ) {i : Fin d}
    (hsad : ∃ k Φ, IsSaddleChart v (a i) k Φ) {y₀ : M}
    (hy₀ : Tendsto (fun t => Θ t y₀) atTop (𝓝 (a i))) {O : Set M} (hO : IsOpen O)
    (hiO : ι '' range (c i) ⊆ O) :
    ∀ᶠ y in 𝓝 y₀, Tendsto (fun t => Θ t y) atTop (𝓝 (a i)) ∨
      (∃ t, g (Θ t y) = 0) ∧ levelPoint g Θ 0 y ∈ O := by
  have h := H.flow
  obtain ⟨k, Φ, hΦ⟩ := hsad
  obtain ⟨ρ, η, hB, -⟩ := hΦ.exists_isSaddleBand h (H.height_neg i)
    ((isCompact_range (H.isEmbedding_circle i).continuous).image H.isEmbedding.continuous)
    ((range_nonempty (c i)).image ι) (H.image_range i) (U := univ) univ_mem
  -- a width of the band inside `O`
  have hev : ∀ z ∈ (univ : Set Circle), ∀ᶠ x : ℝ × Circle in 𝓝 ((0 : ℝ), z),
      bandHit Φ g Θ k ρ (x.2, x.1) ∈ O := fun z _ => by
    have hσ : |((z, (0 : ℝ)) : Circle × ℝ).2| < 2 * ρ := by
      simpa using mul_pos two_pos hB.radius_pos
    have hc := (hΦ.exists_leftInverse_bandHit h hB.radius_pos hB.mem_target hσ
      (hB.exists_time z 0 (by simpa using hB.pos.le))).1.continuousAt
    refine (hc.comp (f := fun x : ℝ × Circle => (x.2, x.1)) (x := ((0 : ℝ), z))
      continuous_swap.continuousAt).preimage_mem_nhds (hO.mem_nhds (hiO ?_))
    rw [H.image_range i, ← hΦ.range_bandHit_core h hB]
    exact mem_range_self z
  obtain ⟨ε, hε, hεO⟩ := Metric.eventually_nhds_iff.1
    (isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun (σ : ℝ) (z : Circle) => bandHit Φ g Θ k ρ (z, σ) ∈ O) hev)
  obtain ⟨W, hW, hWo, hpW⟩ := eventually_nhds_iff.1 (hΦ.eventually_hit h hB (half_pos hε))
  obtain ⟨T, hT⟩ := (hy₀.eventually (hWo.mem_nhds hpW)).exists
  filter_upwards [((h.continuous_time T).tendsto y₀).eventually (hWo.mem_nhds hT)] with y hy
  rcases hW _ hy with hlim | ⟨⟨t, ht⟩, q, hq, hqy⟩
  · refine Or.inl ?_
    simpa [comp_def, ← h.map_add] using
      hlim.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)
  · refine Or.inr ⟨⟨t + T, by rw [h.map_add]; exact ht⟩, ?_⟩
    have hmem : levelPoint g Θ 0 (Θ T y) ∈ O := by
      rw [hqy]
      exact hεO (show dist q.2 0 < ε by rw [Real.dist_0_eq_abs]; linarith) q.1 (mem_univ _)
    by_cases hv : v y = 0
    · rwa [h.flow_of_eq_zero hv T] at hmem
    · rwa [h.levelPoint_flow hv ⟨t + T, by rw [h.map_add]; exact ht⟩ T] at hmem

/-- If the orbit of a point below the level crosses it only in an open set that contains the
circles, so do the orbits near it. -/
theorem eventually_crossing_mem (H : IsSideFlow ι c a v g Θ) {O : Set M} (hO : IsOpen O)
    (hcO : ∀ i, ι '' range (c i) ⊆ O) {q : M} (hq : q ∈ (𝓡∂ 3).interior M) (hq0 : g q < 0)
    (hqO : ∀ t, g (Θ t q) = 0 → Θ t q ∈ O) :
    ∀ᶠ y in 𝓝 q, ∀ t, g (Θ t y) = 0 → Θ t y ∈ O := by
  have h := H.flow
  have hopen : IsOpen ((𝓡∂ 3).interior M ∩ {y | g y < 0}) :=
    (Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).inter
      (isOpen_lt h.contMDiff_height.continuous continuous_const)
  have hev : ∀ᶠ y in 𝓝 q, (∃ t, g (Θ t y) = 0) → levelPoint g Θ 0 y ∈ O := by
    by_cases hex : ∃ t, g (Θ t q) = 0
    · have hv : v q ≠ 0 := fun h0 => by
        obtain ⟨t, ht⟩ := hex
        rw [h.flow_of_eq_zero h0] at ht
        exact hq0.ne ht
      exact ((h.continuousAt_flow_levelTime hv hex).eventually
        (hO.mem_nhds (hqO _ (IsHeightFlow.height_levelPoint hex)))).mono fun _ hy _ => hy
    · have hS : {y | y ∈ (𝓡∂ 3).interior M ∧ g y ≤ 0} ∈ 𝓝 q :=
        mem_of_superset (hopen.mem_nhds ⟨hq, hq0⟩) fun y hy => ⟨hy.1, hy.2.le⟩
      have h1 := H.eventually_levelPoint_mem hq hex hO hcO
      rwa [nhdsWithin_eq_nhds.2 hS] at h1
  filter_upwards [hev, hopen.mem_nhds ⟨hq, hq0⟩] with y hy hy0 t ht
  have hv : v y ≠ 0 := fun h0 => by
    rw [h.flow_of_eq_zero h0] at ht
    exact hy0.2.ne ht
  have h1 := hy ⟨t, ht⟩
  rwa [levelPoint, h.levelTime_eq hv ht] at h1

/-- **Heights of the saddles.**  The flow has a height with the same middle level in which the
saddles below it have any given heights between `lo` and `hi`, and which differs from the old one
only on a compact part of the interior between these two heights, near which the orbits cross the
level only in the given open set about the circles. -/
theorem exists_height (H : IsSideFlow ι c a v g Θ)
    (hsad : ∀ i, ∃ k Φ, IsSaddleChart v (a i) k Φ) {lo hi : ℝ} (hlo : -1 < lo) (hhi : hi < 0)
    (ha : ∀ i, g (a i) ∈ Ioo lo hi) (T : Fin d → ℝ) (hT : ∀ i, T i ∈ Ioo lo hi)
    {W : Set M} (hW : IsOpen W) (hcW : ∀ i, ι '' range (c i) ⊆ W) :
    ∃ (g' : M → ℝ) (K : Set M), IsHeightFlow v g' Θ ∧ (∀ i, g' (a i) = T i) ∧ IsCompact K ∧
      K ⊆ {q | q ∈ (𝓡∂ 3).interior M ∧ g q ∈ Icc lo hi} ∧ (∀ q ∉ K, g' q = g q) ∧
      (∀ q, g' q = g q ∨ g q ∈ Ioo lo hi ∧ g' q ∈ Ioo lo hi) ∧
      ∀ q ∈ K, ∀ᶠ y in 𝓝 q, ∀ s, g (Θ s y) = 0 → Θ s y ∈ W := by
  classical
  have h := H.flow
  have hgc := h.contMDiff_height.continuous
  -- the maps of the line
  have hσex : ∀ i, ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ s, 0 < deriv σ s) ∧ σ (g (a i)) = T i ∧
      ∀ s ∉ Ioo lo hi, σ s = s := fun i => by
    obtain ⟨σ, h1, h2, h3, h4⟩ := FloerAnalysis.BP.exists_increasing_fix (lo := lo) (hi := hi)
      (a := g (a i)) (b := g (a i)) (m := 1) (d := T i - g (a i)) one_pos le_rfl (ha i).1 (ha i).2
      (by linarith [(hT i).1]) (by linarith [(hT i).2])
    exact ⟨σ, h1, h2, by rw [h3 _ (left_mem_Icc.2 le_rfl)]; ring, h4⟩
  choose σ hσs hσd hσT hσfix using hσex
  -- cut-off functions of the circles
  set C : Fin d → Set M := fun i => ι '' range (c i)
  have hCc : ∀ i, IsCompact (C i) := fun i =>
    (isCompact_range (H.isEmbedding_circle i).continuous).image H.isEmbedding.continuous
  have hCint : ∀ i, C i ⊆ (𝓡∂ 3).interior M := fun i q hq => ((H.image_range i).subset hq).1
  have hCd : Pairwise fun i j => Disjoint (C i) (C j) := fun i j hij =>
    (disjoint_image_iff H.isEmbedding.injective).2 (H.disjoint hij)
  obtain ⟨V, hVo, hCV, hVint, hVW, hVd⟩ : ∃ V : Fin d → Set M, (∀ i, IsOpen (V i)) ∧
      (∀ i, C i ⊆ V i) ∧ (∀ i, V i ⊆ (𝓡∂ 3).interior M) ∧ (∀ i, V i ⊆ W) ∧
      Pairwise fun i j => Disjoint (V i) (V j) := by
    have hsep : ∀ i, ∃ A B : Set M, IsOpen A ∧ IsOpen B ∧ C i ⊆ A ∧
        (⋃ j ∈ ({i}ᶜ : Set (Fin d)), C j) ⊆ B ∧ Disjoint A B := fun i =>
      SeparatedNhds.of_isCompact_isCompact (hCc i)
        ((toFinite _).isCompact_biUnion fun j _ => hCc j)
        (disjoint_iUnion₂_right.2 fun j hj => hCd (Ne.symm hj : i ≠ j))
    choose A B hA hB hCA hCB hAB using hsep
    refine ⟨fun i => A i ∩ (⋂ j ∈ ({i}ᶜ : Set (Fin d)), B j) ∩ ((𝓡∂ 3).interior M ∩ W),
      fun i => ((hA i).inter ((toFinite _).isOpen_biInter fun j _ => hB j)).inter
        ((Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).inter hW),
      fun i => subset_inter (subset_inter (hCA i) (subset_iInter₂ fun j hj =>
        (subset_iUnion₂_of_subset (s := C i) i (fun e => hj (e.symm : j = i))
          subset_rfl).trans (hCB j)))
        (subset_inter (hCint i) (hcW i)),
      fun i => inter_subset_right.trans inter_subset_left,
      fun i => inter_subset_right.trans inter_subset_right, fun i j hij => ?_⟩
    exact (hAB i).mono (fun q hq => hq.1.1) fun q hq =>
      mem_iInter₂.1 hq.1.2 i (show i ≠ j from hij)
  have hθex : ∀ i, ∃ (θ : M → ℝ) (t : Set M) (O : Set M), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ θ ∧
      IsCompact t ∧ t ⊆ V i ∧ (∀ q ∉ t, θ q = 0) ∧ (∀ q, θ q ∈ Icc 0 1) ∧
      IsOpen O ∧ C i ⊆ O ∧ O ⊆ V i ∧ ∀ q ∈ O, θ q = 1 := fun i => by
    obtain ⟨t, ht, hCt, htV⟩ := exists_compact_between (hCc i) (hVo i) (hCV i)
    obtain ⟨θ, hθ1, hθ0, hθI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞))
      (𝓡∂ 3) (hCc i).isClosed hCt
    obtain ⟨O, hO, hCO, hO1⟩ := eventually_nhdsSet_iff_exists.1 hθ1
    exact ⟨θ, t, O ∩ V i, θ.contMDiff, ht, htV, hθ0, hθI, hO.inter (hVo i),
      subset_inter hCO (hCV i), inter_subset_right, fun q hq => hO1 q hq.1⟩
  choose θ t O hθs htc htV hθ0 hθI hOo hCO hOV hO1 using hθex
  have hθd : ∀ {i j q}, θ i q ≠ 0 → θ j q ≠ 0 → i = j := fun {i j q} hi hj => by
    by_contra hij
    exact disjoint_left.1 (hVd hij) (htV i (not_not.1 fun hn => hi (hθ0 i q hn)))
      (htV j (not_not.1 fun hn => hj (hθ0 j q hn)))
  -- the weights, constant along the orbits
  let α : Fin d → M → ℝ := fun i y => if ∃ s, g (Θ s y) = 0 then θ i (levelPoint g Θ 0 y)
    else if Tendsto (fun s => Θ s y) atTop (𝓝 (a i)) then 1 else 0
  have hαI : ∀ i y, α i y ∈ Icc (0 : ℝ) 1 := fun i y => by
    simp only [α]
    split_ifs
    exacts [hθI _ _, by norm_num, by norm_num]
  have hαone : ∀ {i j y}, α i y ≠ 0 → α j y ≠ 0 → i = j := fun {i j y} hi hj => by
    simp only [α] at hi hj
    split_ifs at hi hj with h1 h2 h3
    · exact hθd hi hj
    · exact H.injective_zero (tendsto_nhds_unique h2 h3)
    all_goals first | exact absurd rfl hi | exact absurd rfl hj
  have hαflow : ∀ i y s, α i (Θ s y) = α i y := fun i y s => by
    have hiff : (∃ r, g (Θ r (Θ s y)) = 0) ↔ ∃ r, g (Θ r y) = 0 :=
      ⟨fun ⟨r, hr⟩ => ⟨r + s, by rwa [h.map_add]⟩,
        fun ⟨r, hr⟩ => ⟨r - s, by rwa [← h.map_add, sub_add_cancel]⟩⟩
    by_cases hv : v y = 0
    · rw [h.flow_of_eq_zero hv]
    by_cases hy : ∃ r, g (Θ r y) = 0
    · simp only [α, if_pos hy, if_pos (hiff.2 hy), h.levelPoint_flow hv hy]
    · simp only [α, if_neg hy, if_neg (fun h' => hy (hiff.1 h'))]
      refine if_congr ⟨fun hl => ?_, fun hl => ?_⟩ rfl rfl
      · simpa [comp_def, ← h.map_add] using
          hl.comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id)
      · simpa [comp_def, ← h.map_add] using
          hl.comp (tendsto_atTop_add_const_right atTop s tendsto_id)
  let F : M → ℝ → ℝ := fun y s => s + ∑ i, α i y * (σ i s - s)
  set g' : M → ℝ := fun y => F y (g y) with hg'
  have hFd : ∀ y s, ∃ b > 0, HasDerivAt (F y) b s := fun y s => by
    refine ⟨1 + ∑ i, α i y * (deriv (σ i) s - 1), ?_, (hasDerivAt_id' s).fun_add
      (HasDerivAt.fun_sum fun i _ => ((((hσs i).differentiable (by simp) s).hasDerivAt).fun_sub
        (hasDerivAt_id' s)).const_mul _)⟩
    by_cases hex : ∃ i, α i y ≠ 0
    · obtain ⟨i, hi⟩ := hex
      rw [Finset.sum_eq_single i (fun j _ hj => by
        rw [show α j y = 0 from not_not.1 fun hn => hj (hαone hn hi), zero_mul]) (by simp)]
      have h2 := hσd i s
      rcases (hαI i y).2.eq_or_lt with h4 | h4
      · rw [h4]; linarith
      · nlinarith [mul_nonneg (hαI i y).1 h2.le]
    · push Not at hex
      simp [hex]
  have hFm : ∀ y, StrictMono (F y) := fun y => strictMono_of_deriv_pos fun s => by
    obtain ⟨b, hb, hd⟩ := hFd y s
    rwa [hd.deriv]
  have hFfix : ∀ y s, s ∉ Ioo lo hi → F y s = s := fun y s hs => by
    simp [F, fun i => hσfix i s hs]
  have hcases : ∀ q, g' q = g q ∨ g q ∈ Ioo lo hi ∧ g' q ∈ Ioo lo hi := fun q => by
    by_cases hq : g q ∈ Ioo lo hi
    · refine Or.inr ⟨hq, ?_⟩
      constructor
      · simpa [hg', hFfix q lo (by simp)] using hFm q hq.1
      · simpa [hg', hFfix q hi (by simp)] using hFm q hq.2
    · exact Or.inl (hFfix q _ hq)
  have hloc0 : ∀ y₀, g y₀ ∉ Icc lo hi → g' =ᶠ[𝓝 y₀] g := fun y₀ hy₀ =>
    ((isClosed_Icc.isOpen_compl.preimage hgc).mem_nhds hy₀ : g ⁻¹' (Icc lo hi)ᶜ ∈ 𝓝 y₀)
      |> eventually_of_mem <| fun y hy => hFfix y _ fun hy' => hy (Ioo_subset_Icc_self hy')
  have hne : ∀ q, g q = 0 → v q ≠ 0 := fun q hq h0 => by
    obtain ⟨i, rfl⟩ := H.mem_range q h0 (by rw [hq]; norm_num) hq.le
    exact (H.height_neg i).ne hq
  have heq : ∀ y, (∃ s, g (Θ s y) = 0) → (∀ i, levelPoint g Θ 0 y ∉ t i) → g' y = g y := by
    intro y hy hy'
    show F y (g y) = g y
    simp only [F, add_eq_left]
    exact Finset.sum_eq_zero fun i _ => by
      simp only [α, if_pos hy]
      rw [show θ i (levelPoint g Θ 0 y) = 0 from hθ0 i _ (hy' i), zero_mul]
  -- near a point of the slab outside the interior nothing changes
  have hbd : ∀ y₀, g y₀ ∈ Icc lo hi → y₀ ∉ (𝓡∂ 3).interior M → g' =ᶠ[𝓝 y₀] g := by
    intro y₀ hy₀ hbd
    have hex : ∃ s, g (Θ s y₀) = 0 := by
      by_contra hno
      obtain ⟨i, hlim⟩ := H.exists_tendsto_atTop (hlo.trans_le hy₀.1) (by linarith [hy₀.2]) hno
      obtain ⟨s, hs⟩ := (hlim.eventually
        ((Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).mem_nhds (H.mem_interior i))).exists
      exact hbd ((h.mem_interior_iff s y₀).1 hs)
    have hv : v y₀ ≠ 0 := fun h0 => by
      obtain ⟨i, rfl⟩ := H.mem_range y₀ h0 (hlo.trans_le hy₀.1) (by linarith [hy₀.2])
      exact hbd (H.mem_interior i)
    have hout : ∀ i, levelPoint g Θ 0 y₀ ∉ t i := fun i hi' =>
      hbd ((h.mem_interior_iff _ y₀).1 (hVint i (htV i hi')))
    filter_upwards [h.eventually_levelTime_mem hv hex one_pos, eventually_all.2 fun i =>
      (h.continuousAt_flow_levelTime hv hex).eventually ((htc i).isClosed.isOpen_compl.mem_nhds
        (hout i))] with y hy hy'
    exact heq y hy.1 hy'
  have hsm : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g' := fun y₀ => by
    have hgs := h.contMDiff_height y₀
    by_cases hy₀ : g y₀ ∈ Icc lo hi
    swap
    · exact hgs.congr_of_eventuallyEq (hloc0 y₀ hy₀)
    by_cases hint : y₀ ∈ (𝓡∂ 3).interior M
    swap
    · exact hgs.congr_of_eventuallyEq (hbd y₀ hy₀ hint)
    by_cases hex : ∃ s, g (Θ s y₀) = 0
    · have hv : v y₀ ≠ 0 := fun h0 => by
        obtain ⟨s, hs⟩ := hex
        rw [h.flow_of_eq_zero h0] at hs
        exact hne y₀ hs h0
      have hG : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
          (fun y => g y + ∑ i, θ i (levelPoint g Θ 0 y) * (σ i (g y) - g y)) y₀ :=
        hgs.add (ContMDiffAt.sum fun i _ =>
          ((hθs i).contMDiffAt.comp y₀ (h.contMDiffAt_flow_levelTime hint hv hex)).mul
            (((hσs i).contMDiff.contMDiffAt.comp y₀ hgs).sub hgs))
      refine hG.congr_of_eventuallyEq ?_
      filter_upwards [h.eventually_levelTime_mem hv hex one_pos] with y hy
      simp only [hg', F, α, if_pos hy.1]
    · obtain ⟨i, hlim⟩ := H.exists_tendsto_atTop (hlo.trans_le hy₀.1) (by linarith [hy₀.2]) hex
      refine (((hσs i).contMDiff.contMDiffAt).comp y₀ hgs).congr_of_eventuallyEq ?_
      filter_upwards [H.eventually_tendsto_or_levelPoint_mem (hsad i) hlim (hOo i) (hCO i)]
        with y hy
      have hαi : α i y = 1 := by
        rcases hy with hy | ⟨hy, hyO⟩
        · have hno : ¬∃ s, g (Θ s y) = 0 := fun ⟨s, hs⟩ => by
            have h1 : g (Θ s y) ≤ g (a i) :=
              (h.monotone_height y).ge_of_tendsto ((hgc.tendsto _).comp hy) s
            linarith [H.height_neg i]
          simp only [α, if_neg hno, if_pos hy]
        · simp only [α, if_pos hy]
          exact hO1 i _ hyO
      show F y (g y) = σ i (g y)
      simp only [F]
      rw [Finset.sum_eq_single i (fun j _ hj => by
        rw [show α j y = 0 from not_not.1 fun hn =>
          hj (hαone hn (hαi ▸ one_ne_zero)), zero_mul]) (by simp), hαi]
      ring
  have hKsub : closure {q | g' q ≠ g q} ⊆ {q | q ∈ (𝓡∂ 3).interior M ∧ g q ∈ Icc lo hi} := by
    intro q hq
    by_contra hnot
    have hev : g' =ᶠ[𝓝 q] g := by
      by_cases hI : g q ∈ Icc lo hi
      · exact hbd q hI fun hi' => hnot ⟨hi', hI⟩
      · exact hloc0 q hI
    obtain ⟨y, hy, hyne⟩ := mem_closure_iff_nhds.1 hq _ hev
    exact hyne hy
  refine ⟨g', closure {q | g' q ≠ g q}, ?_, fun i => ?_, isClosed_closure.isCompact,
    fun q hq => ?_, fun q hq => not_not.1 fun hn => hq (subset_closure hn), hcases, fun q hq => ?_⟩
  · refine ⟨h.contMDiff_field, hsm, h.continuous_flow, h.map_zero, h.map_add, h.isMIntegralCurve,
      fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
    · rcases hcases q with he | ⟨-, he⟩
      · exact h.field_eq_zero q (he ▸ hq)
      · exact absurd hq (not_le.2 (abs_lt.2 ⟨by linarith [he.1], by linarith [he.2]⟩))
    · obtain ⟨b, hb, hd⟩ := hFd q (g q)
      have h1 : HasDerivAt (fun s => g' (Θ s q))
          (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g' (Θ 0 q) (v (Θ 0 q))) 0 :=
        Manifold.hasDerivAt_comp_of_hasMFDerivAt
          ((hsm (Θ 0 q)).mdifferentiableAt (by simp)) (h.isMIntegralCurve q 0)
      have h2 : HasDerivAt (fun s => g' (Θ s q))
          (b * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (Θ 0 q) (v (Θ 0 q)))) 0 := by
        refine ((show HasDerivAt (F q) b (g (Θ 0 q)) by rwa [h.map_zero]).comp 0
          (h.hasDerivAt_height q 0)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        simp only [hg', F, comp_apply, hαflow]
      have key : ∀ x, Θ 0 q = x →
          0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g' x (v x)) := by
        rintro x rfl
        rw [h1.unique h2]
        exact mul_pos hb (h.mfderiv_pos _ (h.field_flow_ne_zero hq 0))
      exact key q (h.map_zero q)
    · rcases hcases q with he | ⟨-, he⟩
      · rw [he]; exact h.abs_lt_one q hq
      · exact abs_lt.2 ⟨by linarith [he.1], by linarith [he.2]⟩
  · have h0 : v (a i) = 0 := by
      obtain ⟨k, Φ, hΦ⟩ := hsad i
      exact hΦ.field_centre h
    have hno : ¬∃ s, g (Θ s (a i)) = 0 := fun ⟨s, hs⟩ => by
      rw [h.flow_of_eq_zero h0] at hs
      exact (H.height_neg i).ne hs
    have hlim : Tendsto (fun s => Θ s (a i)) atTop (𝓝 (a i)) := by
      simp [h.flow_of_eq_zero h0]
    simp only [hg', F, α, if_neg hno]
    rw [Finset.sum_eq_single i (fun j _ hj => by
      rw [if_neg fun hl => hj (H.injective_zero (tendsto_nhds_unique hl hlim)), zero_mul])
      (by simp), if_pos hlim, hσT]
    ring
  · exact hKsub hq
  · obtain ⟨hint, hIcc⟩ : q ∈ (𝓡∂ 3).interior M ∧ g q ∈ Icc lo hi := hKsub hq
    refine H.eventually_crossing_mem hW hcW hint (by linarith [hIcc.2]) fun s hs => ?_
    have hv : v q ≠ 0 := fun h0 => by
      rw [h.flow_of_eq_zero h0] at hs
      exact hne q hs h0
    rw [← h.levelTime_eq hv hs]
    by_contra hnW
    have hev : g' =ᶠ[𝓝 q] g := by
      filter_upwards [h.eventually_levelTime_mem hv ⟨s, hs⟩ one_pos, eventually_all.2 fun i =>
        (h.continuousAt_flow_levelTime hv ⟨s, hs⟩).eventually
          ((htc i).isClosed.isOpen_compl.mem_nhds fun hi' => hnW (hVW i (htV i hi')))]
        with y hy hy'
      exact heq y hy.1 hy'
    obtain ⟨y, hy, hyne⟩ := mem_closure_iff_nhds.1 hq _ hev
    exact hyne hy

end Sutured.Slides.IsSideFlow

end
