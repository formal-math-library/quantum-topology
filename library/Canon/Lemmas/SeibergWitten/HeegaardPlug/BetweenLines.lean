/-
The zeros of an aligned field lie in a connected set that crosses the pages between the lines.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FilledField

/-!
# A set in which nothing moves, between the lines

The set in which the fields that follow a disc do not move can join the lower zeros to the upper
ones outside of the plug, or inside of it. Here it runs inside, along the lines through a small open
set of the surface that misses the curves of the diagram. So its closure meets no page outside of
the plug.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.exists_path_to_level`: from a neighbourhood of a zero one
  comes to any column of the page region.
* `SeibergWitten.HeegaardPlug.AlignedField.exists_isOutside_of_mem`: the connected set exists.
* `SeibergWitten.HeegaardPlug.AlignedField.exists_isFilled_of_mem`: the unit field of an aligned
  field, with such a set.
-/

open Complex Filter HeegaardFloer Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

namespace PlugField

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  (F : PlugField o ι a b c thin T L)

omit [CompactSpace M] in
/-- **A path to a column.** From a neighbourhood `K` of a point to which the line of `e` runs, one
comes to the point `p` on the level `t₁`, along a line near that of `e` and on the level. -/
theorem exists_path_to_level [RiemannSurface S] {D : Set S} (hD : IsClosed D) (hDc : IsConnected Dᶜ)
    (hDd : Dense Dᶜ) {C K : Set M} (hC : IsCompact C) (hCF : C ⊆ F.page.target) {z : M}
    (hK : K ∈ 𝓝 z) {e p : S} (he : e ≠ c.symm 0) (hp : p ∉ D) (hp0 : p ≠ c.symm 0) {J : Set ℝ}
    (hJ : IsCompact J) (hJc : IsPreconnected J) {t₁ : ℝ} (ht₁ : t₁ ∈ J)
    (hDJ : ∀ q ∉ D, q ≠ c.symm 0 → ∀ t ∈ J, (q, t) ∈ F.page.source)
    (hC₁ : ∀ q, (q, t₁) ∈ F.page.source → F.page (q, t₁) ∉ C)
    (heC : ∀ t ∈ J, (e, t) ∈ F.page.source → F.page (e, t) ∉ C) {l : Filter ℝ} [l.NeBot]
    (hl : Tendsto (fun t => F.page (e, t)) l (𝓝 z))
    (hlJ : ∀ᶠ t in l, t ∈ J ∧ (e, t) ∈ F.page.source) :
    ∃ Q : Set M, IsCompact Q ∧ IsPreconnected Q ∧ F.page (p, t₁) ∈ Q ∧ (Q ∩ K).Nonempty ∧
      ∀ x ∈ Q, x ∉ C ∧ ∃ q ∈ F.page.source, q.2 ∈ J ∧ F.page q = x := by
  obtain ⟨t₂, ht₂K, ht₂, ht₂s⟩ := ((hl.eventually (eventually_mem_nhds_iff.2 hK)).and hlJ).exists
  obtain ⟨q, hqD, ⟨hq0, hqC⟩, hqK⟩ := hDd.inter_nhds_nonempty (x := e)
    (((eventually_ne_nhds he).and
      (F.eventually_page_notMem hC hCF hJ.isClosed he heC)).and
        ((ContinuousAt.comp (g := F.page) (f := fun q => (q, t₂)) (F.page.continuousAt ht₂s)
          (by fun_prop)).eventually ht₂K))
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := inferInstance
  have h1 : IsPreconnected (Dᶜ \ {c.symm 0}) := isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) (by simp)
    hD.isOpen_compl hDc.isPreconnected (fun x _ => BoundarylessManifold.isInteriorPoint)
    (finite_singleton _)
  obtain ⟨γ, hγ⟩ := ((hD.isOpen_compl.sdiff isClosed_singleton).isConnected_iff_isPathConnected.1
    ⟨⟨q, hqD, hq0⟩, h1⟩).joinedIn q ⟨hqD, hq0⟩ p ⟨hp, hp0⟩
  have h2 : ContinuousOn (fun t => F.page (q, t)) J := F.page.continuousOn.comp (by fun_prop)
    fun t ht => hDJ q hqD hq0 t ht
  have h3 : Continuous fun s => F.page (γ s, t₁) := continuous_iff_continuousAt.2 fun s =>
    (F.page.continuousAt (hDJ (γ s) (hγ s).1 (hγ s).2 t₁ ht₁)).comp (f := fun s => (γ s, t₁))
      (by fun_prop)
  refine ⟨(fun t => F.page (q, t)) '' J ∪ range fun s => F.page (γ s, t₁), ?_, ?_, ?_, ?_, ?_⟩
  · exact (hJ.image_of_continuousOn h2).union (isCompact_range h3)
  · exact (hJc.image _ h2).union (F.page (q, t₁)) (mem_image_of_mem _ ht₁) ⟨0, by simp⟩
      (isPreconnected_range h3)
  · exact .inr ⟨1, by simp⟩
  · exact ⟨_, .inl (mem_image_of_mem _ ht₂), hqK⟩
  · rintro _ (⟨t, ht, rfl⟩ | ⟨s, rfl⟩)
    · exact ⟨hqC t ht (hDJ q hqD hq0 t ht), _, hDJ q hqD hq0 t ht, ht, rfl⟩
    · have h2 := hDJ (γ s) (hγ s).1 (hγ s).2 t₁ ht₁
      exact ⟨hC₁ _ h2, _, h2, ht₁, rfl⟩

end PlugField

namespace AlignedField

variable {M : Type} {S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  (N : AlignedField F A H P ν ε δ μ B)

variable [RiemannSurface S] [CompactSpace S] (hD : IsPlugDiagram a b c T)
  (hw : 0 < w) (hd : 0 ≤ d) (hδ : 0 < δ) (hμ : 0 < μ) (hB : H.radius (d + 1) + 1 ≤ B)
  (hε : ε ∈ Ioo 0 (1 / 2)) (hμε : μ ≤ ε)
  (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖ ∧
    ∀ z : ℂ, F.winding x = exp (2 * π / T * z) → z.im ∉ Icc (1 + ε / 2) (2 - ε / 2))
  (hA : ∀ x ∈ A, ∃ t : ℝ, (|t - 1| < 1 / 8 ∨ |t - 2| < 1 / 8) ∧
    F.winding x = exp (2 * π / T * (t * I))) {η : ℝ}
  (hη : ∀ j, ∀ p : ℂ × ℝ, p.2 ∈ Ioo 0 (N.delay j) → |p.1.im| ≤ η * N.height j p.2 →
    p ∈ lineDomain δ μ (-δ) (N.delay j)) {U : Set S} (hU : IsOpen U)
  (hP : ∀ j, ∀ z : ℂ, |z.im| < δ → P j z ∉ U) {p₀ : S} (hp₀ : p₀ ∈ U) (hp₀' : p₀ ≠ c.symm 0)
  (hp₀j : ∀ j, p₀ ∉ range (Sum.elim a b j))

include hD hw hd hδ hμ hB hε hμε hH hA hη hU hP hp₀ hp₀' hp₀j

/-- **A connected set in which nothing moves** contains the zeros, and crosses the pages only on
lines through a given open set of the surface. -/
theorem exists_isOutside_of_mem {r r' : ℝ} (hr0 : 0 < r) (hr : r < r')
    (hr' : r' + 1 ≤ H.tubeLength) : ∃ κ > 0, ∃ V, IsPreconnected V ∧ N.IsOutside κ η r r' V U ∧
      ∀ x ∈ closure V, ∀ z : ℂ, F.winding x = exp (2 * π / T * z) →
        z.im ∉ Icc (5 / 2) (T + 1 / 2) := by
  have hT0 : 0 < T := by linarith [hD.lt]
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have hT := hD.lt
  obtain ⟨U₀, hU₀, hp₀U, hU₀U, -⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := p₀)) hU (singleton_subset_iff.2 hp₀)
  obtain ⟨C, K, hC, hK, hCK, hCA, hCP, hCa, hCl, hKj⟩ :=
    N.exists_barrier hw hd hδ hμ hB hη hr0 hr hr'
  -- points that are not in a slab
  have hslab {x : M} {h t s s' : ℝ} (hx : F.winding x = exp (2 * π / T * (h + t * I)))
      (h1 : t < s ∨ s' < t) (h2 : s' - t < T) (h3 : t - s < T) : x ∉ F.slab s s' := fun h4 => by
    obtain ⟨h', t', ht', h5⟩ := F.exists_winding_eq hT0 h4 (hx ▸ exp_ne_zero _)
    have h6 := eq_of_exp_eq hT0 (abs_lt.2 ⟨by linarith [ht'.2], by linarith [ht'.1]⟩)
      (hx.symm.trans h5)
    obtain h1 | h1 := h1
    · linarith [ht'.1]
    · linarith [ht'.2]
  have hAslab {x : M} (hx : x ∈ A) {s s' : ℝ} (h : ∀ t : ℝ, |t - 1| < 1 / 8 ∨ |t - 2| < 1 / 8 →
      (t < s ∨ s' < t) ∧ s' - t < T ∧ t - s < T) : x ∉ F.slab s s' := by
    obtain ⟨t, ht, hxt⟩ := hA x hx
    obtain ⟨h1, h2, h3⟩ := h t ht
    exact hslab (h := 0) (t := t) (by simpa using hxt) h1 h2 h3
  -- the column
  have hs₀ {t : ℝ} (ht : t ∈ Icc (13 / 16 : ℝ) (35 / 16)) : (p₀, t) ∈ F.page.source := by
    rw [F.page_source]
    exact ⟨hp₀', ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun _ i => hp₀j (.inl i),
      fun _ i => hp₀j (.inr i)⟩
  let Q₀ : Set M := (fun t => F.page (p₀, t)) '' Icc (13 / 16) (35 / 16)
  have hQ₀c : ContinuousOn (fun t => F.page (p₀, t)) (Icc (13 / 16) (35 / 16)) :=
    F.page.continuousOn.comp (by fun_prop) fun t ht => hs₀ ht
  have hQ₀ : IsCompact Q₀ := isCompact_Icc.image_of_continuousOn hQ₀c
  have hCQ : C ⊆ Q₀ᶜ := by
    rintro x hx ⟨t, ht, rfl⟩
    obtain ⟨j, z, t', hz, ht', h⟩ := hCP _ hx
    have h1 : P j z = p₀ := congrArg Prod.fst (F.page.injOn ht' (hs₀ ht) h)
    exact hP j z hz (h1 ▸ hp₀)
  have hCS {x : M} (hx : x ∈ C) :
      x ∉ F.slab (13 / 16) (13 / 16) ∪ F.slab (35 / 16) (35 / 16) := by
    rw [mem_union, not_or]
    exact ⟨hAslab (hCA hx) fun t ht => ⟨.inr (by
        obtain h | h := ht <;> linarith [(abs_lt.1 h).1]), by
        obtain h | h := ht <;> linarith [(abs_lt.1 h).1], by
        obtain h | h := ht <;> linarith [(abs_lt.1 h).2]⟩, hAslab (hCA hx) fun t ht => ⟨.inl (by
        obtain h | h := ht <;> linarith [(abs_lt.1 h).2]), by
        obtain h | h := ht <;> linarith [(abs_lt.1 h).1], by
        obtain h | h := ht <;> linarith [(abs_lt.1 h).2]⟩⟩
  have hCF {x : M} (hx : x ∈ C) : x ∈ F.page.target := by
    obtain ⟨j, z, t, -, ht, rfl⟩ := hCP x hx
    exact F.page.map_source ht
  obtain ⟨C', hC', hCC', hC'F⟩ := exists_compact_between hC
    (((F.page.open_target.inter hK.isClosed.isOpen_compl).inter hQ₀.isClosed.isOpen_compl).inter
      ((F.isCompact_slab (13 / 16) (13 / 16)).union
        (F.isCompact_slab (35 / 16) (35 / 16))).isClosed.isOpen_compl)
    fun x hx => ⟨⟨⟨hCF hx, hCK hx⟩, hCQ hx⟩, hCS hx⟩
  -- the boxes are neighbourhoods of the zeros
  have hR := strictMono_of_deriv_pos H.deriv_radius_pos
  have hB0 : 0 < B := by
    linarith [hr'.trans (H.tubeLength_le_core.trans (H.le_radius 0 le_rfl)),
      hR.monotone (show 0 ≤ d + 1 by linarith)]
  have hKz (j : Fin g ⊕ Fin g) : K j ∈ 𝓝 (N.handle j 0) := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ (N.handle j).source := by
      rw [(N.isScaled j).source_eq]
      exact mem_ball_self hB0
    have h1 := (N.handle j).continuousAt_symm ((N.handle j).map_source h0)
    rw [ContinuousAt, (N.handle j).left_inv h0] at h1
    have h2 (k : Fin 3) {s s' : ℝ} (hs : s < 0) (hs' : 0 < s') :
        ∀ᶠ u : EuclideanSpace ℝ (Fin 3) in 𝓝 0, u k ∈ Icc s s' :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt.eventually
        (by
          rw [map_zero]
          exact Icc_mem_nhds hs hs')
    filter_upwards [(N.handle j).open_target.mem_nhds ((N.handle j).map_source h0),
      h1.eventually (h2 0 (s := -3 / 4) (by norm_num) hr0),
      h1.eventually (h2 1 (s := -(1 / 3)) (s' := 1 / 3) (by norm_num) (by norm_num)),
      h1.eventually (h2 2 (s := -(1 / 3)) (s' := 1 / 3) (by norm_num) (by norm_num))]
      with y hy h3 h4 h5
    set u := (N.handle j).symm y with hu
    have h6 := ((hKj j).2.2 _).2 ⟨(⟨u 0, u 1⟩, u 2), h3, abs_le.2 h4, abs_le.2 h5, rfl⟩
    have h7 : spacePoint (⟨u 0, u 1⟩, u 2) = u := by
      ext k
      fin_cases k <;> rfl
    rwa [h7, hu, (N.handle j).right_inv hy] at h6
  -- paths from the zeros to the column
  have hQ (j : Fin g ⊕ Fin g) : ∃ Q : Set M, IsCompact Q ∧ IsPreconnected Q ∧ (Q ∩ Q₀).Nonempty ∧
      (Q ∩ K j).Nonempty ∧ ∀ x ∈ Q, x ∉ C' ∧ ∃ q ∈ F.page.source, F.page q = x ∧
        (q.2 ∈ Icc (13 / 16) (1 + ε / 4) ∨ q.2 ∈ Icc (2 - ε / 4) (35 / 16)) := by
    have h0 : c.symm 0 ∈ c.symm '' closedBall 0 2 :=
      mem_image_of_mem _ (mem_closedBall_self zero_le_two)
    have hKC (x : M) (hx : x ∈ K j) : x ∉ C' := fun h =>
      (hC'F h).1.1.2 (mem_iUnion_of_mem j hx)
    have hKj0 := hKz j
    rw [N.handle_zero] at hKj0
    have hlev {t : ℝ} (ht : t = 13 / 16 ∨ t = 35 / 16) (q : S) (hq : (q, t) ∈ F.page.source) :
        F.page (q, t) ∉ C' := fun h => (hC'F h).2 (by
      obtain rfl | rfl := ht
      exacts [.inl (F.mem_slab (left_mem_Icc.2 le_rfl) (F.winding_page _ hq)),
        .inr (F.mem_slab (left_mem_Icc.2 le_rfl) (F.winding_page _ hq))])
    obtain i | i := j
    · obtain ⟨τ, hτ, hτK⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
        ((F.tendsto_lower i _ (mem_range_self 1) hKj0))
      have hi : a i 1 ≠ c.symm 0 := fun h =>
        disjoint_left.1 (hD.disjoint_lower i) (mem_range_self 1) (h ▸ h0)
      have hJ : min τ (1 + ε / 4) > 1 := lt_min hτ (by linarith [hε.1])
      have hJ' : min τ (1 + ε / 4) ≤ 1 + ε / 4 := min_le_right _ _
      have hs {q : S} (hq : q ∉ Manifold3.circleSet a) (hq0 : q ≠ c.symm 0) {t : ℝ}
          (ht : t ∈ Icc (13 / 16) (min τ (1 + ε / 4))) : (q, t) ∈ F.page.source := by
        rw [F.page_source]
        exact ⟨hq0, ⟨by linarith [ht.1], by linarith [ht.2, hε.2]⟩,
          fun _ k hk => hq (mem_iUnion_of_mem k hk), fun h => by linarith [ht.2, hε.2]⟩
      have hin (t : ℝ) (ht : t ∈ Icc (13 / 16) (min τ (1 + ε / 4)))
          (hts : (a i 1, t) ∈ F.page.source) : F.page (a i 1, t) ∉ C' := by
        rw [F.page_source] at hts
        exact hKC _ (hτK ⟨not_le.1 fun h => hts.2.2.1 h i (mem_range_self 1),
          ht.2.trans (min_le_left _ _)⟩)
      have hev : ∀ᶠ t in 𝓝[>] (1 : ℝ), t ∈ Icc (13 / 16) (min τ (1 + ε / 4)) ∧
          (a i 1, t) ∈ F.page.source := by
        filter_upwards [Ioc_mem_nhdsGT hJ] with t ht
        refine ⟨⟨by linarith [ht.1], ht.2⟩, ?_⟩
        rw [F.page_source]
        exact ⟨hi, ⟨by linarith [ht.1], by linarith [ht.2, hε.2]⟩, fun h => absurd ht.1 h.not_gt,
          fun h => by linarith [ht.2, hε.2]⟩
      obtain ⟨Q, h1, h2, h3, h4, h5⟩ := F.exists_path_to_level (D := Manifold3.circleSet a)
        (isClosed_iUnion_of_finite fun k =>
          (isCompact_range (hD.isCurveFamily_lower.continuous k)).isClosed) hD.isConnected_lower
        (FloerAnalysis.dense_compl_iUnion_range hD.isCurveFamily_lower) hC' (fun x hx =>
          (hC'F hx).1.1.1) hKj0 hi (fun h => (mem_iUnion.1 h).elim fun k => hp₀j (.inl k)) hp₀'
        isCompact_Icc isPreconnected_Icc (left_mem_Icc.2 (by linarith))
        (fun q hq hq0 t ht => hs hq hq0 ht) (hlev (.inl rfl)) hin
        (F.tendsto_lower i _ (mem_range_self 1)) hev
      exact ⟨Q, h1, h2, ⟨_, h3, mem_image_of_mem _ ⟨le_rfl, by norm_num⟩⟩, h4, fun x hx =>
        ⟨(h5 x hx).1, (h5 x hx).2.imp fun q hq => ⟨hq.1, hq.2.2, .inl ⟨hq.2.1.1,
          hq.2.1.2.trans hJ'⟩⟩⟩⟩
    · obtain ⟨τ, hτ, hτK⟩ := mem_nhdsLT_iff_exists_Ico_subset.1
        ((F.tendsto_upper i _ (mem_range_self 1) hKj0))
      have hi : b i 1 ≠ c.symm 0 := fun h =>
        disjoint_left.1 (hD.disjoint_upper i) (mem_range_self 1) (h ▸ h0)
      have hJ : max τ (2 - ε / 4) < 2 := max_lt hτ (by linarith [hε.1])
      have hJ' : 2 - ε / 4 ≤ max τ (2 - ε / 4) := le_max_right _ _
      have hs {q : S} (hq : q ∉ Manifold3.circleSet b) (hq0 : q ≠ c.symm 0) {t : ℝ}
          (ht : t ∈ Icc (max τ (2 - ε / 4)) (35 / 16)) : (q, t) ∈ F.page.source := by
        rw [F.page_source]
        exact ⟨hq0, ⟨by linarith [ht.1, hε.2], by linarith [ht.2]⟩,
          fun h => by linarith [ht.1, hε.2], fun _ k hk => hq (mem_iUnion_of_mem k hk)⟩
      have hin (t : ℝ) (ht : t ∈ Icc (max τ (2 - ε / 4)) (35 / 16))
          (hts : (b i 1, t) ∈ F.page.source) : F.page (b i 1, t) ∉ C' := by
        rw [F.page_source] at hts
        exact hKC _ (hτK ⟨(le_max_left _ _).trans ht.1,
          not_le.1 fun h => hts.2.2.2 h i (mem_range_self 1)⟩)
      have hev : ∀ᶠ t in 𝓝[<] (2 : ℝ), t ∈ Icc (max τ (2 - ε / 4)) (35 / 16) ∧
          (b i 1, t) ∈ F.page.source := by
        filter_upwards [Ico_mem_nhdsLT hJ] with t ht
        refine ⟨⟨ht.1, by linarith [ht.2]⟩, ?_⟩
        rw [F.page_source]
        exact ⟨hi, ⟨by linarith [ht.1, hε.2], by linarith [ht.2]⟩,
          fun h => by linarith [ht.1, hε.2], fun h => absurd ht.2 h.not_gt⟩
      obtain ⟨Q, h1, h2, h3, h4, h5⟩ := F.exists_path_to_level (D := Manifold3.circleSet b)
        (isClosed_iUnion_of_finite fun k =>
          (isCompact_range (hD.isCurveFamily_upper.continuous k)).isClosed) hD.isConnected_upper
        (FloerAnalysis.dense_compl_iUnion_range hD.isCurveFamily_upper) hC' (fun x hx =>
          (hC'F hx).1.1.1) hKj0 hi (fun h => (mem_iUnion.1 h).elim fun k => hp₀j (.inr k)) hp₀'
        isCompact_Icc isPreconnected_Icc (right_mem_Icc.2 (by linarith))
        (fun q hq hq0 t ht => hs hq hq0 ht) (hlev (.inr rfl)) hin
        (F.tendsto_upper i _ (mem_range_self 1)) hev
      exact ⟨Q, h1, h2, ⟨_, h3, mem_image_of_mem _ ⟨by norm_num, le_rfl⟩⟩, h4, fun x hx =>
        ⟨(h5 x hx).1, (h5 x hx).2.imp fun q hq => ⟨hq.1, hq.2.2, .inr ⟨hJ'.trans hq.2.1.1,
          hq.2.1.2⟩⟩⟩⟩
  choose Q hQc hQp hQQ hQK hQC using hQ
  have hW := F.contMDiff_winding.continuous
  obtain ⟨κ₀, hκ₀, hκQ⟩ := (hQ₀.union (isCompact_iUnion hQc)).exists_forall_le'
    (f := fun x => ‖F.winding x‖) hW.norm.continuousOn (a := 0) fun x hx => by
      have h1 : ∃ q ∈ F.page.source, F.page q = x := by
        obtain ⟨t, ht, rfl⟩ | hx := hx
        · exact ⟨_, hs₀ ht, rfl⟩
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
          obtain ⟨q, hq, h, -⟩ := (hQC j x hj).2
          exact ⟨q, hq, h⟩
      obtain ⟨q, hq, rfl⟩ := h1
      exact norm_pos_iff.2 (F.winding_page q hq ▸ exp_ne_zero _)
  obtain ⟨κ, hκ, hκ1, hκ2⟩ : ∃ κ > 0, 2 * κ < κ₀ ∧ 2 * κ ≤ 1 / 2 :=
    ⟨min κ₀ (1 / 2) / 4, by positivity, by linarith [min_le_left κ₀ (1 / 2)],
      by linarith [min_le_right κ₀ (1 / 2), lt_min hκ₀ (one_half_pos (α := ℝ))]⟩
  have hpage {q : S × ℝ} (hq : q ∈ F.page.source) (ht : q.2 ∈ Icc (13 / 16) (35 / 16)) :
      F.page q ∉ F.slab (19 / 8) (T + 5 / 8) :=
    hslab (F.winding_page q hq) (.inl (by linarith [ht.2])) (by linarith [ht.1])
      (by linarith [ht.2])
  let O : Set M := {x | 2 * κ < ‖F.winding x‖} ∩ C'ᶜ ∩ (F.slab (19 / 8) (T + 5 / 8))ᶜ ∩
    ((F.slab (1 + ε / 2) (2 - ε / 2))ᶜ ∪ F.page '' (F.page.source ∩ {q | q.1 ∈ U₀}))
  have hO : IsOpen O :=
    (((isOpen_lt continuous_const hW.norm).inter hC'.isClosed.isOpen_compl).inter
      (F.isCompact_slab _ _).isClosed.isOpen_compl).inter
        ((F.isCompact_slab _ _).isClosed.isOpen_compl.union
          (F.page.isOpen_image_source_inter (hU₀.preimage continuous_fst)))
  have hQ₀O : Q₀ ⊆ O := by
    rintro x ⟨t, ht, rfl⟩
    have h1 : F.page (p₀, t) ∈ Q₀ := mem_image_of_mem _ ht
    exact ⟨⟨⟨hκ1.trans_le (hκQ _ (.inl h1)), fun h => (hC'F h).1.2 h1⟩, hpage (hs₀ ht) ht⟩,
      .inr (mem_image_of_mem _ ⟨hs₀ ht, show p₀ ∈ U₀ from hp₀U rfl⟩)⟩
  have hQO (j : Fin g ⊕ Fin g) : Q j ⊆ O := fun x hx => by
    obtain ⟨h1, q, hq, rfl, ht⟩ := hQC j x hx
    refine ⟨⟨⟨hκ1.trans_le (hκQ _ (.inr (mem_iUnion_of_mem j hx))), h1⟩, hpage hq ?_⟩,
      .inl (hslab (F.winding_page q hq) ?_ ?_ ?_)⟩
    · exact ht.elim (fun h => ⟨h.1, by linarith [h.2, hε.2]⟩)
        fun h => ⟨by linarith [h.1, hε.2], h.2⟩
    · exact ht.imp (fun h => by linarith [h.2, hε.1]) fun h => by linarith [h.1, hε.1]
    · obtain h | h := ht <;> linarith [h.1, hε.1, hε.2]
    · obtain h | h := ht <;> linarith [h.2, hε.1, hε.2]
  have hKO (j : Fin g ⊕ Fin g) : K j ⊆ O := fun x hx => by
    have h1 := (hKj j).2.1 hx
    obtain ⟨h2, h3⟩ := hH j x h1
    refine ⟨⟨⟨hκ2.trans_lt h2, fun h => (hC'F h).1.1.2 (mem_iUnion_of_mem j hx)⟩,
      hAslab (N.handle_subset j h1) fun t ht => ?_⟩, .inl fun h => ?_⟩
    · obtain h | h := ht <;> have h := abs_lt.1 h <;>
        exact ⟨.inl (by linarith), by linarith, by linarith⟩
    · obtain ⟨h', t', ht', hx'⟩ := F.exists_winding_eq hT0 h (norm_pos_iff.1 (by linarith))
      exact h3 _ hx' (by simpa using ht')
  obtain ⟨V, hVO, hV, hVc, hVY⟩ := exists_component hO (isPreconnected_Icc.image _ hQ₀c) hQ₀O
  have hVC {x : M} (hx : x ∈ closure V) : x ∉ C := fun h => by
    obtain ⟨y, hy, hyV⟩ := mem_closure_iff.1 hx _ isOpen_interior (hCC' h)
    exact (hVO hyV).1.1.2 (interior_subset hy)
  refine ⟨κ, hκ, V, hVc, ⟨hV, fun j p hp => ?_, fun j s hs h => hVC h (hCa j s hs),
    fun j p ht hp h => hVC h (hCl j p ht hp), fun x hx => ?_, fun x hx z hz hzI => ?_⟩,
    fun x hx z hz hzI => ?_⟩
  · obtain ⟨y, hyQ, hyQ₀⟩ := hQQ j
    obtain ⟨y', hyQ', hyK⟩ := hQK j
    exact hVY _ ((hQp j).union y' hyQ' hyK (hKj j).1) (union_subset (hQO j) (hKO j)) y (.inl hyQ)
      hyQ₀ (.inr (((hKj j).2.2 _).2 ⟨p, ⟨hp.1.1.le, hp.1.2.le⟩, hp.2.1.le, hp.2.2.le, rfl⟩))
  · have h1 : closure V ⊆ {x | 2 * κ ≤ ‖F.winding x‖} := closure_minimal
      (fun x hx => show 2 * κ ≤ ‖F.winding x‖ from (hVO hx).1.1.1.le)
        (isClosed_le continuous_const hW.norm)
    exact lt_of_lt_of_le (show κ < 2 * κ by linarith) (h1 hx)
  · have h1 : x ∈ F.page.target :=
      F.mem_page x z ⟨by linarith [hzI.1, hε.1], by linarith [hzI.2, hε.1]⟩ hz
    refine ⟨F.page.symm x, F.page.map_target h1, hU₀U (mem_closure_of_frequently_of_tendsto
      (f := fun y => (F.page.symm y).1) (((mem_closure_iff_frequently.1 hx).and_eventually
        (F.slab_mem_nhds hT0 hz (s := 1 + ε / 2) (t := 2 - ε / 2) ⟨by linarith [hzI.1, hε.1],
          by linarith [hzI.2, hε.1]⟩)).mono fun y hy => ?_)
      (continuous_fst.continuousAt.comp (F.page.continuousAt_symm h1))), F.page.right_inv h1⟩
    obtain h2 | ⟨q, hq, rfl⟩ := (hVO hy.1).2
    · exact absurd hy.2 h2
    · rw [F.page.left_inv hq.1]
      exact hq.2
  · obtain ⟨y, hyV, hy⟩ := ((mem_closure_iff_frequently.1 hx).and_eventually
      (F.slab_mem_nhds hT0 hz (s := 19 / 8) (t := T + 5 / 8) ⟨by linarith [hzI.1],
        by linarith [hzI.2]⟩)).exists
    exact (hVO hyV).1.2 hy

/-- **The unit field of an aligned field**, if the set in which it is not the direction of the field
crosses the pages on lines through a given open set of the surface. -/
theorem exists_isFilled_of_mem {r₀ r₁ r r' : ℝ} (hr₀ : 0 < r₀) (hr₁ : r₀ < r₁) (hr : r₁ < r)
    (hrr' : r < r') (hr' : r' + 1 ≤ H.tubeLength) :
    ∃ κ > 0, ∃ (V V₀ : Set M) (n : M → Fin 3 → ℝ) (m : M → ℝ), N.IsOutside κ η r r' V U ∧
      (∀ x ∈ closure V, ∀ z : ℂ, F.winding x = exp (2 * π / T * z) →
        z.im ∉ Icc (5 / 2) (T + 1 / 2)) ∧ V₀ ⊆ V ∧
      N.IsFilled V₀ n m ∧ (∀ j, ∀ x ∈ Icc 0 r₀, N.handle j (spacePoint (x, 0)) ∈ interior V₀) ∧
      (∀ j, ∀ x ∈ Icc r₁ (H.radius 1), N.handle j (spacePoint (x, 0)) ∉ V₀) ∧
      ∀ j, ∀ x : ℝ, x ∈ Icc (-1 / 4) r' →
        n (N.handle j (spacePoint (x, 0))) = zeroSign j • ![1, 0, 0] := by
  obtain ⟨κ₁, hκ₁, V₁, hc, h₁, ht₁⟩ := N.exists_isOutside_of_mem hD hw hd hδ hμ hB hε hμε hH hA hη
    hU hP hp₀ hp₀' hp₀j (r := r₀ / 4) (r' := r₀ / 2) (by linarith) (by linarith) (by linarith)
  obtain ⟨κ₂, hκ₂, V₂, -, h₂, ht₂⟩ := N.exists_isOutside_of_mem hD hw hd hδ hμ hB hε hμε hH hA hη
    hU hP hp₀ hp₀' hp₀j (hr₀.trans (hr₁.trans hr)) hrr' hr'
  have h1 := (strictMono_of_deriv_pos H.deriv_radius_pos).monotone (show 1 ≤ d + 1 by linarith)
  obtain ⟨V₀, n, m, h2, h3⟩ := h₁.exists_isFilled hμ (by linarith) hr₀ hr₁ hr hrr' hr' hc h₂
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, V₁ ∪ V₂, V₀, n, m, h₁.union h₂ (by linarith),
    fun x hx => ?_, h2, h3⟩
  rw [closure_union] at hx
  exact hx.elim (ht₁ x) (ht₂ x)

end AlignedField

end SeibergWitten.HeegaardPlug
