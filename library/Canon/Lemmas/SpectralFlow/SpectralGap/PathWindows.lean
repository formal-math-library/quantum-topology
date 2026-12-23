/-
Windows with margins along paths of operators in a gap.
-/
import Canon.Lemmas.SpectralFlow.SpectralGap.Flow

/-!
# Windows along a path

Along continuous paths of finitely many operators with discrete spectrum in a gap, invertible at
the ends, one partition carries for all of them windows about zero with a common margin, windows
from one small negative level at the nodes, and no eigenvalues near zero at the ends.  The flow
along each path is the sum of the changes of the windows at the nodes.

## Main results

* `SpectralFlow.HasWindow.mono`: a smaller margin.
* `SpectralFlow.GapResolvent.exists_common_window`: windows near one parameter.
* `SpectralFlow.GapResolvent.exists_path_windows`: the windows and the flow.
-/

open Filter Topology Set Module AffineMap
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

open CompactResolvent (toPMap)

/-- A window has every smaller margin. -/
theorem HasWindow.mono {Z M : Type*} [AddCommGroup Z] [Module ℝ Z] [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] {k t : Z →ₗ[ℝ] M} {c r η η' : ℝ} {W : Submodule ℝ Z}
    (h : HasWindow k t c r η W) (hη : η' ≤ η) : HasWindow k t c r η' W :=
  ⟨h.finite, h.injOn, fun z hz => (h.inner_le z hz).trans (by gcongr),
    fun z hz => le_trans (by gcongr) (h.le_outer z hz)⟩

namespace GapResolvent

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗} {g : ℝ}

/-- An invertible operator has empty windows about zero. -/
theorem eventually_hasWindow_bot (h : GapResolvent j T g) (hg : 0 < g)
    (hinj : Function.Injective T) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), (∀ μ ∈ Icc (-δ) δ, Function.Injective (T - μ • j)) ∧
      ∃ η > 0, HasWindow (j : X →ₗ[ℝ] 𝓗) (T : X →ₗ[ℝ] 𝓗) 0 δ η ⊥ := by
  filter_upwards [h.eventually_forall_injective hg, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hg)] with δ hδ hδ0 hδg
  replace hδ0 : (0 : ℝ) < δ := hδ0
  replace hδg : δ < g := hδg
  have hall : ∀ μ ∈ Icc (-δ) δ, Function.Injective (T - μ • j) := fun μ hμ => by
    rcases eq_or_ne μ 0 with rfl | hne
    · rw [zero_smul, sub_zero]
      exact hinj
    · exact hδ μ hμ hne
  refine ⟨hall, ?_⟩
  obtain ⟨η, hη, W, hW⟩ := h.exists_hasWindow (c := 0) hδ0 (by simpa using hδg)
    (hall _ ⟨by linarith, by linarith⟩) (hall _ ⟨by linarith, by linarith⟩)
  have hcount := hW.eigenCount_eq h hη hδ0.le (by simpa using hδg)
  have h0 : spectralSubspace (toPMap j T) (Icc (0 - δ) (0 + δ)) = ⊥ :=
    eq_bot_iff.2 (iSup₂_le fun μ hμ => ((CompactResolvent.eigenspace_toPMap_eq_bot_iff
      h.injective).2 (hall μ ⟨by linarith [hμ.1], by linarith [hμ.2]⟩)).le)
  rw [eigenCount, h0, finrank_bot] at hcount
  have := hW.finite
  rw [Submodule.finrank_eq_zero.1 hcount.symm] at hW
  exact ⟨η, hη, hW⟩

/-- A window serves the operators of a continuous path near its point. -/
theorem eventually_hasWindow {F : ℝ → X →L[ℝ] 𝓗} {s₀ : ℝ} {s : Set ℝ}
    (hF : ContinuousWithinAt F s s₀) (h : GapResolvent j (F s₀) g) (hg : 0 < g) {c r η : ℝ}
    {W : Submodule ℝ X} (hη : 0 < η) (hηr : η ≤ r)
    (hW : HasWindow (j : X →ₗ[ℝ] 𝓗) (F s₀ : X →ₗ[ℝ] 𝓗) c r η W) :
    ∀ᶠ x in 𝓝[s] s₀, HasWindow (j : X →ₗ[ℝ] 𝓗) (F x : X →ₗ[ℝ] 𝓗) c r (η / 2) W := by
  obtain ⟨C, hC, hb⟩ := h.exists_norm_le hg
  have ht : Tendsto (fun x => ‖F x - F s₀‖ * C * (r + η + |c| + 1)) (𝓝[s] s₀) (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 hF).mul_const C).mul_const (r + η + |c| + 1)
  filter_upwards [ht.eventually (ge_mem_nhds (half_pos hη))] with x hx
  exact hW.of_norm_sub_le hC hb (norm_nonneg _) le_rfl hη.le hηr hx

end GapResolvent

namespace GapResolvent

variable {ι : Type*} [Finite ι] {X 𝓗 : ι → Type*} [∀ i, NormedAddCommGroup (X i)]
  [∀ i, NormedSpace ℝ (X i)] [∀ i, CompleteSpace (X i)] [∀ i, NormedAddCommGroup (𝓗 i)]
  [∀ i, InnerProductSpace ℝ (𝓗 i)] [∀ i, CompleteSpace (𝓗 i)]
  {j : ∀ i, X i →L[ℝ] 𝓗 i} {F : ℝ → ∀ i, X i →L[ℝ] 𝓗 i} {g : ℝ}

/-- Near each point finitely many paths have windows with a common level above `g / 4` and a
common margin. -/
theorem exists_common_window (hg : 0 < g)
    (hF : ∀ i, ContinuousOn (fun s => F s i) (Icc 0 1))
    (hgr : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, GapResolvent (j i) (F s i) g) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    ∃ (U : Set ℝ) (a η : ℝ) (W : ∀ i, Submodule ℝ (X i)), IsOpen U ∧ s₀ ∈ U ∧
      0 < η ∧ 0 < a ∧ (g / 4 ≤ a ∧ a + η ≤ g) ∧ ∀ s ∈ U ∩ Icc 0 1, ∀ i,
        (Function.Injective (F s i - a • j i) ∧ Function.Injective (F s i - (-a) • j i)) ∧
          HasWindow (j i : X i →ₗ[ℝ] 𝓗 i) (F s i : X i →ₗ[ℝ] 𝓗 i) 0 a η (W i) := by
  obtain ⟨a, ha, han⟩ := (Icc_infinite (by linarith : g / 4 < g / 2)).exists_notMem_finite
    (Set.finite_iUnion fun i =>
      ((hgr s₀ hs₀ i).finite_eigenvalues_Icc (x := g / 4) (y := g / 2) (by linarith)
        (by linarith)).union
      (((hgr s₀ hs₀ i).finite_eigenvalues_Icc (x := -(g / 2)) (y := -(g / 4)) (by linarith)
        (by linarith)).image fun μ => -μ))
  simp only [mem_iUnion, mem_union, mem_image, not_exists, not_or] at han
  have ha0 : 0 < a := by linarith [ha.1]
  have hag : a < g := by linarith [ha.2]
  have h1 : ∀ i, Function.Injective (F s₀ i - a • j i) := fun i =>
    not_not.1 fun hn => (han i).1 ⟨ha, hn⟩
  have h2 : ∀ i, Function.Injective (F s₀ i - (-a) • j i) := fun i =>
    not_not.1 fun hn => (han i).2 (-a) ⟨⟨⟨by linarith [ha.2], by linarith [ha.1]⟩, hn⟩, neg_neg a⟩
  choose η hη W hW using fun i => (hgr s₀ hs₀ i).exists_hasWindow (c := 0) ha0
    (by simpa using hag) (by rw [zero_sub]; exact h2 i) (by rw [zero_add]; exact h1 i)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ε ≤ η i := eventually_all.2 fun i =>
    nhdsWithin_le_nhds (Iic_mem_nhds (hη i))
  obtain ⟨ε, ⟨hε, hεa⟩, hε0⟩ :=
    ((hev.and (nhdsWithin_le_nhds (Iic_mem_nhds ha0))).and self_mem_nhdsWithin).exists
  replace hε0 : (0 : ℝ) < ε := hε0
  obtain ⟨U, hU, hsU, hsub⟩ := mem_nhdsWithin.1 (eventually_all.2 fun i =>
    (((hgr s₀ hs₀ i).eventually_injective (hF i s₀ hs₀) (by rwa [abs_of_pos ha0]) (h1 i)).and
      ((hgr s₀ hs₀ i).eventually_injective (hF i s₀ hs₀) (by rwa [abs_neg, abs_of_pos ha0])
        (h2 i))).and
      ((hgr s₀ hs₀ i).eventually_hasWindow (F := fun s => F s i) (hF i s₀ hs₀) hg hε0 hεa
        ((hW i).mono (hε i))))
  exact ⟨U, a, ε / 2, W, hU, hsU, half_pos hε0, ha0, ⟨ha.1, by linarith [ha.2]⟩,
    fun s hs => hsub hs⟩

/-- **Windows along paths.**  One partition, one margin and one negative level serve finitely
many paths invertible at the ends, and the flows are the changes of the windows. -/
theorem exists_path_windows (hg : 0 < g)
    (hF : ∀ i, ContinuousOn (fun s => F s i) (Icc 0 1))
    (hgr : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, GapResolvent (j i) (F s i) g)
    (h0 : ∀ i, Function.Injective (F 0 i)) (h1 : ∀ i, Function.Injective (F 1 i)) :
    ∃ (N : ℕ) (u a : ℕ → ℝ) (δ η : ℝ) (W W₀ W₁ : ℕ → ∀ i, Submodule ℝ (X i)),
      δ + η ≤ g ∧ (∀ m < N, a m + η ≤ g) ∧ u 0 = 0 ∧ u N = 1 ∧ (∀ m < N, u m ≤ u (m + 1)) ∧
      0 < η ∧ η ≤ δ ∧ (∀ m < N, η ≤ a m) ∧
      (∀ m < N, ∀ s ∈ Icc (u m) (u (m + 1)), ∀ i,
        HasWindow (j i : X i →ₗ[ℝ] 𝓗 i) (F s i : X i →ₗ[ℝ] 𝓗 i) 0 (a m) η (W m i)) ∧
      (∀ m < N, ∀ i, HasWindow (j i : X i →ₗ[ℝ] 𝓗 i) (F (u m) i : X i →ₗ[ℝ] 𝓗 i)
        ((a m - δ) / 2) ((a m + δ) / 2) η (W₀ m i)) ∧
      (∀ m < N, ∀ i, HasWindow (j i : X i →ₗ[ℝ] 𝓗 i) (F (u (m + 1)) i : X i →ₗ[ℝ] 𝓗 i)
        ((a m - δ) / 2) ((a m + δ) / 2) η (W₁ m i)) ∧
      (∀ i, HasWindow (j i : X i →ₗ[ℝ] 𝓗 i) (F 0 i : X i →ₗ[ℝ] 𝓗 i) 0 δ η ⊥ ∧
        HasWindow (j i : X i →ₗ[ℝ] 𝓗 i) (F 1 i : X i →ₗ[ℝ] 𝓗 i) 0 δ η ⊥) ∧
      ∀ i, segmentFlow (j i) (fun s => F s i) 0 1 =
        ∑ m ∈ Finset.range N, ((finrank ℝ (W₁ m i) : ℤ) - finrank ℝ (W₀ m i)) := by
  choose U lev mar Wf hU hmem hmar hlev hlevb hgood using
    fun p : Icc (0 : ℝ) 1 => exists_common_window hg hF hgr p.2
  obtain ⟨v, hv0, hmono, ⟨N, hN⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc (zero_le_one (α := ℝ))
      (c := fun i => Subtype.val ⁻¹' U i) (fun i => (hU i).preimage continuous_subtype_val)
      (fun x _ => mem_iUnion.mpr ⟨x, hmem x⟩)
  choose p hp using hsub
  set u : ℕ → ℝ := fun n => (v n : ℝ) with hu
  set a : ℕ → ℝ := fun n => lev (p n)
  have huI : ∀ n, u n ∈ Icc (0 : ℝ) 1 := fun n => (v n).2
  have hstep : ∀ m, ∀ s ∈ Icc (u m) (u (m + 1)), s ∈ U (p m) ∩ Icc 0 1 := fun m s hs => by
    have hsI : s ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc (huI m).1 (huI (m + 1)).2 hs
    exact ⟨hp m (show (⟨s, hsI⟩ : Icc (0 : ℝ) 1) ∈ Icc (v m) (v (m + 1)) from hs), hsI⟩
  have ha0 : ∀ m, 0 < a m := fun m => hlev _
  have hag : ∀ m, a m < g := fun m => by linarith [(hlevb (p m)).2, hmar (p m)]
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < g ∧ (∀ i,
      ((∀ μ ∈ Icc (-δ) δ, Function.Injective (F 0 i - μ • j i)) ∧
        ∃ η > 0, HasWindow (j i : X i →ₗ[ℝ] 𝓗 i) (F 0 i : X i →ₗ[ℝ] 𝓗 i) 0 δ η ⊥) ∧
      ((∀ μ ∈ Icc (-δ) δ, Function.Injective (F 1 i - μ • j i)) ∧
        ∃ η > 0, HasWindow (j i : X i →ₗ[ℝ] 𝓗 i) (F 1 i : X i →ₗ[ℝ] 𝓗 i) 0 δ η ⊥)) ∧
      ∀ m ∈ {m | m ≤ N}, ∀ i, ∀ μ : ℝ, μ ∈ Icc (-δ) δ → μ ≠ 0 →
        Function.Injective (F (u m) i - μ • j i) :=
    Eventually.and (nhdsWithin_le_nhds (Iio_mem_nhds hg)) ((eventually_all.2 fun i =>
      ((hgr 0 (left_mem_Icc.2 zero_le_one) i).eventually_hasWindow_bot hg (h0 i)).and
        ((hgr 1 (right_mem_Icc.2 zero_le_one) i).eventually_hasWindow_bot hg (h1 i))).and
      ((finite_le_nat N).eventually_all.2 fun m _ => eventually_all.2 fun i =>
        (hgr _ (huI m) i).eventually_forall_injective hg))
  obtain ⟨δ, ⟨hδg, hδends, hδnode⟩, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
  replace hδ : (0 : ℝ) < δ := hδ
  have hnode : ∀ m ≤ N, ∀ m' i, Function.Injective (F (u m) i - a m' • j i) →
      ∃ η > 0, ∃ W : Submodule ℝ (X i), HasWindow (j i : X i →ₗ[ℝ] 𝓗 i)
        (F (u m) i : X i →ₗ[ℝ] 𝓗 i) ((a m' - δ) / 2) ((a m' + δ) / 2) η W := fun m hm m' i hi => by
    refine (hgr _ (huI m) i).exists_hasWindow (by linarith [ha0 m']) ?_ ?_ ?_
    · rcases abs_cases ((a m' - δ) / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith [hag m']
    · rw [show (a m' - δ) / 2 - (a m' + δ) / 2 = -δ by ring]
      exact hδnode m hm i _ ⟨le_rfl, by linarith⟩ (by linarith)
    · rwa [show (a m' - δ) / 2 + (a m' + δ) / 2 = a m' by ring]
  have hinj : ∀ m s, s ∈ Icc (u m) (u (m + 1)) → ∀ i,
      Function.Injective (F s i - a m • j i) ∧ Function.Injective (F s i - (-a m) • j i) :=
    fun m s hs i => (hgood (p m) s (hstep m s hs) i).1
  have hle : ∀ m, u m ≤ u (m + 1) := fun m => hmono m.le_succ
  have hL : ∀ m i, ∃ (η : ℝ) (W : Submodule ℝ (X i)), m < N → 0 < η ∧
      HasWindow (j i : X i →ₗ[ℝ] 𝓗 i) (F (u m) i : X i →ₗ[ℝ] 𝓗 i)
        ((a m - δ) / 2) ((a m + δ) / 2) η W := fun m i => by
    by_cases hm : m < N
    · obtain ⟨η, hη, W, hW⟩ := hnode m hm.le m i (hinj m _ ⟨le_rfl, hle m⟩ i).1
      exact ⟨η, W, fun _ => ⟨hη, hW⟩⟩
    · exact ⟨0, ⊥, fun h => absurd h hm⟩
  have hR : ∀ m i, ∃ (η : ℝ) (W : Submodule ℝ (X i)), m < N → 0 < η ∧
      HasWindow (j i : X i →ₗ[ℝ] 𝓗 i) (F (u (m + 1)) i : X i →ₗ[ℝ] 𝓗 i)
        ((a m - δ) / 2) ((a m + δ) / 2) η W := fun m i => by
    by_cases hm : m < N
    · obtain ⟨η, hη, W, hW⟩ := hnode (m + 1) hm m i (hinj m _ ⟨hle m, le_rfl⟩ i).1
      exact ⟨η, W, fun _ => ⟨hη, hW⟩⟩
    · exact ⟨0, ⊥, fun h => absurd h hm⟩
  choose ηL W₀ hW₀ using hL
  choose ηR W₁ hW₁ using hR
  choose η₀ hη₀ hB₀ using fun i => (hδends i).1.2
  choose η₁ hη₁ hB₁ using fun i => (hδends i).2.2
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), δ + η < g ∧ η ≤ δ ∧ (∀ i, η ≤ η₀ i ∧ η ≤ η₁ i) ∧
      ∀ m ∈ {m | m < N}, a m + η < g ∧ η ≤ a m ∧ η ≤ mar (p m) ∧
        ∀ i, η ≤ ηL m i ∧ η ≤ ηR m i := by
    have ev : ∀ {b : ℝ}, 0 < b → ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ b := fun hb =>
      nhdsWithin_le_nhds (Iic_mem_nhds hb)
    have ev' : ∀ {c : ℝ}, c < g → ∀ᶠ η in 𝓝[>] (0 : ℝ), c + η < g := fun {c} hc =>
      Eventually.mono (nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 hc))) fun η hη => by
        linarith [show η < g - c from hη]
    exact (ev' hδg).and ((ev hδ).and ((eventually_all.2 fun i =>
      (ev (hη₀ i)).and (ev (hη₁ i))).and ((finite_lt_nat N).eventually_all.2 fun m hm =>
        (ev' (hag m)).and ((ev (ha0 m)).and ((ev (hmar _)).and (eventually_all.2 fun i =>
          (ev (hW₀ m i hm).1).and (ev (hW₁ m i hm).1)))))))
  obtain ⟨η, ⟨hδη, hηδ, hηe, hηs⟩, hη⟩ := (hsmall.and self_mem_nhdsWithin).exists
  replace hη : (0 : ℝ) < η := hη
  refine ⟨N, u, a, δ, η, fun m => Wf (p m), W₀, W₁, hδη.le, fun m hm => (hηs m hm).1.le,
    by simp [hu, hv0], by simp [hu, hN N le_rfl], fun m _ => hle m, hη, hηδ,
    fun m hm => (hηs m hm).2.1,
    fun m hm s hs i => ((hgood (p m) s (hstep m s hs) i).2).mono (hηs m hm).2.2.1,
    fun m hm i => (hW₀ m i hm).2.mono ((hηs m hm).2.2.2 i).1,
    fun m hm i => (hW₁ m i hm).2.mono ((hηs m hm).2.2.2 i).2,
    fun i => ⟨(hB₀ i).mono (hηe i).1, (hB₁ i).mono (hηe i).2⟩, fun i => ?_⟩
  have hline : ∀ s : ℝ, lineMap (0 : ℝ) 1 s = s := fun s => by
    simp [lineMap_apply_module]
  have hcount : ∀ s ∈ Icc (0 : ℝ) 1, (∀ μ ∈ Icc (-δ) δ, Function.Injective (F s i - μ • j i)) →
      eigenCount (toPMap (j i) (F s i)) (Ico (-δ) 0) = 0 := fun s hs hall => by
    have h0 : spectralSubspace (toPMap (j i) (F s i)) (Ico (-δ) 0) = ⊥ :=
      eq_bot_iff.2 (iSup₂_le fun μ hμ => ((CompactResolvent.eigenspace_toPMap_eq_bot_iff
        (hgr s hs i).injective).2 (hall μ ⟨hμ.1, by linarith [hμ.2]⟩)).le)
    rw [eigenCount, h0, finrank_bot]
  rw [segmentFlow_eq_sum_eigenCount (convex_Icc 0 1) (hF i) (fun s hs => hgr s hs i)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) hδ.le hδg
    (u := u) (a := a) (k := N) (by simp [hu, hv0]) (by simp [hu, hN N le_rfl])
    (fun m _ => hle m) (fun m _ => ha0 m) (fun m _ => hag m)
    (fun m _ s hs => by rw [hline]; exact hinj m s hs i)
    ((hcount 1 (right_mem_Icc.2 zero_le_one) (hδends i).2.1).trans
      (hcount 0 (left_mem_Icc.2 zero_le_one) (hδends i).1.1).symm)]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  have hgw : |(a m - δ) / 2| + (a m + δ) / 2 < g := by
    rcases abs_cases ((a m - δ) / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith [hag m]
  have e1 := (hW₁ m i hm').2.eigenCount_eq (hgr _ (huI (m + 1)) i) (hW₁ m i hm').1
    (by linarith [ha0 m]) hgw
  have e0 := (hW₀ m i hm').2.eigenCount_eq (hgr _ (huI m) i) (hW₀ m i hm').1
    (by linarith [ha0 m]) hgw
  rw [show (a m - δ) / 2 - (a m + δ) / 2 = -δ by ring,
    show (a m - δ) / 2 + (a m + δ) / 2 = a m by ring] at e0 e1
  simp only [hline, e0, e1]

end GapResolvent

end SpectralFlow
