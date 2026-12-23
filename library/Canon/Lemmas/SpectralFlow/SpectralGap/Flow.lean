/-
The spectral flow of families of operators with a gap in the essential spectrum.
-/
import Canon.Lemmas.SpectralFlow.SpectralGap.Window
import Canon.Lemmas.SpectralFlow.CompactResolvent.Segment

/-!
# Spectral flow in a gap

A continuous family of self-adjoint operators with discrete spectrum in a fixed gap about zero has
gap levels inside the gap, so it has a spectral flow, invariant under homotopies along which the
kernels at the ends keep their dimension.  On a convex parameter space the flows along segments
form a cocycle, and they are counted by windows from a small negative level at the nodes.

## Main results

* `SpectralFlow.GapResolvent.exists_isSpectralFlow`: existence.
* `SpectralFlow.GapResolvent.isSpectralFlow_of_homotopy`: homotopy invariance.
* `SpectralFlow.GapResolvent.segmentFlow_add`: the cocycle.
* `SpectralFlow.GapResolvent.segmentFlow_map`: symmetries.
* `SpectralFlow.GapResolvent.segmentFlow_eq_sum_eigenCount`: the count by shifted windows.
-/

open Module Filter Topology Set AffineMap
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow.GapResolvent

open CompactResolvent (toPMap)

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗} {g : ℝ}
  {F : ℝ → X →L[ℝ] 𝓗}

/-- A level in the gap that is, with either sign, never an eigenvalue over an interval is a gap
level. -/
theorem isGapLevel {σ τ a : ℝ} (ha : 0 < a) (hag : a < g) (hcont : ContinuousOn F (Icc σ τ))
    (hreg : ∀ t ∈ Icc σ τ, GapResolvent j (F t) g)
    (hgap : ∀ t ∈ Icc σ τ, Function.Injective (F t - a • j) ∧
      Function.Injective (F t - (-a) • j)) :
    IsGapLevel (fun t => toPMap j (F t)) σ τ a := by
  refine ⟨ha, fun t ht =>
    ⟨(CompactResolvent.eigenspace_toPMap_eq_bot_iff (hreg t ht).injective).mpr (hgap t ht).1,
      (CompactResolvent.eigenspace_toPMap_eq_bot_iff (hreg t ht).injective).mpr (hgap t ht).2,
      (hreg t ht).finiteDimensional_spectralSubspace (by linarith) hag,
      fun x hxI y hyI hx hy => ?_⟩⟩
  exact (hreg t ht).eventually_eigenCount_eq (hcont t ht)
    (eventually_nhdsWithin_of_forall hreg) (by linarith [hxI.1]) (by linarith [hyI.2])
    ((CompactResolvent.eigenspace_toPMap_eq_bot_iff (hreg t ht).injective).mp hx)
    ((CompactResolvent.eigenspace_toPMap_eq_bot_iff (hreg t ht).injective).mp hy)

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- Below every positive bound in the gap some level is, with either sign, no eigenvalue. -/
theorem exists_pos_level (h : GapResolvent j T g) {b : ℝ} (hb : 0 < b) (hbg : b ≤ g) :
    ∃ a, 0 < a ∧ a < b ∧ Function.Injective (T - a • j) ∧ Function.Injective (T - (-a) • j) := by
  obtain ⟨a, ha, han⟩ := (Icc_infinite (by linarith : b / 4 < b / 2)).exists_notMem_finite
    ((h.finite_eigenvalues_Icc (x := b / 4) (y := b / 2) (by linarith) (by linarith)).union
      ((h.finite_eigenvalues_Icc (x := -(b / 2)) (y := -(b / 4)) (by linarith) (by linarith)).image
        fun μ => -μ))
  simp only [mem_union, mem_image, not_or, not_exists, not_and] at han
  refine ⟨a, by linarith [ha.1], by linarith [ha.2], not_not.mp fun hn => han.1 ⟨ha, hn⟩,
    not_not.mp fun hn => han.2 (-a) ⟨⟨by linarith [ha.2], by linarith [ha.1]⟩, hn⟩ (neg_neg a)⟩

/-- A continuous family has a partition with gap levels. -/
theorem exists_partition {α β : ℝ} (hαβ : α ≤ β) (hcont : ContinuousOn F (Icc α β))
    (hg : 0 < g) (hreg : ∀ t ∈ Icc α β, GapResolvent j (F t) g) :
    ∃ (k : ℕ) (t a : ℕ → ℝ), t 0 = α ∧ t k = β ∧ (∀ i, t i ∈ Icc α β) ∧
      ∀ i, t i ≤ t (i + 1) ∧ (0 < a i ∧ a i < g) ∧ ∀ s ∈ Icc (t i) (t (i + 1)),
        Function.Injective (F s - a i • j) ∧ Function.Injective (F s - (-a i) • j) := by
  have key : ∀ t : Icc α β, ∃ U : Set ℝ, ∃ a : ℝ, IsOpen U ∧ (t : ℝ) ∈ U ∧ (0 < a ∧ a < g) ∧
      ∀ s ∈ U ∩ Icc α β, Function.Injective (F s - a • j) ∧
        Function.Injective (F s - (-a) • j) := by
    rintro ⟨t, ht⟩
    obtain ⟨a, ha, hag, h1, h2⟩ := (hreg t ht).exists_pos_level hg le_rfl
    obtain ⟨U, hU, htU, hsub⟩ := mem_nhdsWithin.mp
      (((hreg t ht).eventually_injective (hcont t ht) (by rwa [abs_of_pos ha]) h1).and
        ((hreg t ht).eventually_injective (hcont t ht) (by rwa [abs_neg, abs_of_pos ha]) h2))
    exact ⟨U, a, hU, htU, ⟨ha, hag⟩, fun s hs => hsub hs⟩
  choose U a hU hmem ha hgap using key
  obtain ⟨u, hu0, hmono, ⟨k, hk⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc hαβ
    (c := fun i => Subtype.val ⁻¹' U i) (fun i => (hU i).preimage continuous_subtype_val)
    (fun x _ => mem_iUnion.mpr ⟨x, hmem x⟩)
  choose i hi using hsub
  refine ⟨k, fun n => (u n : ℝ), fun n => a (i n), hu0, by simp [hk k le_rfl], fun n => (u n).2,
    fun n => ⟨hmono n.le_succ, ha _, fun s hs => ?_⟩⟩
  have hsI : s ∈ Icc α β := Icc_subset_Icc (u n).2.1 (u (n + 1)).2.2 hs
  exact hgap _ s ⟨hi n (show (⟨s, hsI⟩ : Icc α β) ∈ Icc (u n) (u (n + 1)) from hs), hsI⟩

/-- **Existence of the spectral flow** of a family of partially defined operators whose
eigenspaces are the images under an injective map of those of a continuous family of self-adjoint
operators with compact resolvent. -/
theorem exists_isSpectralFlow {V : Type*} [AddCommGroup V] [Module ℝ V] {α β : ℝ} (hαβ : α ≤ β)
    (hcont : ContinuousOn F (Icc α β)) (hg : 0 < g) (hreg : ∀ t ∈ Icc α β, GapResolvent j (F t) g)
    (e : 𝓗 →ₗ[ℝ] V) (he : Function.Injective e) {D : ℝ → (V →ₗ.[ℝ] V)}
    (hD : ∀ t ∈ Icc α β, ∀ μ, eigenspace (D t) μ = (eigenspace (toPMap j (F t)) μ).map e) :
    ∃ n, IsSpectralFlow D α β n := by
  obtain ⟨k, t, a, h0, hk, htI, hstep⟩ := exists_partition hαβ hcont hg hreg
  refine ⟨_, k, t, a, h0, hk, fun i _ => ⟨(hstep i).1, ?_⟩, rfl⟩
  have hsub : Icc (t i) (t (i + 1)) ⊆ Icc α β := Icc_subset_Icc (htI i).1 (htI (i + 1)).2
  exact IsGapLevel.of_eigenspace_eq_map e he (fun s hs μ _ => hD s (hsub hs) μ)
    (isGapLevel (hstep i).2.1.1 (hstep i).2.1.2 (hcont.mono hsub) (fun s hs => hreg s (hsub hs))
        (hstep i).2.2)

/-- A window from `-δ` to `a` splits at zero. -/
theorem eigenCount_Icc_neg_eq_add (h : GapResolvent j T g) {δ a : ℝ} (hδ : 0 ≤ δ) (hδg : δ < g)
    (ha : 0 ≤ a) (hag : a < g) :
    eigenCount (toPMap j T) (Icc (-δ) a) =
      eigenCount (toPMap j T) (Ico (-δ) 0) + eigenCount (toPMap j T) (Icc 0 a) := by
  have := h.finiteDimensional_spectralSubspace (x := -δ) (y := a) (by linarith) hag
  have h1 : Ico (-δ) 0 ⊆ Icc (-δ) a := fun x hx => ⟨hx.1, hx.2.le.trans ha⟩
  have := Submodule.finiteDimensional_of_le (spectralSubspace_mono (toPMap j T) h1)
  have := h.finiteDimensional_spectralSubspace (x := 0) (y := a) (by linarith) hag
  rw [← Ico_union_Icc_eq_Icc (neg_nonpos.mpr hδ) ha, eigenCount_union]
  exact Set.disjoint_left.mpr fun x hx hx' => absurd hx'.1 (not_le.mpr hx.2)

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- Just off zero there are no eigenvalues. -/
theorem eventually_forall_injective (h : GapResolvent j T g) (hg : 0 < g) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ∀ μ : ℝ, μ ∈ Icc (-δ) δ → μ ≠ 0 → Function.Injective (T - μ • j) := by
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ μ ∈ {μ : ℝ | μ ∈ Icc (-(g / 2)) (g / 2) ∧ ¬ Function.Injective (T - μ • j)},
        μ = 0 ∨ δ < |μ| := by
    refine (h.finite_eigenvalues _ (half_lt_self hg)).eventually_all.mpr fun μ _ => ?_
    rcases eq_or_ne μ 0 with rfl | hμ
    · exact Eventually.of_forall fun δ => Or.inl rfl
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (abs_pos.mpr hμ))] with δ hδ
      exact Or.inr hδ
  filter_upwards [hev, nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hg))] with δ hδ hδ1 μ hμ hμ0
  by_contra hne
  have hδ1' : δ < g / 2 := hδ1
  rcases hδ μ ⟨⟨by linarith [hμ.1], by linarith [hμ.2]⟩, hne⟩ with h | h
  · exact hμ0 h
  · exact absurd (abs_le.mpr ⟨hμ.1, hμ.2⟩) (not_le.mpr h)

/-- Operators that tend to `T` and have as large a kernel have no small negative eigenvalues. -/
theorem eventually_eigenCount_Ico_neg_eq_zero (h : GapResolvent j T g) {ι : Type*} {l : Filter ι}
    {F : ι → X →L[ℝ] 𝓗} (hF : Tendsto F l (𝓝 T)) (hFc : ∀ᶠ i in l, GapResolvent j (F i) g)
    (hker : ∀ᶠ i in l, eigenCount (toPMap j (F i)) {0} = eigenCount (toPMap j T) {0})
    {δ : ℝ} (hδ : 0 < δ) (hδg : δ < g)
        (hoff : ∀ μ ∈ Icc (-δ) δ, μ ≠ 0 → Function.Injective (T - μ • j)) :
    ∀ᶠ i in l, eigenCount (toPMap j (F i)) (Ico (-δ) 0) = 0 := by
  have h1 : eigenCount (toPMap j T) (Icc (-δ) δ) = eigenCount (toPMap j T) {0} :=
    congrArg (fun W : Submodule ℝ 𝓗 => finrank ℝ W) (spectralSubspace_eq_of_subset _
      (singleton_subset_iff.mpr ⟨by linarith, hδ.le⟩) fun μ hμ hne =>
        (CompactResolvent.eigenspace_toPMap_eq_bot_iff h.injective).mpr (hoff μ hμ hne))
  filter_upwards [h.eventually_eigenCount_eq hF hFc (by linarith) hδg
      (hoff (-δ) ⟨le_rfl, by linarith⟩ (by linarith))
    (hoff δ ⟨by linarith, le_rfl⟩ hδ.ne'), hker, hFc] with i hi hik hiR
  have := hiR.finiteDimensional_spectralSubspace (x := 0) (y := δ) (by linarith) hδg
  have hle : eigenCount (toPMap j (F i)) {0} ≤ eigenCount (toPMap j (F i)) (Icc 0 δ) :=
    Submodule.finrank_mono (spectralSubspace_mono _ (singleton_subset_iff.mpr ⟨le_rfl, hδ.le⟩))
  rw [hiR.eigenCount_Icc_neg_eq_add hδ.le hδg hδ.le hδg, h1, ← hik] at hi
  omega

variable {G : ℝ → ℝ → X →L[ℝ] 𝓗} {α β γ ν : ℝ}
  {V : Type*} [AddCommGroup V] [Module ℝ V] {D : ℝ → ℝ → (V →ₗ.[ℝ] V)}

/-- Along a homotopy the spectral flow is locally constant if the kernels at the ends keep their
dimension. -/
theorem eventually_isSpectralFlow_of_homotopy (hαβ : α ≤ β) (e : 𝓗 →ₗ[ℝ] V)
    (he : Function.Injective e)
    (hD : ∀ u ∈ Icc γ ν, ∀ t ∈ Icc α β, ∀ μ,
      eigenspace (D u t) μ = (eigenspace (toPMap j (G u t)) μ).map e)
    (hg : 0 < g) (hreg : ∀ u ∈ Icc γ ν, ∀ t ∈ Icc α β, GapResolvent j (G u t) g)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Icc γ ν ×ˢ Icc α β))
    {u₀ : ℝ} (hu₀ : u₀ ∈ Icc γ ν)
    (hends : ∀ t ∈ ({α, β} : Set ℝ), ∀ᶠ u in 𝓝[Icc γ ν] u₀,
      eigenCount (toPMap j (G u t)) {0} = eigenCount (toPMap j (G u₀ t)) {0}) :
    ∃ n, ∀ᶠ u in 𝓝[Icc γ ν] u₀, IsSpectralFlow (D u) α β n := by
  have hct : ∀ u ∈ Icc γ ν, ContinuousOn (G u) (Icc α β) := fun u hu =>
    hcont.comp (by fun_prop : ContinuousOn (fun t : ℝ => (u, t)) (Icc α β))
      fun t ht => ⟨hu, ht⟩
  have hcu : ∀ t ∈ Icc α β, Tendsto (fun u => G u t) (𝓝[Icc γ ν] u₀) (𝓝 (G u₀ t)) := fun t ht =>
    (hcont.comp (by fun_prop : ContinuousOn (fun u : ℝ => (u, t)) (Icc γ ν))
      fun u hu => ⟨hu, ht⟩) u₀ hu₀
  obtain ⟨k, t, a, ht0, htk, htI, hstep⟩ := exists_partition hαβ (hct u₀ hu₀) hg (hreg u₀ hu₀)
  have hru : ∀ i, ∀ᶠ u in 𝓝[Icc γ ν] u₀, GapResolvent j (G u (t i)) g := fun i =>
    eventually_mem_nhdsWithin.mono fun u hu => hreg u hu _ (htI i)
  have hsm : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < g := nhdsWithin_le_nhds (Iio_mem_nhds hg)
  obtain ⟨δ, ⟨hδ, hδg⟩, hδ0⟩ := ((((Finset.range (k + 1)).eventually_all).mpr fun i _ =>
    (hreg u₀ hu₀ _ (htI i)).eventually_forall_injective hg).and hsm).and
      self_mem_nhdsWithin |>.exists
  replace hδ0 : (0 : ℝ) < δ := hδ0
  have hoff : ∀ i ≤ k, Function.Injective (G u₀ (t i) - (-δ) • j) := fun i hi =>
    hδ i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) (-δ) ⟨le_rfl, by linarith⟩ (by linarith)
  set C : ℝ → ℕ → Set ℝ → ℤ := fun u i w => (eigenCount (toPMap j (G u (t i))) w : ℤ) with hC
  refine ⟨∑ i ∈ Finset.range k,
    (C u₀ (i + 1) (Icc (-δ) (a i)) - C u₀ i (Icc (-δ) (a i))), ?_⟩
  have habs : ∀ i, |a i| < g ∧ |(-a i)| < g := fun i =>
    ⟨(abs_of_pos (hstep i).2.1.1).trans_lt (hstep i).2.1.2,
      ((abs_neg _).trans (abs_of_pos (hstep i).2.1.1)).trans_lt (hstep i).2.1.2⟩
  have hgap : ∀ i, ∀ᶠ u in 𝓝[Icc γ ν] u₀, ∀ s ∈ Icc (t i) (t (i + 1)),
      Function.Injective (G u s - a i • j) ∧ Function.Injective (G u s - (-a i) • j) := by
    intro i
    have hsub : Icc (t i) (t (i + 1)) ⊆ Icc α β := Icc_subset_Icc (htI i).1 (htI (i + 1)).2
    have hnear : ∀ s ∈ Icc (t i) (t (i + 1)), ∀ᶠ p : ℝ × ℝ in
        𝓝[Icc γ ν ×ˢ Icc α β] (u₀, s),
          Function.Injective (G p.1 p.2 - a i • j) ∧ Function.Injective (G p.1 p.2 - (-a i) • j) :=
      fun s hs =>
        ((hreg u₀ hu₀ s (hsub hs)).eventually_injective (hcont (u₀, s) ⟨hu₀, hsub hs⟩)
          (habs i).1 ((hstep i).2.2 s hs).1).and
        ((hreg u₀ hu₀ s (hsub hs)).eventually_injective (hcont (u₀, s) ⟨hu₀, hsub hs⟩)
          (habs i).2 ((hstep i).2.2 s hs).2)
    have htube := isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun u s => u ∈ Icc γ ν → s ∈ Icc α β →
        Function.Injective (G u s - a i • j) ∧ Function.Injective (G u s - (-a i) • j))
      (x₀ := u₀) fun s hs => by
        filter_upwards [eventually_nhdsWithin_iff.mp (hnear s hs)] with p hp h1 h2
        exact hp ⟨h1, h2⟩
    filter_upwards [nhdsWithin_le_nhds htube, self_mem_nhdsWithin] with u hu huI s hs
    exact hu s hs huI (hsub hs)
  have hnode : ∀ᶠ u in 𝓝[Icc γ ν] u₀, ∀ i ∈ Finset.range k,
      C u (i + 1) (Icc (-δ) (a i)) = C u₀ (i + 1) (Icc (-δ) (a i)) ∧
        C u i (Icc (-δ) (a i)) = C u₀ i (Icc (-δ) (a i)) := by
    refine (eventually_all_finset _).mpr fun i hi => ?_
    have hik : i < k := Finset.mem_range.mp hi
    refine (((hreg u₀ hu₀ _ (htI (i + 1))).eventually_eigenCount_eq (hcu _ (htI _)) (hru _)
      (by linarith) (hstep i).2.1.2 (hoff _ hik) ((hstep i).2.2 _ ⟨(hstep i).1, le_rfl⟩).1).and
      ((hreg u₀ hu₀ _ (htI i)).eventually_eigenCount_eq (hcu _ (htI _)) (hru _)
      (by linarith) (hstep i).2.1.2 (hoff _ hik.le) ((hstep i).2.2 _ ⟨le_rfl, (hstep i).1⟩).1)).mono
          fun u hu => ?_
    exact ⟨congrArg Nat.cast hu.1, congrArg Nat.cast hu.2⟩
  have hend : ∀ i ≤ k, t i ∈ ({α, β} : Set ℝ) →
      ∀ᶠ u in 𝓝[Icc γ ν] u₀, C u i (Ico (-δ) 0) = 0 := fun i hi hmem =>
    ((hreg u₀ hu₀ _ (htI i)).eventually_eigenCount_Ico_neg_eq_zero (hcu _ (htI i)) (hru i)
      (hends _ hmem) hδ0 hδg (hδ i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))).mono
        fun u hu => Int.natCast_eq_zero.mpr hu
  filter_upwards [self_mem_nhdsWithin, (eventually_all_finset (Finset.range k)).mpr fun i _ =>
    hgap i, hnode, hend 0 k.zero_le (by simp [ht0]), hend k le_rfl (by simp [htk])]
    with u hu hg hn h0 hβ
  refine ⟨k, t, a, ht0, htk, fun i hi => ⟨(hstep i).1, ?_⟩, ?_⟩
  · have hsub : Icc (t i) (t (i + 1)) ⊆ Icc α β := Icc_subset_Icc (htI i).1 (htI (i + 1)).2
    exact IsGapLevel.of_eigenspace_eq_map e he (fun s hs μ _ => hD u hu s (hsub hs) μ)
      (isGapLevel (hstep i).2.1.1 (hstep i).2.1.2 ((hct u hu).mono hsub)
          (fun s hs => hreg u hu s (hsub hs))
        (hg i (Finset.mem_range.mpr hi)))
  · have htel : ∀ i ∈ Finset.range k,
        (eigenCount (D u (t (i + 1))) (Icc 0 (a i)) : ℤ) -
          (eigenCount (D u (t i)) (Icc 0 (a i)) : ℤ) =
        (C u₀ (i + 1) (Icc (-δ) (a i)) - C u₀ i (Icc (-δ) (a i))) -
          (C u (i + 1) (Ico (-δ) 0) - C u i (Ico (-δ) 0)) := by
      intro i hi
      rw [← (hn i hi).1, ← (hn i hi).2,
        eigenCount_eq_of_forall_eigenspace e he fun μ _ => hD u hu _ (htI (i + 1)) μ,
        eigenCount_eq_of_forall_eigenspace e he fun μ _ => hD u hu _ (htI i) μ]
      simp only [hC, (hreg u hu _ (htI (i + 1))).eigenCount_Icc_neg_eq_add hδ0.le hδg
          (hstep i).2.1.1.le (hstep i).2.1.2,
        (hreg u hu _ (htI i)).eigenCount_Icc_neg_eq_add hδ0.le hδg (hstep i).2.1.1.le
            (hstep i).2.1.2, Nat.cast_add]
      ring
    have h2 := Finset.sum_range_sub (fun i => C u i (Ico (-δ) 0)) k
    simp only [h0, hβ, sub_self, Finset.sum_sub_distrib] at h2
    rw [Finset.sum_congr rfl htel]
    simp only [Finset.sum_sub_distrib]
    linarith

/-- **Homotopy invariance of the spectral flow**: if the multiplicity of zero at both ends does
not depend on the parameter, all the families have the same spectral flow. -/
theorem isSpectralFlow_of_homotopy (hαβ : α ≤ β) (e : 𝓗 →ₗ[ℝ] V) (he : Function.Injective e)
    (hD : ∀ u ∈ Icc γ ν, ∀ t ∈ Icc α β, ∀ μ,
      eigenspace (D u t) μ = (eigenspace (toPMap j (G u t)) μ).map e)
    (hg : 0 < g) (hreg : ∀ u ∈ Icc γ ν, ∀ t ∈ Icc α β, GapResolvent j (G u t) g)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Icc γ ν ×ˢ Icc α β))
    (hends : ∀ u ∈ Icc γ ν, ∀ t ∈ ({α, β} : Set ℝ),
      eigenCount (toPMap j (G u t)) {0} = eigenCount (toPMap j (G γ t)) {0})
    {u u' : ℝ} (hu : u ∈ Icc γ ν) (hu' : u' ∈ Icc γ ν) {n : ℤ}
    (h : IsSpectralFlow (D u) α β n) : IsSpectralFlow (D u') α β n := by
  classical
  have hloc := fun w (hw : w ∈ Icc γ ν) =>
    eventually_isSpectralFlow_of_homotopy hαβ e he hD hg hreg hcont hw fun t ht =>
      eventually_mem_nhdsWithin.mono fun x hx => (hends x hx t ht).trans (hends w hw t ht).symm
  have hex : ∀ w ∈ Icc γ ν, ∃ m, IsSpectralFlow (D w) α β m := fun w hw => by
    obtain ⟨m, hm⟩ := hloc w hw
    exact ⟨m, hm.self_of_nhdsWithin hw⟩
  choose F hFs using hex
  have hFc : ContinuousOn (fun w => if hw : w ∈ Icc γ ν then F w hw else 0) (Icc γ ν) := by
    intro w hw
    obtain ⟨m, hm⟩ := hloc w hw
    refine (continuousWithinAt_const (b := m)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hm, self_mem_nhdsWithin] with x hx hxI
      simp only [dif_pos hxI]
      exact (hFs x hxI).unique hx
    · simp only [dif_pos hw]
      exact (hFs w hw).unique (hm.self_of_nhdsWithin hw)
  have hc := isPreconnected_Icc.constant hFc hu hu'
  simp only [dif_pos hu, dif_pos hu'] at hc
  rw [← (hFs u hu).unique h, hc]
  exact hFs u' hu'

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : Y → X →L[ℝ] 𝓗} {C : Set Y}
  (hC : Convex ℝ C) (hS : ContinuousOn S C) (hg : 0 < g) (hcr : ∀ p ∈ C, GapResolvent j (S p) g)

include hC hS hcr hg in
/-- Every segment has its spectral flow. -/
theorem isSpectralFlow_segmentFlow {x y : Y} (hx : x ∈ C) (hy : y ∈ C) :
    IsSpectralFlow (fun t => toPMap j (S (lineMap x y t))) 0 1 (segmentFlow j S x y) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, lineMap x y t ∈ C := fun t ht => hC.lineMap_mem hx hy ht
  obtain ⟨n, hn⟩ := exists_isSpectralFlow (F := fun t => S (lineMap x y t)) zero_le_one
    (hS.comp lineMap_continuous.continuousOn hmem) hg (fun t ht => hcr _ (hmem t ht))
    LinearMap.id Function.injective_id (D := fun t => toPMap j (S (lineMap x y t)))
    fun _ _ _ => (Submodule.map_id _).symm
  rwa [segmentFlow_eq hn]

include hC hS hcr hg in
/-- A segment along which the kernels keep their dimension has no flow. -/
theorem segmentFlow_eq_zero {x y : Y} (hx : x ∈ C) (hy : y ∈ C)
    (hker : ∀ t ∈ Icc (0 : ℝ) 1, eigenCount (toPMap j (S (lineMap x y t))) {0} =
      eigenCount (toPMap j (S x)) {0}) : segmentFlow j S x y = 0 := by
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, u * t ∈ Icc (0 : ℝ) 1 :=
    fun u hu t ht => ⟨mul_nonneg hu.1 ht.1, mul_le_one₀ hu.2 ht.1 ht.2⟩
  have hcont : ContinuousOn (fun p : ℝ × ℝ => S (lineMap x y (p.1 * p.2)))
      (Icc 0 1 ×ˢ Icc 0 1) :=
    hS.comp (lineMap_continuous.comp (continuous_fst.mul continuous_snd)).continuousOn
      fun p hp => hC.lineMap_mem hx hy (hmem _ hp.1 _ hp.2)
  refine segmentFlow_eq ?_
  obtain ⟨n, hn⟩ := exists_isSpectralFlow (F := fun _ : ℝ => S x) zero_le_one continuousOn_const
    hg (fun _ _ => hcr x hx) LinearMap.id Function.injective_id (D := fun _ => toPMap j (S x))
    fun _ _ _ => (Submodule.map_id _).symm
  obtain rfl := hn.eq_zero_of_constant
  have h := isSpectralFlow_of_homotopy (G := fun u t => S (lineMap x y (u * t)))
    (D := fun u t => toPMap j (S (lineMap x y (u * t)))) (γ := 0) (ν := 1) zero_le_one LinearMap.id
    Function.injective_id (fun _ _ _ _ _ => (Submodule.map_id _).symm)
    hg (fun u hu t ht => hcr _ (hC.lineMap_mem hx hy (hmem u hu t ht))) hcont
    (fun u hu t ht => ?_) (u := 0) (u' := 1) (n := 0) (by simp) (by simp) (by simpa using hn)
  · simpa using h
  · rcases ht with rfl | rfl
    · simp
    · simpa using hker u hu

include hC hS hcr hg in
/-- **The flows along segments form a cocycle.** -/
theorem segmentFlow_add {x y z : Y} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) :
    segmentFlow j S x y + segmentFlow j S y z = segmentFlow j S x z := by
  set P₀ : ℝ → Y := fun t => min t (2 - t) • (y - x) + max 0 (t - 1) • (z - x) + x with hP₀
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, P₀ t = lineMap x y t := fun t ht => by
    simp only [hP₀, lineMap_apply_module', min_eq_left (show t ≤ 2 - t by linarith [ht.2]),
      max_eq_left (show t - 1 ≤ 0 by linarith [ht.2])]
    module
  have h1 : ∀ t ∈ Icc (1 : ℝ) 2, P₀ t = lineMap y z (t - 1) := fun t ht => by
    simp only [hP₀, lineMap_apply_module', min_eq_right (show 2 - t ≤ t by linarith [ht.1]),
      max_eq_right (show 0 ≤ t - 1 by linarith [ht.1])]
    module
  set P : ℝ → ℝ → Y := fun u t => lineMap (P₀ t) (lineMap x z (t / 2)) u with hP
  have hPC : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 2, P u t ∈ C := fun u hu t ht => by
    refine hC.lineMap_mem ?_ (hC.lineMap_mem hx hz ⟨by linarith [ht.1], by linarith [ht.2]⟩) hu
    rcases le_total t 1 with h | h
    · rw [h0 t ⟨ht.1, h⟩]
      exact hC.lineMap_mem hx hy ⟨ht.1, h⟩
    · rw [h1 t ⟨h, ht.2⟩]
      exact hC.lineMap_mem hy hz ⟨by linarith, by linarith [ht.2]⟩
  have hend : ∀ u, P u 0 = x ∧ P u 2 = z := fun u => by
    simp only [hP, h0 0 (by simp), h1 2 (by norm_num)]
    norm_num
  have hleft : IsSpectralFlow (fun t => toPMap j (S (P 0 t))) 0 2
      (segmentFlow j S x y + segmentFlow j S y z) := by
    refine ((isSpectralFlow_segmentFlow hC hS hg hcr hx hy).congr_family fun t ht => ?_).append
      (IsSpectralFlow.congr_family (D := fun t => toPMap j (S (lineMap y z (t - 1))))
        (fun t ht => ?_) ?_)
    · simp [hP, h0 t ht]
    · simp [hP, h1 t ht]
    · have h := IsSpectralFlow.shift (D := fun t => toPMap j (S (lineMap y z (t - 1)))) (α := 0)
        (β := 1) 1 (by simpa using isSpectralFlow_segmentFlow hC hS hg hcr hy hz)
      norm_num at h
      exact h
  have hright : IsSpectralFlow (fun t => toPMap j (S (P 1 t))) 0 2 (segmentFlow j S x z) := by
    have h := IsSpectralFlow.comp_mul (D := fun t => toPMap j (S (lineMap x z t))) (α := 0)
      (β := 2) (c := 1 / 2) (by norm_num)
      (by norm_num; exact isSpectralFlow_segmentFlow hC hS hg hcr hx hz)
    refine h.congr_family fun t _ => ?_
    simp only [hP, lineMap_apply_one]
    congr 3
    ring
  have hPc : Continuous fun p : ℝ × ℝ => P p.1 p.2 := by
    simp only [hP, hP₀, lineMap_apply_module']
    fun_prop
  refine (isSpectralFlow_of_homotopy (G := fun u t => S (P u t))
    (D := fun u t => toPMap j (S (P u t))) (γ := 0) (ν := 1) (by norm_num : (0 : ℝ) ≤ 2)
    LinearMap.id Function.injective_id (fun _ _ _ _ _ => (Submodule.map_id _).symm)
    hg (fun u hu t ht => hcr _ (hPC u hu t ht))
    (hS.comp hPc.continuousOn fun p hp => hPC _ hp.1 _ hp.2)
    (fun u _ t ht => ?_) (u := 0) (u' := 1) (by simp) (by simp) hleft).unique hright
  rcases ht with rfl | rfl
  · rw [(hend u).1, (hend 0).1]
  · rw [(hend u).2, (hend 0).2]

include hC hS hcr hg in
/-- The flow from a fixed point is constant near a point without kernel. -/
theorem eventually_segmentFlow_eq {x y : Y} (hx : x ∈ C) (hy : y ∈ C)
    (hinj : Function.Injective (S y)) :
    ∀ᶠ p in 𝓝[C] y, segmentFlow j S x p = segmentFlow j S x y := by
  have hev : ∀ᶠ p in 𝓝[C] y, Function.Injective (S p) := by
    simpa using (hcr y hy).eventually_injective (c := 0) (hS y hy) (by rwa [abs_zero])
        (by simpa using hinj)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  filter_upwards [inter_mem_nhdsWithin C (Metric.ball_mem_nhds y hr)] with p hp
  rw [← segmentFlow_add hC hS hg hcr hx hy hp.1, segmentFlow_eq_zero hC hS hg hcr hy hp.1 fun t ht
      => ?_,
    add_zero]
  rw [CompactResolvent.eigenCount_singleton_zero (hcr y hy).injective hinj,
    CompactResolvent.eigenCount_singleton_zero (hcr y hy).injective
        (hball ⟨(convex_ball y r).lineMap_mem
      (Metric.mem_ball_self hr) hp.2 ht, hC.lineMap_mem hy hp.1 ht⟩)]

include hC hS hcr hg in
/-- **A linear symmetry carries the flow along.** -/
theorem segmentFlow_map {x y x' y' : Y} (hx : x ∈ C) (hy : y ∈ C) (U : 𝓗 ≃ₗ[ℝ] 𝓗)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ μ, eigenspace (toPMap j (S (lineMap x' y' t))) μ =
      (eigenspace (toPMap j (S (lineMap x y t))) μ).map (U : 𝓗 →ₗ[ℝ] 𝓗)) :
    segmentFlow j S x' y' = segmentFlow j S x y := by
  set c : ℝ → ℝ := fun t => projIcc 0 1 zero_le_one t
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, c t = t := fun t ht => by simp [c, projIcc_of_mem _ ht]
  refine segmentFlow_eq (IsSpectralFlow.congr_family
    (D := fun t => toPMap j (S (lineMap x' y' (c t)))) (fun t ht => by rw [hc t ht]) ?_)
  refine IsSpectralFlow.of_eigenspace_eq_map U (fun t μ => h (c t) (projIcc 0 1 _ t).2 μ) ?_
  exact (isSpectralFlow_segmentFlow hC hS hg hcr hx hy).congr_family fun t ht => by rw [hc t ht]

include hC hS hcr in
/-- **The flow along a segment from shifted windows at the nodes.** -/
theorem segmentFlow_eq_sum_eigenCount {x y : Y} (hx : x ∈ C) (hy : y ∈ C) {k : ℕ} {u a : ℕ → ℝ}
    {δ : ℝ} (hδ : 0 ≤ δ) (hδg : δ < g) (hu0 : u 0 = 0) (huk : u k = 1)
    (hmono : ∀ m < k, u m ≤ u (m + 1))
    (ha : ∀ m < k, 0 < a m) (hag : ∀ m < k, a m < g)
    (hgap : ∀ m < k, ∀ s ∈ Icc (u m) (u (m + 1)),
      Function.Injective (S (lineMap x y s) - a m • j) ∧
        Function.Injective (S (lineMap x y s) - (-a m) • j))
    (hends : eigenCount (toPMap j (S y)) (Ico (-δ) 0) = eigenCount (toPMap j (S x)) (Ico (-δ) 0)) :
    segmentFlow j S x y = ∑ m ∈ Finset.range k,
      ((eigenCount (toPMap j (S (lineMap x y (u (m + 1))))) (Icc (-δ) (a m)) : ℤ) -
        eigenCount (toPMap j (S (lineMap x y (u m)))) (Icc (-δ) (a m))) := by
  have hle : ∀ l ≤ k, ∀ i ≤ l, u i ≤ u l := by
    intro l
    induction l with
    | zero =>
      intro _ i hi
      rw [Nat.le_zero.1 hi]
    | succ l ih =>
      intro hl i hi
      rcases Nat.lt_or_eq_of_le hi with h | h
      · exact (ih (Nat.le_of_succ_le hl) i (Nat.le_of_lt_succ h)).trans (hmono l hl)
      · rw [h]
  have hu : ∀ i ≤ k, u i ∈ Icc (0 : ℝ) 1 := fun i hi =>
    ⟨hu0 ▸ hle i hi 0 i.zero_le, huk ▸ hle k le_rfl i hi⟩
  have hmem : ∀ i ≤ k, lineMap x y (u i) ∈ C := fun i hi => hC.lineMap_mem hx hy (hu i hi)
  set N : ℕ → Set ℝ → ℤ := fun i w => (eigenCount (toPMap j (S (lineMap x y (u i)))) w : ℤ) with hN
  have hsplit : ∀ i ≤ k, ∀ b, 0 ≤ b → b < g →
      N i (Icc (-δ) b) = N i (Ico (-δ) 0) + N i (Icc 0 b) := fun i hi b hb hbg => by
    simp only [hN, (hcr _ (hmem i hi)).eigenCount_Icc_neg_eq_add hδ hδg hb hbg, Nat.cast_add]
  refine segmentFlow_eq ⟨k, u, a, hu0, huk, fun m hm => ⟨hmono m hm, ?_⟩, ?_⟩
  · have hsub : Icc (u m) (u (m + 1)) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (hu m hm.le).1 (hu _ hm).2
    exact isGapLevel (ha m hm) (hag m hm)
      (hS.comp lineMap_continuous.continuousOn fun s hs => hC.lineMap_mem hx hy (hsub hs))
      (fun s hs => hcr _ (hC.lineMap_mem hx hy (hsub hs))) (hgap m hm)
  · show (∑ m ∈ Finset.range k, (N (m + 1) (Icc (-δ) (a m)) - N m (Icc (-δ) (a m)))) =
      ∑ m ∈ Finset.range k, (N (m + 1) (Icc 0 (a m)) - N m (Icc 0 (a m)))
    have hterm : ∀ m ∈ Finset.range k, N (m + 1) (Icc (-δ) (a m)) - N m (Icc (-δ) (a m)) =
        (N (m + 1) (Ico (-δ) 0) - N m (Ico (-δ) 0)) +
          (N (m + 1) (Icc 0 (a m)) - N m (Icc 0 (a m))) := fun m hm => by
      have hm' := Finset.mem_range.1 hm
      rw [hsplit (m + 1) hm' _ (ha m hm').le (hag m hm'), hsplit m hm'.le _ (ha m hm').le
          (hag m hm')]
      ring
    have hzero : N k (Ico (-δ) 0) = N 0 (Ico (-δ) 0) := by
      simp only [hN, hu0, huk, lineMap_apply_zero, lineMap_apply_one, hends]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      Finset.sum_range_sub (fun i => N i (Ico (-δ) 0)) k, hzero, sub_self, zero_add]

end SpectralFlow.GapResolvent

end
