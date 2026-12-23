/-
Invariance of the spectral flow of families of operators with compact resolvent.
-/
import Mathlib.Topology.Compactness.Compact
import Canon.Lemmas.SpectralFlow.CompactResolvent.Flow

/-!
# Invariance of the spectral flow

A family without kernel has spectral flow zero, and the spectral flow of a continuous family of
self-adjoint operators with compact resolvent does not change under a homotopy along which the
kernels at the two ends keep their dimension.

## Main results

* `SpectralFlow.IsSpectralFlow.eq_zero_of_forall_eigenspace_zero`: flow zero without kernels.
* `SpectralFlow.CompactResolvent.isSpectralFlow_of_homotopy`: homotopy invariance.
-/

open Module Filter Topology Set
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

/-- A family whose operators have no kernel has spectral flow zero. -/
theorem IsSpectralFlow.eq_zero_of_forall_eigenspace_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {D : ℝ → (V →ₗ.[ℝ] V)} {α β : ℝ} {n : ℤ} (h : IsSpectralFlow D α β n)
    (h0 : ∀ t ∈ Icc α β, eigenspace (D t) 0 = ⊥) : n = 0 := by
  have key : ∀ (γ : ℝ) (m : ℤ) (_ : IsPartitionCount D α γ m),
      (∀ t ∈ Icc α γ, eigenspace (D t) 0 = ⊥) → m = 0 := by
    intro γ m hm
    induction hm using IsPartitionCount.induction with
    | refl => intro _; rfl
    | step β γ m a hc ih hle ha =>
      intro hk
      have hαβ := hc.left_le
      have h1 := ih fun t ht => hk t ⟨ht.1, ht.2.trans hle⟩
      have h2 : eigenCount (D γ) (Icc 0 a) = eigenCount (D β) (Icc 0 a) :=
        ha.eigenCount_eq_of_forall ⟨by linarith [ha.1], ha.1.le⟩ ⟨by linarith [ha.1], le_rfl⟩
          (fun t ht => hk t ⟨hαβ.trans ht.1, ht.2⟩) (fun t ht => (ha.2 t ht).1)
          ⟨hle, le_rfl⟩ ⟨le_rfl, hle⟩
      rw [h1, h2, sub_self, add_zero]
  exact key β n h h0

namespace CompactResolvent

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}

/-- A window from `-δ` to `a` splits at zero. -/
theorem eigenCount_Icc_neg_eq_add (h : CompactResolvent j T) {δ a : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) :
    eigenCount (toPMap j T) (Icc (-δ) a) =
      eigenCount (toPMap j T) (Ico (-δ) 0) + eigenCount (toPMap j T) (Icc 0 a) := by
  have := h.finiteDimensional_spectralSubspace (-δ) a
  have h1 : Ico (-δ) 0 ⊆ Icc (-δ) a := fun x hx => ⟨hx.1, hx.2.le.trans ha⟩
  have := Submodule.finiteDimensional_of_le (spectralSubspace_mono (toPMap j T) h1)
  have := h.finiteDimensional_spectralSubspace 0 a
  rw [← Ico_union_Icc_eq_Icc (neg_nonpos.mpr hδ) ha, eigenCount_union]
  exact Set.disjoint_left.mpr fun x hx hx' => absurd hx'.1 (not_le.mpr hx.2)

/-- Just off zero there are no eigenvalues. -/
theorem eventually_forall_injective (h : CompactResolvent j T) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ∀ μ : ℝ, μ ∈ Icc (-δ) δ → μ ≠ 0 → Function.Injective (T - μ • j) := by
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ μ ∈ {μ : ℝ | μ ∈ Icc (-1) 1 ∧ ¬ Function.Injective (T - μ • j)}, μ = 0 ∨ δ < |μ| := by
    refine (h.finite_eigenvalues (-1) 1).eventually_all.mpr fun μ _ => ?_
    rcases eq_or_ne μ 0 with rfl | hμ
    · exact Eventually.of_forall fun δ => Or.inl rfl
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (abs_pos.mpr hμ))] with δ hδ
      exact Or.inr hδ
  filter_upwards [hev, nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one' ℝ))] with δ hδ hδ1 μ hμ hμ0
  by_contra hne
  have hδ1' : δ < 1 := hδ1
  rcases hδ μ ⟨⟨by linarith [hμ.1], by linarith [hμ.2]⟩, hne⟩ with h | h
  · exact hμ0 h
  · exact absurd (abs_le.mpr ⟨hμ.1, hμ.2⟩) (not_le.mpr h)

/-- Operators that tend to `T` and have as large a kernel have no small negative eigenvalues. -/
theorem eventually_eigenCount_Ico_neg_eq_zero (h : CompactResolvent j T) {ι : Type*} {l : Filter ι}
    {F : ι → X →L[ℝ] 𝓗} (hF : Tendsto F l (𝓝 T)) (hFc : ∀ᶠ i in l, CompactResolvent j (F i))
    (hker : ∀ᶠ i in l, eigenCount (toPMap j (F i)) {0} = eigenCount (toPMap j T) {0})
    {δ : ℝ} (hδ : 0 < δ) (hoff : ∀ μ ∈ Icc (-δ) δ, μ ≠ 0 → Function.Injective (T - μ • j)) :
    ∀ᶠ i in l, eigenCount (toPMap j (F i)) (Ico (-δ) 0) = 0 := by
  have h1 : eigenCount (toPMap j T) (Icc (-δ) δ) = eigenCount (toPMap j T) {0} :=
    congrArg (fun W : Submodule ℝ 𝓗 => finrank ℝ W) (spectralSubspace_eq_of_subset _
      (singleton_subset_iff.mpr ⟨by linarith, hδ.le⟩) fun μ hμ hne =>
        (eigenspace_toPMap_eq_bot_iff h.injective).mpr (hoff μ hμ hne))
  filter_upwards [h.eventually_eigenCount_eq hF hFc (hoff (-δ) ⟨le_rfl, by linarith⟩ (by linarith))
    (hoff δ ⟨by linarith, le_rfl⟩ hδ.ne'), hker, hFc] with i hi hik hiR
  have := hiR.finiteDimensional_spectralSubspace 0 δ
  have hle : eigenCount (toPMap j (F i)) {0} ≤ eigenCount (toPMap j (F i)) (Icc 0 δ) :=
    Submodule.finrank_mono (spectralSubspace_mono _ (singleton_subset_iff.mpr ⟨le_rfl, hδ.le⟩))
  rw [hiR.eigenCount_Icc_neg_eq_add hδ.le hδ.le, h1, ← hik] at hi
  omega

variable {G : ℝ → ℝ → X →L[ℝ] 𝓗} {α β γ ν : ℝ}
  {V : Type*} [AddCommGroup V] [Module ℝ V] {D : ℝ → ℝ → (V →ₗ.[ℝ] V)}

/-- Along a homotopy the spectral flow is locally constant if the kernels at the ends keep their
dimension. -/
theorem eventually_isSpectralFlow_of_homotopy (hαβ : α ≤ β) (e : 𝓗 →ₗ[ℝ] V)
    (he : Function.Injective e)
    (hD : ∀ u ∈ Icc γ ν, ∀ t ∈ Icc α β, ∀ μ,
      eigenspace (D u t) μ = (eigenspace (toPMap j (G u t)) μ).map e)
    (hreg : ∀ u ∈ Icc γ ν, ∀ t ∈ Icc α β, CompactResolvent j (G u t))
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
  obtain ⟨k, t, a, ht0, htk, htI, hstep⟩ := exists_partition hαβ (hct u₀ hu₀) (hreg u₀ hu₀)
  have hru : ∀ i, ∀ᶠ u in 𝓝[Icc γ ν] u₀, CompactResolvent j (G u (t i)) := fun i =>
    eventually_mem_nhdsWithin.mono fun u hu => hreg u hu _ (htI i)
  obtain ⟨δ, hδ, hδ0⟩ := (((Finset.range (k + 1)).eventually_all).mpr fun i _ =>
    (hreg u₀ hu₀ _ (htI i)).eventually_forall_injective).and self_mem_nhdsWithin |>.exists
  replace hδ0 : (0 : ℝ) < δ := hδ0
  have hoff : ∀ i ≤ k, Function.Injective (G u₀ (t i) - (-δ) • j) := fun i hi =>
    hδ i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) (-δ) ⟨le_rfl, by linarith⟩ (by linarith)
  set C : ℝ → ℕ → Set ℝ → ℤ := fun u i w => (eigenCount (toPMap j (G u (t i))) w : ℤ) with hC
  refine ⟨∑ i ∈ Finset.range k,
    (C u₀ (i + 1) (Icc (-δ) (a i)) - C u₀ i (Icc (-δ) (a i))), ?_⟩
  have hgap : ∀ i, ∀ᶠ u in 𝓝[Icc γ ν] u₀, ∀ s ∈ Icc (t i) (t (i + 1)),
      Function.Injective (G u s - a i • j) ∧ Function.Injective (G u s - (-a i) • j) := by
    intro i
    have hsub : Icc (t i) (t (i + 1)) ⊆ Icc α β := Icc_subset_Icc (htI i).1 (htI (i + 1)).2
    have hnear : ∀ s ∈ Icc (t i) (t (i + 1)), ∀ᶠ p : ℝ × ℝ in
        𝓝[Icc γ ν ×ˢ Icc α β] (u₀, s),
          Function.Injective (G p.1 p.2 - a i • j) ∧ Function.Injective (G p.1 p.2 - (-a i) • j) :=
      fun s hs =>
        ((hreg u₀ hu₀ s (hsub hs)).eventually_injective (hcont (u₀, s) ⟨hu₀, hsub hs⟩)
          ((hstep i).2.2 s hs).1).and
        ((hreg u₀ hu₀ s (hsub hs)).eventually_injective (hcont (u₀, s) ⟨hu₀, hsub hs⟩)
          ((hstep i).2.2 s hs).2)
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
      (hoff _ hik) ((hstep i).2.2 _ ⟨(hstep i).1, le_rfl⟩).1).and
      ((hreg u₀ hu₀ _ (htI i)).eventually_eigenCount_eq (hcu _ (htI _)) (hru _)
      (hoff _ hik.le) ((hstep i).2.2 _ ⟨le_rfl, (hstep i).1⟩).1)).mono fun u hu => ?_
    exact ⟨congrArg Nat.cast hu.1, congrArg Nat.cast hu.2⟩
  have hend : ∀ i ≤ k, t i ∈ ({α, β} : Set ℝ) →
      ∀ᶠ u in 𝓝[Icc γ ν] u₀, C u i (Ico (-δ) 0) = 0 := fun i hi hmem =>
    ((hreg u₀ hu₀ _ (htI i)).eventually_eigenCount_Ico_neg_eq_zero (hcu _ (htI i)) (hru i)
      (hends _ hmem) hδ0 (hδ i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))).mono
        fun u hu => Int.natCast_eq_zero.mpr hu
  filter_upwards [self_mem_nhdsWithin, (eventually_all_finset (Finset.range k)).mpr fun i _ =>
    hgap i, hnode, hend 0 k.zero_le (by simp [ht0]), hend k le_rfl (by simp [htk])]
    with u hu hg hn h0 hβ
  refine ⟨k, t, a, ht0, htk, fun i hi => ⟨(hstep i).1, ?_⟩, ?_⟩
  · have hsub : Icc (t i) (t (i + 1)) ⊆ Icc α β := Icc_subset_Icc (htI i).1 (htI (i + 1)).2
    exact IsGapLevel.of_eigenspace_eq_map e he (fun s hs μ _ => hD u hu s (hsub hs) μ)
      (isGapLevel (hstep i).2.1 ((hct u hu).mono hsub) (fun s hs => hreg u hu s (hsub hs))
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
      simp only [hC, (hreg u hu _ (htI (i + 1))).eigenCount_Icc_neg_eq_add hδ0.le (hstep i).2.1.le,
        (hreg u hu _ (htI i)).eigenCount_Icc_neg_eq_add hδ0.le (hstep i).2.1.le, Nat.cast_add]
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
    (hreg : ∀ u ∈ Icc γ ν, ∀ t ∈ Icc α β, CompactResolvent j (G u t))
    (hcont : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Icc γ ν ×ˢ Icc α β))
    (hends : ∀ u ∈ Icc γ ν, ∀ t ∈ ({α, β} : Set ℝ),
      eigenCount (toPMap j (G u t)) {0} = eigenCount (toPMap j (G γ t)) {0})
    {u u' : ℝ} (hu : u ∈ Icc γ ν) (hu' : u' ∈ Icc γ ν) {n : ℤ}
    (h : IsSpectralFlow (D u) α β n) : IsSpectralFlow (D u') α β n := by
  classical
  have hloc := fun w (hw : w ∈ Icc γ ν) =>
    eventually_isSpectralFlow_of_homotopy hαβ e he hD hreg hcont hw fun t ht =>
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

end CompactResolvent

end SpectralFlow
