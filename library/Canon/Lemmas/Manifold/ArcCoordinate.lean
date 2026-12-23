/-
An arc in a one-dimensional manifold lies in the domain of one coordinate.
-/
import Canon.Lemmas.Analysis.ReparamGluing
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Manifold.SphereBall
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.UnitInterval

/-!
# Coordinates along an arc

Let `c` be an embedding of the line, not necessarily smooth, in a smooth manifold of dimension one.
Every compact piece of the line has a coordinate: a function on the manifold that is a local
diffeomorphism at the points of the piece and increases along `c`.  Coordinates of two successive
pieces are joined by a change of the second one.

## Main results

* `Manifold.exists_coordinate_along`: the coordinate.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Manifold

/-- An increasing local diffeomorphism of the line is smooth nearby and has positive derivative. -/
theorem deriv_pos_of_isLocalDiffeomorphAt {f : ℝ → ℝ} {x : ℝ}
    (h : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f x) {V : Set ℝ} (hV : V ∈ 𝓝 x)
    (hm : MonotoneOn f V) : (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) ∧ 0 < deriv f x := by
  refine ⟨?_, lt_of_le_of_ne ?_ fun h0 => ?_⟩
  · obtain ⟨Φ, hx, hΦ⟩ := h
    filter_upwards [Φ.open_source.mem_nhds hx] with y hy
    exact (Φ.contMDiffOn.contDiffOn.congr hΦ).contDiffAt (Φ.open_source.mem_nhds hy)
  · rw [← derivWithin_of_mem_nhds hV]
    exact hm.derivWithin_nonneg
  · have h1 : Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x) :=
      (h.mfderivToContinuousLinearEquiv (by simp)).injective
    rw [mfderiv_eq_fderiv] at h1
    have h2 : fderiv ℝ f x 1 = fderiv ℝ f x 0 := by
      rw [map_zero]
      exact h0.symm
    exact one_ne_zero (α := ℝ) (h1 h2)

/-- A smooth function is a local diffeomorphism where its derivative is positive. -/
theorem isLocalDiffeomorphAt_line_of_deriv_pos {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {t : ℝ}
    (hd : 0 < deriv g t) : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ g t :=
  isLocalDiffeomorphAt_of_hasFDerivAt_bijective (.of_forall fun _ => hg.contDiffAt)
    (hg.differentiable (by simp) t).hasDerivAt.hasFDerivAt
    ⟨fun _ _ h => mul_right_cancel₀ hd.ne' h, fun v => ⟨v / deriv g t, div_mul_cancel₀ v hd.ne'⟩⟩

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
  [IsManifold (𝓡 1) ∞ N] {c : ℝ → N}

/-- A compact piece of the line that goes to the domain of a chart has a coordinate. -/
theorem exists_coordinate_of_mem_chart_source (hc : IsOpenEmbedding c) {s t : ℝ} (hst : s ≤ t)
    {x : N} (h : ∀ u ∈ Icc s t, c u ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) x).source) :
    ∃ χ : N → ℝ, ∃ a < s, ∃ b > t, StrictMonoOn (χ ∘ c) (Ioo a b) ∧
      ∀ u ∈ Ioo a b, IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ (c u) := by
  let e := chartAt (EuclideanSpace ℝ (Fin 1)) x
  let L : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  have hO : IsOpen (c ⁻¹' e.source) := e.open_source.preimage hc.continuous
  obtain ⟨a, ha, haO⟩ := exists_Ioc_subset_of_mem_nhds
    (hO.mem_nhds (h s (left_mem_Icc.2 hst))) (exists_lt s)
  obtain ⟨b, hb, hbO⟩ := exists_Ico_subset_of_mem_nhds
    (hO.mem_nhds (h t (right_mem_Icc.2 hst))) (exists_gt t)
  have hab : ∀ u ∈ Ioo a b, c u ∈ e.source := fun u hu => by
    rcases le_total u s with h1 | h1
    · exact haO ⟨hu.1, h1⟩
    rcases le_total u t with h2 | h2
    · exact h u ⟨h1, h2⟩
    · exact hbO ⟨h2, hu.2⟩
  have he : ∀ (K : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ), ∀ u ∈ Ioo a b,
      IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (K ∘ e) (c u) := fun K u hu =>
    IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℝ) ℝ ((partialDiffeomorphOfChartSymm e
      (IsManifold.chart_mem_maximalAtlas x)).symm.isLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ (hab u hu))
      (K.toDiffeomorph.isLocalDiffeomorph _)
  have hm : ContinuousOn (L ∘ e ∘ c) (Ioo a b) :=
    L.continuous.comp_continuousOn (e.continuousOn.comp hc.continuous.continuousOn hab)
  have hi : InjOn (L ∘ e ∘ c) (Ioo a b) := fun u hu v hv huv =>
    hc.injective (e.injOn (hab u hu) (hab v hv) (L.injective huv))
  rcases hm.strictMonoOn_of_injOn_Ioo ((ha.trans_le hst).trans hb) hi with h1 | h1
  · exact ⟨L ∘ e, a, ha, b, hb, h1, he L⟩
  · exact ⟨L.trans (.neg ℝ) ∘ e, a, ha, b, hb, fun u hu v hv huv => neg_lt_neg (h1 hu hv huv),
      he _⟩

omit [IsManifold (𝓡 1) ∞ N] in
/-- Coordinates of two successive pieces are joined. -/
theorem exists_coordinate_trans (hc : IsOpenEmbedding c) {t a₁ b₁ a₂ b₂ : ℝ} {χ₁ χ₂ : N → ℝ}
    (ht₁ : t ∈ Ioo a₁ b₁) (ht₂ : t ∈ Ioo a₂ b₂) (h₁ : StrictMonoOn (χ₁ ∘ c) (Ioo a₁ b₁))
    (h₁' : ∀ u ∈ Ioo a₁ b₁, IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ₁ (c u))
    (h₂ : StrictMonoOn (χ₂ ∘ c) (Ioo a₂ b₂))
    (h₂' : ∀ u ∈ Ioo a₂ b₂, IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ₂ (c u)) :
    ∃ χ : N → ℝ, StrictMonoOn (χ ∘ c) (Ioo a₁ b₂) ∧
      ∀ u ∈ Ioo a₁ b₂, IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ (c u) := by
  classical
  -- the change of coordinates
  have hχ₂ := h₂' t ht₂
  let ψ : ℝ → ℝ := χ₁ ∘ hχ₂.localInverse
  have hinv : hχ₂.localInverse (χ₂ (c t)) = c t :=
    hχ₂.localInverse_left_inv hχ₂.localInverse_mem_target
  have hψ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ψ (χ₂ (c t)) :=
    IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℝ) ℝ hχ₂.localInverse_isLocalDiffeomorphAt
      (hinv.symm ▸ h₁' t ht₁)
  have hψc : ∀ᶠ u in 𝓝 t, ψ (χ₂ (c u)) = χ₁ (c u) :=
    (hc.continuous.continuousAt.eventually hχ₂.localInverse_eventuallyEq_left).mono fun u hu =>
      congrArg χ₁ hu
  have hmap : map (χ₂ ∘ c) (𝓝 t) = 𝓝 (χ₂ (c t)) := by
    rw [← map_map, hc.map_nhds_eq, hχ₂.map_nhds_eq']
  -- it increases
  have hV : (χ₂ ∘ c) '' ({u | ψ (χ₂ (c u)) = χ₁ (c u)} ∩ (Ioo a₁ b₁ ∩ Ioo a₂ b₂)) ∈
      𝓝 (χ₂ (c t)) := by
    rw [← hmap]
    exact image_mem_map (inter_mem hψc (inter_mem (isOpen_Ioo.mem_nhds ht₁)
      (isOpen_Ioo.mem_nhds ht₂)))
  obtain ⟨hψs, hψd⟩ := deriv_pos_of_isLocalDiffeomorphAt hψ hV (by
    rintro _ ⟨u, ⟨hu, hu₁, hu₂⟩, rfl⟩ _ ⟨v, ⟨hv, hv₁, hv₂⟩, rfl⟩ huv
    have huv' : u ≤ v := (h₂.le_iff_le hu₂ hv₂).1 huv
    show ψ (χ₂ (c u)) ≤ ψ (χ₂ (c v))
    rw [hu, hv]
    exact (h₁.le_iff_le hu₁ hv₁).2 huv')
  obtain ⟨r, hr, g, ⟨hg, hg', -⟩, hgψ⟩ :=
    MonotoneInterpolation.exists_isIncrDiffeo_eqOn_of_eventually hψs hψd
  let χ : N → ℝ := fun y => if y ∈ c '' Iic t then χ₁ y else g (χ₂ y)
  have hle : ∀ u ≤ t, χ (c u) = χ₁ (c u) := fun u hu => if_pos ⟨u, hu, rfl⟩
  have hgt : ∀ u, t < u → χ (c u) = g (χ₂ (c u)) := fun u hu => if_neg fun ⟨v, hv, hvu⟩ =>
    (hc.injective hvu ▸ hu).not_ge hv
  have hgt' : ∀ᶠ u in 𝓝 t, g (χ₂ (c u)) = χ₁ (c u) := by
    have h3 : ∀ᶠ z in map (χ₂ ∘ c) (𝓝 t), z ∈ Icc (χ₂ (c t) - r) (χ₂ (c t) + r) := by
      rw [hmap]
      exact Icc_mem_nhds (by linarith) (by linarith)
    filter_upwards [eventually_map.1 h3, hψc] with u hu hu'
    rw [← hu']
    exact hgψ hu
  have hge : ∀ u, t ≤ u → χ (c u) = g (χ₂ (c u)) := fun u hu => by
    rcases hu.eq_or_lt with rfl | hu
    · rw [hle _ le_rfl, hgt'.self_of_nhds]
    · exact hgt u hu
  refine ⟨χ, ?_, fun u hu => ?_⟩
  · rw [← Ioc_union_Ico_eq_Ioo ht₁.1 ht₂.2]
    refine StrictMonoOn.union (c := t) (fun u hu v hv huv => ?_) (fun u hu v hv huv => ?_)
      (isGreatest_Ioc ht₁.1) (isLeast_Ico ht₂.2)
    · show χ (c u) < χ (c v)
      rw [hle u hu.2, hle v hv.2]
      exact h₁ ⟨hu.1, hu.2.trans_lt ht₁.2⟩ ⟨hv.1, hv.2.trans_lt ht₁.2⟩ huv
    · show χ (c u) < χ (c v)
      rw [hge u hu.1, hge v hv.1]
      exact strictMono_of_deriv_pos hg'
        (h₂ ⟨ht₂.1.trans_le hu.1, hu.2⟩ ⟨ht₂.1.trans_le hv.1, hv.2⟩ huv)
  · rcases le_or_gt u t with hut | hut
    · refine isLocalDiffeomorphAt_congr_of_eventuallyEq (h₁' u ⟨hu.1, hut.trans_lt ht₁.2⟩) ?_
      rw [EventuallyEq, ← hc.map_nhds_eq, eventually_map]
      rcases hut.eq_or_lt with rfl | hut
      · filter_upwards [hgt'] with v hv
        rcases le_total v u with h | h
        · exact (hle v h).symm
        · rw [hge v h, hv]
      · filter_upwards [gt_mem_nhds hut] with v hv using (hle v hv.le).symm
    · refine isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℝ) ℝ
        (h₂' u ⟨ht₂.1.trans hut, hu.2⟩) (isLocalDiffeomorphAt_line_of_deriv_pos hg (hg' _))) ?_
      rw [EventuallyEq, ← hc.map_nhds_eq, eventually_map]
      filter_upwards [lt_mem_nhds hut] with v hv using (hge v hv.le).symm

/-- **An arc in a manifold of dimension one has a coordinate.** -/
theorem exists_coordinate_along (hc : IsOpenEmbedding c) {s t : ℝ} (hst : s ≤ t) :
    ∃ χ : N → ℝ, ∃ a < s, ∃ b > t, StrictMonoOn (χ ∘ c) (Ioo a b) ∧
      ∀ u ∈ Ioo a b, IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ (c u) := by
  obtain ⟨τ, h0, hτ, ⟨m, hm⟩, hτc⟩ := exists_monotone_Icc_subset_open_cover_Icc hst
    (c := fun x : N => {u : Icc s t | c u ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) x).source})
    (fun x => (chartAt _ x).open_source.preimage (hc.continuous.comp continuous_subtype_val))
    fun u _ => mem_iUnion.2 ⟨c u, mem_chart_source _ _⟩
  suffices key : ∀ n, ∃ χ : N → ℝ, ∃ a < s, ∃ b > (τ n : ℝ), StrictMonoOn (χ ∘ c) (Ioo a b) ∧
      ∀ u ∈ Ioo a b, IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ (c u) by
    simpa only [hm m le_rfl] using key m
  intro n
  induction n with
  | zero =>
    rw [h0]
    refine exists_coordinate_of_mem_chart_source hc le_rfl (x := c s) fun u hu => ?_
    rw [le_antisymm hu.2 hu.1]
    exact mem_chart_source _ _
  | succ n ih =>
    obtain ⟨χ₁, a₁, ha₁, b₁, hb₁, h₁, h₁'⟩ := ih
    obtain ⟨x, hx⟩ := hτc n
    obtain ⟨χ₂, a₂, ha₂, b₂, hb₂, h₂, h₂'⟩ := exists_coordinate_of_mem_chart_source hc
      (hτ n.le_succ) (x := x) fun u hu =>
        hx (show (⟨u, (τ n).2.1.trans hu.1, hu.2.trans (τ (n + 1)).2.2⟩ : Icc s t) ∈ _ from hu)
    obtain ⟨χ, h, h'⟩ := exists_coordinate_trans hc (t := τ n) ⟨ha₁.trans_le (τ n).2.1, hb₁⟩
      ⟨ha₂, (show (τ n : ℝ) ≤ τ (n + 1) from hτ n.le_succ).trans_lt hb₂⟩ h₁ h₁' h₂ h₂'
    exact ⟨χ, a₁, ha₁, b₂, hb₂, h, h'⟩

end Manifold
