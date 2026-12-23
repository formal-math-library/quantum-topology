/-
Sections with three derivatives in square mean over a cobordism converge uniformly.
-/
import Canon.Lemmas.Analysis.SobolevSup
import Canon.Lemmas.TopologicalTheories.Excision.CovariantNorm.Spaces
import Canon.Lemmas.TopologicalTheories.Excision.SobolevLimits

/-!
# Uniform convergence in the Sobolev spaces of a cobordism

In dimension four a function is bounded by its derivatives up to the order three in square mean.  So
smooth sections which converge in `L²_k` over a cobordism with cylindrical ends, with `k ≥ 3`,
converge uniformly, on the compact parts of the charts and on the half cylinders.

## Main results

* `FarTopology.Excision.exists_enorm_sq_le_normSq`: the bound on balls.
* `FarTopology.Excision.TendsToIn.tendstoUniformlyOn`: uniform convergence.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Filter Metric MeasureTheory InstantonWeb

noncomputable section

namespace FarTopology.Excision

section Ball

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- Three derivatives in square mean bound the values of a function of four variables. -/
theorem exists_enorm_sq_le_normSq (hk : 3 ≤ k) {r : ℝ} (hr : 0 < r) : ∃ C : ℝ≥0,
    ∀ (v : Coord 4 → F) (z : Coord 4) (D : Set (Coord 4)), ball z r ⊆ D →
      ContDiffOn ℝ ∞ v (ball z r) → ‖v z‖ₑ ^ 2 ≤ C * normSq 0 k D v := by
  obtain ⟨C, hC⟩ := SobolevSup.exists_enorm_sq_le_lintegral_ball (E := Coord 4) (V := F) volume
    (k := k) (by rw [finrank_euclideanSpace_fin]; omega) hr
  refine ⟨C, fun v z D hD hv => (hC v z hv).trans (mul_le_mul' le_rfl ?_)⟩
  rw [SobolevLimits.normSq_zero]
  exact Finset.sum_le_sum fun j _ => lintegral_mono_set hD

/-- A Cauchy sequence in `L²_k` is one for uniform convergence. -/
theorem uniformCauchySeqOn_of_normSq (hk : 3 ≤ k) {Ω C D : Set (Coord 4)}
    {φ : ℕ → Coord 4 → F} (hφ : ∀ n, ContDiffOn ℝ ∞ (φ n) Ω) {r : ℝ} (hr : 0 < r)
    (hC : ∀ z ∈ C, ball z r ⊆ D) (hD : D ⊆ Ω)
    (h : Tendsto (fun n : ℕ × ℕ => normSq 0 k D (φ n.1 - φ n.2)) atTop (𝓝 0)) :
    UniformCauchySeqOn φ atTop C := by
  obtain ⟨K, hK⟩ := exists_enorm_sq_le_normSq (F := F) hk hr
  exact SobolevLimits.uniformCauchySeqOn_of_tendsto h fun n z hz =>
    hK _ z D (hC z hz) (((hφ n.1).sub (hφ n.2)).mono ((hC z hz).trans hD))

/-- The points with times in a compact set over a compact set form a compact set. -/
theorem isCompact_timeSpace {I : Set ℝ} {C : Set (Coord 3)} (hI : IsCompact I) (hC : IsCompact C) :
    IsCompact {z : Coord 4 | z 0 ∈ I ∧ spacePart z ∈ C} := by
  have h : Continuous fun p : ℝ × Coord 3 => timeCons p.1 p.2 :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
      cases k using Fin.cases <;> simp <;> fun_prop)
  convert (hI.prod hC).image h using 1
  exact Subset.antisymm (fun z hz => ⟨(z 0, spacePart z), hz, timeCons_spacePart z⟩)
    (image_subset_iff.2 fun p hp => ⟨hp.1, (spacePart_timeCons p.1 p.2).symm ▸ hp.2⟩)

/-- Over the half cylinders, with a strip at their beginnings. -/
theorem uniformCauchySeqOn_halfCylinder (hk : 3 ≤ k) {T T' I : Set ℝ} {U C : Set (Coord 3)}
    (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) {φ : ℕ → Coord 4 → F}
    (hφ : ∀ n, ContDiffOn ℝ ∞ (φ n) {z | z 0 ∈ T ∧ spacePart z ∈ U}) (hT : T' ⊆ T) (hI : I ⊆ T)
    (hIc : IsCompact I) (h0 : ∀ t ∈ T', ball t (1 / 2) ⊆ T' ∨ ball t (1 / 2) ⊆ I)
    (h1 : ∀ D ⊆ {z : Coord 4 | z 0 ∈ T ∧ spacePart z ∈ U}, IsCompact D →
      Tendsto (fun n : ℕ × ℕ => normSq 0 k D (φ n.1 - φ n.2)) atTop (𝓝 0))
    (h2 : ∀ D ⊆ U, IsCompact D → Tendsto (fun n : ℕ × ℕ =>
      normSq 0 k {z | z 0 ∈ T' ∧ spacePart z ∈ D} (φ n.1 - φ n.2)) atTop (𝓝 0)) :
    UniformCauchySeqOn φ atTop {z | z 0 ∈ T' ∧ spacePart z ∈ C} := by
  obtain ⟨δ, hδ, hD⟩ := hC.exists_cthickening_subset_open hU hCU
  have hDc : IsCompact (cthickening δ C) := hC.cthickening
  have hr : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  have hb {z y : Coord 4} (hy : y ∈ ball z (min δ (1 / 2))) (hz : spacePart z ∈ C) :
      y 0 ∈ ball (z 0) (1 / 2) ∧ spacePart y ∈ cthickening δ C := by
    have h3 := (timeSpaceCLM.le_of_opNorm_le norm_timeSpaceCLM_le (y - z)).trans_lt
      ((one_mul _).trans_lt (mem_ball_iff_norm.1 hy))
    refine ⟨mem_ball_iff_norm.2 ((le_max_left _ _).trans_lt (h3.trans_le (min_le_right _ _))),
      mem_cthickening_of_dist_le _ _ δ C hz ?_⟩
    rw [dist_eq_norm]
    exact (le_max_right _ _).trans (h3.le.trans (min_le_left _ _))
  have h3 := uniformCauchySeqOn_of_normSq hk hφ hr (C := {z | ball (z 0) (1 / 2) ⊆ T' ∧
    spacePart z ∈ C}) (D := {z | z 0 ∈ T' ∧ spacePart z ∈ cthickening δ C})
      (fun z hz y hy => ⟨hz.1 (hb hy hz.2).1, (hb hy hz.2).2⟩) (fun z hz => ⟨hT hz.1, hD hz.2⟩)
        (h2 _ hD hDc)
  have h4 := uniformCauchySeqOn_of_normSq hk hφ hr (C := {z | ball (z 0) (1 / 2) ⊆ I ∧
    spacePart z ∈ C}) (D := {z | z 0 ∈ I ∧ spacePart z ∈ cthickening δ C})
      (fun z hz y hy => ⟨hz.1 (hb hy hz.2).1, (hb hy hz.2).2⟩) (fun z hz => ⟨hI hz.1, hD hz.2⟩)
        (h1 _ (fun z hz => ⟨hI hz.1, hD hz.2⟩) (isCompact_timeSpace hIc hDc))
  intro u hu
  filter_upwards [h3 u hu, h4 u hu] with n hn hn' z hz
  exact (h0 _ hz.1).elim (fun h => hn z ⟨h, hz.2⟩) fun h => hn' z ⟨h, hz.2⟩

end Ball

variable {M M' W : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S : Set W} {A : BifoldAtlas 4 (𝓡 4) W S}
  {g : BifoldMetric A} {K : Set M} {K' : Set M'} {A₃ : BifoldAtlas 3 (𝓡 3) M K}
  {A₃' : BifoldAtlas 3 (𝓡 3) M' K'} {g₃ : BifoldMetric A₃} {g₃' : BifoldMetric A₃'}
  {collar : ℝ × M → W} {collar' : ℝ × M' → W}
  {e : CylindricalEnd g g₃ collar (Iio (-1))} {e' : CylindricalEnd g g₃' collar' (Ioi 1)}

/-- **Convergence in `L²_k` is uniform** on the parts of the charts, for `k ≥ 3`. -/
theorem TendsToIn.tendstoUniformlyOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (hk : 3 ≤ k) {φ : ℕ → A.Index → Coord 4 → F} {u : A.Index → Coord 4 → F}
    (hφ : ∀ n i, ContDiffOn ℝ ∞ (φ n i) (A.domain i)) (h : TendsToIn e e' 0 k φ u) {i : A.Index}
    {C : Set (Coord 4)} (hC : CovariantNorm.IsPart e e' i C) :
    TendstoUniformlyOn (fun n => φ n i) (u i) atTop C := by
  refine UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto ?_ fun z _ => h.1 i z
  cases hC with
  | compact hCi hC =>
    obtain ⟨δ, hδ, hD⟩ := hC.exists_cthickening_subset_open (A.isOpen_domain i) hCi
    exact uniformCauchySeqOn_of_normSq hk (fun n => hφ n i) hδ (fun z hz =>
      (ball_subset_thickening hz δ).trans (thickening_subset_cthickening δ C)) hD
        (h.2.1 i _ hD hC.cthickening)
  | @left j C hCi hC =>
    refine uniformCauchySeqOn_halfCylinder hk (T := Iio (-1)) (I := Icc (-3) (-3 / 2)) hC
      (A₃.isOpen_domain j) hCi (fun n => e.domain_index j ▸ hφ n _)
      (Iic_subset_Iio.2 (by norm_num)) (fun t ht => mem_Iio.2 (by linarith [ht.2])) isCompact_Icc
      (fun t ht => ?_) (fun D hD => h.2.1 _ D (e.domain_index j ▸ hD)) (h.2.2.1 j)
    rw [Real.ball_eq_Ioo]
    rcases le_total t (-5 / 2) with h1 | h1
    · exact .inl fun s hs => mem_Iic.2 (by linarith [hs.2])
    · exact .inr fun s hs => ⟨by linarith [hs.1], by linarith [hs.2, mem_Iic.1 ht]⟩
  | @right j C hCi hC =>
    refine uniformCauchySeqOn_halfCylinder hk (T := Ioi 1) (I := Icc (3 / 2) 3) hC
      (A₃'.isOpen_domain j) hCi (fun n => e'.domain_index j ▸ hφ n _)
      (Ici_subset_Ioi.2 (by norm_num)) (fun t ht => mem_Ioi.2 (by linarith [ht.1])) isCompact_Icc
      (fun t ht => ?_) (fun D hD => h.2.1 _ D (e'.domain_index j ▸ hD)) (h.2.2.2 j)
    rw [Real.ball_eq_Ioo]
    rcases le_total (5 / 2) t with h1 | h1
    · exact .inl fun s hs => mem_Ici.2 (by linarith [hs.1])
    · exact .inr fun s hs => ⟨by linarith [hs.1, mem_Ici.1 ht], by linarith [hs.2]⟩

end FarTopology.Excision
