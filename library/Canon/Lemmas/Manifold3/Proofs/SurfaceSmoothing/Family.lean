/-
A smooth family of charts near a surface with a bicollar.
-/
import Canon.Lemmas.Manifold3.Proofs.SurfaceSmoothing.Charts
import Canon.Lemmas.TopManifold.FlowBicollar
import Canon.Topology.ThreeManifold.Moise.Proofs.Smooth.Family

/-!
# A smooth family of charts near a surface

Let a surface in a smooth three-manifold be smooth where a function `u` is less than `1`, and let a
bicollar of it follow a smooth flow where `1 / 4 ≤ u ≤ 3 / 4`.  A smooth structure of the surface
that is the given one where `3 / 8 ≤ u ≤ 5 / 8` gives charts of the bicollar.  These are compatible
with the smooth charts of the part `u < 1 / 2`.

## Main results

* `SurfaceSmoothing.exists_smoothCharts_of_bicollar`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace SurfaceSmoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]

private theorem contDiffAt_change {e e' : OpenPartialHomeomorph M E3} {x : M} (hx : x ∈ e.source)
    (h : ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞ e.symm (e x)) (h' : ContMDiffAt (𝓡 3) 𝓘(ℝ, E3) ∞ e' x) :
    ContDiffAt ℝ ∞ (e' ∘ e.symm) (e x) :=
  contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (e x) (by rwa [e.left_inv hx]) h)

variable {P : Set M} {u : M → ℝ} {f : M → ℝ} {Θ : ℝ → M → M} {O : Set M}
  {ε μ δ : ℝ} {b : M × ℝ → M}

/-- A bicollar of a surface that follows a smooth flow over a part gives, with a smooth structure of
the surface, charts compatible with the smooth ones there. -/
theorem exists_smoothCharts_of_bicollar (hu : Continuous u)
    (hb : ContinuousOn b ((frontier P ∩ {x | 1 / 8 ≤ u x}) ×ˢ univ))
    (hbi : InjOn b ((frontier P ∩ {x | 1 / 8 ≤ u x}) ×ˢ Icc (-1) 1))
    (hb0 : ∀ y ∈ frontier P ∩ {x | 1 / 8 ≤ u x}, b (y, 0) = y)
    (hbP : ∀ y ∈ frontier P ∩ {x | 1 / 8 ≤ u x}, ∀ r ∈ Icc (-1 : ℝ) 1, b (y, r) ∈ P ↔ 0 ≤ r)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (hflow : TopManifold.IsSideFlow P f Θ O ε)
    (hKO : frontier P ∩ {x | 1 / 4 ≤ u x ∧ u x ≤ 3 / 4} ⊆ O) (hμ : 0 < μ) (hδ : 0 < δ)
    (hbK : ∀ y ∈ frontier P ∩ {x | 1 / 4 ≤ u x ∧ u x ≤ 3 / 4}, ∀ r, |r| ≤ δ →
      b (y, r) = Θ (μ * r) y)
    {A : Set (OpenPartialHomeomorph (frontier P) ℂ)}
    (hA : ∀ χ ∈ A, ∀ χ' ∈ A, ∀ x ∈ χ.source, x ∈ χ'.source → ContDiffAt ℝ ∞ (χ' ∘ χ.symm) (χ x))
    (hcov : ∀ x : frontier P, 3 / 8 < u x → ∃ χ ∈ A, x ∈ χ.source)
    (hsl : ∀ x : frontier P, 3 / 8 < u x → u x < 5 / 8 →
      ∃ χ ∈ A, x ∈ χ.source ∧ χ ∈ sliceCharts M (frontier P)) :
    ∃ B : Set (OpenPartialHomeomorph M E3), Manifold3.SmoothlyRelated B B univ ∧
      Manifold3.restrictCharts (IsManifold.maximalAtlas (𝓡 3) ∞ M)
        (isOpen_lt hu continuous_const : IsOpen {x | u x < 1 / 2}) ⊆ B ∧
      ∀ x ∈ frontier P, 3 / 8 < u x →
        ∃ e ∈ B, x ∈ e.source ∧ e x 0 = 0 ∧ e.IsImage P {v | 0 ≤ v 0} := by
  set d := min (min δ 1) (ε / μ) with hd
  have hd0 : 0 < d := lt_min (lt_min hδ one_pos) (div_pos hflow.pos hμ)
  have hdδ : d ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hd1 : d ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hdε : ∀ r, |r| < d → |μ * r| < ε := fun r hr => by
    have := (lt_div_iff₀ hμ).1 (hr.trans_le (min_le_right _ _))
    rwa [abs_mul, abs_of_pos hμ, mul_comm]
  let g : frontier P × ℝ → M := fun p => b (p.1, p.2)
  let U₀ : Set (frontier P × ℝ) := {p | 3 / 8 < u p.1 ∧ |p.2| < d}
  have hU₀ : IsOpen U₀ :=
    (isOpen_lt continuous_const (hu.comp (continuous_subtype_val.comp continuous_fst))).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  have hY : ∀ p ∈ U₀, (p.1 : M) ∈ frontier P ∩ {x | 1 / 8 ≤ u x} := fun p hp =>
    ⟨p.1.2, le_trans (by norm_num) hp.1.le⟩
  have hg₀ : ContinuousOn g U₀ := hb.comp (f := fun p : frontier P × ℝ => ((p.1 : M), p.2))
    (by fun_prop) fun p hp => ⟨hY p hp, mem_univ _⟩
  set U : Set (frontier P × ℝ) := U₀ ∩ (fun p => |u (g p) - u p.1|) ⁻¹' Iio (1 / 8) with hU'
  have hU : IsOpen U := ((hu.comp_continuousOn hg₀).sub (by fun_prop)).abs.isOpen_inter_preimage
    hU₀ isOpen_Iio
  have hI : ∀ p ∈ U, p.2 ∈ Icc (-1 : ℝ) 1 := fun p hp =>
    abs_le.1 (hp.1.2.le.trans hd1)
  have hg : ContinuousOn g U := hg₀.mono inter_subset_left
  have hgi : InjOn g U := fun p hp q hq h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hbi (x₁ := (↑p.1, p.2)) (x₂ := (↑q.1, q.2))
      ⟨hY p hp.1, hI p hp⟩ ⟨hY q hq.1, hI q hq⟩ h)
    exact Prod.ext (Subtype.ext h1) h2
  -- a chart of the bicollar is smooth in the part where the bicollar follows the flow
  have key : ∀ χ ∈ A, ∀ e : OpenPartialHomeomorph M E3, IsProductChart g U χ e → ∀ y ∈ e.source,
      u y < 1 / 2 → ContMDiffAt (𝓡 3) 𝓘(ℝ, E3) ∞ e y ∧
        ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞ e.symm (e y) := by
    intro χ hχ e he y hy hyu
    obtain ⟨p, hp, hpχ, rfl, -⟩ := he y hy
    have hp1 : u p.1 < 5 / 8 := by
      have := (abs_lt.1 (show |u (g p) - u p.1| < 1 / 8 from hp.2)).1
      linarith
    obtain ⟨χ', hχ', hpχ', φ, hφ, hs⟩ := hsl p.1 hp.1.1 hp1
    refine he.contMDiffAt_of_flow hgi hφ hs hp hy hpχ' (hA χ' hχ' χ hχ p.1 hpχ' hpχ)
      (hA χ hχ χ' hχ' p.1 hpχ hpχ') hf hΘ hμ.ne' ?_
    have hnear : ∀ᶠ q : frontier P × ℝ in 𝓝 p, (1 / 4 < u q.1 ∧ u q.1 < 3 / 4) ∧ |q.2| < d :=
      ((isOpen_lt continuous_const (hu.comp (continuous_subtype_val.comp continuous_fst))).inter
        (isOpen_lt (hu.comp (continuous_subtype_val.comp continuous_fst)) continuous_const)
        |>.inter (isOpen_lt continuous_snd.abs continuous_const)).mem_nhds
        ⟨⟨lt_trans (by norm_num) hp.1.1, hp1.trans (by norm_num)⟩, hp.1.2⟩
    filter_upwards [hnear] with q ⟨⟨hq1, hq2⟩, hq3⟩
    have hqK : (q.1 : M) ∈ frontier P ∩ {x | 1 / 4 ≤ u x ∧ u x ≤ 3 / 4} :=
      ⟨q.1.2, hq1.le, hq2.le⟩
    have hgq : g q = Θ (μ * q.2) q.1 := hbK _ hqK _ (hq3.le.trans hdδ)
    refine ⟨hgq, ?_, ?_⟩
    · rw [hgq, hflow.apply_eq _ (hKO hqK) _ (hdε _ hq3),
        (hflow.apply_eq_zero (hKO hqK)).1 q.1.2, zero_add]
    · rw [hgq, ← hflow.map_add, neg_add_cancel, hflow.map_zero]
  set R : Set (OpenPartialHomeomorph M E3) := Manifold3.restrictCharts
    (IsManifold.maximalAtlas (𝓡 3) ∞ M) (isOpen_lt hu continuous_const : IsOpen {x | u x < 1 / 2})
  have hrest : ∀ e ∈ R, ∀ y ∈ e.source, u y < 1 / 2 ∧
      ContMDiffAt (𝓡 3) 𝓘(ℝ, E3) ∞ e y ∧ ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞ e.symm (e y) := by
    rintro _ ⟨e, he, rfl⟩ y hy
    have h1 := contMDiffAt_of_mem_maximalAtlas he hy.1
    have h2 := contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hy.1)
    exact ⟨hy.2, h1, h2⟩
  refine ⟨{e | ∃ χ ∈ A, IsProductChart g U χ e} ∪ R, ?_, subset_union_right, fun x hx hux => ?_⟩
  · rintro e he e' he' x - hx hx'
    by_cases hux : u x < 1 / 2
    · have h1 : ∀ e ∈ {e | ∃ χ ∈ A, IsProductChart g U χ e} ∪ R, x ∈ e.source →
          ContMDiffAt (𝓡 3) 𝓘(ℝ, E3) ∞ e x ∧ ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞ e.symm (e x) := by
        rintro e (⟨χ, hχ, he⟩ | he) hx
        exacts [key χ hχ e he x hx hux, (hrest e he x hx).2]
      exact ⟨contDiffAt_change hx (h1 e he hx).2 (h1 e' he' hx').1,
        contDiffAt_change hx' (h1 e' he' hx').2 (h1 e he hx).1⟩
    · obtain ⟨χ, hχ, he⟩ := he.resolve_right fun he => hux (hrest e he x hx).1
      obtain ⟨χ', hχ', he'⟩ := he'.resolve_right fun he' => hux (hrest e' he' x hx').1
      exact ⟨he.contDiffAt he' hgi (hA χ hχ χ' hχ') hx hx',
        he'.contDiffAt he hgi (hA χ' hχ' χ hχ) hx' hx⟩
  · obtain ⟨χ, hχ, hxχ⟩ := hcov ⟨x, hx⟩ hux
    have hx0 : g (⟨x, hx⟩, 0) = x := hb0 x ⟨hx, le_trans (by norm_num) hux.le⟩
    have hxU : ((⟨x, hx⟩, 0) : frontier P × ℝ) ∈ U := by
      refine ⟨⟨hux, by simpa using hd0⟩, ?_⟩
      show |u (g (⟨x, hx⟩, 0)) - u x| < 1 / 8
      rw [hx0]
      norm_num
    obtain ⟨e, hxe, he⟩ := exists_productChart
      (fun y => ⟨chartAt E3 y, mem_chart_source E3 y⟩) hU hg hgi χ hxU hxχ
    have h1 := (he.mem_source hgi hxU hxe).2
    rw [hx0] at hxe h1
    refine ⟨e, .inl ⟨χ, hχ, he⟩, hxe, congrArg Prod.fst h1, fun y hy => ?_⟩
    obtain ⟨q, hq, -, rfl, h2⟩ := he y hy
    have h3 : e (g q) 0 = q.2 := congrArg Prod.fst h2
    rw [mem_ofPred_eq, h3]
    exact (hbP q.1 (hY q hq.1) q.2 (hI q hq)).symm

end SurfaceSmoothing
