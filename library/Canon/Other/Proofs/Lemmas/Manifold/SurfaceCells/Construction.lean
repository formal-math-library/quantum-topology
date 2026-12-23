import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.Flat
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Site nets on compact surfaces exist

A compact surface embeds in Euclidean space and, enlarged enough, is nearly flat at unit scale
round any compact set of interior points. A maximal one-separated set of its points there is then
a net of sites, and with an orientation the planes can be chosen coherently.

## Main results

* `Canon.SurfaceCells.exists_siteNet`: every compact surface carries a site net.
-/

noncomputable section

open Set Metric Module
open scoped Manifold ContDiff Topology

namespace Canon.SurfaceCells

/-- A compact set contains finitely many points with distances at least `1` such that every point
is at distance less than `1` from one of them. -/
lemma exists_separated_cover {X : Type*} [PseudoMetricSpace X] {Z : Set X} (hZ : IsCompact Z) :
    ∃ (n : ℕ) (s : Fin n → X), (∀ i, s i ∈ Z) ∧ (∀ i j, i ≠ j → 1 ≤ dist (s i) (s j)) ∧
      ∀ x ∈ Z, ∃ i, dist x (s i) < 1 := by
  classical
  obtain ⟨t, -, htfin, htcov⟩ := finite_cover_balls_of_compact hZ (e := 1 / 2) (by norm_num)
  let P : ℕ → Prop := fun k =>
    ∃ s : Fin k → X, (∀ i, s i ∈ Z) ∧ ∀ i j, i ≠ j → 1 ≤ dist (s i) (s j)
  have h0 : P 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hbound : ∀ k, P k → k ≤ htfin.toFinset.card := by
    rintro k ⟨s, hsZ, hs⟩
    have hc : ∀ i, ∃ c ∈ t, dist (s i) c < 1 / 2 := fun i => by simpa using htcov (hsZ i)
    choose c hct hc using hc
    have hinj : Function.Injective c := fun i j h => by
      by_contra hij
      have := dist_triangle_right (s i) (s j) (c i)
      have := hc j
      rw [← h] at this
      linarith [hs i j hij, hc i]
    calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
      _ = (Finset.univ.image c).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ htfin.toFinset.card := Finset.card_le_card fun x hx => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        simpa using hct i
  obtain ⟨s, hsZ, hs⟩ := Nat.findGreatest_spec (Nat.zero_le htfin.toFinset.card) h0
  refine ⟨_, s, hsZ, hs, fun x hx => ?_⟩
  by_contra hne
  push Not at hne
  have hP : P (Nat.findGreatest P htfin.toFinset.card + 1) := by
    refine ⟨Fin.cons x s, Fin.cases hx hsZ, fun i j hij => ?_⟩
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact absurd rfl hij
    · simpa using hne _
    · simpa [dist_comm] using hne _
    · simpa using hs _ _ fun h => hij (congrArg Fin.succ h)
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hbound _ hP) hP

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

section Scale

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A surface that is flat at scale `r` round a compact core carries, enlarged `20 / r` times, a
site net; positively matched planes give a coherent one. -/
lemma exists_siteNet_of_flat [CompactSpace M] {Φ : M → V} (hΦ : Continuous Φ) {K₀ : Set M}
    (hK₀ : IsCompact K₀) {r : ℝ} (hr : 0 < r) (chart : V → ℂ →ₗᵢ[ℝ] V)
    (h : ∀ a ∈ range Φ ∩ thickening r (Φ '' K₀), a ∈ Φ '' I.interior M ∧
      (∀ x ∈ range Φ ∩ ball a r, ∀ y ∈ range Φ ∩ ball a r,
        ‖x - y - chart a (plane (chart a) (x - y))‖ ≤ 1 / 10000 * ‖x - y‖) ∧
      ∀ u : ℂ, ‖u‖ < r / 2 → ∃ x ∈ range Φ ∩ ball a r, plane (chart a) (x - a) = u) :
    ∃ N : SiteNet V, N.S = range (fun x => (20 / r) • Φ x) ∧
      N.K = (fun x => (20 / r) • Φ x) '' K₀ ∧
      (∀ x ∈ N.S, N.Near 12 x → x ∈ (fun x => (20 / r) • Φ x) '' I.interior M) ∧
      ((∀ a ∈ range Φ ∩ thickening r (Φ '' K₀), ∀ b ∈ range Φ ∩ thickening r (Φ '' K₀),
        ‖a - b‖ < r / 2 →
          0 < cross (plane (chart b) (chart a 1)) (plane (chart b) (chart a Complex.I))) →
        N.IsCoherent) := by
  set c : ℝ := 20 / r with hc_def
  have hc : 0 < c := by positivity
  have hcr : c * r = 20 := div_mul_cancel₀ _ hr.ne'
  set Φ' : M → V := fun x => c • Φ x
  have hnorm : ∀ x y : V, ‖c • x - c • y‖ = c * ‖x - y‖ := fun x y => by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
  have hplane : ∀ (ι : ℂ →ₗᵢ[ℝ] V) (z : V), plane ι (c • z) = c • plane ι z := fun ι z =>
    (planeCLM ι).map_smul c z
  -- a point near the enlarged core comes from the zone
  have hzone : ∀ a ∈ range Φ', (∃ k ∈ Φ' '' K₀, ‖a - k‖ ≤ 12) →
      c⁻¹ • a ∈ range Φ ∩ thickening r (Φ '' K₀) := by
    rintro _ ⟨m, rfl⟩ ⟨_, ⟨k, hk, rfl⟩, hle⟩
    rw [inv_smul_smul₀ hc.ne']
    rw [hnorm] at hle
    refine ⟨⟨m, rfl⟩, mem_thickening_iff.2 ⟨Φ k, mem_image_of_mem _ hk, ?_⟩⟩
    rw [dist_eq_norm]
    nlinarith
  have hball : ∀ {a x : V}, ‖x - a‖ < 20 → x ∈ range Φ' →
      c⁻¹ • x ∈ range Φ ∩ ball (c⁻¹ • a) r := by
    rintro a _ hx ⟨m, rfl⟩
    refine ⟨⟨m, (inv_smul_smul₀ hc.ne' _).symm⟩, mem_ball_iff_norm.2 ?_⟩
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le), inv_mul_lt_iff₀ hc, hcr]
    exact hx
  have hcompact : IsCompact (range Φ') := isCompact_range (hΦ.const_smul c)
  have hKc : IsCompact (Φ' '' K₀) := hK₀.image (hΦ.const_smul c)
  have hZ : IsCompact (range Φ' ∩ {x | ∃ k ∈ Φ' '' K₀, ‖x - k‖ ≤ 12}) := by
    refine hcompact.inter_right ?_
    have : {x : V | ∃ k ∈ Φ' '' K₀, ‖x - k‖ ≤ 12} = cthickening 12 (Φ' '' K₀) := by
      rw [hKc.cthickening_eq_biUnion_closedBall (by norm_num : (0 : ℝ) ≤ 12)]
      ext x
      simp [mem_closedBall, dist_eq_norm]
    rw [this]
    exact isClosed_cthickening
  obtain ⟨n, site, hsite, hsep, hcov⟩ := exists_separated_cover hZ
  refine ⟨
    { S := range Φ'
      K := Φ' '' K₀
      n := n
      site := site
      isCompact_S := hcompact
      site_mem := fun i => (hsite i).1
      sep := fun i j hij => by simpa [dist_eq_norm] using hsep i j hij
      cover := fun x hx hn => by simpa [dist_eq_norm] using hcov x ⟨hx, hn⟩
      frame := fun a => chart (c⁻¹ • a)
      flat := ?_
      onto := ?_ }, rfl, rfl, ?_, ?_⟩
  · intro a ha hn x hx y hy hxa hya
    have := (h _ (hzone a ha hn)).2.1 _ (hball hxa hx) _ (hball hya hy)
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    simp only [Φ', inv_smul_smul₀ hc.ne'] at this ⊢
    rw [← smul_sub, hplane, LinearIsometry.map_smul, ← smul_sub, norm_smul, norm_smul,
      Real.norm_of_nonneg hc.le]
    nlinarith
  · intro a ha hn u hu
    obtain ⟨x, ⟨⟨m, rfl⟩, hxa⟩, hxu⟩ := (h _ (hzone a ha hn)).2.2 (c⁻¹ • u) (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le), inv_mul_lt_iff₀ hc]
      nlinarith)
    refine ⟨c • Φ m, ⟨m, rfl⟩, ?_, ?_⟩
    · rw [mem_ball_iff_norm] at hxa
      calc ‖c • Φ m - a‖ = c * ‖Φ m - c⁻¹ • a‖ := by rw [← hnorm, smul_inv_smul₀ hc.ne']
        _ < 20 := by rw [← hcr]; exact mul_lt_mul_of_pos_left hxa hc
    · calc plane (chart (c⁻¹ • a)) (c • Φ m - a)
          = plane (chart (c⁻¹ • a)) (c • (Φ m - c⁻¹ • a)) := by
            rw [smul_sub, smul_inv_smul₀ hc.ne']
        _ = u := by rw [hplane, hxu, smul_inv_smul₀ hc.ne']
  · intro x hx hn
    obtain ⟨m, hm, hme⟩ := (h _ (hzone x hx hn)).1
    exact ⟨m, hm, by simp only [Φ', hme, smul_inv_smul₀ hc.ne']⟩
  · intro hor a ha b hb han hbn hab
    refine hor _ (hzone a ha han) _ (hzone b hb hbn) ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le), inv_mul_lt_iff₀ hc]
    change ‖a - b‖ ≤ 4 at hab
    nlinarith

end Scale

/-- Every compact surface carries a site net round any nonempty compact set of interior points,
coherent when the surface is orientable. -/
theorem exists_siteNet [T2Space M] [CompactSpace M] (hE : finrank ℝ E = 2) {K₀ : Set M}
    (hK₀ : IsCompact K₀) (hne : K₀.Nonempty) (hint : K₀ ⊆ I.interior M) :
    ∃ (n : ℕ) (Φ : M → EuclideanSpace ℝ (Fin n)) (N : SiteNet (EuclideanSpace ℝ (Fin n))),
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ Φ ∧ Topology.IsClosedEmbedding Φ ∧
      N.S = range Φ ∧ N.K = Φ '' K₀ ∧
      (∀ x ∈ N.S, N.Near 12 x → x ∈ Φ '' I.interior M) ∧
      (IsSmoothlyOrientable I M → N.IsCoherent) := by
  classical
  obtain ⟨n, Φ, hΦ, hemb, himm⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have hK : IsCompact (Φ '' K₀) := hK₀.image hΦ.continuous
  have hη : (0 : ℝ) < 1 / 10000 := by norm_num
  obtain ⟨r, hr, chart, hflat, hor⟩ : ∃ r > 0, ∃ chart : _ → (ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
      (∀ a ∈ range Φ ∩ thickening r (Φ '' K₀), a ∈ Φ '' I.interior M ∧
        (∀ x ∈ range Φ ∩ ball a r, ∀ y ∈ range Φ ∩ ball a r,
          ‖x - y - chart a (plane (chart a) (x - y))‖ ≤ 1 / 10000 * ‖x - y‖) ∧
        ∀ u : ℂ, ‖u‖ < r / 2 → ∃ x ∈ range Φ ∩ ball a r, plane (chart a) (x - a) = u) ∧
      (IsSmoothlyOrientable I M → ∀ a ∈ range Φ ∩ thickening r (Φ '' K₀),
        ∀ b ∈ range Φ ∩ thickening r (Φ '' K₀), ‖a - b‖ < r / 2 →
          0 < cross (plane (chart b) (chart a 1)) (plane (chart b) (chart a Complex.I))) := by
    by_cases ho : IsSmoothlyOrientable I M
    · obtain ⟨o⟩ := ho
      obtain ⟨r, hr, chart, h⟩ := exists_flat_oriented hE o hΦ hemb.injective himm hK
        (hne.image Φ) (image_mono hint) hη
      exact ⟨r, hr, chart, fun a ha => ⟨(h a ha).1, (h a ha).2.1, (h a ha).2.2.1⟩,
        fun _ a ha => (h a ha).2.2.2⟩
    · obtain ⟨r, hr, h⟩ := exists_flat hE hΦ hemb.injective himm hK (image_mono hint) hη
      obtain ⟨k, hk⟩ := hne
      obtain ⟨ι₀, -⟩ := (h (Φ k) ⟨⟨k, rfl⟩, self_subset_thickening hr _ ⟨k, hk, rfl⟩⟩).2
      have : Nonempty (ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) := ⟨ι₀⟩
      choose! chart hchart using fun a ha => (h a ha).2
      exact ⟨r, hr, chart, fun a ha => ⟨(h a ha).1, hchart a ha⟩, fun h' => absurd h' ho⟩
  obtain ⟨N, hS, hNK, hN, hco⟩ := exists_siteNet_of_flat hΦ.continuous hK₀ hr chart hflat
  have hc : (20 / r : ℝ) ≠ 0 := by positivity
  have hconst : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun _ : M => (20 / r : ℝ) := contMDiff_const
  have hΦ' : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ fun x => (20 / r) • Φ x :=
    hconst.smul hΦ
  exact ⟨n, _, N, hΦ', hΦ'.continuous.isClosedEmbedding
    fun x y h => hemb.injective (smul_right_injective _ hc h), hS, hNK, hN,
    fun h => hco (hor h)⟩

end Canon.SurfaceCells
