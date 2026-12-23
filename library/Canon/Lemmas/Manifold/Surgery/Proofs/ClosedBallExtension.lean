/-
Smooth maps of a product with a closed ball, extended across the sphere.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Geometry.Manifold.PeriodRealisation.Retraction
import Canon.Manifold.Models.ClosedBallOrientation

/-!
# Extension across the boundary of a ball

A smooth map of `X × Dᵐ`, where `X` is a manifold without boundary and `Dᵐ` the closed unit ball as
a manifold with boundary, is the restriction of a smooth map of `X × ℝᵐ`.  For maps into a vector
space this is Seeley's theorem in charts and a partition of unity; for compact `X` and maps into a
manifold without boundary one embeds a neighbourhood of the image into a Euclidean space.

## Main results

* `Manifold.ClosedBall.exists_contMDiff_prod_extension`: maps into a vector space.
* `Manifold.ClosedBall.exists_contMDiff_prod_extension_manifold`: maps into a manifold.
-/

open Set Filter Metric EuclideanGeometry
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.ClosedBall

variable {m : ℕ} [NeZero m] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [T2Space X]

/-- **Extension across the sphere**, for maps into a vector space. -/
theorem exists_contMDiff_prod_extension [SigmaCompactSpace X] {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {g : X × ClosedBall m → V}
    (hg : ContMDiff (I.prod (𝓡∂ m)) 𝓘(ℝ, V) ∞ g) :
    ∃ G : X × EuclideanSpace ℝ (Fin m) → V, ContMDiff (I.prod (𝓡 m)) 𝓘(ℝ, V) ∞ G ∧
      ∀ x (y : ClosedBall m), G (x, y.val) = g (x, y) := by
  classical
  set f : X × EuclideanSpace ℝ (Fin m) → V :=
    fun p => if h : ‖p.2‖ ≤ 1 then g (p.1, mk p.2 h) else 0
  have hf : ∀ p (h : ‖p.2‖ ≤ 1), f p = g (p.1, mk p.2 h) := fun p h => dif_pos h
  obtain ⟨G, hG, hGf⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local
    (I := I.prod (𝓡 m)) (C := {p : X × EuclideanSpace ℝ (Fin m) | ‖p.2‖ ≤ 1})
    (isClosed_le continuous_snd.norm continuous_const) (f := f) (by
      rintro ⟨x, y⟩ (hy : ‖y‖ ≤ 1)
      set b : ClosedBall m := mk y hy
      obtain ⟨U, hU, hev⟩ := extChartAt_eq_inversion b
      set κ := extChartAt (I.prod (𝓡∂ m)) (x, b) with hκ
      -- the map in charts, extended across the hyperplane
      have hc : ContDiffOn ℝ ∞ (g ∘ κ.symm) κ.target :=
        contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm (x, b)))
      obtain ⟨W, hW, haW, hWκ⟩ := mem_nhdsWithin.1
        (extChartAt_target_mem_nhdsWithin (I := I.prod (𝓡∂ m)) (x, b))
      let ℓ : E × EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
        (EuclideanSpace.proj (0 : Fin m)).comp (ContinuousLinearMap.snd ℝ _ _)
      have hrange : range (I.prod (𝓡∂ m)) = {q | 0 ≤ ℓ q} := by
        rw [ModelWithCorners.range_prod, I.range_eq_univ, range_modelWithCornersEuclideanHalfSpace]
        ext q
        simp [ℓ]
      rw [hrange] at hWκ
      have hc' : ContDiffOn ℝ ∞ (g ∘ κ.symm) (W ∩ {q | 0 ≤ ℓ q}) := hc.mono hWκ
      have he0 : ℓ (0, EuclideanSpace.single 0 1) = 1 := by simp [ℓ]
      have hWn : W ∈ 𝓝 (κ (x, b)) := hW.mem_nhds haW
      obtain ⟨e, O, hO, haO, he, heg⟩ :=
        SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds ℓ he0 hc' hWn
      -- the charts, defined on both sides of the sphere
      let θ : X × EuclideanSpace ℝ (Fin m) → E × EuclideanSpace ℝ (Fin m) :=
        fun q => (extChartAt I x q.1, inversion (pole m) (Real.sqrt 2) (U q.2))
      set N : Set (X × EuclideanSpace ℝ (Fin m)) :=
        (extChartAt I x).source ×ˢ {v | U v ≠ pole m} with hN
      have hNo : IsOpen N := (isOpen_extChartAt_source x).prod
        (isOpen_ne_fun U.continuous continuous_const)
      have hxN : (x, y) ∈ N := ⟨mem_extChartAt_source x, hU⟩
      have hθ : ContMDiffOn (I.prod (𝓡 m)) 𝓘(ℝ, E × EuclideanSpace ℝ (Fin m)) ∞ θ N := by
        have h1 : ContMDiffOn (I.prod (𝓡 m)) 𝓘(ℝ, E) ∞
            (fun q : X × EuclideanSpace ℝ (Fin m) => extChartAt I x q.1) N :=
          (contMDiffOn_extChartAt (x := x)).comp contMDiffOn_fst fun q hq => by
            simpa [extChartAt_source] using hq.1
        have h2 : ContDiffOn ℝ ∞ (fun v => inversion (pole m) (Real.sqrt 2) (U v))
            {v | U v ≠ pole m} :=
          ContDiffOn.inversion contDiffOn_const contDiffOn_const U.contDiff.contDiffOn
            fun v hv => hv
        exact h1.prodMk_space ((contMDiffOn_iff_contDiffOn.2 h2).comp contMDiffOn_snd
          fun q hq => hq.2)
      have hκθ : ∀ᶠ z in 𝓝 b, z ∈ (extChartAt (𝓡∂ m) b).source ∧
          ∀ q, κ (q, z) = θ (q, z.val) := by
        filter_upwards [extChartAt_source_mem_nhds (I := 𝓡∂ m) b, hev] with z hz h
        refine ⟨hz, fun q => ?_⟩
        rw [hκ, extChartAt_prod]
        exact Prod.ext rfl h
      obtain ⟨B, hB, hBb⟩ := (isEmbedding_val.nhds_eq_comap b ▸ hκθ : ∀ᶠ z in comap val (𝓝 y), _)
      have hev' : ∀ᶠ q in 𝓝 (x, y), q ∈ N ∧ θ q ∈ O ∧ q.2 ∈ B := by
        have hθO : O ∈ 𝓝 (θ (x, y)) := hO.mem_nhds ((hκθ.self_of_nhds.2 x) ▸ haO)
        filter_upwards [hNo.mem_nhds hxN,
          (hθ.continuousOn.continuousAt (hNo.mem_nhds hxN)).preimage_mem_nhds hθO,
          continuous_snd.continuousAt.preimage_mem_nhds hB] with q h1 h2 h3
        exact ⟨h1, h2, h3⟩
      refine ⟨_, hev', e ∘ θ, ?_, ?_⟩
      · exact (contMDiffOn_iff_contDiffOn.2 he).comp (hθ.mono fun q hq => hq.1) fun q hq => hq.2.1
      · rintro q ⟨⟨hqN, hqO, hqB⟩, hq⟩
        obtain ⟨hz, hqz⟩ := hBb (show mk q.2 hq ∈ val ⁻¹' B from hqB)
        have hsrc : (q.1, mk q.2 hq) ∈ κ.source := by
          rw [hκ, extChartAt_prod]
          exact ⟨hqN.1, hz⟩
        have h0 : 0 ≤ ℓ (θ q) := inversion_apply_zero_nonneg hqN.2 (by rwa [U.norm_map])
        calc e (θ q) = g (κ.symm (κ (q.1, mk q.2 hq))) := by rw [hqz]; exact heg _ hqO h0
          _ = f q := by
            rw [κ.left_inv hsrc, hf q hq])
  · refine ⟨G, hG, fun x y => ?_⟩
    have hxy : (x, y.val) ∈ {p : X × EuclideanSpace ℝ (Fin m) | ‖p.2‖ ≤ 1} := y.norm_val_le
    rw [hGf hxy, hf _ hxy]
    rfl

/-- A smooth map of the Euclidean space into a neighbourhood of the closed unit ball that is the
identity on the ball. -/
theorem exists_contDiff_mem_of_closedBall_subset {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsOpen B) (hB' : closedBall 0 1 ⊆ B) :
    ∃ s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ s ∧ (∀ y, s y ∈ B) ∧
      ∀ y, ‖y‖ ≤ 1 → s y = y := by
  obtain ⟨δ, hδ, hδB⟩ := (isCompact_closedBall 0 1).exists_thickening_subset_open hB hB'
  rw [thickening_closedBall hδ zero_le_one] at hδB
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, δ + 1, one_pos, by linarith⟩
  refine ⟨fun y => χ y • y, χ.contDiff.smul contDiff_id, fun y => hδB ?_, fun y hy => ?_⟩
  · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg χ.nonneg]
    rcases lt_or_ge ‖y‖ (δ + 1) with h | h
    · exact (mul_le_of_le_one_left (norm_nonneg y) χ.le_one).trans_lt h
    · rw [χ.zero_of_le_dist (by simpa [χ] using h), zero_mul]
      linarith
  · change χ y • y = y
    rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy), one_smul]

/-- **Extension across the sphere**, for maps into a manifold without boundary. -/
theorem exists_contMDiff_prod_extension_manifold [CompactSpace X] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]
    {f : X × ClosedBall m → M} (hf : ContMDiff (I.prod (𝓡∂ m)) J ∞ f) :
    ∃ F : X × EuclideanSpace ℝ (Fin m) → M, ContMDiff (I.prod (𝓡 m)) J ∞ F ∧
      ∀ x (y : ClosedBall m), F (x, y.val) = f (x, y) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun q => hX.elim q.1, fun q => hX.elim q.1, fun x => hX.elim x⟩
  have : Nonempty M := ⟨f (x₀, mk 0 (by simp))⟩
  obtain ⟨d, ι, U, r, W, hι, hU, hr, -, hW, hrι⟩ :=
    exists_smooth_retraction_near_isCompact (I := J) (isCompact_range hf.continuous)
  obtain ⟨G, hG, hGf⟩ := exists_contMDiff_prod_extension (hι.comp hf)
  obtain ⟨A, B, hA, hB, hXA, hDB, hAB⟩ := generalized_tube_lemma (isCompact_univ (X := X))
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) (hU.preimage hG.continuous) (by
      rintro ⟨x, y⟩ ⟨-, hy⟩
      have h := hGf x (mk y (mem_closedBall_zero_iff.1 hy))
      rw [val_mk] at h
      rw [mem_preimage, h]
      exact (hrι _ (hW (mem_range_self _))).1)
  obtain ⟨s, hs, hsB, hs1⟩ := exists_contDiff_mem_of_closedBall_subset hB hDB
  refine ⟨fun q => r (G (q.1, s q.2)), ?_, fun x y => ?_⟩
  · refine hr.comp_contMDiff (hG.comp (contMDiff_fst.prodMk (hs.contMDiff.comp contMDiff_snd)))
      fun q => hAB ⟨hXA (mem_univ _), hsB _⟩
  · change r (G (x, s y.val)) = f (x, y)
    rw [hs1 _ y.norm_val_le, hGf]
    exact (hrι _ (hW (mem_range_self _))).2

end Manifold.ClosedBall
