/-
Collapse does not occur, given the models at the anchors.
-/
import Canon.Lemmas.Riemannian.Geometrisation.Collapse.Anchor
import Canon.Lemmas.Riemannian.Geometrisation.Collapse.EnlargedScale
import Canon.Lemmas.Riemannian.Geometrisation.Collapse.Models
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.LoopImages

/-!
# Collapse with local models does not occur

In a closed orientable irreducible 3-manifold with infinite fundamental group that is not Seifert
fibred and has no incompressible collared torus, no sequence of metrics with local control of the
curvature becomes thin everywhere, given three inputs: small balls near anchors have Euclidean
volume, anchors with non-null loops have a tube with essential core, boundary near the anchor and
amenable images outside it, and hyperbolisation.

Route: if all loops near all anchors are null the cover at the scale of collapse is impossible;
otherwise the scale is enlarged around the tube of one bad anchor and its cover is impossible.

## Main results

* `Geometrisation.false_of_collapse`: there is no such sequence.
-/

open Bundle Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology
open Canon (IsTube knotExterior)
open Manifold3 (IsIrreducible)
open Manifold3.CoreExterior (coreLoop)

noncomputable section

namespace Geometrisation

open Riemannian

/-- The balls of a Riemannian metric are path connected. -/
theorem isPathConnected_ball {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) (z : M) {a : ℝ} (ha : 0 < a) :
    IsPathConnected (Riemannian.ball g z a) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x) := isContinuousRiemannianBundle g
  refine ⟨z, mem_ball_self g z ha, fun {y} hy => ?_⟩
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt
    (show Manifold.riemannianEDist (𝓡 3) z y < ENNReal.ofReal a from hy)
  refine JoinedIn.ofLine hγ.continuousOn h0 h1 (image_subset_iff.2 fun t ht => ?_)
  exact ((Manifold.riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2)) h0 rfl
    ht.1).trans (Manifold.pathELength_mono le_rfl ht.2)).trans_lt hlen

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- An anchor for a small `ε` is one for every larger. -/
theorem IsAnchor.mono {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} {w ε ε' : ℝ} {z : M} {s : ℝ}
    (h : IsAnchor g w ε z s) (hε : 0 < ε) (hle : ε ≤ ε') : IsAnchor g w ε' z s := by
  refine ⟨⟨h.1.1, h.1.2.trans hle⟩, fun y hy e he hye u v huv => mem_Ici.2 ?_, h.2.2⟩
  refine le_trans (neg_le_neg ?_) (mem_Ici.1 (h.2.1 y (Riemannian.ball_subset_ball g z
    (div_le_div_of_nonneg_left h.1.1.le hε hle) hy) e he hye u v huv))
  exact pow_le_pow_left₀ (div_nonneg hε.le h.1.1.le) (div_le_div_of_nonneg_right hle h.1.1.le) 2

/-- **Collapse does not occur.** -/
theorem false_of_collapse (hor : Manifold.IsOrientableB (𝓡 3) M) (hirr : IsIrreducible M) (x : M)
    [Infinite (FundamentalGroup M x)]
    (hsf : IsEmpty (Manifold3.SeifertFibration M))
    (hnt : ∀ (c : Canon.Torus × ℝ → M) (hc : Topology.IsOpenEmbedding c),
      ¬ Injective (FundamentalGroup.map
        (⟨fun p => c (p, 0), hc.continuous.comp (by fun_prop)⟩ : C(Canon.Torus, M)) (1, 1)))
    {rbar : ℕ → ℝ} {K : ℕ → ℕ → ℝ} (hrbar : ∀ j, 0 < rbar j)
    (g : ℕ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hctrl : ∀ n, HasLocalControl (g n) (φ n) rbar K) (hthin : ∀ n y, IsThinAt (g n) n y)
    (hsmall : ∃ c₀ > (0 : ℝ), ∀ w > (0 : ℝ), ∀ A : ℝ, ∃ ι > (0 : ℝ), ∃ ε > (0 : ℝ),
      ∀ᶠ n in atTop, ∀ z s, IsAnchor (g n) w ε z s → ∀ y ∈ Riemannian.ball (g n) z (A * s),
        ∀ t ∈ Ioc 0 (ι * s), c₀ * t ^ 3 ≤
          (Riemannian.volumeMeasure (g n)).real (Riemannian.ball (g n) y t))
    (htube : ∀ w > (0 : ℝ), ∀ ν : ℕ → ℕ, Tendsto ν atTop atTop → ∀ (z : ℕ → M) (s ε : ℕ → ℝ),
      Tendsto ε atTop (𝓝 0) → (∀ i, IsAnchor (g (ν i)) w (ε i) (z i) (s i)) →
      (∀ i, ∃ u, ∃ γ : Path u u, (∀ t, γ t ∈ Riemannian.ball (g (ν i)) (z i) (21 * s i)) ∧
        ¬ γ.Homotopic (Path.refl u)) →
      ∃ D : ℝ, ∀ A : ℝ, ∃ᶠ i in atTop, ∃ τ : Canon.SolidTorus → M, ∃ hτ : IsTube τ,
        ¬ (coreLoop hτ).Nullhomotopic ∧
        τ '' range Canon.SolidTorus.boundaryMap ⊆ Riemannian.ball (g (ν i)) (z i) (D * s i) ∧
        HasAmenableImage (⟨Set.inclusion (inter_subset_right :
          Riemannian.ball (g (ν i)) (z i) (A * s i) ∩ knotExterior τ ⊆ _), continuous_inclusion _⟩ :
          C(↥(Riemannian.ball (g (ν i)) (z i) (A * s i) ∩ knotExterior τ), ↥(knotExterior τ))))
    (hhyp : ∀ (P : Type) [TopologicalSpace P],
      NormalSurfaces.TorusUniqueness.IsToralPiece P → Manifold3.IsOrientableManifold P →
      Manifold3.IsAtoroidal P → Nonempty (Manifold3.SeifertFibration P) ∨
        ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ, S.volume ≠ ⊤) : False := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  -- the constants
  obtain ⟨c₀, hc₀, hsmall⟩ := hsmall
  obtain ⟨C₀, hscale⟩ := exists_collapse_scale (M := M)
  obtain ⟨C₁, hC₁, henlarge⟩ := exists_enlarged_scale (M := M)
  obtain ⟨δc, hδc, hcover⟩ := CollapseCover.exists_riemannian_cover_of_scale (M := M) (max C₀ C₁)
  set δ := min (δc / C₁) (min δc (32 * c₀)) with hδdef
  have hδ : 0 < δ := lt_min (div_pos hδc hC₁) (lt_min hδc (by positivity))
  obtain ⟨w, hw, hscale⟩ := hscale δ hδ
  obtain ⟨Cv, εv, hεv, hloops⟩ := exists_virtuallyAbelian_loops hrbar g hφ hctrl hw 21
  set C' := max Cv 21 with hC'def
  have hC' : 21 ≤ C' := le_max_right _ _
  obtain ⟨ι, hι, εs, hεs, hsmall⟩ := hsmall w hw (2 * C')
  set ε : ℕ → ℝ := fun i => min (min 1 (min εv εs)) (1 / (i + 1)) with hεdef
  have hε : ∀ i, 0 < ε i := fun i => lt_min (lt_min one_pos (lt_min hεv hεs)) (by positivity)
  have hε1 : ∀ i, ε i ≤ 1 := fun i => (min_le_left _ _).trans (min_le_left _ _)
  have hε0 : Tendsto ε atTop (𝓝 0) := squeeze_zero (fun i => (hε i).le) (fun i => min_le_right _ _)
    tendsto_one_div_add_atTop_nhds_zero_nat
  choose N hN using fun i => hscale (ε i) ⟨hε i, hε1 i⟩
  obtain ⟨N', hN'⟩ := eventually_atTop.1 (hloops.and hsmall)
  set ν : ℕ → ℕ := fun i => max i (max (N i) N')
  have hν : Tendsto ν atTop atTop := tendsto_atTop_mono (fun i => le_max_left _ _) tendsto_id
  choose r hr hlip hdouble hrthin hanchor using fun i =>
    hN i (ν i) ((le_max_left _ _).trans (le_max_right _ _)) (g (ν i)) (hthin (ν i))
  have hN'ν : ∀ i, N' ≤ ν i := fun i => (le_max_right _ _).trans (le_max_right _ _)
  -- every ball of a cover lies near an anchor
  have hmem : ∀ i y, ∃ z s, IsAnchor (g (ν i)) w (ε i) z s ∧ r i z ≤ 4 * s ∧
      Riemannian.ball (g (ν i)) y (2 * r i y) ⊆ Riemannian.ball (g (ν i)) z (21 * s) := by
    intro i y
    obtain ⟨z, s, hs, hrs, hy, hK, hv⟩ := hanchor i y
    obtain ⟨m, hm, hd⟩ := exists_metricSpace (g (ν i))
    let m' : MetricSpace M := m.replaceTopology hm.symm
    have hball : ∀ x a, Riemannian.ball (g (ν i)) x a = Metric.ball x a := ball_eq_metricBall hd
    refine ⟨z, s, ⟨hs, hK, hv⟩, ?_, ?_⟩
    · have := (abs_le.1 (hlip i z y (17 * s) hy)).2
      linarith [hs.1]
    · rw [hball, Metric.mem_ball] at hy
      rw [hball, hball]
      exact Metric.ball_subset_ball' (by linarith [hr i y])
  -- some anchor has a loop that is not null
  have hbad : ∀ i, ∃ z s, IsAnchor (g (ν i)) w (ε i) z s ∧ r i z ≤ 4 * s ∧
      ∃ u, ∃ γ : Path u u, (∀ t, γ t ∈ Riemannian.ball (g (ν i)) z (21 * s)) ∧
        ¬ γ.Homotopic (Path.refl u) := by
    intro i
    by_contra! hall
    obtain ⟨n, U, c, -, hU, hUcov, hUsub, -, -, h4⟩ := hcover (g (ν i)) (r i) (hr i) (hlip i)
      (fun y => (hdouble i y).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) measureReal_nonneg))
      (fun y => (hrthin i y).trans (mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans (min_le_left _ _)) (pow_nonneg (hr i y).le 3))) x
    refine false_of_thin_cover_null hor hirr x U hU hUcov h4 fun a u γ hγ => ?_
    obtain ⟨z, s, hzs, hrz, hsub⟩ := hmem i (c a)
    exact hall z s hzs hrz u γ fun t => hsub (hUsub a (hγ (mem_range_self t)))
  choose z s hzs hrz hloop using hbad
  obtain ⟨D₀, hD₀⟩ := htube w hw ν hν z s ε hε0 hzs hloop
  set D := max D₀ 0 with hDdef
  have hD : 0 ≤ D := le_max_right _ _
  set Λ := D / C' + 16 / ι with hΛdef
  have hC'0 : 0 < C' := by linarith
  have hΛ : 0 ≤ Λ := by positivity
  set A := 18 * (D + 1) + (C' + 21) * Λ with hAdef
  obtain ⟨i, ⟨τ, hτ, hess, htorus, himage⟩, hεi⟩ := ((hD₀ A).and_eventually
    (hε0.eventually (ge_mem_nhds (show (0 : ℝ) < (80 * (D + 1))⁻¹ by positivity)))).exists
  set G := g (ν i)
  have hsi : 0 < s i := (hzs i).1.1
  set R := (D + 1) * s i with hRdef
  have hR : 0 < R := by positivity
  -- the enlarged scale and its cover
  have hcurv : CurvatureMemOn G (Riemannian.ball G (z i) (80 * R)) (Ici (-((80 * R) ^ 2)⁻¹)) := by
    have h80 : ε i * (80 * (D + 1)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hεi (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
    have hsub : 80 * R ≤ s i / ε i := by
      rw [le_div_iff₀ (hε i), hRdef]
      nlinarith
    intro y hy e he hye u v huv
    refine mem_Ici.2 (le_trans (neg_le_neg ?_) (mem_Ici.1
      ((hzs i).2.1 y (Riemannian.ball_subset_ball G (z i) hsub hy) e he hye u v huv)))
    rw [← inv_pow]
    refine pow_le_pow_left₀ (div_nonneg (hε i).le hsi.le) ?_ 2
    rw [← inv_div]
    exact inv_anti₀ (by positivity) hsub
  obtain ⟨r', hrr', hr'z, hlip', hdouble', hthin', hr'eq⟩ :=
    henlarge C₀ δ hδ.le G (r i) (hr i) (hlip i) (hdouble i) (hrthin i) (z i) R hR hcurv
  obtain ⟨n, U, c, hc0, hU, hUcov, hUsub, hU0, hUdis, h4⟩ := hcover G r'
    (fun y => (hr i y).trans_le (hrr' y)) hlip' hdouble' (fun y => (hthin' y).trans
      (mul_le_mul_of_nonneg_right ((le_div_iff₀' hC₁).1 (min_le_left _ _))
        (pow_nonneg ((hr i y).le.trans (hrr' y)) 3))) (z i)
  obtain ⟨m, hm, hd⟩ := exists_metricSpace G
  let m' : MetricSpace M := m.replaceTopology hm.symm
  have hball : ∀ x a, Riemannian.ball G x a = Metric.ball x a := ball_eq_metricBall hd
  have hT : τ '' range Canon.SolidTorus.boundaryMap ⊆ Riemannian.ball G (z i) (r' (z i)) :=
    htorus.trans (Riemannian.ball_subset_ball G (z i)
      ((mul_le_mul_of_nonneg_right (le_max_left D₀ 0) hsi.le).trans
        ((mul_le_mul_of_nonneg_right (by linarith) hsi.le).trans hr'z)))
  have hnearA : ∀ y ρ, y ∈ Metric.ball (z i) (16 * R) → ρ ≤ 2 * R →
      Metric.ball y ρ ⊆ Metric.ball (z i) (A * s i) := fun y ρ hy hρ => by
    refine Metric.ball_subset_ball' ?_
    rw [Metric.mem_ball] at hy
    have : 0 ≤ (C' + 21) * Λ * s i := by positivity
    rw [hAdef, hRdef] at *
    nlinarith
  refine false_of_cover_near_tube hor hirr x hsf hnt hτ hess U hU hUcov h4
    (fun a ha => (hUdis a ha).mono_right (hT.trans subset_closure))
    (N := Riemannian.ball G (z i) (A * s i)) ?_ himage (fun a => ?_) hhyp
  · refine (hUsub 0).trans ?_
    rw [hc0, hball, hball]
    refine Metric.ball_subset_ball ?_
    have h1 : r' (z i) ≤ 4 * R := by
      rcases hr'eq (z i) with h | h
      · rw [h, hRdef]
        nlinarith [hrz i]
      · linarith [h.1]
    have : 0 ≤ (C' + 21) * Λ * s i := by positivity
    rw [hAdef, hRdef] at *
    nlinarith
  rcases hr'eq (c a) with hsame | ⟨hle, hnear⟩
  swap
  · left
    refine (hUsub a).trans ?_
    rw [hball] at hnear
    rw [hball, hball]
    exact hnearA _ _ hnear (by linarith)
  obtain ⟨zc, sc, hanc, -, hsub⟩ := hmem i (c a)
  have hsub' : U a ⊆ Riemannian.ball G zc (21 * sc) := by
    refine (hUsub a).trans ?_
    rw [hsame]
    exact hsub
  have hsc : 0 < sc := hanc.1.1
  by_cases hd' : Disjoint (Riemannian.ball G zc (C' * sc)) (τ '' range Canon.SolidTorus.boundaryMap)
  · refine Or.inr ⟨_, _, Riemannian.ball_subset_ball G zc
      (mul_le_mul_of_nonneg_right hC' hsc.le), hsub',
      (isPathConnected_ball G zc (mul_pos hC'0 hsc)).isConnected.isPreconnected, hd', ?_⟩
    obtain ⟨F, -, hF, B, hB, hcomm⟩ := (hN' (ν i) (hN'ν i)).1 zc sc
      ⟨hsc, hanc.1.2.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
      ((hanc.mono (hε i) ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).2.1)
      hanc.2.2 _ (Riemannian.ball_subset_ball G zc
        (mul_le_mul_of_nonneg_right (le_max_left Cv 21) hsc.le))
      (mem_ball_self G zc (mul_pos hC'0 hsc))
    exact hasAmenableImage_inclusion_of_loops subset_rfl
      (Riemannian.ball_subset_ball G zc (mul_le_mul_of_nonneg_right hC' hsc.le))
      (isPathConnected_ball G zc (mul_pos (by norm_num) hsc)) _
      (mem_ball_self G zc (mul_pos (by norm_num) hsc)) F
      (hasInvariantMean_of_virtuallyAbelian B hcomm) hF
  · left
    obtain ⟨p, hp, hpT⟩ := not_disjoint_iff.1 hd'
    have hp' := htorus hpT
    rw [hball, Metric.mem_ball] at hp hp'
    have hp'' : dist p (z i) < D * s i :=
      hp'.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hsi.le)
    have hdist : dist zc (z i) < C' * sc + D * s i := by
      linarith [dist_triangle_left zc (z i) p, dist_comm p zc]
    have hscΛ : sc ≤ Λ * s i := by
      rcases le_or_gt (C' * sc) (D * s i) with h | h
      · calc sc ≤ D / C' * s i := by rw [div_mul_eq_mul_div, le_div_iff₀' hC'0]; exact h
          _ ≤ Λ * s i := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hsi.le
      · have hzi : z i ∈ Riemannian.ball G zc (2 * C' * sc) := by
          rw [hball, Metric.mem_ball, dist_comm]
          linarith
        have hlt : ι * sc < 4 * r i (z i) := by
          by_contra! hle
          have h1 := ((hN' (ν i) (hN'ν i)).2 zc sc (hanc.mono (hε i) ((min_le_left _ _).trans
            ((min_le_right _ _).trans (min_le_right _ _)))) (z i) hzi (4 * r i (z i))
            ⟨by linarith [hr i (z i)], hle⟩).trans (hrthin i (z i))
          have h2 : δ ≤ 32 * c₀ := (min_le_right _ _).trans (min_le_right _ _)
          nlinarith [pow_pos (hr i (z i)) 3]
        calc sc ≤ 16 / ι * s i := by
              rw [div_mul_eq_mul_div, le_div_iff₀' hι]
              linarith [hrz i]
          _ ≤ Λ * s i := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hsi.le
    refine hsub'.trans ?_
    rw [hball, hball]
    refine Metric.ball_subset_ball' ?_
    rw [hAdef]
    nlinarith

end Geometrisation

end
