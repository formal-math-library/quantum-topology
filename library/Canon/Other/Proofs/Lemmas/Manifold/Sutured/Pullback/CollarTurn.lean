import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.BandAngle
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.CollarChart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.LevelTurn
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials

/-!
# Turning a sheet at a handle

A sheet that climbs with the suture function on a narrow band about a filled suture is turned,
inside the collar chart there, until near the unit cylinder it is a straight angle of the rescaled
level; along the way it stays a sheet and has no other rim near the suture.

## Main results

* `Canon.Sutured.exists_norm_sq_margin`
* `Canon.Sutured.IsCollarChart.exists_levelTurn`
-/

noncomputable section

open Set Metric Function Filter Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- An open set about the unit circle holds a collar of it. -/
theorem exists_norm_sq_margin {u : Set ℂ} (hu : IsOpen u) (h : sphere (0 : ℂ) 1 ⊆ u) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ z : ℂ, |‖z‖ ^ 2 - 1| ≤ ρ → z ∈ u := by
  obtain ⟨d, hd, hdu⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hu h
  refine ⟨min d 1 / 2, ⟨half_pos (lt_min hd one_pos), by linarith [min_le_right d 1]⟩,
    fun z hz => hdu (Metric.mem_thickening_iff.2 ?_)⟩
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h0 => by
    rw [h0, norm_zero] at hz
    norm_num at hz
    linarith [min_le_right d 1]
  refine ⟨(‖z‖⁻¹ : ℝ) • z, by simp [hz0.ne'], ?_⟩
  have hd1 : dist z ((‖z‖⁻¹ : ℝ) • z) = |‖z‖ - 1| := by
    rw [dist_eq_norm]
    nth_rw 1 [← one_smul ℝ z]
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, ← abs_of_pos hz0, ← abs_mul, sub_mul,
      abs_of_pos hz0, inv_mul_cancel₀ hz0.ne', one_mul]
  have h2 : |‖z‖ - 1| ≤ |‖z‖ ^ 2 - 1| := by
    rw [show ‖z‖ ^ 2 - 1 = (‖z‖ - 1) * (‖z‖ + 1) by ring, abs_mul,
      abs_of_pos (by linarith : 0 < ‖z‖ + 1)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  rw [hd1]
  linarith [min_le_left d 1]

/-- The interpolation of two angles at the share `σ`, bent to climb with the level. -/
private def mixAngle (g f ε t σ : ℝ) : ℝ := g + σ * (f - g) + σ * (1 - σ) * (ε * t)

/-- Near one end the interpolation stays near the value there. -/
private theorem abs_mixAngle_sub_le {g f ε t σ c κ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hg : |g - c| ≤ κ)
    (hf : |f - c| ≤ κ) (ht : |ε * t| ≤ κ) : |mixAngle g f ε t σ - c| ≤ 2 * κ := by
  rw [abs_le] at hg hf ht ⊢
  obtain ⟨h0, h1⟩ := hσ
  have h1' : 0 ≤ 1 - σ := sub_nonneg.2 h1
  have hs : σ * (1 - σ) ≤ 1 := mul_le_one₀ h1 h1' (by linarith)
  have hs0 : 0 ≤ σ * (1 - σ) := mul_nonneg h0 h1'
  simp only [mixAngle]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hg.1 h1', mul_le_mul_of_nonneg_left hg.2 h1',
    mul_le_mul_of_nonneg_left hf.1 h0, mul_le_mul_of_nonneg_left hf.2 h0,
    mul_le_mul_of_nonneg_left ht.1 hs0, mul_le_mul_of_nonneg_left ht.2 hs0]

variable {N M : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
variable {ι : N → M} {P : Piece N} {φ : N → ℂ} {x : N} {e : ℂ × ℝ → M}
  {E : OpenPartialHomeomorph (ℂ × ℝ) N}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A function that rises along a line of the chart on which the height stays is regular, jointly
with the height on the edge. -/
private theorem IsCollarChart.regular_of_deriv_ne (h : IsCollarChart ι P x e E) {g : N → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {p : ℂ × ℝ} (hp : p ∈ E.source) {a : ℝ → ℝ} {d : ℝ}
    (ha : HasDerivAt a d p.2) (hga : ∀ᶠ s in 𝓝 p.2, g (E (p.1, s)) = a s) (hd : d ≠ 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (E p) ≠ 0 ∧ (P.height (E p) = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, g y)) (E p))) := by
  have hE : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) E p :=
    (h.contMDiffOn.contMDiffAt (E.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  set X : TangentSpace (𝓡 3) (E p) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) E p ((0 : ℂ), (1 : ℝ))
  have hline : ∀ F : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F →
      HasDerivAt (fun s => F (E (p.1, s))) (mvfderiv (𝓡 3) F (E p) X) p.2 := fun F hF => by
    have hc := mfderiv_comp p ((hF (E p)).mdifferentiableAt (by simp)) hE
    rw [mfderiv_eq_fderiv] at hc
    have hd' : DifferentiableAt ℝ (F ∘ E) p :=
      ((contMDiffAt_iff_contDiffAt.1 ((hF (E p)).comp p
        (h.contMDiffOn.contMDiffAt (E.open_source.mem_nhds hp)))).differentiableAt (by simp))
    refine (hd'.hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).congr_deriv ?_
    exact DFunLike.congr_fun hc ((0 : ℂ), (1 : ℝ))
  have hgX : mvfderiv (𝓡 3) g (E p) X = d := (hline g hg).unique (ha.congr_of_eventuallyEq hga)
  refine ⟨fun h0 => hd ?_, fun hy => ?_⟩
  · rw [← hgX]
    exact DFunLike.congr_fun h0 X
  · have h1 : ‖p.1‖ = 1 := (h.mem_edge p hp).1 hy
    have hX : mvfderiv (𝓡 3) P.height (E p) X = 0 := by
      refine (hline _ P.isCompactSide.contMDiff).unique
        ((hasDerivAt_const p.2 (0 : ℝ)).congr_of_eventuallyEq ?_)
      have hc : ContinuousAt (fun s : ℝ => (p.1, s)) p.2 := by fun_prop
      filter_upwards [hc.preimage_mem_nhds (E.open_source.mem_nhds hp)] with s hs
      exact (h.mem_edge _ hs).2 h1
    exact surjective_mfderiv_pair ((P.isCompactSide.contMDiff _).mdifferentiableAt (by simp))
      ((hg _).mdifferentiableAt (by simp)) (P.isCompactSide.regular _ hy) hX
      (show mvfderiv (𝓡 3) g (E p) X ≠ 0 from hgX ▸ hd)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A sheet that climbs with the suture function on a band of the width `r` about a filled suture,
so narrow that the suture function climbs with the level on the cylinder there, is turned to a
straight angle of the level scaled by any small factor. The turn is supported in a compact part
`K` of the chart, and all rim of the turned sheet in the band is in the scaled middle. -/
theorem IsCollarChart.exists_levelTurn (h : IsCollarChart ι P x e E) (hx : x ∈ P.filled)
    (hφ : P.IsSheet φ) {η r : ℝ} (hη : η ∈ Ioc (0 : ℝ) 1)
    (hSt : ∀ w ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (-η) η, 0 < fderiv ℝ (P.sign ∘ E) (w, t) (0, 1))
    (hr : r ∈ Ioc (0 : ℝ) 1)
    (hrη : ∀ w ∈ sphere (0 : ℂ) 1, r < |P.sign (E (w, η))| ∧ r < |P.sign (E (w, -η))|)
    {θ : ℝ → ℝ} (hmono : MonotoneOn θ (Icc (-r) r)) (hcont : ContinuousOn θ (Icc (-r) r))
    (hl : Circle.exp (θ (-r)) ≠ 1) (hu : Circle.exp (θ r) ≠ 1)
    (heq : ∀ y ∈ connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ r} x,
      φ y = Circle.exp (θ (P.sign y))) :
    ∃ θf : ℝ → ℝ, IsStraightAngle θf ∧ ∃ lam₀ > (0 : ℝ), ∀ lam ∈ Ioc 0 lam₀,
      ∃ (D : ℝ × N → ℝ) (K : Set N) (ρ : ℝ), 0 < ρ ∧
        ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ D ∧ (∀ y, D (0, y) = 0) ∧
        IsCompact K ∧ K ⊆ E.target ∧ (∀ v, ∀ y ∉ K, D (v, y) = 0) ∧
        (∀ v ∈ Icc (0 : ℝ) 1, P.IsSheet fun y => φ y * (Circle.exp (D (v, y)) : ℂ)) ∧
        (∀ p ∈ E.source, 1 ≤ ‖p.1‖ → ‖p.1‖ ^ 2 ≤ 1 + ρ → |p.2| ≤ 2 * lam →
          φ (E p) * (Circle.exp (D (1, E p)) : ℂ) = Circle.exp (θf (p.2 / lam))) ∧
        (∀ y ∈ K, y ∈ P.edge → y ∈ connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ r} x) ∧
        E '' (sphere 0 1 ×ˢ Icc (-(2 * lam)) (2 * lam)) ⊆
          connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ r} x ∧
        connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ r} x ⊆ E.target ∧
        ∀ y ∈ connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ r} x,
          φ y * (Circle.exp (D (1, y)) : ℂ) = 1 →
            y ∈ E '' (sphere 0 1 ×ˢ Ioo (-(lam / 2)) (lam / 2)) := by
  obtain ⟨hη0, hη1⟩ := hη
  obtain ⟨hr0, hr1⟩ := hr
  set S : ℂ × ℝ → ℝ := P.sign ∘ E
  set C := connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ r} x
  set Cyl : Set (ℂ × ℝ) := sphere 0 1 ×ˢ Icc (-η) η
  have hcyl : ∀ w : ℂ, ‖w‖ = 1 → ∀ t : ℝ, |t| < 2 → (w, t) ∈ E.source ∧ E (w, t) ∈ P.edge :=
    fun w hw t ht =>
    ⟨h.mem_source_of_norm_eq_one hw (abs_lt.1 ht),
      (h.mem_edge _ (h.mem_source_of_norm_eq_one hw (abs_lt.1 ht))).2 hw⟩
  have hCyl : Cyl ⊆ E.source := fun p hp => (hcyl p.1 (mem_sphere_zero_iff_norm.1 hp.1) p.2
    ((abs_le.2 hp.2).trans_lt (by linarith))).1
  have hCylc : IsCompact Cyl := (isCompact_sphere _ _).prod isCompact_Icc
  have hSs : ContDiffOn ℝ ∞ S E.source := fun p hp =>
    (contMDiffAt_iff_contDiffAt.1 ((P.contMDiff_sign _).comp p
      (h.contMDiffOn.contMDiffAt (E.open_source.mem_nhds hp)))).contDiffWithinAt
  have hSc := hSs.continuousOn
  have hsgn : ∀ p ∈ Cyl, (0 < S p ↔ 0 < p.2) ∧ (S p = 0 ↔ p.2 = 0) := fun p hp =>
    h.sign p (hCyl hp) (mem_sphere_zero_iff_norm.1 hp.1)
  -- the suture function climbs on the lines of the cylinder
  have hSline : ∀ p ∈ E.source, HasDerivAt (fun t => S (p.1, t)) (fderiv ℝ S p (0, 1)) p.2 :=
    fun p hp => ((hSs.contDiffAt (E.open_source.mem_nhds hp)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  have hSmono : ∀ w ∈ sphere (0 : ℂ) 1, StrictMonoOn (fun t => S (w, t)) (Icc (-η) η) :=
    fun w hw => strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hSc.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht => hCyl ⟨hw, ht⟩)
      fun t ht => by
        rw [(hSline (w, t) (hCyl ⟨hw, interior_subset ht⟩)).deriv]
        exact hSt w hw t (interior_subset ht)
  -- the band is in the cylinder
  obtain ⟨w₀, hw₀, hx₀⟩ : ∃ w₀ ∈ sphere (0 : ℂ) 1, E (w₀, 0) ∈ connectedComponentIn P.filled x :=
    ⟨1, by simp, h.circle ▸ mem_image_of_mem _ ⟨by simp, rfl⟩⟩
  have hfilledC : connectedComponentIn P.filled x ⊆ C :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hx)
      fun y hy => by
        obtain ⟨hye, hys⟩ := P.filled_subset (connectedComponentIn_subset _ _ hy)
        exact ⟨hye, by rw [hys, abs_zero]; exact hr0.le⟩
  have hband : ∀ p ∈ Cyl, |S p| ≤ r → E p ∈ C := by
    rintro ⟨w, t⟩ ⟨hw, ht⟩ hS
    have hsub : uIcc 0 t ⊆ Icc (-η) η := uIcc_subset_Icc ⟨by linarith, hη0.le⟩ ht
    have hmem : E '' ((fun s => (w, s)) '' uIcc 0 t) ⊆ {z ∈ P.edge | |P.sign z| ≤ r} := by
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      refine ⟨(hcyl w (mem_sphere_zero_iff_norm.1 hw) s
        ((abs_le.2 (hsub hs)).trans_lt (by linarith))).2, ?_⟩
      have h0 : S (w, 0) = 0 := ((hsgn (w, 0) ⟨hw, by linarith, hη0.le⟩).2).2 rfl
      have hm := (hSmono w hw).monotoneOn
      have hmem0 : (0 : ℝ) ∈ Icc (-η) η := ⟨by linarith, hη0.le⟩
      show |S (w, s)| ≤ r
      rcases mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have a := hm hmem0 (hsub hs) h1
        have b := hm (hsub hs) ht h2
        simp only [h0] at a b
        rw [abs_of_nonneg a]
        exact b.trans ((le_abs_self _).trans hS)
      · have a := hm (hsub hs) hmem0 h2
        have b := hm ht (hsub hs) h1
        simp only [h0] at a b
        rw [abs_of_nonpos a]
        linarith [neg_abs_le (S (w, t))]
    have hpre : IsPreconnected (E '' ((fun s => (w, s)) '' uIcc 0 t)) :=
      (isPreconnected_uIcc.image _ (Continuous.prodMk_right w).continuousOn).image _
        (E.continuousOn.mono (image_subset_iff.2 fun s hs => hCyl ⟨hw, hsub hs⟩))
    have h0C : E (w, 0) ∈ C :=
      hfilledC (h.circle ▸ mem_image_of_mem _ ⟨hw, rfl⟩)
    have := hpre.subset_connectedComponentIn
      ⟨(w, 0), mem_image_of_mem _ left_mem_uIcc, rfl⟩ hmem
      ⟨(w, t), mem_image_of_mem _ right_mem_uIcc, rfl⟩
    rwa [← connectedComponentIn_eq h0C] at this
  have hCsub : C ⊆ E '' Cyl := by
    set U := E '' (E.source ∩ univ ×ˢ Ioo (-η) η)
    have hU : IsOpen U := E.isOpen_image_of_subset_source
      (E.open_source.inter (isOpen_univ.prod isOpen_Ioo)) inter_subset_left
    have hcl : IsClosed (E '' Cyl) :=
      (hCylc.image_of_continuousOn (E.continuousOn.mono hCyl)).isClosed
    have hUC : C ∩ U ⊆ E '' Cyl := by
      rintro _ ⟨hy, p, ⟨hp, -, hp2⟩, rfl⟩
      exact ⟨p, ⟨mem_sphere_zero_iff_norm.2
        ((h.mem_edge p hp).1 (connectedComponentIn_subset _ _ hy).1), Ioo_subset_Icc_self hp2⟩, rfl⟩
    have hcover : C ⊆ U ∪ (E '' Cyl)ᶜ := fun z hz => by
      by_cases hzc : z ∈ E '' Cyl
      · obtain ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩ := hzc
        have hS : |S (w, t)| ≤ r := (connectedComponentIn_subset _ _ hz).2
        refine .inl ⟨(w, t), ⟨hCyl ⟨hw, ht⟩, mem_univ _, ht.1.lt_of_ne fun h' => ?_,
          ht.2.lt_of_ne fun h' => ?_⟩, rfl⟩
        · exact ((hrη w hw).2.trans_le (h' ▸ hS)).false
        · exact ((hrη w hw).1.trans_le (h' ▸ hS)).false
      · exact .inr hzc
    intro y hy
    by_contra hyn
    obtain ⟨z, hz, hzU, hzn⟩ := isPreconnected_connectedComponentIn U (E '' Cyl)ᶜ hU
      hcl.isOpen_compl hcover ⟨E (w₀, 0), hfilledC hx₀, (w₀, 0),
        ⟨hCyl ⟨hw₀, by linarith, hη0.le⟩, mem_univ _, by linarith, hη0⟩, rfl⟩ ⟨y, hy, hyn⟩
    exact hzn (hUC ⟨hz, hzU⟩)
  -- the straight angle and the widths
  obtain ⟨hθs, hθlevel⟩ := hφ.exists_bandAngle (P.filled_subset hx) hr0 hr1 hmono hcont heq
  obtain ⟨s, ⟨hs0, hsr⟩, κ, hκ, hκu, hκl, hnu, hnl⟩ := exists_levelMargin hr0 hcont hl hu
  have h0I : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr0.le⟩
  have hθ0 : Circle.exp (θ 0) ≠ 1 := fun h0 => hφ.ne_one_of_filled x hx (by
    rw [heq x (hfilledC (mem_connectedComponentIn hx)), show P.sign x = 0 from
      (P.filled_subset hx).2, h0, Circle.coe_one])
  obtain ⟨θf, hθf, hθfm, hfl, hf0, hfu, -⟩ := exists_straightAngle
    (a := θ (-r) - κ) (m := θ 0) (b := θ r + κ)
    (by linarith [hmono (left_mem_Icc.2 (by linarith)) h0I (by linarith : -r ≤ (0 : ℝ))])
    (by linarith [hmono h0I (right_mem_Icc.2 (by linarith)) hr0.le])
    (hnl _ (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hκ]; linarith))
    hθ0 (hnu _ (by rw [add_sub_cancel_left, abs_of_pos hκ]; linarith))
  obtain ⟨lam₀, hlam₀, hlamη, hsmall⟩ : ∃ lam₀ > (0 : ℝ), 2 * lam₀ ≤ η ∧
      ∀ w ∈ sphere (0 : ℂ) 1, ∀ t : ℝ, |t| ≤ 2 * lam₀ → |S (w, t)| < s := by
    obtain ⟨u, v, hu', hv, hsu, hsv, huv⟩ := generalized_tube_lemma (isCompact_sphere (0 : ℂ) 1)
      (isCompact_singleton (x := (0 : ℝ)))
      (hSc.abs.isOpen_inter_preimage E.open_source (isOpen_Iio (a := s)))
      (by
        rintro ⟨w, t⟩ ⟨hw, ht⟩
        obtain rfl : t = 0 := ht
        have hp : (w, (0 : ℝ)) ∈ Cyl := ⟨hw, by linarith, hη0.le⟩
        refine ⟨hCyl hp, ?_⟩
        show |S (w, 0)| < s
        rw [((hsgn _ hp).2).2 rfl, abs_zero]
        exact hs0)
    obtain ⟨d, hd, hdv⟩ := nhds_basis_closedBall.mem_iff.1 (hv.mem_nhds (hsv rfl))
    refine ⟨min d η / 2, half_pos (lt_min hd hη0), by linarith [min_le_right d η], fun w hw t ht =>
      (huv (a := (w, t)) ⟨hsu hw, hdv ?_⟩).2⟩
    rw [mem_closedBall, Real.dist_eq, sub_zero]
    linarith [min_le_left d η]
  refine ⟨θf, hθf, lam₀, hlam₀, fun lam hlam => ?_⟩
  obtain ⟨hlam0, hlamle⟩ := hlam
  set ε := κ / η
  have hε : 0 < ε := div_pos hκ hη0
  -- the angle of the sheet and its interpolations
  obtain ⟨s', hss', hs'r⟩ := exists_between hsr
  set β : ℝ → ℝ := fun S => smoothTransition ((s' ^ 2 - S ^ 2) / (s' ^ 2 - s ^ 2))
  have hk : 0 < s' ^ 2 - s ^ 2 := by nlinarith
  have hβs : ContDiff ℝ ∞ β := smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
  have hβI : ∀ a, β a ∈ Icc (0 : ℝ) 1 := fun a =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hβ1 : ∀ a, |a| ≤ s → β a = 1 := fun a ha => smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ hk]; nlinarith [sq_abs a, abs_nonneg a])
  have hβ0 : ∀ a, s' ≤ |a| → β a = 0 := fun a ha => smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs a]) hk.le)
  set R : ℂ × ℝ → ℂ := fun p => φ (E p) * Complex.exp (-(θ (S p) : ℂ) * Complex.I)
  set Z₀ : Set (ℂ × ℝ) := E.source ∩ univ ×ˢ Ioo (-η) η ∩ S ⁻¹' Ioo (-r) r
  have hZ₀ : IsOpen Z₀ := (hSc.mono inter_subset_left).isOpen_inter_preimage
    (E.open_source.inter (isOpen_univ.prod isOpen_Ioo)) isOpen_Ioo
  have hθS : ContDiffOn ℝ ∞ (fun p => θ (S p)) Z₀ :=
    hθs.comp (hSs.mono fun p hp => hp.1.1) fun p hp => hp.2
  have hRs : ContDiffOn ℝ ∞ R Z₀ := by
    refine ContDiffOn.mul (fun p hp => (contMDiffAt_iff_contDiffAt.1 ((hφ.contMDiff _).comp p
      (h.contMDiffOn.contMDiffAt (E.open_source.mem_nhds hp.1.1)))).contDiffWithinAt) ?_
    exact (((Complex.ofRealCLM.contDiff.comp_contDiffOn hθS).neg).mul contDiffOn_const).cexp
  set Z : Set (ℂ × ℝ) := Z₀ ∩ R ⁻¹' Complex.slitPlane
  have hZ : IsOpen Z := hRs.continuousOn.isOpen_inter_preimage hZ₀ Complex.isOpen_slitPlane
  set G : ℂ × ℝ → ℝ := fun p => θ (S p) + (Complex.log (R p)).im
  have hGs : ContDiffOn ℝ ∞ G Z := (hθS.mono inter_subset_left).add fun p hp =>
    (Complex.imCLM.contDiff.contDiffAt.comp p
      (((Complex.contDiffAt_log hp.2).restrict_scalars ℝ).comp p
        (hRs.contDiffAt (hZ₀.mem_nhds hp.1)))).contDiffWithinAt
  have hGφ : ∀ p ∈ Z, 1 ≤ ‖p.1‖ → φ (E p) = Circle.exp (G p) := fun p hp h1 => by
    have hn : ‖R p‖ = 1 := by
      simp only [R, norm_mul, hφ.norm_eq_one _ ((h.mem_side p hp.1.1.1).2 h1), one_mul]
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
    have h2 := Complex.norm_mul_exp_arg_mul_I (R p)
    rw [hn, Complex.ofReal_one, one_mul] at h2
    rw [Circle.coe_exp]
    simp only [G, Complex.log_im]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, h2]
    simp only [R]
    rw [mul_comm (φ (E p)), ← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel,
      Complex.exp_zero, one_mul]
  set Kc : Set (ℂ × ℝ) := Cyl ∩ S ⁻¹' Icc (-s') s'
  have hKc : IsCompact Kc := hCylc.of_isClosed_subset
    ((hSc.mono hCyl).preimage_isClosed_of_isClosed hCylc.isClosed isClosed_Icc) inter_subset_left
  have hKc' : ∀ p ∈ Kc, p ∈ Z ∧ G p = θ (S p) := by
    rintro ⟨w, t⟩ ⟨hp, hS⟩
    have hSr : |S (w, t)| < r := (abs_le.2 hS).trans_lt hs'r
    have hp0 : (w, t) ∈ Z₀ := ⟨⟨hCyl hp, mem_univ _, hp.2.1.lt_of_ne fun h' =>
      ((hrη w hp.1).2.trans (h' ▸ hSr)).false, hp.2.2.lt_of_ne fun h' =>
      ((hrη w hp.1).1.trans (h' ▸ hSr)).false⟩, abs_lt.1 hSr⟩
    have hR : R (w, t) = 1 := by
      simp only [R]
      rw [heq _ (hband _ hp hSr.le), Circle.coe_exp,
        show P.sign (E (w, t)) = S (w, t) from rfl, ← Complex.exp_add, neg_mul, add_neg_cancel,
        Complex.exp_zero]
    exact ⟨⟨hp0, show R (w, t) ∈ _ by rw [hR]; exact Complex.one_mem_slitPlane⟩,
      by simp [G, hR]⟩
  set A : ℝ → ℂ × ℝ → ℝ := fun σ p => mixAngle (G p) (θf (p.2 / lam)) ε p.2 σ
  set a : ℝ × (ℂ × ℝ) → ℝ := fun q => A (q.1 * β (S q.2)) q.2
  have hfs : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => θf (q.2.2 / lam) :=
    hθf.contDiff.comp ((contDiff_snd.comp contDiff_snd).div_const lam)
  have hG2 : ContDiffOn ℝ ∞ (fun q : ℝ × (ℂ × ℝ) => G q.2) (univ ×ˢ Z) :=
    hGs.comp contDiff_snd.contDiffOn fun q hq => hq.2
  have hAs : ∀ σ : ℝ × (ℂ × ℝ) → ℝ, ContDiffOn ℝ ∞ σ (univ ×ˢ Z) →
      ContDiffOn ℝ ∞ (fun q => A (σ q) q.2) (univ ×ˢ Z) := fun σ hσ =>
    (hG2.add (hσ.mul (hfs.contDiffOn.sub hG2))).add ((hσ.mul (contDiffOn_const.sub hσ)).mul
      (contDiff_const.mul (contDiff_snd.comp contDiff_snd)).contDiffOn)
  have hβS : ContDiffOn ℝ ∞ (fun q : ℝ × (ℂ × ℝ) => β (S q.2)) (univ ×ˢ Z) :=
    hβs.comp_contDiffOn (hSs.comp contDiff_snd.contDiffOn fun q hq => hq.2.1.1.1)
  have has : ContDiffOn ℝ ∞ a (univ ×ˢ Z) := hAs _ (contDiff_fst.contDiffOn.mul hβS)
  have hUZ : IsOpen ((univ : Set ℝ) ×ˢ Z) := isOpen_univ.prod hZ
  set da : ℝ × (ℂ × ℝ) → ℝ := fun q => fderiv ℝ a q (0, ((0 : ℂ), (1 : ℝ)))
  have hdac : ContinuousOn da (univ ×ˢ Z) :=
    (has.continuousOn_fderiv_of_isOpen hUZ (by simp)).clm_apply continuousOn_const
  have haline : ∀ q ∈ (univ : Set ℝ) ×ˢ Z,
      HasDerivAt (fun t => a (q.1, (q.2.1, t))) (da q) q.2.2 := fun q hq => by
    have hd : HasFDerivAt a (fderiv ℝ a q) q :=
      ((has.contDiffAt (hUZ.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    exact hd.comp_hasDerivAt q.2.2 ((hasDerivAt_const q.2.2 q.1).prodMk
      ((hasDerivAt_const q.2.2 q.2.1).prodMk (hasDerivAt_id' q.2.2)))
  have hfend : ∀ t : ℝ, lam / 2 ≤ t → θf (t / lam) = θ r + κ := fun t ht => by
    rw [hθf.eq_of_ge _ (by rw [le_div_iff₀ hlam0]; linarith), hfu]
  have hfend' : ∀ t : ℝ, t ≤ -(lam / 2) → θf (t / lam) = θ (-r) - κ := fun t ht => by
    rw [hθf.eq_of_le _ (by rw [div_le_iff₀ hlam0]; linarith), hfl]
  have hfnot : ∀ t : ℝ, Circle.exp (θf (t / lam)) = 1 → |t| < lam / 2 := fun t ht => by
    by_contra! hge
    rcases le_abs.1 hge with h' | h'
    · exact hnu _ (by rw [hfend t h', add_sub_cancel_left, abs_of_pos hκ]; linarith) ht
    · exact hnl _ (by rw [hfend' t (by linarith), sub_sub_cancel_left, abs_neg, abs_of_pos hκ]
                      linarith) ht
  -- in the margins the interpolations have no level
  have hmargin : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ Cyl, s ≤ |S p| → |S p| ≤ r →
      Circle.exp (mixAngle (θ (S p)) (θf (p.2 / lam)) ε p.2 σ) ≠ 1 := by
    intro σ hσ p hp hge hle
    have hlt2 : 2 * lam < |p.2| := not_le.1 fun hle' =>
      (hsmall p.1 hp.1 p.2 (by linarith)).not_ge hge
    have hεt : |ε * p.2| ≤ κ := by
      rw [abs_mul, abs_of_pos hε]
      calc ε * |p.2| ≤ ε * η := mul_le_mul_of_nonneg_left (abs_le.2 hp.2) hε.le
        _ = κ := div_mul_cancel₀ _ hη0.ne'
    rcases le_abs.1 hge with h' | h'
    · have ht : 0 < p.2 := (hsgn p hp).1.1 (hs0.trans_le h')
      rw [abs_of_pos ht] at hlt2
      refine hnu _ (abs_mixAngle_sub_le hσ (hκu _ ⟨h', (le_abs_self _).trans hle⟩).le ?_ hεt)
      rw [hfend _ (by linarith), add_sub_cancel_left, abs_of_pos hκ]
    · have hS0 : S p < 0 := by linarith
      have ht : p.2 < 0 := lt_of_le_of_ne (not_lt.1 fun h'' => ((hsgn p hp).1.2 h'').not_gt hS0)
        fun h'' => hS0.ne ((hsgn p hp).2.2 h'')
      rw [abs_of_neg ht] at hlt2
      refine hnl _ (abs_mixAngle_sub_le hσ
        (hκl _ ⟨(abs_le.1 hle).1, by linarith⟩).le ?_ hεt)
      rw [hfend' _ (by linarith), sub_sub_cancel_left, abs_neg, abs_of_pos hκ]
  -- on the cylinder every interpolation climbs at its levels
  have hclimb : ∀ w ∈ Icc (0 : ℝ) 1, ∀ p ∈ Kc, Circle.exp (a (w, p)) = 1 → 0 < da (w, p) := by
    intro σ₀ hσ₀ p hp h1
    obtain ⟨hpZ, hpG⟩ := hKc' p hp
    have hpI : S p ∈ Icc (-r) r := ⟨hpZ.1.2.1.le, hpZ.1.2.2.le⟩
    have hσ : σ₀ * β (S p) ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hσ₀.1 (hβI _).1,
      mul_le_one₀ hσ₀.2 (hβI _).1 (hβI _).2⟩
    rcases le_or_gt s |S p| with hge | hlt
    · refine absurd ?_ (hmargin _ hσ p hp.1 hge ((abs_le.2 hp.2).trans hs'r.le))
      rwa [← hpG]
    · -- in the middle all climb
      have hSI : S p ∈ Ioo (-r) r := abs_lt.1 (hlt.trans hsr)
      have hev : ∀ᶠ t in 𝓝 p.2, a (σ₀, (p.1, t)) = mixAngle (θ (S (p.1, t)))
          (θf (t / lam)) ε t σ₀ := by
        have hc : ContinuousAt (fun t : ℝ => (p.1, t)) p.2 := by fun_prop
        have hopen : IsOpen (Z ∩ S ⁻¹' Ioo (-s) s) :=
          (hSc.mono fun q hq => hq.1.1.1).isOpen_inter_preimage hZ isOpen_Ioo
        filter_upwards [hc.preimage_mem_nhds (hopen.mem_nhds ⟨hpZ, abs_lt.1 hlt⟩)] with t ht
        have hq : (p.1, t) ∈ Kc := ⟨⟨hp.1.1, Ioo_subset_Icc_self ht.1.1.1.2.2⟩,
          abs_le.1 ((abs_lt.2 ht.2).le.trans hss'.le)⟩
        simp only [a, A, (hKc' _ hq).2, hβ1 _ (abs_lt.2 ht.2).le, mul_one]
      have hd1 : HasDerivAt (fun t => θ (S (p.1, t)))
          (deriv θ (S p) * fderiv ℝ S p (0, 1)) p.2 :=
        ((hθs.contDiffAt (Ioo_mem_nhds hSI.1 hSI.2)).differentiableAt
          (by simp)).hasDerivAt.comp p.2 (hSline p (hCyl hp.1))
      have hd2 : HasDerivAt (fun t => θf (t / lam)) (deriv θf (p.2 / lam) * (1 / lam)) p.2 :=
        ((hθf.contDiff.differentiable (by simp)) _).hasDerivAt.comp p.2
          ((hasDerivAt_id' p.2).div_const lam)
      have hd : HasDerivAt (fun t => mixAngle (θ (S (p.1, t))) (θf (t / lam)) ε t σ₀)
          (deriv θ (S p) * fderiv ℝ S p (0, 1) + σ₀ * (deriv θf (p.2 / lam) * (1 / lam) -
            deriv θ (S p) * fderiv ℝ S p (0, 1)) + σ₀ * (1 - σ₀) * (ε * 1)) p.2 :=
        (hd1.add ((hd2.sub hd1).const_mul σ₀)).add
          (((hasDerivAt_id' p.2).const_mul ε).const_mul _)
      have hval := (haline (σ₀, p) ⟨mem_univ _, hpZ⟩).unique (hd.congr_of_eventuallyEq hev)
      rw [hval]
      have hSp : 0 < fderiv ℝ S p (0, 1) := hSt p.1 hp.1.1 p.2 hp.1.2
      have hθ' : 0 ≤ deriv θ (S p) := by
        rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hSI.1 hSI.2)]
        exact hmono.derivWithin_nonneg
      have hθf' : 0 ≤ deriv θf (p.2 / lam) := hθfm.deriv_nonneg
      have h1' : Circle.exp (mixAngle (θ (S p)) (θf (p.2 / lam)) ε p.2 σ₀) = 1 := by
        rwa [← hev.self_of_nhds]
      rcases eq_or_lt_of_le hσ₀.1 with h0 | h0
      · subst h0
        simp only [mixAngle, zero_mul, add_zero] at h1'
        simp only [zero_mul, add_zero]
        exact mul_pos (hθlevel _ hSI h1') hSp
      rcases eq_or_lt_of_le hσ₀.2 with h2 | h2
      · subst h2
        simp only [mixAngle, one_mul, sub_self, zero_mul, add_zero, add_sub_cancel] at h1'
        simp only [one_mul, sub_self, zero_mul, add_zero, add_sub_cancel]
        refine mul_pos (hθf.deriv_pos _ ?_) (one_div_pos.2 hlam0)
        have hd := abs_lt.1 (hfnot _ h1')
        constructor
        · rw [lt_div_iff₀ hlam0]; linarith
        · rw [div_lt_iff₀ hlam0]; linarith
      have e1 : 0 ≤ (1 - σ₀) * (deriv θ (S p) * fderiv ℝ S p (0, 1)) :=
        mul_nonneg (sub_nonneg.2 hσ₀.2) (mul_nonneg hθ' hSp.le)
      have e2 : 0 ≤ σ₀ * (deriv θf (p.2 / lam) * (1 / lam)) :=
        mul_nonneg hσ₀.1 (mul_nonneg hθf' (one_div_pos.2 hlam0).le)
      have e3 : 0 < σ₀ * (1 - σ₀) * (ε * 1) :=
        mul_pos (mul_pos h0 (sub_pos.2 h2)) (by linarith)
      linarith
  -- the collar
  set T : Set (ℝ × (ℂ × ℝ)) := univ ×ˢ Z ∩ a ⁻¹' {b | Circle.exp b ≠ 1} ∪
    univ ×ˢ Z ∩ da ⁻¹' Ioi 0
  have hT : IsOpen T := (has.continuousOn.isOpen_inter_preimage hUZ
    (isOpen_ne_fun Circle.exp.continuous continuous_const)).union
      (hdac.isOpen_inter_preimage hUZ isOpen_Ioi)
  obtain ⟨uI, O, -, hO, hIu, hKO, huO⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ))
    (b := 1)) hKc hT (by
      rintro ⟨w, p⟩ ⟨hw, hp⟩
      by_cases h1 : Circle.exp (a (w, p)) = 1
      · exact .inr ⟨⟨mem_univ _, (hKc' p hp).1⟩, hclimb w hw p hp h1⟩
      · exact .inl ⟨⟨mem_univ _, (hKc' p hp).1⟩, h1⟩)
  have hOZ : O ⊆ Z := fun p hp => (huO (a := ((0 : ℝ), p))
    ⟨hIu (left_mem_Icc.2 zero_le_one), hp⟩).elim (fun h => h.1.2) fun h => h.1.2
  have hOs : O ⊆ E.source := fun p hp => (hOZ hp).1.1.1
  obtain ⟨u₁, v₁, hu₁, -, hsu₁, htv₁, huv₁⟩ := generalized_tube_lemma
    (isCompact_sphere (0 : ℂ) 1) (isCompact_Icc (a := -η) (b := η))
    (hO.union (hSc.abs.isOpen_inter_preimage E.open_source (isOpen_Ioi (a := s'))))
    (fun p hp => by
      by_cases hS : |S p| ≤ s'
      · exact .inl (hKO ⟨hp, abs_le.1 hS⟩)
      · exact .inr ⟨hCyl hp, not_le.1 hS⟩)
  obtain ⟨u₂, v₂, hu₂, -, hsu₂, htv₂, huv₂⟩ := generalized_tube_lemma
    (isCompact_sphere (0 : ℂ) 1) (isCompact_Icc (a := -(2 * lam)) (b := 2 * lam))
    (hSc.abs.isOpen_inter_preimage E.open_source (isOpen_Iio (a := s)))
    (fun p hp => ⟨hCyl ⟨hp.1, Icc_subset_Icc (by linarith) (by linarith) hp.2⟩,
      hsmall p.1 hp.1 p.2 ((abs_le.2 hp.2).trans (by linarith))⟩)
  obtain ⟨ρ, ⟨hρ, hρ1⟩, hρu⟩ := exists_norm_sq_margin (hu₁.inter hu₂) (subset_inter hsu₁ hsu₂)
  set box : Set (ℂ × ℝ) := {z | |‖z‖ ^ 2 - 1| ≤ ρ} ×ˢ Icc (-η) η
  have hboxc : IsCompact box := by
    refine IsCompact.prod ?_ isCompact_Icc
    refine (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun z hz => mem_closedBall_zero_iff.2 ?_
    have := (abs_le.1 (show |‖z‖ ^ 2 - 1| ≤ ρ from hz)).2
    nlinarith [norm_nonneg z]
  have hboxO : ∀ p ∈ box, p ∈ O ∨ p ∈ E.source ∧ s' < |S p| := fun p hp =>
    huv₁ ⟨(hρu _ hp.1).1, htv₁ hp.2⟩
  have hboxs : box ⊆ E.source := fun p hp => (hboxO p hp).elim (fun h => hOs h) fun h => h.1
  set Kp : Set (ℂ × ℝ) := box ∩ S ⁻¹' Icc (-s') s'
  have hKp : IsCompact Kp := hboxc.of_isClosed_subset
    ((hSc.mono hboxs).preimage_isClosed_of_isClosed hboxc.isClosed isClosed_Icc) inter_subset_left
  have hKpO : Kp ⊆ O := fun p hp => (hboxO p hp.1).resolve_right fun h' =>
    ((abs_le.2 hp.2).trans_lt h'.2).false
  set K := E '' Kp
  have hKcl : IsClosed K :=
    (hKp.image_of_continuousOn (E.continuousOn.mono (hKpO.trans hOs))).isClosed
  -- the turn
  set κc : ℂ → ℝ := fun z => smoothTransition (2 - 2 * ((‖z‖ ^ 2 - 1) / ρ) ^ 2)
  have hκcI : ∀ z, κc z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hκc0 : ∀ z, ρ ≤ |‖z‖ ^ 2 - 1| → κc z = 0 := fun z hz => smoothTransition.zero_of_nonpos (by
    have : 1 ≤ ((‖z‖ ^ 2 - 1) / ρ) ^ 2 := by
      rw [← sq_abs, abs_div, abs_of_pos hρ]
      exact one_le_pow₀ ((one_le_div hρ).2 hz)
    linarith)
  have hκc1 : ∀ z, |‖z‖ ^ 2 - 1| ≤ ρ / 2 → κc z = 1 := fun z hz =>
    smoothTransition.one_of_one_le (by
    have : ((‖z‖ ^ 2 - 1) / ρ) ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [← sq_abs, abs_div, abs_of_pos hρ]
      exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hρ).2 (by linarith)) 2
    linarith)
  set D₀ : ℝ × (ℂ × ℝ) → ℝ := fun q => a (q.1 * κc q.2.1, q.2) - G q.2
  have hD₀ : ContDiffOn ℝ ∞ D₀ (univ ×ˢ Z) := by
    refine (has.comp ?_ fun q hq => ⟨mem_univ _, hq.2⟩).sub hG2
    refine ((contDiff_fst.mul (smoothTransition.contDiff.comp (contDiff_const.sub
      (contDiff_const.mul ((((contDiff_norm_sq ℝ).comp (contDiff_fst.comp contDiff_snd)).sub
        contDiff_const).div_const ρ |>.pow 2))))).prodMk contDiff_snd).contDiffOn
  classical
  set D : ℝ × N → ℝ := fun q => if q.2 ∈ E '' O then D₀ (q.1, E.symm q.2) else 0
  have hDp : ∀ v, ∀ p ∈ O, D (v, E p) = D₀ (v, p) := fun v p hp => by
    simp only [D, mem_image_of_mem E hp, if_true, E.left_inv (hOs hp)]
  have hD0K : ∀ v, ∀ p ∈ O, p ∉ Kp → D₀ (v, p) = 0 := fun v p hp hn => by
    have hz : κc p.1 * β (S p) = 0 := by
      by_cases hbox : p ∈ box
      · refine mul_eq_zero_of_right _ (hβ0 _ (le_of_lt ?_))
        exact not_le.1 fun hle => hn ⟨hbox, abs_le.1 hle⟩
      · refine mul_eq_zero_of_left (hκc0 _ (le_of_lt (not_le.1 fun hle => hbox ?_))) _
        exact ⟨hle, Ioo_subset_Icc_self (hOZ hp).1.1.2.2⟩
    have hz' : v * κc p.1 * β (S p) = 0 := by rw [mul_assoc, hz, mul_zero]
    simp only [D₀, a, A, hz', mixAngle, zero_mul, add_zero, sub_self]
  have hDK : ∀ v, ∀ y ∉ K, D (v, y) = 0 := fun v y hy => by
    by_cases hyO : y ∈ E '' O
    · obtain ⟨p, hp, rfl⟩ := hyO
      rw [hDp v p hp, hD0K v p hp fun h' => hy (mem_image_of_mem _ h')]
    · simp only [D, hyO, if_false]
  have hEO : IsOpen (E '' O) := E.isOpen_image_of_subset_source hO hOs
  have hDs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ D := by
    intro q
    by_cases hq : q.2 ∈ E '' O
    · obtain ⟨p, hp, hpq⟩ := hq
      have hpe : E.symm q.2 = p := by rw [← hpq, E.left_inv (hOs hp)]
      have hsym : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (ℂ × ℝ)) ∞
          (fun q : ℝ × N => (q.1, E.symm q.2)) q :=
        contMDiffAt_fst.prodMk_space ((h.contMDiffOn_symm.contMDiffAt
          (E.open_target.mem_nhds (hpq ▸ E.map_source (hOs hp)))).comp q contMDiffAt_snd)
      refine (((hD₀.contDiffAt (hUZ.mem_nhds ⟨mem_univ q.1, show E.symm q.2 ∈ Z from
        hpe ▸ hOZ hp⟩)).contMDiffAt).comp q hsym).congr_of_eventuallyEq ?_
      filter_upwards [(hEO.preimage continuous_snd).mem_nhds ⟨p, hp, hpq⟩] with z hz
      simp only [D, show z.2 ∈ E '' O from hz, if_true, comp_apply]
    · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(hKcl.isOpen_compl.preimage continuous_snd).mem_nhds
        fun h' => hq (image_mono hKpO h')] with z hz
      exact hDK z.1 z.2 hz
  -- values
  have hmul : ∀ v, ∀ p ∈ O, 1 ≤ ‖p.1‖ →
      φ (E p) * (Circle.exp (D (v, E p)) : ℂ) = Circle.exp (a (v * κc p.1, p)) :=
        fun v p hp h1 => by
    rw [hDp v p hp, hGφ p (hOZ hp) h1, ← Circle.coe_mul, ← Circle.exp_add]
    simp [D₀]
  have hφv : ∀ v, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y =>
    φ y * (Circle.exp (D (v, y)) : ℂ) := fun v => by
    have hF : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1 * Complex.exp (q.2 * Complex.I) :=
      contDiff_fst.mul ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp
    refine (hF.contMDiff.comp (hφ.contMDiff.prodMk_space (show ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      fun y => D (v, y) from hDs.comp (contMDiff_const.prodMk contMDiff_id)))).congr fun y => ?_
    simp [Circle.coe_exp]
  have hne0 : ∀ v ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, P.height y = 0 → P.sign y = 0 →
      φ y * (Circle.exp (D (v, y)) : ℂ) ≠ 1 := by
    rintro v hv _ ⟨p, hp, rfl⟩ hy hs1 h1
    have hn : ‖p.1‖ = 1 := (h.mem_edge p (hOs (hKpO hp))).1 hy
    have hpc : p ∈ Cyl := ⟨mem_sphere_zero_iff_norm.2 hn, hp.1.2⟩
    rw [hmul v p (hKpO hp) hn.ge, Circle.coe_eq_one] at h1
    simp only [a, A, (hKc' p ⟨hpc, hp.2⟩).2, show S p = 0 from hs1, mixAngle,
      ((hsgn p hpc).2).1 hs1, zero_div, hf0, sub_self, mul_zero, add_zero] at h1
    exact hθ0 h1
  have hev : ∀ v, ∀ y ∉ K,
      (fun z => φ z * (Circle.exp (D (v, z)) : ℂ)) =ᶠ[𝓝 y] φ := fun v y hy => by
    filter_upwards [hKcl.isOpen_compl.mem_nhds hy] with z hz
    rw [hDK v z hz, Circle.exp_zero, Circle.coe_one, mul_one]
  -- the turned maps are regular where they are one
  have hreg : ∀ v ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, 0 ≤ P.height y →
      φ y * (Circle.exp (D (v, y)) : ℂ) = 1 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z * (Circle.exp (D (v, z)) : ℂ)).im) y ≠ 0 ∧
        (P.height y = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
          (fun z => (P.height z, (φ z * (Circle.exp (D (v, z)) : ℂ)).im)) y)) := by
    rintro v hv _ ⟨p, hp, rfl⟩ hy h1
    have hpO := hKpO hp
    have hn : 1 ≤ ‖p.1‖ := (h.mem_side p (hOs hpO)).1 hy
    rw [hmul v p hpO hn, Circle.coe_eq_one] at h1
    have hw : v * κc p.1 ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hv.1 (hκcI _).1, mul_le_one₀ hv.2 (hκcI _).1 (hκcI _).2⟩
    have hd : 0 < da (v * κc p.1, p) :=
      ((huO (a := (v * κc p.1, p)) ⟨hIu hw, hpO⟩).resolve_left fun h' => h'.2 h1).2
    have hderiv : HasDerivAt (fun t => Real.sin (a (v * κc p.1, (p.1, t))))
        (Real.cos (a (v * κc p.1, p)) * da (v * κc p.1, p)) p.2 :=
      (haline (v * κc p.1, p) ⟨mem_univ _, hOZ hpO⟩).sin
    have hcos : Real.cos (a (v * κc p.1, p)) = 1 := by
      have := congrArg (fun z : Circle => (z : ℂ).re) h1
      simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using this
    rw [hcos, one_mul] at hderiv
    refine h.regular_of_deriv_ne (Complex.imCLM.contDiff.contMDiff.comp (hφv v)) (hOs hpO) hderiv
      ?_ hd.ne'
    have hc : ContinuousAt (fun t : ℝ => (p.1, t)) p.2 := by fun_prop
    filter_upwards [hc.preimage_mem_nhds (hO.mem_nhds hpO)] with t ht
    show (φ (E (p.1, t)) * (Circle.exp (D (v, E (p.1, t))) : ℂ)).im = _
    rw [hmul v _ ht hn, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  refine ⟨D, K, ρ / 2, half_pos hρ, hDs, fun y => ?_,
    hKp.image_of_continuousOn (E.continuousOn.mono (hKpO.trans hOs)),
    image_subset_iff.2 fun p hp => E.map_source (hOs (hKpO hp)), hDK,
    fun v hv => ⟨hφv v, fun y hy => ?_, fun y hy h1 => ?_, fun y hy h1 => ?_,
      fun y hy hs1 h1 => ?_, fun y hy => ?_⟩,
    fun p hp h1 hρp ht => ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hy : y ∈ E '' O
    · simp only [D, hy, if_true, D₀, a, A, mixAngle, zero_mul, add_zero, sub_self]
    · simp only [D, hy, if_false]
  · simp [hφ.norm_eq_one y hy]
  · by_cases hK : y ∈ K
    · exact (hreg v hv y hK hy h1).1
    · have hev' : (fun z => (φ z * (Circle.exp (D (v, z)) : ℂ)).im) =ᶠ[𝓝 y] fun z => (φ z).im :=
        (hev v y hK).fun_comp Complex.im
      rw [hev'.mfderiv_eq]
      exact hφ.regular y hy (((hev v y hK).self_of_nhds).symm.trans h1)
  · by_cases hK : y ∈ K
    · exact (hreg v hv y hK hy.ge h1).2 hy
    · rw [(EventuallyEq.rfl.prodMk ((hev v y hK).fun_comp Complex.im) :
        (fun z => (P.height z, (φ z * (Circle.exp (D (v, z)) : ℂ)).im)) =ᶠ[𝓝 y]
          fun z => (P.height z, (φ z).im)).mfderiv_eq]
      exact hφ.transverse y hy (((hev v y hK).self_of_nhds).symm.trans h1)
  · by_cases hK : y ∈ K
    · exact absurd h1 (hne0 v hv y hK hy hs1)
    · rw [(EventuallyEq.rfl.prodMk (EventuallyEq.rfl.prodMk ((hev v y hK).fun_comp Complex.im)) :
        (fun z => (P.height z, P.sign z, (φ z * (Circle.exp (D (v, z)) : ℂ)).im)) =ᶠ[𝓝 y]
          fun z => (P.height z, P.sign z, (φ z).im)).mfderiv_eq]
      exact hφ.transverse_sutures y hy hs1 (((hev v y hK).self_of_nhds).symm.trans h1)
  · intro h1
    by_cases hK : y ∈ K
    · exact hne0 v hv y hK (P.filled_subset hy).1 (P.filled_subset hy).2 h1
    · exact hφ.ne_one_of_filled y hy (((hev v y hK).self_of_nhds).symm.trans h1)
  · -- straight
    have hρ' : |‖p.1‖ ^ 2 - 1| ≤ ρ := by
      rw [abs_of_nonneg (by nlinarith)]; linarith
    have hS : |S p| < s := (huv₂ ⟨(hρu _ hρ').2, htv₂ (abs_le.1 ht)⟩).2
    have hpO : p ∈ O := hKpO ⟨⟨hρ', abs_le.1 (ht.trans (by linarith))⟩,
      abs_le.1 (hS.le.trans hss'.le)⟩
    rw [hmul 1 p hpO h1, one_mul, hκc1 _ (by rw [abs_of_nonneg (by nlinarith)]; linarith)]
    simp [a, A, hβ1 _ hS.le, mixAngle]
  · rintro _ ⟨p, hp, rfl⟩ hy
    exact hband p ⟨mem_sphere_zero_iff_norm.2 ((h.mem_edge p (hOs (hKpO hp))).1 hy), hp.1.2⟩
      ((abs_le.2 hp.2).trans hs'r.le)
  · rintro _ ⟨p, hp, rfl⟩
    exact hband p ⟨hp.1, Icc_subset_Icc (by linarith) (by linarith) hp.2⟩
      ((hsmall p.1 hp.1 p.2 ((abs_le.2 hp.2).trans (by linarith))).trans hsr).le
  · exact hCsub.trans (image_subset_iff.2 fun p hp => E.map_source (hCyl hp))
  · intro y hy h1
    obtain ⟨p, hp, rfl⟩ := hCsub hy
    have hn : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.1 hp.1
    have hSr : |S p| ≤ r := (connectedComponentIn_subset _ _ hy).2
    have hlevel : ∀ {b : ℝ}, Circle.exp b = 1 →
      (|b - θ r| ≤ 2 * κ ∨ |b - θ (-r)| ≤ 2 * κ) → False :=
      fun hb h' => h'.elim (fun h' => hnu _ h' hb) fun h' => hnl _ h' hb
    by_cases hpK : p ∈ Kp
    · rw [hmul 1 p (hKpO hpK) hn.ge, one_mul, hκc1 _ (by rw [hn]; norm_num; linarith),
        Circle.coe_eq_one] at h1
      have hpc : p ∈ Kc := ⟨hp, hpK.2⟩
      refine ⟨p, ⟨hp.1, ?_⟩, rfl⟩
      by_cases hlt : |S p| < s
      · simp only [a, A, hβ1 _ hlt.le, mul_one, mixAngle, one_mul, sub_self, zero_mul, add_zero,
          add_sub_cancel] at h1
        exact abs_lt.1 (hfnot _ h1)
      · refine absurd ?_ (hmargin (β (S p)) (hβI _) p hp (not_lt.1 hlt) hSr)
        simpa only [a, A, (hKc' p hpc).2, one_mul] using h1
    · exfalso
      have hyK : E p ∉ K := by
        rintro ⟨q, hq, hqe⟩
        exact hpK (E.injOn (hOs (hKpO hq)) (hCyl hp) hqe ▸ hq)
      rw [hDK 1 _ hyK, Circle.exp_zero, Circle.coe_one, mul_one, heq _ hy, Circle.coe_eq_one] at h1
      have hgt : s' < |S p| := not_le.1 fun hle =>
        hpK ⟨⟨by simp [hn, hρ.le], hp.2⟩, abs_le.1 hle⟩
      rcases lt_abs.1 hgt with h' | h'
      · exact hlevel h1 (.inl ((hκu _ ⟨by linarith, (le_abs_self _).trans hSr⟩).le.trans
          (by linarith)))
      · exact hlevel h1 (.inr ((hκl _ ⟨(abs_le.1 hSr).1, by linarith⟩).le.trans (by linarith)))

end Canon.Sutured

end
