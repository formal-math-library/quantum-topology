/-
The edges of a collapsed pair as families of forms with flat limits.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.DirectEdge
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.StratumFamily

/-!
# Edges as families with flat limits

Two points of configurations which have collapsed on the seam give the image edge and the direct
edge as families of forms in configuration and width.  Read at a radius they are the edges at that
radius; so they have as their flat limits the flat edges, which are flat families.  At a point of
the stratum these are the kernels on pairs, after motions of the normal vectors and shear.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.imageFamily`, `flatImageFamily`: the image edge.
* `QuantisationTheory.BVBFV.ClusterLimit.directFamily`, `flatDirectFamily`: the direct edge.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.IsEdgeModel.isFlatFamily_image`, `isFlatLimit_image`
* `QuantisationTheory.BVBFV.ClusterLimit.IsPairModel.isFlatFamily_direct`, `isFlatLimit_direct`
* `QuantisationTheory.BVBFV.ClusterLimit.IsSeamChart.isPairPart_flatImageFamily`,
  `isPairPart_flatDirectFamily`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Metric AngularForm
open scoped ContDiff Topology
open BVBFV
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

section Scaling

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k : ℕ} {G : E → F} {G' : E → E →L[ℝ] F} {G'' : E → E →L[ℝ] E →L[ℝ] F}
  {ℓ : E →L[ℝ] ℝ} {ν : F} {Pj : E → F →L[ℝ] F} {θ : E × F → (E × F) [⋀^Fin k]→L[ℝ] ℝ}
  {Θ : ℝ × (E × F) → (ℝ × (E × F)) [⋀^Fin k]→L[ℝ] ℝ} {s : Set E}

theorem profile_mul {c : ℝ} (hc : 0 < c) (σ t : ℝ) :
    profile (c * σ) (c * t) = c * profile σ t := by
  rw [profile, profile, mul_div_mul_left _ _ hc.ne', mul_assoc]

theorem profileVelocity_mul {c : ℝ} (hc : 0 < c) (σ t σ' t' : ℝ) :
    profileVelocity (c * σ) (c * t) (c * σ') (c * t') = c * profileVelocity σ t σ' t' := by
  rw [profileVelocity, profileVelocity, mul_div_mul_left _ _ hc.ne']
  ring

/-- **The flat edge is homogeneous**, radial velocities scaling with positions and width. -/
theorem flatEdge_smul {c : ℝ} (hc : 0 < c) (w ya yb : E) (σ : ℝ) (v : Fin k → E × E × E × ℝ) :
    flatEdge G' G'' ℓ ν Θ w (c • ya) (c • yb) (c * σ)
        (fun i => ((v i).1, c • (v i).2.1, c • (v i).2.2.1, c * (v i).2.2.2)) =
      flatEdge G' G'' ℓ ν Θ w ya yb σ v := by
  have hm : edgeScale ℓ (c • ya) (c • yb) (c * σ) = c * edgeScale ℓ ya yb σ := by
    simp only [edgeScale, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, map_smul, smul_eq_mul,
      abs_mul, abs_of_pos hc, ← mul_max_of_nonneg _ _ hc.le]
  have hh : edgeHeight ℓ (c • ya) (c • yb) (c * σ) = c * edgeHeight ℓ ya yb σ := by
    simp only [edgeHeight, map_smul, smul_eq_mul, profile_mul hc, mul_add]
  have hv : ∀ u : E × E × E × ℝ, heightVelocity ℓ (c • ya) (c • yb) (c * σ)
      (u.1, c • u.2.1, c • u.2.2.1, c * u.2.2.2) = c * heightVelocity ℓ ya yb σ u := fun u => by
    simp only [heightVelocity_apply, map_smul, smul_eq_mul, profileVelocity_mul hc, mul_add]
  have key : ∀ x : F, (c * edgeScale ℓ ya yb σ)⁻¹ • c • x = (edgeScale ℓ ya yb σ)⁻¹ • x :=
    fun x => by
    rw [smul_smul, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  simp only [flatEdge_apply, hm, hh, hv, ← smul_sub, map_smul, FunLike.coe_smul, Pi.smul_apply,
    mul_smul, ← smul_add, key]

/-- The edge at radius `r` in the coordinates of the points. -/
theorem scaledEdge_one {r : ℝ} (hr : 0 < r) {w : E} (hw : ℓ w = 0) (ya yb : E) (σ : ℝ)
    (v : Fin k → E × E × E × ℝ) (hv : ∀ i, ℓ (v i).1 = 0) :
    scaledEdge G G' ℓ ν θ 1 0 (w + r • ya) (w + r • yb) (r * σ)
        (fun i => (0, (v i).1 + r • (v i).2.1, (v i).1 + r • (v i).2.2.1, r * (v i).2.2.2)) =
      scaledEdge G G' ℓ ν θ r w ya yb σ v := by
  simp only [scaledEdge_apply, heightVelocity_apply, edgeHeight, map_add, map_smul, smul_eq_mul,
    hw, hv, zero_add, one_smul, one_mul, profile_mul hr, profileVelocity_mul hr, mul_add]

/-- The direct edge at radius `r` in the coordinates of the points. -/
theorem scaledDirect_one (r : ℝ) (w ya yb : E) (v : Fin k → E × E × E) :
    scaledDirect G G' θ 1 0 (w + r • ya) (w + r • yb)
        (fun i => (0, (v i).1 + r • (v i).2.1, (v i).1 + r • (v i).2.2)) =
      scaledDirect G G' θ r w ya yb v := by
  simp only [scaledDirect_apply, zero_add, one_smul]

/-- **The flat edge of width one is continuous** at the seam. -/
theorem IsEdgeModel.continuousOn_flatEdge (h : IsEdgeModel G G' G'' ℓ ν Pj θ Θ s)
    (v : Fin k → E × E × E × ℝ) :
    ContinuousOn (fun p : E × E × E => flatEdge G' G'' ℓ ν Θ p.1 p.2.1 p.2.2 1 v)
      {p | p.1 ∈ s ∧ ℓ p.1 = 0} := by
  set T := {p : E × E × E | p.1 ∈ s ∧ ℓ p.1 = 0}
  obtain ⟨c, hc, hlow⟩ := h.lower
  obtain ⟨c₀, B, hc₀, -, hB⟩ := exists_edgeHeight_bounds (E := E)
  have hm : ∀ p : E × E × E, 1 ≤ edgeScale ℓ p.2.1 p.2.2 1 := fun p =>
    (le_max_right _ _).trans (le_max_left _ _)
  have hG' : ContinuousOn (fun p : E × E × E => G' p.1) T := ContinuousOn.comp
    (g := G') (t := s) (fun x hx => (h.hasFDeriv' x hx).continuousWithinAt)
    continuous_fst.continuousOn fun p hp => hp.1
  have hG'' : ContinuousOn (fun p : E × E × E => G'' p.1) T :=
    h.continuousOn.comp continuous_fst.continuousOn fun p hp => hp.1
  have hd : ContinuousOn (fun p : E × E × E => p.2.1 - p.2.2) T := by fun_prop
  have hn : ContinuousOn (fun p : E × E × E => (edgeScale ℓ p.2.1 p.2.2 1)⁻¹) T := by
    refine ContinuousOn.inv₀ ?_ fun p hp => (one_pos.trans_le (hm p)).ne'
    simp only [edgeScale]
    fun_prop
  have hprof : Continuous fun p : E × E × E => edgeHeight ℓ p.2.1 p.2.2 1 := by
    have := contDiff_unitProfile.continuous
    simp only [edgeHeight, profile]
    fun_prop
  have hvel : ∀ u : E × E × E × ℝ,
      Continuous fun p : E × E × E => heightVelocity ℓ p.2.1 p.2.2 1 u := fun u => by
    have := contDiff_unitProfile.continuous
    have := contDiff_unitProfile.continuous_deriv (by simp)
    simp only [heightVelocity_apply, profileVelocity, homogeneityDefect]
    fun_prop
  simp only [flatEdge_apply]
  have h1 : ContinuousOn (fun p : E × E × E => ((0 : ℝ), (p.1, (edgeScale ℓ p.2.1 p.2.2 1)⁻¹ •
      (G' p.1 (p.2.1 - p.2.2) + edgeHeight ℓ p.2.1 p.2.2 1 • ν)))) T :=
    continuousOn_const.prodMk (continuous_fst.continuousOn.prodMk
      (hn.smul ((hG'.clm_apply hd).add (hprof.continuousOn.smul continuousOn_const))))
  refine continuous_eval.comp_continuousOn ((h.continuousOn_polar.comp h1 fun p hp =>
    ⟨hp.1, ?_⟩).prodMk (continuousOn_pi.2 fun i => continuousOn_const.prodMk
      (continuousOn_const.prodMk (hn.smul ((((hG''.clm_apply hd).clm_apply continuousOn_const).add
        (hG'.clm_apply continuousOn_const)).add ((hvel (v i)).continuousOn.smul
          continuousOn_const))))))
  obtain ⟨hlo, -, hmax⟩ := hB ℓ p.2.1 p.2.2 1 one_pos
  have h2 := hlow p.1 hp.1 hp.2 _ _ hlo
  show Pj p.1 ((edgeScale ℓ p.2.1 p.2.2 1)⁻¹ • (G' p.1 (p.2.1 - p.2.2) + _ • ν)) ≠ 0
  rw [map_smul]
  refine smul_ne_zero (inv_ne_zero (one_pos.trans_le (hm p)).ne') fun h0 => ?_
  rw [h0, norm_zero] at h2
  nlinarith [mul_le_mul_of_nonneg_left hmax hc.le, mul_pos hc hc₀, hm p]

end Scaling

section Family

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {k : ℕ} {G : Coord (n + 1) → F} {G' : Coord (n + 1) → Coord (n + 1) →L[ℝ] F}
  {G'' : Coord (n + 1) → Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] F}
  {ℓ : Coord (n + 1) →L[ℝ] ℝ} {ν : F} {Pj : Coord (n + 1) → F →L[ℝ] F}
  {θ : Coord (n + 1) × F → (Coord (n + 1) × F) [⋀^Fin k]→L[ℝ] ℝ}
  {Θ : ℝ × (Coord (n + 1) × F) → (ℝ × (Coord (n + 1) × F)) [⋀^Fin k]→L[ℝ] ℝ}
  {s : Set (Coord (n + 1))} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The image edge between two points of configurations, at a width. -/
def imageFamily (G : Coord (n + 1) → F) (G' : Coord (n + 1) → Coord (n + 1) →L[ℝ] F)
    (ℓ : Coord (n + 1) →L[ℝ] ℝ) (ν : F)
    (θ : Coord (n + 1) × F → (Coord (n + 1) × F) [⋀^Fin k]→L[ℝ] ℝ)
    (pu pv : Z →L[ℝ] Coord (n + 1)) (h : ℝ) (w : Z) : (Z × ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
  (scaledEdge G G' ℓ ν θ 1 0 (pu w) (pv w) h).compContinuousLinearMap
    ((0 : Z × ℝ →L[ℝ] Coord (n + 1)).prod ((pu.comp (ContinuousLinearMap.fst ℝ Z ℝ)).prod
      ((pv.comp (ContinuousLinearMap.fst ℝ Z ℝ)).prod (ContinuousLinearMap.snd ℝ Z ℝ))))

open Classical in
/-- The direct edge between two points of configurations, zero where they coincide. -/
def directFamily (G : Coord (n + 1) → F) (G' : Coord (n + 1) → Coord (n + 1) →L[ℝ] F)
    (θ : Coord (n + 1) × F → (Coord (n + 1) × F) [⋀^Fin k]→L[ℝ] ℝ)
    (pu pv : Z →L[ℝ] Coord (n + 1)) (_h : ℝ) (w : Z) : (Z × ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
  if pu w = pv w then 0 else
    (scaledDirect G G' θ 1 0 (pu w) (pv w)).compContinuousLinearMap
      ((0 : Z × ℝ →L[ℝ] Coord (n + 1)).prod ((pu.comp (ContinuousLinearMap.fst ℝ Z ℝ)).prod
        (pv.comp (ContinuousLinearMap.fst ℝ Z ℝ))))

open Classical in
/-- The flat image edge of a pair collapsed by `R`, over the part `s` of the coordinates. -/
def flatImageFamily (G' : Coord (n + 1) → Coord (n + 1) →L[ℝ] F)
    (G'' : Coord (n + 1) → Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] F)
    (ℓ : Coord (n + 1) →L[ℝ] ℝ) (ν : F)
    (Θ : ℝ × (Coord (n + 1) × F) → (ℝ × (Coord (n + 1) × F)) [⋀^Fin k]→L[ℝ] ℝ)
    (s : Set (Coord (n + 1))) (R : Z →L[ℝ] Z) (pu pv : Z →L[ℝ] Coord (n + 1)) (σ : ℝ) (w : Z) :
    (Z × ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
  if pv (w - R w) ∈ s then
    (flatEdge G' G'' ℓ ν Θ (pv (w - R w)) (pu (R w)) (pv (R w)) σ).compContinuousLinearMap
      (((pv.comp (ContinuousLinearMap.id ℝ Z - R)).comp (ContinuousLinearMap.fst ℝ Z ℝ)).prod
        (((pu.comp R).comp (ContinuousLinearMap.fst ℝ Z ℝ)).prod
          (((pv.comp R).comp (ContinuousLinearMap.fst ℝ Z ℝ)).prod
            (ContinuousLinearMap.snd ℝ Z ℝ))))
  else 0

open Classical in
/-- The flat direct edge of a pair collapsed by `R`, zero where the points coincide. -/
def flatDirectFamily (G' : Coord (n + 1) → Coord (n + 1) →L[ℝ] F)
    (G'' : Coord (n + 1) → Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] F)
    (Θ : ℝ × (Coord (n + 1) × F) → (ℝ × (Coord (n + 1) × F)) [⋀^Fin k]→L[ℝ] ℝ)
    (s : Set (Coord (n + 1))) (R : Z →L[ℝ] Z) (pu pv : Z →L[ℝ] Coord (n + 1)) (_σ : ℝ) (w : Z) :
    (Z × ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
  if pv (w - R w) ∈ s ∧ pu (R w) ≠ pv (R w) then
    (flatDirect G' G'' Θ (pv (w - R w)) (pu (R w)) (pv (R w))).compContinuousLinearMap
      (((pv.comp (ContinuousLinearMap.id ℝ Z - R)).comp (ContinuousLinearMap.fst ℝ Z ℝ)).prod
        (((pu.comp R).comp (ContinuousLinearMap.fst ℝ Z ℝ)).prod
          ((pv.comp R).comp (ContinuousLinearMap.fst ℝ Z ℝ))))
  else 0

variable {R : Z →L[ℝ] Z} {pu pv : Z →L[ℝ] Coord (n + 1)} {J K : Type*} {H : J → Z →L[ℝ] ℝ}
  {D : K → Z →L[ℝ] Coord (n + 1)} {S : Set Z}

/-- The position of a point at radius `r`. -/
theorem apply_radiusScale (p : Z →L[ℝ] Coord (n + 1)) (r : ℝ) (w : Z) :
    p (radiusScale R r w) = p (w - R w) + r • p (R w) := by
  rw [radiusScale_apply, map_add, map_smul]

/-- The parts of a configuration at radius `r`. -/
theorem sub_apply_radiusScale (hR : ∀ w, R (R w) = R w) (r : ℝ) (w : Z) :
    radiusScale R r w - R (radiusScale R r w) = w - R w ∧
      R (radiusScale R r w) = r • R w := by
  have h : R (radiusScale R r w) = r • R w := by
    rw [radiusScale_apply, map_add, map_smul, map_sub, hR, sub_self, zero_add]
  exact ⟨by rw [h, radiusScale_apply, add_sub_cancel_right], h⟩

/-- Relative positions of radius one are bounded. -/
theorem norm_apply_le_add {w : Z} (hw : ‖w‖ ≤ 1) :
    ‖pu w‖ ≤ ‖pu‖ + ‖pv‖ ∧ ‖pv w‖ ≤ ‖pu‖ + ‖pv‖ :=
  ⟨(pu.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) hw).trans
      (le_add_of_nonneg_right (norm_nonneg _))),
    (pv.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) hw).trans
      (le_add_of_nonneg_left (norm_nonneg _)))⟩

/-- A position within a margin of the stratum stays in the set. -/
theorem add_smul_mem {ρ B r : ℝ} {x y : Coord (n + 1)} (hx : closedBall x ρ ⊆ s) (hy : ‖y‖ ≤ B)
    (hr : 0 ≤ r) (hrB : r ≤ ρ / (B + 1)) : x + r • y ∈ s := by
  have hB1 : 0 < B + 1 := by linarith [norm_nonneg y]
  refine hx (mem_closedBall_iff_norm.2 ?_)
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr]
  exact (mul_le_mul_of_nonneg_left (hy.trans (by linarith)) hr).trans ((le_div_iff₀ hB1).1 hrB)

section Image

variable (hcol : ∀ w, pu (w - R w) = pv (w - R w)) (hl : ∀ w, ℓ (pv (w - R w)) = 0) {j₁ j₂ : J}
  {a : K} (hj₁ : H j₁ = ℓ.comp pu) (hj₂ : H j₂ = ℓ.comp pv) (hD : D a = pu - pv)
  (h : IsEdgeModel G G' G'' ℓ ν Pj θ Θ s)

include hcol hl hj₁ hj₂ hD in
/-- A velocity which respects the scales scales the collapsed pair. -/
theorem exists_isEdgeTame_collapsed (C : ℝ) :
    ∃ C', 0 ≤ C' ∧ ∀ w σ, 0 < σ → ∀ v : Z × ℝ, IsSeamTame H D C w σ v →
      IsEdgeTame ℓ C' (pu (R w)) (pv (R w)) σ
        (pv (v.1 - R v.1), pu (R v.1), pv (R v.1), v.2) := by
  have hsplit : ∀ (p : Z →L[ℝ] Coord (n + 1)) (w : Z), p w = p (w - R w) + p (R w) := fun p w => by
    rw [← map_add, sub_add_cancel]
  obtain ⟨C', hC', h⟩ := exists_isEdgeTame (H := H) (D := D) (j := j₁) (k := j₂) (a := a) ℓ
    (pv.comp (ContinuousLinearMap.id ℝ Z - R)) (pu.comp R) (pv.comp R)
    (hj₁.trans (ContinuousLinearMap.ext fun w => by
      show ℓ (pu w) = ℓ (pu (R w))
      rw [hsplit pu w, map_add, hcol, hl, zero_add]))
    (hj₂.trans (ContinuousLinearMap.ext fun w => by
      show ℓ (pv w) = ℓ (pv (R w))
      rw [hsplit pv w, map_add, hl, zero_add]))
    (hD.trans (ContinuousLinearMap.ext fun w => by
      show pu w - pv w = pu (R w) - pv (R w)
      rw [hsplit pu w, hsplit pv w, hcol]
      abel)) C
  exact ⟨C', hC', h⟩

include hcol hl hj₁ hj₂ hD h in
/-- **The flat image edge is a flat family.** -/
theorem IsEdgeModel.isFlatFamily_image [MeasurableSpace Z] [BorelSpace Z]
    (hR : ∀ w, R (R w) = R w) :
    IsFlatFamily R H D S (flatImageFamily G' G'' ℓ ν Θ s R pu pv) where
  bound C := by
    obtain ⟨C', hC', htame⟩ := exists_isEdgeTame_collapsed hcol hl hj₁ hj₂ hD C
    obtain ⟨M, κ, r₀, -, -, hM⟩ := h.exists_edge_limit hC' (R := ‖pu‖ + ‖pv‖) (by positivity)
    refine ⟨max M 0, le_max_right _ _, fun w _ hw1 σ hσ u hu => ?_⟩
    simp only [flatImageFamily]
    split_ifs with hs
    · refine le_trans ?_ (le_max_left _ _)
      exact (hM _ hs (hl w) _ _ (norm_apply_le_add hw1).1 (norm_apply_le_add hw1).2 σ hσ _
        fun i => htame w σ hσ.1 (u i) (hu i)).1
    · simp
  homogeneous c hc w _ σ _ := by
    obtain ⟨h1, h2⟩ := sub_apply_radiusScale hR c w
    simp only [flatImageFamily]
    rw [h1, h2]
    split_ifs
    · ext u
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, map_smul]
      refine Eq.trans (congrArg _ (funext fun i => ?_)) (flatEdge_smul hc _ _ _ _ _)
      simp [scaleVelocity, radiusScale_apply, hR]
    · ext u
      rfl
  measurable u := by
    classical
    set T : Set Z := {w | pv (w - R w) ∈ s}
    have hT : MeasurableSet T := (h.isCompact.isClosed.preimage (by fun_prop)).measurableSet
    have heq : (fun w => flatImageFamily G' G'' ℓ ν Θ s R pu pv 1 w u) = T.piecewise
        (fun w => flatEdge G' G'' ℓ ν Θ (pv (w - R w)) (pu (R w)) (pv (R w)) 1
          fun i => (pv ((u i).1 - R (u i).1), pu (R (u i).1), pv (R (u i).1), (u i).2))
        fun _ => 0 := funext fun w => by
      by_cases hw : w ∈ T
      · rw [piecewise_eq_of_mem _ _ _ hw, flatImageFamily,
          if_pos (show pv (w - R w) ∈ s from hw)]
        rfl
      · rw [piecewise_eq_of_notMem _ _ _ hw, flatImageFamily,
          if_neg (show pv (w - R w) ∉ s from hw)]
        rfl
    rw [heq]
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hT
    exact (h.continuousOn_flatEdge _).comp (f := fun w : Z =>
      (pv (w - R w), pu (R w), pv (R w))) (by fun_prop) fun w hw => ⟨hw, hl w⟩

include hcol hl hj₁ hj₂ hD h in
/-- **The image edge tends to the flat one** near a part of the stratum with a margin in `s`. -/
theorem IsEdgeModel.isFlatLimit_image {ρ : ℝ} (hρ : 0 < ρ)
    (hS : ∀ x ∈ S, closedBall (pv x) ρ ⊆ s) :
    IsFlatLimit R H D S (imageFamily G G' ℓ ν θ pu pv)
      (flatImageFamily G' G'' ℓ ν Θ s R pu pv) := fun C => by
  obtain ⟨C', hC', htame⟩ := exists_isEdgeTame_collapsed hcol hl hj₁ hj₂ hD C
  set B := ‖pu‖ + ‖pv‖
  obtain ⟨M, κ, r₀, hr₀, hκ, hlim⟩ := h.exists_edge_limit hC' (R := B) (by positivity)
  refine ⟨min r₀ (ρ / (B + 1)), lt_min hr₀ (by positivity), κ, hκ,
    fun w hw hw1 σ hσ u hu r hr => ?_⟩
  have hball := hS _ hw
  have hs : pv (w - R w) ∈ s := hball (mem_closedBall_self hρ.le)
  obtain ⟨hya, hyb⟩ := norm_apply_le_add (pu := pu) (pv := pv) hw1
  have key := (hlim _ hs (hl w) _ _ hya hyb σ hσ _ fun i => htame w σ hσ.1 (u i) (hu i)).2 r
    ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
    (add_smul_mem hball hya hr.1.le (hr.2.trans (min_le_right _ _)))
    (add_smul_mem hball hyb hr.1.le (hr.2.trans (min_le_right _ _)))
  rw [← scaledEdge_one (G' := G') hr.1 (hl w) _ _ _ _ fun i => hl _] at key
  simp only [flatImageFamily, if_pos hs, imageFamily,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, apply_radiusScale, hcol]
  refine le_of_eq_of_le ?_ key
  refine congrArg abs (congrArg₂ (· - ·) (congrArg _ (funext fun i => ?_)) rfl)
  simp [scaleVelocity, apply_radiusScale, hcol]

end Image

section Direct

variable (hcol : ∀ w, pu (w - R w) = pv (w - R w)) {a : K} (hD : D a = pu - pv)
  (h : IsPairModel G G' G'' Pj θ Θ s) {c : ℝ} (hc : 0 < c)
  (hlow : ∀ w ∈ s, ∀ d, c * ‖d‖ ≤ ‖Pj w (G' w d)‖)

include hcol hD in
/-- A velocity which respects the scales scales the collapsed separation. -/
theorem exists_isDirectTame_collapsed (C : ℝ) :
    ∃ C', 0 ≤ C' ∧ ∀ w σ, ∀ v : Z × ℝ, IsSeamTame H D C w σ v →
      IsDirectTame C' (pu (R w)) (pv (R w)) (pv (v.1 - R v.1), pu (R v.1), pv (R v.1)) := by
  obtain ⟨C', hC', h⟩ := exists_isDirectTame (H := H) (D := D) (a := a)
    (pv.comp (ContinuousLinearMap.id ℝ Z - R)) (pu.comp R) (pv.comp R)
    (hD.trans (ContinuousLinearMap.ext fun w => by
      show pu w - pv w = pu (R w) - pv (R w)
      have h1 := hcol w
      rw [map_sub, map_sub, sub_eq_iff_eq_add] at h1
      rw [h1]
      abel)) C
  exact ⟨C', hC', h⟩

include hcol hD h hc hlow in
/-- **The flat direct edge is a flat family.** -/
theorem IsPairModel.isFlatFamily_direct [MeasurableSpace Z] [BorelSpace Z]
    (hR : ∀ w, R (R w) = R w) :
    IsFlatFamily R H D S (flatDirectFamily G' G'' Θ s R pu pv) where
  bound C := by
    obtain ⟨C', hC', htame⟩ := exists_isDirectTame_collapsed hcol hD C
    obtain ⟨M, κ, r₀, -, -, hM⟩ :=
      h.exists_direct_limit hc hlow hC' (R := ‖pu‖ + ‖pv‖) (by positivity)
    refine ⟨max M 0, le_max_right _ _, fun w _ hw1 σ hσ u hu => ?_⟩
    simp only [flatDirectFamily]
    split_ifs with hs
    · refine le_trans ?_ (le_max_left _ _)
      exact (hM _ hs.1 _ _ (norm_apply_le_add hw1).1 (norm_apply_le_add hw1).2 hs.2 _
        fun i => htame w σ (u i) (hu i)).1
    · simp
  homogeneous e he w _ σ _ := by
    obtain ⟨h1, h2⟩ := sub_apply_radiusScale hR e w
    simp only [flatDirectFamily]
    rw [h1, h2]
    have hiff : pu (e • R w) ≠ pv (e • R w) ↔ pu (R w) ≠ pv (R w) := by
      rw [map_smul, map_smul, ne_eq, ne_eq, smul_right_inj he.ne']
    by_cases hT : pv (w - R w) ∈ s ∧ pu (R w) ≠ pv (R w)
    · rw [if_pos ⟨hT.1, hiff.2 hT.2⟩, if_pos hT]
      ext u
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, map_smul]
      refine Eq.trans (congrArg _ (funext fun i => ?_)) (flatDirect_smul he _ _ _ _)
      simp [scaleVelocity, radiusScale_apply, hR]
    · rw [if_neg fun h => hT ⟨h.1, hiff.1 h.2⟩, if_neg hT]
      ext u
      rfl
  measurable u := by
    classical
    set T : Set Z := {w | pv (w - R w) ∈ s ∧ pu (R w) ≠ pv (R w)}
    have hT : MeasurableSet T := (h.isCompact.isClosed.preimage (by fun_prop)).measurableSet.inter
      (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet.compl
    have heq : (fun w => flatDirectFamily G' G'' Θ s R pu pv 1 w u) = T.piecewise
        (fun w => flatDirect G' G'' Θ (pv (w - R w)) (pu (R w)) (pv (R w))
          fun i => (pv ((u i).1 - R (u i).1), pu (R (u i).1), pv (R (u i).1)))
        fun _ => 0 := funext fun w => by
      by_cases hw : w ∈ T
      · rw [piecewise_eq_of_mem _ _ _ hw, flatDirectFamily,
          if_pos (show pv (w - R w) ∈ s ∧ pu (R w) ≠ pv (R w) from hw)]
        rfl
      · rw [piecewise_eq_of_notMem _ _ _ hw, flatDirectFamily,
          if_neg (show ¬(pv (w - R w) ∈ s ∧ pu (R w) ≠ pv (R w)) from hw)]
        rfl
    rw [heq]
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hT
    refine (h.continuousOn_flatDirect (fun x hx d hd h0 => ?_) _).comp (f := fun w : Z =>
      (pv (w - R w), pu (R w), pv (R w))) (by fun_prop) fun w hw => hw
    have := hlow x hx d
    rw [h0, norm_zero] at this
    linarith [mul_pos hc (norm_pos_iff.2 hd)]

include hcol hD h hc hlow in
/-- **The direct edge tends to the flat one** near a part of the stratum with a margin in `s`. -/
theorem IsPairModel.isFlatLimit_direct {ρ : ℝ} (hρ : 0 < ρ)
    (hS : ∀ x ∈ S, closedBall (pv x) ρ ⊆ s) :
    IsFlatLimit R H D S (directFamily G G' θ pu pv)
      (flatDirectFamily G' G'' Θ s R pu pv) := fun C => by
  obtain ⟨C', hC', htame⟩ := exists_isDirectTame_collapsed hcol hD C
  set B := ‖pu‖ + ‖pv‖
  obtain ⟨M, κ, r₀, hr₀, hκ, hlim⟩ := h.exists_direct_limit hc hlow hC' (R := B) (by positivity)
  refine ⟨min r₀ (ρ / (B + 1)), lt_min hr₀ (by positivity), fun r => |κ r|,
    by simpa using hκ.abs, fun w hw hw1 σ hσ u hu r hr => ?_⟩
  have hball := hS _ hw
  have hs : pv (w - R w) ∈ s := hball (mem_closedBall_self hρ.le)
  by_cases hne : pu (R w) = pv (R w)
  · simp [directFamily, flatDirectFamily, apply_radiusScale, hcol, hne]
  obtain ⟨hya, hyb⟩ := norm_apply_le_add (pu := pu) (pv := pv) hw1
  have key := ((hlim _ hs _ _ hya hyb hne _ fun i => htame w σ (u i) (hu i)).2 r
    ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
    (add_smul_mem hball hya hr.1.le (hr.2.trans (min_le_right _ _)))
    (add_smul_mem hball hyb hr.1.le (hr.2.trans (min_le_right _ _)))).trans (le_abs_self _)
  rw [← scaledDirect_one (G' := G')] at key
  simp only [flatDirectFamily, if_pos (And.intro hs hne), directFamily, apply_radiusScale, hcol,
    add_right_inj, smul_right_inj hr.1.ne', if_neg hne,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine le_of_eq_of_le ?_ key
  refine congrArg abs (congrArg₂ (· - ·) (congrArg _ (funext fun i => ?_)) rfl)
  simp [scaleVelocity, apply_radiusScale, hcol]

end Direct

end Family

section Seam

variable {n N : ℕ} {g : Coord N → ℝ} {ε : ℝ} (hg : ContDiff ℝ ∞ g)
  (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε) {G : Coord (n + 2) → Coord N} {ν : Coord N}
  {l : Coord (n + 2) →L[ℝ] ℝ} {U s : Set (Coord (n + 2))} (hF : IsSeamChart G ν l U)
  (c : Coord (n + 2) → ℝ) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {R : Z →L[ℝ] Z}
  {pu pv : Z →L[ℝ] Coord (n + 2)} {x : Z}

include hg hε hF in
/-- **At a point of the stratum the flat image edge is the kernel on a pair.** -/
theorem IsSeamChart.isPairPart_flatImageFamily {e : Coord (n + 2)} (he : l e = 1) (hsU : s ⊆ U)
    (hx : R x = 0) (hxs : pv x ∈ s) :
    IsPairPart R x ((pu - pv).prod (l.comp pv)) (baseMotion U (seamDeriv G ν l) (pv x) R pv)
      (baseShear (seamDeriv G ν l) G (pv x) R pv)
      (flatFactor g (seamDeriv G ν l (pv x)) l (fderiv ℝ G (pv x)) ν (c (pv x)) (pairFst e)
        (pairSnd e))
      (flatImageFamily (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G)) l ν
        (fieldPolar g U c (seamDeriv G ν l)) s R pu pv 1) :=
  hF.isPairPart_flatEdge hg hε c he (hsU hxs) fun y hy u => by
    have h1 : x + y - R (x + y) = x := by simp [map_add, hx, hy]
    have h2 : R (x + y) = y := by simp [map_add, hx, hy]
    simp only [flatImageFamily]
    rw [h1, h2, if_pos hxs]
    rfl

include hg hε hF in
/-- **At a point of the stratum the flat direct edge is the kernel on a pair.** -/
theorem IsSeamChart.isPairPart_flatDirectFamily (e : Coord (n + 2)) (hsU : s ⊆ U)
    (hx : R x = 0) (hxs : pv x ∈ s) :
    IsPairPart R x ((pu - pv).prod (l.comp pv)) (baseMotion U (seamDeriv G ν l) (pv x) R pv)
      (baseShear (seamDeriv G ν l) G (pv x) R pv)
      (flatFactor g (seamDeriv G ν l (pv x)) 0 (seamDeriv G ν l (pv x)) 0 (c (pv x)) (pairFst e)
        (pairSnd e))
      (flatDirectFamily (seamDeriv G ν l) (fderiv ℝ (fderiv ℝ G))
        (fieldPolar g U c (seamDeriv G ν l)) s R pu pv 1) :=
  hF.isPairPart_flatDirect hg hε (hsU hxs) fun y hy u => by
    have h1 : x + y - R (x + y) = x := by simp [map_add, hx, hy]
    have h2 : R (x + y) = y := by simp [map_add, hx, hy]
    by_cases hne : pu y = pv y
    · simp only [flatDirectFamily]
      rw [h1, h2, if_neg fun h => h.2 hne, if_pos hne]
      rfl
    · simp only [flatDirectFamily]
      rw [h1, h2, if_pos (And.intro hxs hne), if_neg hne]
      rfl

end Seam

end QuantisationTheory.BVBFV.ClusterLimit

end
