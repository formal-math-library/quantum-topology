/-
Coordinates of a piece with linear scales near a configuration with points on a seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.LocalIntegrability
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.SeamChart

/-!
# Scales of a piece in coordinates of the seam

Near a configuration of points of a seam and of other points of a piece there are coordinates in
which the seam points have their coordinates on the seam, so that two pieces share them, and in
which regular factors of the piece are bounded on velocities respecting the scales of the piece.

## Main definitions

* `QuantisationTheory.BVBFV.IsClusterTame`: the velocities respecting the scales.

## Main results

* `QuantisationTheory.BVBFV.exists_pieceCoordinates`

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Function Filter Manifold
open scoped Manifold ContDiff Topology
open _root_.BVBFV (PolarisedManifold GaugeData PointFactor IsSmoothOnTwoPoints PowerVector
  ConfigurationVector configurationPosition configurationBulkPoint configurationBoundaryPoint
  IsPairTame IsSeparated Centring bulkPoints boundaryPoints chartPoint centredMap centredPosition
  separatedSet chartValue chartValue_deriv horizontalProj horizontalLift exists_bound_apply
  exists_nearbyPair_lift_bound isSeparated_centredMap)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n k K m : ℕ} {P : PolarisedManifold n}
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S] {oS : Manifold.Orientation (𝓡 n) S} {σ : S → P.N} {ε : ℝ}
  {c : Fin K → P.M} {e : Fin k → S} {e' : Fin m → P.N}

/-- The velocity `x` at `w` respects, with constant `C`, the scales of the pairs of the clusters. -/
def IsClusterTame {α : Type*} {q : ℕ} (cl : Fin K ⊕ Fin q → α) (C : ℝ)
    (w x : ConfigurationVector n K q) : Prop :=
  ‖x‖ ≤ C ∧ ∀ p p', cl p = cl p' → p ≠ p' →
    IsPairTame C (configurationPosition p w) (configurationPosition p' w)
      (configurationPosition p x, configurationPosition p' x)

/-- A configuration is bounded by the positions of its points. -/
theorem norm_configuration_le {q : ℕ} (y : ConfigurationVector n K q) :
    ‖y‖ ≤ (1 + ‖horizontalProj n‖) * ∑ p : Fin K ⊕ Fin q, ‖configurationPosition p y‖ := by
  have hle : ∀ p : Fin K ⊕ Fin q, ‖configurationPosition p y‖ ≤
      ∑ p : Fin K ⊕ Fin q, ‖configurationPosition p y‖ := fun p =>
    Finset.single_le_sum (fun p _ => norm_nonneg (configurationPosition p y)) (Finset.mem_univ p)
  have h0 : 0 ≤ ∑ p : Fin K ⊕ Fin q, ‖configurationPosition p y‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine max_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun v => ?_)
    ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_)
  · refine (hle (Sum.inl v)).trans (le_mul_of_one_le_left h0 ?_)
    exact le_add_of_nonneg_right (norm_nonneg _)
  · have h : y.2 b = horizontalProj n (configurationPosition (Sum.inr b) y) :=
      (horizontalProj_horizontalLift _).symm
    rw [h]
    refine ((horizontalProj n).le_opNorm _).trans ?_
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (hle _) (norm_nonneg _) (by positivity)

variable {φ : P.M → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {B : P.M → Set (EuclideanSpace ℝ (Fin n))} {Λ : P.M → ℝ} {cl : Fin K ⊕ Fin (k + m) → P.M}

/-- The differential of a map of clusters with bounded distortion is bounded. -/
theorem exists_clusterMapDeriv_bound
    (hφ : ∀ x, HasDistortionBound (φ x) (fderiv ℝ (φ x)) (B x) (Λ x)) (C : ℝ) :
    ∃ R : ℝ, ∀ w x : ConfigurationVector n K (k + m),
      (∀ p, horizontalProj n (configurationPosition p w) ∈ B (cl p)) → ‖x‖ ≤ C →
        ‖clusterMapDeriv cl φ w x‖ ≤ R := by
  choose Γ hΓ hΓb using fun p => exists_horizontalMap_bounds (hφ (cl p))
  refine ⟨(1 + ‖horizontalProj n‖) * ∑ p, Γ p * (‖configurationPosition (n := n) p‖ * C),
    fun w x hw hx => (norm_configuration_le _).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun p _ => ?_) (by positivity))⟩
  rw [configurationPosition_clusterMapDeriv]
  refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hΓb p _ _ (hw p) (hw p)).1
    (((configurationPosition p).le_opNorm x).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) (norm_nonneg _) (zero_le_one.trans (hΓ p))))

variable {b : Fin k → P.N} {sK : Set (ConfigurationVector n K (k + m))}
  {C₀ : Centring P c (Fin.append b e') sK} {Gd : GaugeData n P.M P.N}
  {s t : Set (PowerVector n k × ConfigurationVector n K m)}
  {coord : PowerVector n k × ConfigurationVector n K m → ConfigurationVector n K (k + m)}

omit [IsManifold (𝓡 n) ∞ S] in
/-- **Regular factors in these coordinates are bounded** on velocities respecting the scales. -/
theorem exists_factor_bound
    (hφ : ∀ x, HasDistortionBound (φ x) (fderiv ℝ (φ x)) (B x) (Λ x))
    (hs : IsCompact s) (hsK : MapsTo (seamEmbed σ e b) s sK)
    (hembed : ContinuousOn (seamEmbed σ e b) s) (hcoord : ContinuousOn coord s) (hts : t ⊆ s)
    (hcl : ∀ p q, cl p = cl q → C₀.centre p = C₀.centre q)
    (hne : ∀ z ∈ s, ∀ p q, cl p ≠ cl q →
      chartPoint P c (Fin.append b e') (seamEmbed σ e b z) p ≠
        chartPoint P c (Fin.append b e') (seamEmbed σ e b z) q)
    (hmem : ∀ z ∈ s, ∀ p, horizontalProj n (configurationPosition p (coord z)) ∈ B (cl p))
    (hpos : ∀ z ∈ s, ∀ p, horizontalMap (φ (cl p)) (configurationPosition p (coord z)) =
      configurationPosition p (centredMap P c (Fin.append b e') C₀.centre (seamEmbed σ e b z)))
    (hsep : ∀ z ∈ t, IsSeparated cl (coord z))
    (heta : IsSmoothOnTwoPoints P Gd.eta) {j : PointFactor n K (k + m) P.M P.N} (hj : j.IsRegular)
    (C : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ t, ∀ x : Fin j.degree → ConfigurationVector n K (k + m),
      (∀ i, IsClusterTame cl C (coord z) (x i)) →
        |chartValue C₀ Gd (seamEmbed σ e b z) j fun i => clusterMapDeriv cl φ (coord z) (x i)| ≤
          R := by
  obtain ⟨R₀, hR₀⟩ := exists_clusterMapDeriv_bound (cl := cl) hφ C
  have hbounded : ∀ {q : ℕ} (a : PowerVector n k × ConfigurationVector n K m →
      ConfigurationVector n K (k + m) [⋀^Fin q]→L[ℝ] ℝ), ContinuousOn a s →
      ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ t, ∀ x : Fin q → ConfigurationVector n K (k + m),
        (∀ i, IsClusterTame cl C (coord z) (x i)) →
          |a z fun i => clusterMapDeriv cl φ (coord z) (x i)| ≤ R := fun a ha => by
    obtain ⟨R, hR0, hR⟩ := exists_bound_apply hs ha R₀
    exact ⟨R, hR0, fun z hz x hx =>
      hR z (hts hz) _ fun i => hR₀ _ _ (hmem z (hts hz)) (hx i).1⟩
  have hpair : ∀ (p p' : Fin K ⊕ Fin (k + m)) (q : ℕ) (f : P.PairForm q),
      IsSmoothOnTwoPoints P f → p ≠ p' →
      ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ t, ∀ x : Fin q → ConfigurationVector n K (k + m),
        (∀ i, IsClusterTame cl C (coord z) (x i)) →
          |chartValue C₀ Gd (seamEmbed σ e b z) (PointFactor.pair p p' q f)
            fun i => clusterMapDeriv cl φ (coord z) (x i)| ≤ R := by
    intro p p' q f hf hpp'
    by_cases hc : cl p = cl p'
    · let T := (fun z => centredPosition C₀ (seamEmbed σ e b z) p) '' s ∪
        (fun z => centredPosition C₀ (seamEmbed σ e b z) p') '' s
      have hT : IsCompact T := (hs.image_of_continuousOn
        ((_root_.BVBFV.continuousOn_centredPosition p).comp hembed hsK)).union
          (hs.image_of_continuousOn ((_root_.BVBFV.continuousOn_centredPosition p').comp hembed hsK))
      have hTt : T ⊆ (extChartAt (𝓡∂ (n + 1)) (C₀.centre p)).target := by
        rintro a (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
        · exact (extChartAt (𝓡∂ (n + 1)) _).map_source (C₀.source_mem _ (hsK hz) p)
        · change centredPosition C₀ (seamEmbed σ e b z) p' ∈ _
          rw [hcl p p' hc]
          exact (extChartAt (𝓡∂ (n + 1)) _).map_source (C₀.source_mem _ (hsK hz) p')
      obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn hcoord
      obtain ⟨C', -, hlift⟩ := exists_lift_horizontalMap (hφ (cl p)) C
        ((‖configurationPosition (n := n) p‖ + ‖configurationPosition (n := n) p'‖) * M)
      obtain ⟨R, hR0, hR⟩ := exists_nearbyPair_lift_bound hf (C₀.centre p) hT hTt C'
      refine ⟨R, hR0, fun z hz x hx => ?_⟩
      have hzs := hts hz
      set a := configurationPosition p (coord z)
      set a' := configurationPosition p' (coord z)
      have haa' : a ≠ a' := (hsep z hz).2 p p' hc hpp'
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z hzs)
      have ha : ‖a‖ ≤ (‖configurationPosition (n := n) p‖ + ‖configurationPosition (n := n) p'‖) * M :=
        ((configurationPosition p).le_opNorm _).trans (mul_le_mul
          (le_add_of_nonneg_right (norm_nonneg _)) (hM z hzs) (norm_nonneg _) (by positivity))
      have ha' : ‖a'‖ ≤ (‖configurationPosition (n := n) p‖ + ‖configurationPosition (n := n) p'‖) * M :=
        ((configurationPosition p').le_opNorm _).trans (mul_le_mul
          (le_add_of_nonneg_left (norm_nonneg _)) (hM z hzs) (norm_nonneg _) (by positivity))
      have h0 : 0 ≤ a 0 := by
        rcases p with v | v
        · exact ((hsep z hz).1 v).le
        · exact le_of_eq (_root_.BVBFV.horizontalLift_apply_zero _).symm
      have hu : centredPosition C₀ (seamEmbed σ e b z) p = horizontalMap (φ (cl p)) a :=
        ((hpos z hzs p).trans (C₀.position _ (hsK hzs) p)).symm
      have hu' : centredPosition C₀ (seamEmbed σ e b z) p' = horizontalMap (φ (cl p)) a' := by
        rw [hc]
        exact ((hpos z hzs p').trans (C₀.position _ (hsK hzs) p')).symm
      have hne' : centredPosition C₀ (seamEmbed σ e b z) p ≠
          centredPosition C₀ (seamEmbed σ e b z) p' := by
        obtain ⟨Γ, -, hΓ⟩ := exists_horizontalMap_bounds (hφ (cl p))
        have h := (hΓ a a' (hmem z hzs p) (hc ▸ hmem z hzs p')).2.1
        rw [hu, hu']
        intro heq
        rw [heq, sub_self] at h
        refine absurd h (not_le.2 ?_)
        simpa [_root_.BVBFV.coordinateNorm] using
          _root_.BVBFV.coordinateNorm_pos (sub_ne_zero.2 haa'.symm)
      refine le_trans (le_of_eq ?_) (hR _ (Or.inl ⟨z, hzs, rfl⟩) _ (Or.inr ⟨z, hzs, rfl⟩) hne'
        (fun i => (configurationPosition p (clusterMapDeriv cl φ (coord z) (x i)),
          configurationPosition p' (clusterMapDeriv cl φ (coord z) (x i)))) fun i => ?_)
      · simp only [chartValue, ← hcl p p' hc]
        rfl
      · obtain ⟨u, hu1, hu2⟩ := hlift a a' haa' h0 ha ha' (hmem z hzs p)
          (hc ▸ hmem z hzs p') _ ((hx i).2 p p' hc hpp')
        refine ⟨u, hu1, ?_⟩
        simp only
        rw [hu, hu', hu2, configurationPosition_clusterMapDeriv,
          configurationPosition_clusterMapDeriv, ← hc]
    · have ht : seamEmbed σ e b '' s ⊆ sK := hsK.image_subset
      exact hbounded (fun z => chartValue C₀ Gd (seamEmbed σ e b z) (PointFactor.pair p p' q f))
        ((_root_.BVBFV.continuousOn_chartValue_pair (G := Gd) hf p p' ht fun u hu => by
          obtain ⟨z, hz, rfl⟩ := hu
          exact hne z hz p p' hc).comp hembed (mapsTo_image _ _))
  cases j with
  | point p q f =>
    exact hbounded (fun z => chartValue C₀ Gd (seamEmbed σ e b z) (PointFactor.point p q f))
      ((_root_.BVBFV.continuousOn_chartValue_of_ne_edge (G := Gd) hj (by simp) (by simp)).comp hembed hsK)
  | boundary r q f =>
    exact hbounded (fun z => chartValue C₀ Gd (seamEmbed σ e b z) (PointFactor.boundary r q f))
      ((_root_.BVBFV.continuousOn_chartValue_of_ne_edge (G := Gd) hj (by simp) (by simp)).comp hembed hsK)
  | edge p p' => exact hpair p p' n Gd.eta heta hj
  | pair p p' q f => exact hpair p p' q f hj.2 hj.1

/-- **Near a configuration a piece has coordinates with scales** which are those of the seam at
seam points. -/
theorem exists_pieceCoordinates (h : IsSeamMap oS P.boundaryOrientation σ ε)
    (hincl : Gd.incl = P.incl) (heta : IsSmoothOnTwoPoints P Gd.eta)
    {z₀ : PowerVector n k × ConfigurationVector n K m}
    (he : ∀ r, z₀.1 r ∈ (extChartAt (𝓡 n) (e r)).target)
    (hc : ∀ v, z₀.2.1 v ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).target)
    (he' : ∀ i, z₀.2.2 i ∈ (extChartAt (𝓡 n) (e' i)).target) :
    ∃ (s U : Set (PowerVector n k × ConfigurationVector n K m))
      (cl : Fin K ⊕ Fin (k + m) → P.M)
      (coord : PowerVector n k × ConfigurationVector n K m → ConfigurationVector n K (k + m)),
      IsCompact s ∧ IsOpen U ∧ z₀ ∈ U ∧ ContinuousOn coord s ∧ InjOn coord s ∧
      (∀ z ∈ s, ∀ r, (coord z).2 (Fin.castAdd m r) =
        seamChange (e r) ((extChartAt (𝓡 n) (e r)).symm (z₀.1 r)) (z.1 r)) ∧
      (∀ z ∈ U ∩ seamSeparated σ c e e',
        z ∈ s ∧ s ∈ 𝓝 z ∧ DifferentiableAt ℝ coord z ∧ IsSeparated cl (coord z)) ∧
      ∀ (L : List (PointFactor n K (k + m) P.M P.N)), (∀ j ∈ L, j.IsRegular) → ∀ C : ℝ,
        ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ U ∩ seamSeparated σ c e e', ∀ j ∈ L,
          ∃ F : ConfigurationVector n K (k + m) [⋀^Fin j.degree]→L[ℝ] ℝ,
            (∀ x : Fin j.degree → PowerVector n k × ConfigurationVector n K m,
              j.value Gd (configurationBulkPoint c z.2) (seamPoints σ e e' z)
                  (⇑(seamFrame σ c e e' z) ∘ x) = F (⇑(fderiv ℝ coord z) ∘ x)) ∧
            ∀ x, (∀ i, IsClusterTame cl C (coord z) (x i)) → |F x| ≤ R := by
  classical
  set y₀ : Fin k → S := fun r => (extChartAt (𝓡 n) (e r)).symm (z₀.1 r) with hy₀
  set b : Fin k → P.N := fun r => σ (y₀ r) with hb
  set u₀ := seamEmbed σ e b z₀
  have hu₀b : ∀ i, u₀.2 i ∈ (extChartAt (𝓡 n) (Fin.append b e' i)).target := fun i => by
    show (seamJoin _).2 i ∈ _
    rw [seamJoin_snd]
    induction i using Fin.addCases with
    | left r =>
      rw [Fin.append_left, Fin.append_left]
      exact (extChartAt (𝓡 n) (b r)).map_source (mem_extChartAt_source _)
    | right r => simpa using he' r
  obtain ⟨sK, hsKc, hsKn, ⟨C₀⟩⟩ :=
    _root_.BVBFV.exists_centring P c (Fin.append b e') (u₀ := u₀) hc hu₀b
  have hu₀s : u₀ ∈ sK := mem_of_mem_nhdsWithin
    (show u₀ ∈ {u | ∀ v, u.1 v ∈ range (𝓡∂ (n + 1))} from
      fun v => extChartAt_target_subset_range (c v) (hc v)) hsKn
  have hpts₀ : boundaryPoints P (Fin.append b e') u₀ = seamPoints σ e e' z₀ :=
    boundaryPoints_seamEmbed fun r => mem_extChartAt_source _
  have hyr : ∀ r, boundaryPoints P (Fin.append b e') u₀ (Fin.castAdd m r) = σ (y₀ r) := fun r => by
    rw [hpts₀, seamPoints, Fin.append_left]
  obtain ⟨φ, ψ, B, W, Λ, hch, hW₀, hseam⟩ := exists_seamCharts h y₀ C₀ hu₀s hsKn hyr
  set cl := chartPoint P c (Fin.append b e') u₀
  set Ψ := fun z => centredMap P c (Fin.append b e') C₀.centre (seamEmbed σ e b z)
  set coord := fun z => clusterMap cl ψ (Ψ z)
  have hcl : ∀ p q, cl p = cl q → C₀.centre p = C₀.centre q := fun p q hpq =>
    by_contra fun hne => C₀.separated u₀ hu₀s p q hne hpq
  set A : Set (PowerVector n k × ConfigurationVector n K m) :=
    {z | ∀ v, z.2.1 v ∈ range (𝓡∂ (n + 1))}
  have hbr : ∀ r, σ ((extChartAt (𝓡 n) (e r)).symm (z₀.1 r)) ∈
      (extChartAt (𝓡 n) (b r)).source := fun r => mem_extChartAt_source _
  have hTc : ContinuousAt (seamEmbed σ e b) z₀ :=
    (h.hasFDerivAt_seamEmbed he hbr).continuousAt
  have hT : Tendsto (seamEmbed σ e b) (𝓝[A] z₀)
      (𝓝[{u | ∀ v, u.1 v ∈ range (𝓡∂ (n + 1))}] u₀) :=
    tendsto_nhdsWithin_iff.2 ⟨hTc.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun z hz => hz⟩
  have hTs : Tendsto (seamEmbed σ e b) (𝓝[A] z₀) (𝓝[sK] u₀) :=
    tendsto_nhdsWithin_iff.2 ⟨hTc.tendsto.mono_left nhdsWithin_le_nhds, hT hsKn⟩
  have hsymm : ∀ r, Tendsto
      (fun z : PowerVector n k × ConfigurationVector n K m => (extChartAt (𝓡 n) (e r)).symm (z.1 r))
      (𝓝[A] z₀) (𝓝 (y₀ r)) := fun r =>
    ((continuousAt_extChartAt_symm'' (he r)).comp
      (f := fun z : PowerVector n k × ConfigurationVector n K m => z.1 r)
      (((continuous_apply r).comp continuous_fst).continuousAt)).tendsto.mono_left
        nhdsWithin_le_nhds
  have hall : ∀ᶠ z in 𝓝[A] z₀,
      (∀ r, z.1 r ∈ (extChartAt (𝓡 n) (e r)).target ∧
        σ ((extChartAt (𝓡 n) (e r)).symm (z.1 r)) ∈ (extChartAt (𝓡 n) (b r)).source ∧
        ψ (P.incl (σ (y₀ r))) (horizontalProj n (extChartAt (𝓡∂ (n + 1))
          (C₀.centre (Sum.inr (Fin.castAdd m r)))
            (P.incl (σ ((extChartAt (𝓡 n) (y₀ r)).symm (seamChange (e r) (y₀ r) (z.1 r))))))) =
          seamChange (e r) (y₀ r) (z.1 r) ∧
        (extChartAt (𝓡 n) (e r)).symm (z.1 r) ∈ (extChartAt (𝓡 n) (y₀ r)).source) ∧
      seamEmbed σ e b z ∈ sK ∧
      (∀ p, horizontalProj n (configurationPosition p (Ψ z)) ∈ W (cl p)) ∧
      ∀ p q, cl p ≠ cl q → chartPoint P c (Fin.append b e') (seamEmbed σ e b z) p ≠
        chartPoint P c (Fin.append b e') (seamEmbed σ e b z) q := by
    have hΨ : Tendsto Ψ (𝓝[A] z₀) (𝓝 (Ψ z₀)) := (C₀.continuousOn u₀ hu₀s).tendsto.comp hTs
    have hX : ∀ p, Tendsto (fun z => chartPoint P c (Fin.append b e') (seamEmbed σ e b z) p)
        (𝓝[A] z₀) (𝓝 (cl p)) := by
      rintro (v | i)
      · exact ((_root_.BVBFV.continuousOn_bulkPoints C₀ v) u₀ hu₀s).tendsto.comp hTs
      · exact (P.smooth_incl.continuous.continuousAt.tendsto.comp
          ((_root_.BVBFV.continuousOn_boundaryPoints C₀ i) u₀ hu₀s).tendsto).comp hTs
    refine (eventually_all.2 fun r => ?_).and
      ((tendsto_nhdsWithin_iff.1 hTs).2.and ((eventually_all.2 fun p => ?_).and
        (eventually_all.2 fun p => eventually_all.2 fun q => ?_)))
    · have h1 : ∀ᶠ z in 𝓝[A] z₀, z.1 r ∈ (extChartAt (𝓡 n) (e r)).target :=
        (((continuous_apply r).comp continuous_fst).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds).eventually_mem ((isOpen_extChartAt_target (e r)).mem_nhds (he r))
      have h2 := (hsymm r).eventually_mem
        (((isOpen_extChartAt_source (b r)).preimage h.smooth.continuous).mem_nhds (hbr r))
      have h3 : ∀ᶠ z in 𝓝[A] z₀, _ :=
        (((continuousAt_extChartAt (I := 𝓡 n) (y₀ r)).tendsto.comp (hsymm r))).eventually (hseam r)
      filter_upwards [h1, h2, h3, (hsymm r).eventually_mem (extChartAt_source_mem_nhds (I := 𝓡 n) (y₀ r))]
        with z a1 a2 a3 a4
      exact ⟨a1, a2, a3, a4⟩
    · exact (((horizontalProj n).continuous.comp
        (configurationPosition p).continuous).continuousAt.tendsto.comp hΨ).eventually_mem
          ((hch (cl p)).2.2.1.mem_nhds (hW₀ p))
    · rcases eq_or_ne (cl p) (cl q) with hpq | hpq
      · exact Eventually.of_forall fun z hne => absurd hpq hne
      · filter_upwards [((hX p).prodMk_nhds (hX q)).eventually
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hpq)] with z hz _ using hz
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhdsWithin_iff.1 hall
  set s := Metric.closedBall z₀ (δ / 2) ∩ A
  have hs := fun z (hz : z ∈ s) => hδsub
    ⟨lt_of_le_of_lt (Metric.mem_closedBall.1 hz.1) (by linarith), hz.2⟩
  have hAc : IsClosed A := by
    simp only [A, Set.ofPred_forall]
    exact isClosed_iInter fun v => (𝓡∂ (n + 1)).isClosed_range.preimage
      ((continuous_apply v).comp (continuous_fst.comp continuous_snd))
  have hsK : MapsTo (seamEmbed σ e b) s sK := fun z hz => (hs z hz).2.1
  have hembed : ContinuousOn (seamEmbed σ e b) s := fun z hz =>
    (h.hasFDerivAt_seamEmbed (fun r => ((hs z hz).1 r).1)
      fun r => ((hs z hz).1 r).2.1).continuousAt.continuousWithinAt
  have hΨc : ContinuousOn Ψ s := C₀.continuousOn.comp hembed hsK
  have hcoordc : ContinuousOn coord s := by
    have hp : ∀ p, ContinuousOn (fun z => ψ (cl p) (horizontalProj n
        (configurationPosition p (Ψ z)))) s := fun p =>
      (hch (cl p)).2.2.2.1.continuousOn.comp (((horizontalProj n).continuous.comp
        (configurationPosition p).continuous).comp_continuousOn hΨc)
          fun z hz => (hs z hz).2.2.1 p
    refine ContinuousOn.prodMk (continuousOn_pi.2 fun v => ?_) (continuousOn_pi.2 fun i => ?_)
    · exact ((horizontalLift n).continuous.comp_continuousOn (hp (Sum.inl v))).add
        ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.comp
          (configurationPosition (Sum.inl v)).continuous).comp_continuousOn hΨc).smul
            continuousOn_const)
    · refine (hp (Sum.inr i)).congr fun z _ => ?_
      show ψ (cl (Sum.inr i)) ((Ψ z).2 i) = _
      simp only [_root_.BVBFV.configurationPosition_inr, horizontalProj_horizontalLift]
  have hinv : ∀ z ∈ s, clusterMap cl φ (coord z) = Ψ z := fun z hz =>
    clusterMap_clusterMap fun p => ((hch (cl p)).2.2.2.2 _ ((hs z hz).2.2.1 p)).2
  have hmem : ∀ z ∈ s, ∀ p,
      horizontalProj n (configurationPosition p (coord z)) ∈ B (cl p) := fun z hz p => by
    rw [configurationPosition_clusterMap, horizontalProj_horizontalMap]
    exact ((hch (cl p)).2.2.2.2 _ ((hs z hz).2.2.1 p)).1
  have hpos : ∀ z ∈ s, ∀ p, horizontalMap (φ (cl p)) (configurationPosition p (coord z)) =
      configurationPosition p (Ψ z) := fun z hz p => by
    rw [← configurationPosition_clusterMap, hinv z hz]
  set U := Metric.ball z₀ (δ / 2)
  have hUs : ∀ z ∈ U ∩ seamSeparated σ c e e', z ∈ s ∧ s ∈ 𝓝 z := fun z hz => by
    have hA : ∀ v, z.2.1 v ∈ range (𝓡∂ (n + 1)) :=
      fun v => extChartAt_target_subset_range (c v) (hz.2.2.1 v)
    refine ⟨⟨Metric.ball_subset_closedBall hz.1, hA⟩, inter_mem
      (mem_of_superset (Metric.isOpen_ball.mem_nhds hz.1) Metric.ball_subset_closedBall) ?_⟩
    simp only [A, range_modelWithCornersEuclideanHalfSpace] at hA ⊢
    have hev : ∀ᶠ w in 𝓝 z, ∀ v, 0 ≤ w.2.1 v 0 := eventually_all.2 fun v => by
      have hc : Continuous fun w : PowerVector n k × ConfigurationVector n K m => w.2.1 v 0 :=
        (PiLp.continuous_apply 2 _ 0).comp
          ((continuous_apply v).comp (continuous_fst.comp continuous_snd))
      exact (hc.continuousAt.eventually (eventually_gt_nhds
        (lt_of_le_of_ne (hA v) (Ne.symm (hz.2.2.2.2.2.2 v))))).mono fun w hw => hw.le
    exact hev
  have hsepΨ : ∀ z ∈ U ∩ seamSeparated σ c e e',
      seamEmbed σ e b z ∈ separatedSet C₀ := fun z hz => by
    have hzs := (hUs z hz).1
    refine ⟨hsK hzs, hz.2.2.2.2.1, ?_, hz.2.2.2.2.2.2⟩
    rw [boundaryPoints_seamEmbed fun r => ((hs z hzs).1 r).2.1]
    exact hz.2.2.2.2.2.1
  have hsep : ∀ z ∈ U ∩ seamSeparated σ c e e', IsSeparated cl (coord z) := fun z hz => by
    have hzs := (hUs z hz).1
    have hC := isSeparated_centredMap (hsepΨ z hz)
    refine ⟨fun v => ?_, fun p q hpq hne heq => hC.2 p q (hcl p q hpq) hne ?_⟩
    · show 0 < horizontalMap _ ((Ψ z).1 v) 0
      rw [horizontalMap_apply_zero]
      exact hC.1 v
    · show configurationPosition p (Ψ z) = configurationPosition q (Ψ z)
      rw [← hpos z hzs p, ← hpos z hzs q, hpq, heq]
  have hΨd : ∀ z ∈ U ∩ seamSeparated σ c e e',
      HasFDerivAt Ψ ((C₀.deriv (seamEmbed σ e b z)).comp (seamEmbedDeriv σ e b z)) z := by
    intro z hz
    obtain ⟨hzs, hsn⟩ := hUs z hz
    exact ((C₀.hasFDerivWithinAt _ (hsK hzs)).comp z (h.hasFDerivAt_seamEmbed
      (fun r => ((hs z hzs).1 r).1) fun r => ((hs z hzs).1 r).2.1).hasFDerivWithinAt
        hsK).hasFDerivAt hsn
  have hdiff : ∀ z ∈ U ∩ seamSeparated σ c e e', DifferentiableAt ℝ coord z := fun z hz => by
    have hzs := (hUs z hz).1
    exact ((hasFDerivAt_clusterMap fun p => (((hch (cl p)).2.2.2.1.differentiableOn (by simp)) _
      ((hs z hzs).2.2.1 p)).differentiableAt ((hch (cl p)).2.2.1.mem_nhds
        ((hs z hzs).2.2.1 p))).comp z (hΨd z hz)).differentiableAt
  refine ⟨s, U, cl, coord, (isCompact_closedBall _ _).inter_right hAc, Metric.isOpen_ball,
    Metric.mem_ball_self (by linarith), hcoordc, ?_, ?_,
    fun z hz => ⟨(hUs z hz).1, (hUs z hz).2, hdiff z hz, hsep z hz⟩, fun L hL C => ?_⟩
  · intro z hz z' hz' heq
    refine seamEmbed_injective h.injective (fun r => ((hs z hz).1 r).1)
      (fun r => ((hs z hz).1 r).2.1) (fun r => ((hs z' hz').1 r).1)
      (fun r => ((hs z' hz').1 r).2.1) (C₀.injOn (hsK hz) (hsK hz') ?_)
    show Ψ z = Ψ z'
    rw [← hinv z hz, heq, hinv z' hz']
  · intro z hz r
    obtain ⟨-, hb2, hψ, hy⟩ := (hs z hz).1 r
    rw [← hψ]
    show ψ (cl (Sum.inr (Fin.castAdd m r))) ((Ψ z).2 (Fin.castAdd m r)) = _
    have hpt : boundaryPoints P (Fin.append b e') (seamEmbed σ e b z) (Fin.castAdd m r) =
        σ ((extChartAt (𝓡 n) (e r)).symm (z.1 r)) := by
      rw [boundaryPoints_seamEmbed fun r => ((hs z hz).1 r).2.1, seamPoints, Fin.append_left]
    have hclr : cl (Sum.inr (Fin.castAdd m r)) = P.incl (σ (y₀ r)) := congrArg P.incl (hyr r)
    rw [hclr]
    show ψ _ (horizontalProj n _) = _
    rw [hpt, seamChange, (extChartAt (𝓡 n) (y₀ r)).left_inv hy]
  · have hbound := fun j (hj : j ∈ L) => exists_factor_bound (C₀ := C₀) (Gd := Gd)
      (fun x => (hch x).1) ((isCompact_closedBall _ _).inter_right hAc) hsK hembed hcoordc
      (t := U ∩ seamSeparated σ c e e') (fun z hz => (hUs z hz).1) hcl
      (fun z hz => (hs z hz).2.2.2) hmem hpos hsep heta (hL j hj) C
    choose R hR0 hR using hbound
    refine ⟨∑ j : {j // j ∈ L.toFinset}, R j.1 (List.mem_toFinset.1 j.2),
      Finset.sum_nonneg fun j _ => hR0 _ _, fun z hz j hj => ?_⟩
    obtain ⟨hzs, hsn⟩ := hUs z hz
    refine ⟨(chartValue C₀ Gd (seamEmbed σ e b z) j).compContinuousLinearMap
      (clusterMapDeriv cl φ (coord z)), fun x => ?_, fun x hx => ?_⟩
    · have heq : (C₀.deriv (seamEmbed σ e b z)).comp (seamEmbedDeriv σ e b z) =
          (clusterMapDeriv cl φ (coord z)).comp (fderiv ℝ coord z) :=
        (hΨd z hz).unique (((hasFDerivAt_clusterMap fun p =>
          (hch (cl p)).2.1 _ (hmem z hzs p)).comp z (hdiff z hz).hasFDerivAt).congr_of_eventuallyEq
            (eventually_of_mem hsn fun w hw => (hinv w hw).symm))
      have h1 := chartValue_deriv (K := C₀) hincl (hsK hzs) j (⇑(seamEmbedDeriv σ e b z) ∘ x)
      rw [show ⇑(_root_.BVBFV.frameMap P c (Fin.append b e') (seamEmbed σ e b z)) ∘
          ⇑(seamEmbedDeriv σ e b z) ∘ x = ⇑(seamFrame σ c e e' z) ∘ x from funext fun i =>
        frameMap_seamEmbedDeriv (fun r => ((hs z hzs).1 r).2.1) (x i),
        boundaryPoints_seamEmbed fun r => ((hs z hzs).1 r).2.1] at h1
      exact h1.trans (congrArg (chartValue C₀ Gd (seamEmbed σ e b z) j)
        (funext fun i => congrArg (fun T => T (x i)) heq))
    · exact (hR j hj z hz x hx).trans (Finset.single_le_sum
        (f := fun i : {j // j ∈ L.toFinset} => R i.1 (List.mem_toFinset.1 i.2))
        (fun i _ => hR0 _ _) (Finset.mem_univ ⟨j, List.mem_toFinset.2 hj⟩))

end QuantisationTheory.BVBFV
