/-
The image form at a seam as a model of an edge of a cluster.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.PairSmooth
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.EdgeLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SeamChart
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.Change

/-!
# The image form as the model of an edge

The angular form of a smooth field of differentials, with a map whose differences are read by it,
satisfies the hypotheses on a pair.  In straightened coordinates at a seam the horizontal part,
the projections onto the tangent planes and the polar extension satisfy those on an edge of a
cluster, and the edge at radius `r` is the family of image forms at width `r σ`, read in these
coordinates with the width varying.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.isPairModel_field`
* `QuantisationTheory.BVBFV.ClusterLimit.IsSeamChart.isEdgeModel`
* `QuantisationTheory.BVBFV.ClusterLimit.scaledEdge_eq_familyPullback`
-/

open Set Filter AngularForm
open scoped Manifold ContDiff Topology RealInnerProductSpace
open BVBFV
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

section Model

variable {n N : ℕ} {g : Coord N → ℝ} {ε : ℝ} (hg : ContDiff ℝ ∞ g)
  (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε) {U : Set (Coord (n + 1))} {c : Coord (n + 1) → ℝ}
  (hc : ContinuousOn c U) {s : Set (Coord (n + 1))} (hs : Convex ℝ s) (hsc : IsCompact s)
  (hsU : s ⊆ U)

include hg hε hc hs hsc hsU in
/-- **The angular form of a field and a map** satisfy the hypotheses on a pair. -/
theorem isPairModel_field (hU : IsOpen U) {A : Coord (n + 1) → Coord (n + 1) →L[ℝ] Coord N}
    (hA : ContDiffOn ℝ ∞ A U) (hAi : ∀ x ∈ U, A x ∈ immersive) {G : Coord (n + 1) → Coord N}
    (hG : ContDiffOn ℝ ∞ G U) :
    IsPairModel G (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G)) (fun x => rangeProj (A x))
      (fieldAngular g U c A) (fieldPolar g U c A) s := by
  have hG' : ContDiffOn ℝ ∞ (fderiv ℝ G) U := hG.fderiv_of_isOpen hU le_rfl
  have hsp : {p : ℝ × (Coord (n + 1) × Coord N) | p.2.1 ∈ s ∧ rangeProj (A p.2.1) p.2.2 ≠ 0} ⊆
      (univ : Set ℝ) ×ˢ localDomain U A := fun p hp =>
    ⟨mem_univ _, ⟨hsU hp.1, mem_univ _⟩, hp.2⟩
  refine
    { convex := hs
      isCompact := hsc
      hasFDeriv := fun x hx => ((hG.contDiffAt (hU.mem_nhds (hsU hx))).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt
      hasFDeriv' := fun x hx => ((hG'.contDiffAt (hU.mem_nhds (hsU hx))).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt
      continuousOn := (hG'.continuousOn_fderiv_of_isOpen hU (by simp)).mono hsU
      continuousOn_proj := ((contDiffOn_rangeProj.comp hA hAi).continuousOn).mono hsU
      continuousOn_polar := ?_
      polar_fst := fun p u => rfl
      polar_law := fun ρ hρ b hb V hV u => ?_ }
  · exact ((hc.mono hsU).comp (continuous_fst.comp continuous_snd).continuousOn
      fun p hp => hp.1).smul
        ((ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (F := ℝ) (ι := Fin n)
          (ContinuousLinearMap.snd ℝ ℝ (Coord (n + 1) × Coord N))).continuous.comp_continuousOn
          ((contDiffOn_polarLocal hg hε hU.uniqueDiffOn hA hAi
            (contDiffOn_const (c := (0 : Coord N)))).continuousOn.mono hsp))
  · set δ := jetField U A 0 b
    have hδ : δ.1 ∈ immersive := hAi b (hsU hb)
    have hline : Continuous fun ρ : ℝ => thomValue g δ (ρ • V) := by
      have h : ContinuousOn (fun p : Jet (n + 1) N × Coord N => thomValue g p.1 p.2)
          (thomDomain (n + 1) N) := (contDiffOn_thomValue hg hε).continuousOn
      exact h.comp_continuous (f := fun ρ : ℝ => (δ, ρ • V))
        (continuous_const.prodMk (continuous_id.smul continuous_const)) fun _ => hδ
    have hdom : (δ, V) ∈ angularDomain (n + 1) N := ⟨hδ, hV⟩
    have hlaw := radialValue_smul (a := thomValue g δ) (z := b) hρ hline
      fun ρ' h => thomValue_smul_eq_zero hε hdom h
    simp only [fieldAngular, fieldPolar, angularLocal, polarLocal,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    refine congrArg (c b * ·) ?_
    rw [← hlaw, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    refine congrArg _ (funext fun i => ?_)
    simp [fderiv_polarMap, add_comm]

variable {G : Coord (n + 1) → Coord N} {ν : Coord N} {ℓ : Coord (n + 1) →L[ℝ] ℝ}
  (hF : IsSeamChart G ν ℓ U)

include hg hε hc hs hsc hsU hF in
/-- **The image form is a model of an edge.** -/
theorem IsSeamChart.isEdgeModel :
    IsEdgeModel G (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G)) ℓ ν
      (fun x => rangeProj (seamDeriv G ν ℓ x)) (fieldAngular g U c (seamDeriv G ν ℓ))
      (fieldPolar g U c (seamDeriv G ν ℓ)) s := by
  obtain ⟨c', hc', hlow⟩ := hF.exists_velocity_lower hsc hsU
  exact
    { toIsPairModel := isPairModel_field hg hε hc hs hsc hsU hF.isOpen hF.contDiffOn_seamDeriv
        hF.immersive hF.contDiffOn
      lower := ⟨c', hc', fun w hw _ d τ hτ => by
        rw [hF.rangeProj_velocity (hsU hw)]
        exact hlow w hw d τ hτ⟩ }

end Model

section Family

variable {n N : ℕ} {P : PolarisedManifold (n + 1)} {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N}
  {es : P.M → EuclideanSpace ℝ (Fin N)} {t : P.M → ℝ} {ν : EuclideanSpace ℝ (Fin N)} {W : Set P.M}
  (h : IsSeamFrame A es t ν W) (heW : ∀ x ∈ W, A.e x = es x + t x • ν) (z₀ : P.M)
  {ψ : Coord (n + 2) → Coord (n + 2)} {U : Set (Coord (n + 2))} (hU : IsOpen U)
  (hψ : ContDiffOn ℝ ∞ ψ U) (hinj : ∀ x ∈ U, Function.Injective (fderiv ℝ ψ x))
  (hψt : MapsTo ψ U (interior (extChartAt (𝓡∂ (n + 2)) z₀).target))
  (hψW : MapsTo ((extChartAt (𝓡∂ (n + 2)) z₀).symm ∘ ψ) U W) {ℓ : Coord (n + 2) →L[ℝ] ℝ}
  (hℓ : ∀ x ∈ U, t ((extChartAt (𝓡∂ (n + 2)) z₀).symm (ψ x)) = ℓ x)

include h heW hU hψ hinj hψt hψW hℓ in
/-- **The edge at radius `r` is the family of image forms at width `r σ`**, read in straightened
coordinates, on velocities along the seam at the base point, the width varying with them. -/
theorem scaledEdge_eq_familyPullback (hs : ∀ x, A.s x = 0) {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    {w ya yb : Coord (n + 2)} (hw : ℓ w = 0) (ha : w + r • ya ∈ U) (hb : w + r • yb ∈ U)
    (v : Fin (n + 1) → Coord (n + 2) × Coord (n + 2) × Coord (n + 2) × ℝ)
    (hv : ∀ i, ℓ (v i).1 = 0) :
    scaledEdge (es ∘ (extChartAt (𝓡∂ (n + 2)) z₀).symm ∘ ψ)
        (fderiv ℝ (es ∘ (extChartAt (𝓡∂ (n + 2)) z₀).symm ∘ ψ)) ℓ ν
        (fieldAngular A.g U (straightSign A z₀ ψ)
          (seamDeriv (es ∘ (extChartAt (𝓡∂ (n + 2)) z₀).symm ∘ ψ) ν ℓ)) r w ya yb σ v =
      Manifold.formInChartB (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) ((z₀, z₀), (0 : ℝ))
        (familyPullback es t ν A.angular)
        ((ψ (w + r • ya), ψ (w + r • yb)), Real.log (r * σ))
        (fun i => ((fderiv ℝ ψ (w + r • ya) ((v i).1 + r • (v i).2.1),
          fderiv ℝ ψ (w + r • yb) ((v i).1 + r • (v i).2.2.1)), (v i).2.2.2 / σ)) := by
  set I := 𝓡∂ (n + 2)
  set φ := extChartAt I z₀
  set II := (I.prod I).prod 𝓘(ℝ)
  set IF := I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
  set G := es ∘ φ.symm ∘ ψ
  set a := w + r • ya
  set b := w + r • yb
  set lam := Real.log (r * σ)
  have hF := isSeamChart_straightened h heW z₀ hU hψ hinj hψt hψW hℓ
  have hrσ : 0 < r * σ := mul_pos hr hσ
  have hga : HasFDerivAt G (fderiv ℝ G a) a :=
    ((hF.contDiffOn.contDiffAt (hU.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
  have hgb : HasFDerivAt G (fderiv ℝ G b) b :=
    ((hF.contDiffOn.contDiffAt (hU.mem_nhds hb)).differentiableAt (by simp)).hasFDerivAt
  have hψa : HasFDerivAt ψ (fderiv ℝ ψ a) a :=
    ((hψ.contDiffAt (hU.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
  have hψb : HasFDerivAt ψ (fderiv ℝ ψ b) b :=
    ((hψ.contDiffAt (hU.mem_nhds hb)).differentiableAt (by simp)).hasFDerivAt
  set pa : (Coord (n + 2) × Coord (n + 2)) × ℝ →L[ℝ] Coord (n + 2) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ ℝ)
  set pb : (Coord (n + 2) × Coord (n + 2)) × ℝ →L[ℝ] Coord (n + 2) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ ℝ)
  -- the family in the coordinates, and the change to the charts
  let g : (Coord (n + 2) × Coord (n + 2)) × ℝ → Coord (n + 2) × Coord N := fun q =>
    (ψ q.1.2, G q.1.1 - G q.1.2 +
      (profile (Real.exp q.2) (ℓ q.1.1) + profile (Real.exp q.2) (ℓ q.1.2)) • ν)
  let Ψ : (Coord (n + 2) × Coord (n + 2)) × ℝ → (Coord (n + 2) × Coord (n + 2)) × ℝ := fun q =>
    ((ψ q.1.1, ψ q.1.2), q.2)
  set F := extChartAt IF (z₀, (0 : EuclideanSpace ℝ (Fin N))) ∘ familyMap es t ν ∘
    (extChartAt II ((z₀, z₀), (0 : ℝ))).symm
  have hev : F ∘ Ψ =ᶠ[𝓝 ((a, b), lam)] g := by
    filter_upwards [prod_mem_nhds (prod_mem_nhds (hU.mem_nhds ha) (hU.mem_nhds hb))
      (univ_mem (f := 𝓝 lam))] with q hq
    simp only [F, Ψ, Function.comp_apply, II, IF, extChartAt_prod, PartialEquiv.prod_coe,
      PartialEquiv.prod_coe_symm, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, id_eq, familyMap, FieldTheoryResults.BVBFV.mapDifference, profileMap, g, G]
    refine Prod.ext (φ.right_inv (interior_subset (hψt hq.1.2))) ?_
    rw [hℓ _ hq.1.1, hℓ _ hq.1.2]
    module
  have hprof : ∀ {x : Coord (n + 2)} {π : (Coord (n + 2) × Coord (n + 2)) × ℝ →L[ℝ] Coord (n + 2)},
      π ((a, b), lam) = x →
      HasFDerivAt (fun q => profile (Real.exp q.2) (ℓ (π q)))
        ((homogeneityDefect (ℓ x / (r * σ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            deriv unitProfile (ℓ x / (r * σ)) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (((r * σ) • ContinuousLinearMap.snd ℝ _ ℝ).prod (ℓ.comp π))) ((a, b), lam) := by
    intro x π hx
    have h1 : HasFDerivAt (fun q : (Coord (n + 2) × Coord (n + 2)) × ℝ => (Real.exp q.2, ℓ (π q)))
        (((r * σ) • ContinuousLinearMap.snd ℝ _ ℝ).prod (ℓ.comp π)) ((a, b), lam) := by
      have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := ((a, b), lam))).exp
      rw [show Real.exp (((a, b), lam) : (Coord (n + 2) × Coord (n + 2)) × ℝ).2 = r * σ from
        Real.exp_log hrσ] at h2
      exact h2.prodMk (ℓ.comp π).hasFDerivAt
    have h3 := hasFDerivAt_profile hrσ (ℓ x)
    refine HasFDerivAt.comp (g := fun p : ℝ × ℝ => profile p.1 p.2) ((a, b), lam) ?_ h1
    simpa only [hx, show Real.exp lam = r * σ from Real.exp_log hrσ] using h3
  have hg : HasFDerivAt g _ ((a, b), lam) :=
    (hψb.comp (f := pb) ((a, b), lam) pb.hasFDerivAt).prodMk
      (((hga.comp (f := pa) ((a, b), lam) pa.hasFDerivAt).sub
        (hgb.comp (f := pb) ((a, b), lam) pb.hasFDerivAt)).add
        (((hprof (x := a) (π := pa) rfl).add (hprof (x := b) (π := pb) rfl)).smul_const ν))
  have hΨ : HasFDerivAt Ψ
      ((((fderiv ℝ ψ a).comp pa).prod ((fderiv ℝ ψ b).comp pb)).prod
        (ContinuousLinearMap.snd ℝ _ ℝ)) ((a, b), lam) :=
    ((hψa.comp (f := pa) ((a, b), lam) pa.hasFDerivAt).prodMk
      (hψb.comp (f := pb) ((a, b), lam) pb.hasFDerivAt)).prodMk hasFDerivAt_snd
  have htar : Ψ ((a, b), lam) ∈ (extChartAt II ((z₀, z₀), (0 : ℝ))).target := by
    simp only [Ψ, II, extChartAt_prod, PartialEquiv.prod_target, extChartAt_model_space_eq_id,
      PartialEquiv.refl_target, mem_prod, mem_univ, and_true]
    exact ⟨interior_subset (hψt ha), interior_subset (hψt hb)⟩
  have hfz : familyMap es t ν ((extChartAt II ((z₀, z₀), (0 : ℝ))).symm (Ψ ((a, b), lam))) ∈
      (extChartAt IF (z₀, (0 : EuclideanSpace ℝ (Fin N)))).source := by
    simp only [Ψ, II, IF, extChartAt_prod, PartialEquiv.prod_source, PartialEquiv.prod_coe_symm,
      familyMap, FieldTheoryResults.BVBFV.mapDifference, mem_prod]
    exact ⟨φ.map_target (interior_subset (hψt hb)), by simp [chartAt_self_eq]⟩
  have hopen : (interior φ.target ×ˢ interior φ.target) ×ˢ (univ : Set ℝ) ∈
      𝓝 (Ψ ((a, b), lam)) :=
    ((isOpen_interior.prod isOpen_interior).prod isOpen_univ).mem_nhds
      ⟨⟨hψt ha, hψt hb⟩, mem_univ _⟩
  have hrange : range II ∈ 𝓝 (Ψ ((a, b), lam)) := by
    refine mem_of_superset hopen ?_
    simp only [II, ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id]
    exact prod_mono (prod_mono (interior_subset.trans (extChartAt_target_subset_range z₀))
      (interior_subset.trans (extChartAt_target_subset_range z₀))) subset_rfl
  have hFd : DifferentiableAt ℝ F (Ψ ((a, b), lam)) := by
    refine (((contMDiff_iff.1 (h.contMDiff_familyMap)).2 ((z₀, z₀), (0 : ℝ))
      (z₀, (0 : EuclideanSpace ℝ (Fin N)))).contDiffAt ?_).differentiableAt (by simp)
    refine mem_of_superset hopen fun q hq => ⟨?_, ?_⟩
    · simp only [extChartAt_prod, PartialEquiv.prod_target, extChartAt_model_space_eq_id,
        PartialEquiv.refl_target, mem_prod, mem_univ, and_true]
      exact ⟨interior_subset hq.1.1, interior_subset hq.1.2⟩
    · simp only [mem_preimage, extChartAt_prod, PartialEquiv.prod_source,
        PartialEquiv.prod_coe_symm, familyMap, FieldTheoryResults.BVBFV.mapDifference, mem_prod]
      exact ⟨φ.map_target (interior_subset hq.1.2), by simp [chartAt_self_eq]⟩
  -- the two sides
  have hval : F (Ψ ((a, b), lam)) = g ((a, b), lam) := hev.eq_of_nhds
  have hder : ∀ u, fderiv ℝ F (Ψ ((a, b), lam)) ((((fderiv ℝ ψ a).comp pa).prod
      ((fderiv ℝ ψ b).comp pb)).prod (ContinuousLinearMap.snd ℝ _ ℝ) u) =
      fderiv ℝ g ((a, b), lam) u := fun u =>
    DFunLike.congr_fun (((hFd.hasFDerivAt.comp _ hΨ).fderiv).symm.trans hev.fderiv_eq) u
  have hne : rangeProj (seamDeriv G ν ℓ b) (g ((a, b), lam)).2 ≠ 0 := by
    rw [rangeProj_straightened h heW z₀ hU hψ hinj hψt hψW hℓ hb,
      A.rangeProj_derivIn (interior_subset (hψt hb))]
    refine fun h0 => h.proj_ne_zero (q := (φ.symm (ψ a), φ.symm (ψ b)))
      ⟨hψW ha, hψW hb⟩ hrσ (Eq.trans (congrArg _ ?_) h0)
    simp only [g, lam, Real.exp_log hrσ, profileMap, G, Function.comp_apply, ← hℓ a ha, ← hℓ b hb]
    module
  have hvel : ∀ i, (((fderiv ℝ ψ a ((v i).1 + r • (v i).2.1),
      fderiv ℝ ψ b ((v i).1 + r • (v i).2.2.1)), (v i).2.2.2 / σ) :
      (Coord (n + 2) × Coord (n + 2)) × ℝ) =
      (((fderiv ℝ ψ a).comp pa).prod ((fderiv ℝ ψ b).comp pb)).prod (ContinuousLinearMap.snd ℝ _ ℝ)
        (((v i).1 + r • (v i).2.1, (v i).1 + r • (v i).2.2.1), (v i).2.2.2 / σ) := fun i => rfl
  show _ = Manifold.formInChartB II _ _ (Ψ ((a, b), lam)) _
  rw [familyPullback, formInChartB_pullback_apply_eq (I := II) (I' := IF)
    (y₀ := (z₀, (0 : EuclideanSpace ℝ (Fin N)))) htar hfz
    ((h.contMDiff_familyMap _).mdifferentiableAt (by simp)) A.angular,
    fderivWithin_of_mem_nhds hrange, scaledEdge_apply]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, hvel]
  have hsc : ∀ y, profile (r * σ) (ℓ (w + r • y)) = r * profile σ (ℓ y) := fun y => by
    rw [map_add, hw, zero_add, map_smul, smul_eq_mul, profile, profile,
      mul_div_mul_left _ _ hr.ne', mul_assoc]
  refine Eq.trans ?_ (congrArg₂ (fun p q => Manifold.formInChartB IF
    (z₀, (0 : EuclideanSpace ℝ (Fin N))) A.angular p q) hval (funext fun i => hder _)).symm
  refine Eq.trans ?_ ((DFunLike.congr_fun (formInChart_angular_straightened h heW z₀ hU hψ hinj
    hψt hψW hℓ hs 0 hb hne) fun i => ((v i).1 + r • (v i).2.2.1,
      (fderiv ℝ g ((a, b), lam) (((v i).1 + r • (v i).2.1, (v i).1 + r • (v i).2.2.1),
        (v i).2.2.2 / σ)).2)).symm.trans ?_)
  · congr 1
    · simp only [g, a, b, lam, Real.exp_log hrσ, hsc, edgeHeight, mul_add]
      rfl
    · funext i
      refine Prod.ext rfl ?_
      rw [hg.fderiv]
      simp [a, b, pa, pb, hw, mul_div_mul_left _ _ hr.ne', heightVelocity_apply, profileVelocity,
        hv, smul_smul]
      field_simp
  · rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    refine congrArg₂ (fun p q => Manifold.formInChartB IF _ A.angular p q) rfl
      (funext fun i => Prod.ext ?_ rfl)
    rw [hg.fderiv]
    rfl

end Family

end QuantisationTheory.BVBFV.ClusterLimit

end
