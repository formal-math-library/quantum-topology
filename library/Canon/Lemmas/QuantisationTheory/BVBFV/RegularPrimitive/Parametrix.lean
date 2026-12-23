/-
A parametrix of the exterior derivative on pairs of points of a closed oriented manifold.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.PairSmooth
import Canon.Lemmas.Manifold.BoundaryKernel.Periods
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Global.Gluing
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.AngularPairs
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.PairKernel

/-!
# A parametrix on pairs of points of a closed manifold

On a closed oriented manifold there is a form on pairs of points with logarithmic corners whose
differential at distinct points extends to a closed smooth form on the square with non-zero
integral over each slice.  It is the pull-back of an angular form by the difference of an
embedding, near the diagonal; near the diagonal of the blown-up configurations this is the
pull-back of the polar extension of the angular form.

## Main results

* `QuantisationTheory.BVBFV.RegularPrimitive.exists_parametrixKernel`: the parametrix.
-/

open Module Set Filter Function MeasureTheory
open FieldTheoryResults.BVBFV
open AngularForm (Data derivAt)
open scoped Manifold ContDiff Topology RealInnerProductSpace
open _root_.BVBFV (PowerVector)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.RegularPrimitive

variable {m k D K : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N]

section Pairs

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N] in
/-- Of two distinct points: the scale is positive, the difference is the scale times the
difference of the normalised positions, which is at least one. -/
theorem blowupMap_pair {x : Fin 2 → EuclideanSpace ℝ (Fin D)} (hx : Injective x) :
    0 < clusterScale x Finset.univ ∧
      x 1 - x 0 = clusterScale x Finset.univ •
        ((blowupMap x).2 Finset.univ 1 - (blowupMap x).2 Finset.univ 0) ∧
      1 ≤ ‖(blowupMap x).2 Finset.univ 1 - (blowupMap x).2 Finset.univ 0‖ := by
  set σ := clusterScale x Finset.univ with hσ
  have hσ0 : 0 < σ := clusterScale_pos (by simp) hx
  have h0 : centredPositions x Finset.univ 0 = (2 : ℝ)⁻¹ • (x 0 - x 1) := by
    simp only [centredPositions, Finset.mem_univ, if_true, Finset.card_univ, Fintype.card_fin,
      Fin.sum_univ_two, Nat.cast_ofNat]
    module
  have h1 : centredPositions x Finset.univ 1 = (2 : ℝ)⁻¹ • (x 1 - x 0) := by
    simp only [centredPositions, Finset.mem_univ, if_true, Finset.card_univ, Fintype.card_fin,
      Fin.sum_univ_two, Nat.cast_ofNat]
    module
  have hle : σ ≤ ‖x 1 - x 0‖ := by
    rw [hσ, clusterScale, Fin.sum_univ_two, h0, h1, Real.sqrt_le_left (norm_nonneg _), norm_smul,
      norm_smul, norm_sub_rev (x 0) (x 1)]
    norm_num
    nlinarith [norm_nonneg (x 1 - x 0)]
  have hd : (blowupMap x).2 Finset.univ 1 - (blowupMap x).2 Finset.univ 0 =
      σ⁻¹ • (x 1 - x 0) := by
    show σ⁻¹ • centredPositions x Finset.univ 1 - σ⁻¹ • centredPositions x Finset.univ 0 = _
    rw [h0, h1]
    module
  refine ⟨hσ0, by rw [hd, smul_inv_smul₀ hσ0.ne'], ?_⟩
  rw [hd, norm_smul, norm_inv, Real.norm_of_nonneg hσ0.le, inv_mul_eq_div, le_div_iff₀ hσ0, one_mul]
  exact hle

/-- The blown-up positions of a pair. -/
def pairBlowup (ε : N → EuclideanSpace ℝ (Fin D)) (q : N × N) : BlowupSpace D 2 :=
  blowupMap (ε ∘ ![q.1, q.2])

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N] in
/-- They are those of the configuration. -/
theorem pairBlowup_apply (ε : N → EuclideanSpace ℝ (Fin D)) (y : Fin 2 → N) :
    pairBlowup ε (y 0, y 1) = blowupMap (ε ∘ y) := by
  refine congrArg blowupMap (funext fun i => ?_)
  fin_cases i <;> rfl

/-- The differential of the blown-up positions of a pair. -/
theorem hasMFDerivAt_pairBlowup {ε : N → EuclideanSpace ℝ (Fin D)}
    (hε : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) {q : N × N}
    (hq : Injective (ε ∘ ![q.1, q.2])) :
    ∃ T : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] BlowupSpace D 2,
      HasMFDerivAt ((𝓡 (m + 1)).prod (𝓡 (m + 1))) 𝓘(ℝ, BlowupSpace D 2) (pairBlowup ε) q T ∧
      ∀ u v, T (u, v) = fderiv ℝ blowupMap (ε ∘ ![q.1, q.2])
        ![(mfderiv (𝓡 (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε q.1 u : EuclideanSpace ℝ (Fin D)),
          (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε q.2 v :
            EuclideanSpace ℝ (Fin D))] := by
  let P : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) →L[ℝ]
      Fin 2 → EuclideanSpace ℝ (Fin D) :=
    ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ _ _, ContinuousLinearMap.snd ℝ _ _]
  have hP : ∀ a b, P (a, b) = ![a, b] := fun a b => funext fun i => by fin_cases i <;> rfl
  have hpt : P (ε q.1, ε q.2) = ε ∘ ![q.1, q.2] := funext fun i => by fin_cases i <;> rfl
  have h1 := (hε.mdifferentiableAt (x := q.1) (by simp)).hasMFDerivAt.comp q
    (hasMFDerivAt_fst (I := 𝓡 (m + 1)) (I' := 𝓡 (m + 1)) q)
  have h2 := (hε.mdifferentiableAt (x := q.2) (by simp)).hasMFDerivAt.comp q
    (hasMFDerivAt_snd (I := 𝓡 (m + 1)) (I' := 𝓡 (m + 1)) q)
  have h3 : HasFDerivAt (blowupMap ∘ P)
      ((fderiv ℝ blowupMap (ε ∘ ![q.1, q.2])).comp P) (ε q.1, ε q.2) := by
    have := ((contDiffAt_blowupMap hq).differentiableAt (by simp)).hasFDerivAt
    rw [← hpt] at this ⊢
    exact this.comp (ε q.1, ε q.2) P.hasFDerivAt
  have hfun : pairBlowup ε = (blowupMap ∘ P) ∘ fun p : N × N => (ε p.1, ε p.2) := by
    funext p
    refine congrArg blowupMap (funext fun i => ?_)
    fin_cases i <;> rfl
  rw [hfun]
  have h12 : HasMFDerivAt ((𝓡 (m + 1)).prod (𝓡 (m + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D))
      (fun p : N × N => (ε p.1, ε p.2)) q _ := ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
  refine ⟨_, h3.hasMFDerivAt.comp q h12, fun u v => ?_⟩
  exact congrArg (fderiv ℝ blowupMap (ε ∘ ![q.1, q.2])) (hP _ _)

variable [IsManifold (𝓡 (m + 1)) ∞ N]

omit [IsManifold (𝓡 (m + 1)) ∞ N] in
/-- A pull-back along the blown-up positions, read on pairs. -/
theorem pairReading_pullback_pairBlowup {ε : N → EuclideanSpace ℝ (Fin D)}
    (hε : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (hinj : Injective ε)
    (ζ : BlowupSpace D 2 → BlowupSpace D 2 [⋀^Fin k]→L[ℝ] ℝ) {y : Fin 2 → N} (hy : Injective y)
    (w : Fin k → PowerVector (m + 1) 2) :
    pairReading (Manifold.pullback ((𝓡 (m + 1)).prod (𝓡 (m + 1))) 𝓘(ℝ, BlowupSpace D 2)
      (pairBlowup ε) ζ) y w = blowupPullback ε ζ y w := by
  have hy' : ![y 0, y 1] = y := funext fun i => by fin_cases i <;> rfl
  obtain ⟨T, hT, hTv⟩ := hasMFDerivAt_pairBlowup hε (q := (y 0, y 1))
    (by simpa only [hy'] using hinj.comp hy)
  simp only at hTv
  rw [hy'] at hTv
  show ζ (pairBlowup ε (y 0, y 1)) (fun a => mfderiv ((𝓡 (m + 1)).prod (𝓡 (m + 1)))
    𝓘(ℝ, BlowupSpace D 2) (pairBlowup ε) (y 0, y 1) (w a 0, w a 1)) = _
  rw [hT.mfderiv, pairBlowup_apply]
  refine congrArg (ζ _) (funext fun a => (hTv _ _).trans (congrArg _ (funext fun i => ?_)))
  fin_cases i <;> rfl

omit [IsManifold (𝓡 (m + 1)) ∞ N] in
/-- If near a point the form is a pull-back along the blown-up positions of a smooth form, it has
an expansion there. -/
theorem exists_localExpansion_of_eq_pullback {ε : N → EuclideanSpace ℝ (Fin D)}
    (hε : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (hinj : Injective ε)
    {η : (x : N × N) → TangentSpace ((𝓡 (m + 1)).prod (𝓡 (m + 1))) x [⋀^Fin k]→L[ℝ] ℝ}
    {z₀ : BlowupSpace D 2} {O : Set (BlowupSpace D 2)} (hO : IsOpen O) (hz₀ : z₀ ∈ O)
    {ζ : BlowupSpace D 2 → BlowupSpace D 2 [⋀^Fin k]→L[ℝ] ℝ} (hζ : ContDiffOn ℝ ∞ ζ O)
    (h : ∀ q : N × N, q.1 ≠ q.2 → pairBlowup ε q ∈ O →
      η q = Manifold.pullback ((𝓡 (m + 1)).prod (𝓡 (m + 1))) 𝓘(ℝ, BlowupSpace D 2)
        (pairBlowup ε) ζ q) :
    ∃ (O : Set (BlowupSpace D 2)) (J : ℕ) (p : Fin J → Finset (Fin 2) → ℕ)
      (Θ : Fin J → BlowupSpace D 2 → BlowupSpace D 2 [⋀^Fin k]→L[ℝ] ℝ),
      IsOpen O ∧ z₀ ∈ O ∧ (∀ j, ContDiffOn ℝ ∞ (Θ j) O) ∧
        ∀ y, Injective y → blowupMap (ε ∘ y) ∈ O → ∀ w,
          pairReading η y w =
            ∑ j, logarithmicMonomial (ε ∘ y) (p j) * blowupPullback ε (Θ j) y w := by
  refine ⟨O, 1, fun _ => 0, fun _ => ζ, hO, hz₀, fun _ => hζ, fun y hy hyO w => ?_⟩
  rw [Fin.sum_univ_one, show logarithmicMonomial (ε ∘ y) 0 = 1 from
    Finset.prod_eq_one fun _ _ => pow_zero _, one_mul,
    ← pairReading_pullback_pairBlowup hε hinj ζ hy]
  have hq := h (y 0, y 1) (hy.ne (by decide)) (by rwa [pairBlowup_apply])
  simp only [pairReading, hq]

end Pairs

section Corners

variable [IsManifold (𝓡 (m + 1)) ∞ N] [T2Space N] [CompactSpace N]
  (A : Data (𝓡 (m + 1)) N K)

omit [T2Space N] [CompactSpace N] in
/-- The domain of the polar extension is open. -/
theorem isOpen_polarDomain (c : N) : IsOpen (A.polarDomain c) := by
  have hT : IsOpen {p : ℝ × (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin K)) |
      p.2.1 ∈ (extChartAt (𝓡 (m + 1)) c).target} :=
    (isOpen_extChartAt_target c).preimage (continuous_fst.comp continuous_snd)
  have hc : ContinuousOn (fun p : ℝ × (EuclideanSpace ℝ (Fin (m + 1)) ×
      EuclideanSpace ℝ (Fin K)) => A.proj ((extChartAt (𝓡 (m + 1)) c).symm p.2.1) p.2.2)
      {p | p.2.1 ∈ (extChartAt (𝓡 (m + 1)) c).target} :=
    (A.contMDiff_proj.continuous.comp_continuousOn ((continuousOn_extChartAt_symm c).comp
      (continuous_fst.comp continuous_snd).continuousOn fun _ hp => hp)).clm_apply
      (continuous_snd.comp continuous_snd).continuousOn
  exact hc.isOpen_inter_preimage hT isOpen_ne

omit [T2Space N] [CompactSpace N] in
/-- In polar coordinates the angular form pulls back to the polar extension. -/
theorem pullback_angular_eq_polar {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {R : Z → ℝ × (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin K))}
    {f : Z → N} {z : Z} {c : N}
    (hf : ∀ᶠ z' in 𝓝 z, f z' ∈ (extChartAt (𝓡 (m + 1)) c).source ∧
      (R z').2.1 = extChartAt (𝓡 (m + 1)) c (f z'))
    (hfd : MDifferentiableAt 𝓘(ℝ, Z) (𝓡 (m + 1)) f z) (hR : DifferentiableAt ℝ R z)
    (hz : R z ∈ A.polarDomain c) (hr : 0 < (R z).1) :
    (A.polar c (R z)).compContinuousLinearMap (fderiv ℝ R z) =
      Manifold.pullback 𝓘(ℝ, Z) ((𝓡 (m + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin K)))
        (fun z' => (f z', (R z').1 • (R z').2.2)) A.angular z := by
  set F : Z → N × EuclideanSpace ℝ (Fin K) := fun z' => (f z', (R z').1 • (R z').2.2) with hF
  set Pol : ℝ × (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin K) :=
    fun p => (p.2.1, p.1 • p.2.2) with hPol
  have hFd : MDifferentiableAt 𝓘(ℝ, Z) ((𝓡 (m + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin K))) F z :=
    hfd.prodMk (mdifferentiableAt_iff_differentiableAt.2 (hR.fst.smul hR.snd.snd))
  have hsrc : F z ∈ (extChartAt ((𝓡 (m + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin K)))
      (c, (0 : EuclideanSpace ℝ (Fin K)))).source := by
    rw [extChartAt_prod]
    exact ⟨hf.self_of_nhds.1, by simp [chartAt_self_eq]⟩
  have h := BVBFV.formInChartB_pullback_apply_eq (I := 𝓘(ℝ, Z))
    (I' := (𝓡 (m + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin K))) (x₀ := z) (z := z)
    (y₀ := (c, (0 : EuclideanSpace ℝ (Fin K)))) (f := F) (by simp [chartAt_self_eq])
    (by simpa [chartAt_self_eq] using hsrc) (by simpa [chartAt_self_eq] using hFd) A.angular
  have hcomp : extChartAt ((𝓡 (m + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin K)))
      (c, (0 : EuclideanSpace ℝ (Fin K))) ∘ F ∘ (extChartAt 𝓘(ℝ, Z) z).symm =ᶠ[𝓝 z] Pol ∘ R := by
    filter_upwards [hf] with z' hz'
    simp [hF, hPol, hz'.2, chartAt_self_eq]
  rw [Manifold.formInChart_modelSpace, modelWithCornersSelf_coe, range_id, fderivWithin_univ,
    hcomp.fderiv_eq, hcomp.self_of_nhds] at h
  have hPs : ContDiff ℝ ∞ Pol := (contDiff_fst.comp contDiff_snd).prodMk
    (contDiff_fst.smul (contDiff_snd.comp contDiff_snd))
  have hPd : DifferentiableAt ℝ Pol (R z) := hPs.differentiable (by simp) _
  rw [fderiv_comp z hPd hR] at h
  rw [A.polar_eq c hz hr 0]
  refine Eq.trans ?_ h.symm
  rfl

/-- **Logarithmic corners.**  A form on pairs which is smooth at distinct points and near the
diagonal is minus the angular form pulled back has them. -/
theorem hasLogarithmicCorners_of_angular
    {η : (x : N × N) → TangentSpace ((𝓡 (m + 1)).prod (𝓡 (m + 1))) x [⋀^Fin m]→L[ℝ] ℝ}
    (hη : Manifold.IsSmoothFormOn ((𝓡 (m + 1)).prod (𝓡 (m + 1))) {q : N × N | q.1 ≠ q.2} η)
    {δ : ℝ} (hδ : 0 < δ)
    (hnear : ∀ q : N × N, ‖A.e q.2 - A.e q.1‖ < δ →
      η q = (-1 : ℝ) • Manifold.pullback ((𝓡 (m + 1)).prod (𝓡 (m + 1)))
        ((𝓡 (m + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin K))) (basedDifference A.e) A.angular q) :
    (formTerm (pairReading η)).HasLogarithmicCorners := by
  intro D ε hε hemb hdε
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun y => (hN.false (y (0 : Fin 2))).elim⟩
  obtain ⟨U, ρ, hU, hρ, hmem, hinv⟩ :=
    Manifold.exists_smooth_retraction_of_embedding hε hemb.injective hdε
  refine exists_cornerExpansion_of_local (γ := fun y w => pairReading η y w) hε.continuous
    fun z₀ hz₀ => ?_
  have hρ' : ∀ x ∈ U, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) (𝓡 (m + 1)) ∞ ρ x := fun x hx =>
    (hρ x hx).contMDiffAt (hU.mem_nhds hx)
  -- the limit of the positions, and of the normalised difference
  have hpos : ∀ i, z₀.1 i ∈ range ε := fun i =>
    closure_minimal (s := (fun y => blowupMap (ε ∘ y)) '' {y : Fin 2 → N | Injective y})
      (t := {z : BlowupSpace D 2 | z.1 i ∈ range ε}) (by rintro _ ⟨y, -, rfl⟩; exact ⟨y i, rfl⟩)
      ((isCompact_range hε.continuous).isClosed.preimage (by fun_prop)) hz₀
  have hV₀ : 1 ≤ ‖z₀.2 Finset.univ 1 - z₀.2 Finset.univ 0‖ :=
    closure_minimal (s := (fun y => blowupMap (ε ∘ y)) '' {y : Fin 2 → N | Injective y})
      (t := {z : BlowupSpace D 2 | 1 ≤ ‖z.2 Finset.univ 1 - z.2 Finset.univ 0‖})
      (by rintro _ ⟨y, hy, rfl⟩; exact (blowupMap_pair (hemb.injective.comp hy)).2.2)
      (isClosed_le continuous_const (by fun_prop)) hz₀
  obtain ⟨c, hc⟩ := hpos 0
  obtain ⟨c', hc'⟩ := hpos 1
  have hx0 : Continuous fun z : BlowupSpace D 2 => z.1 0 := by fun_prop
  have hx1 : Continuous fun z : BlowupSpace D 2 => z.1 1 := by fun_prop
  have hs : ∀ i, ContDiff ℝ ∞ fun z : BlowupSpace D 2 => z.1 i := fun i =>
    (contDiff_apply ℝ (EuclideanSpace ℝ (Fin D)) i).comp contDiff_fst
  have hgmem : ∀ q : N × N, (pairBlowup ε q).1 0 = ε q.1 ∧ (pairBlowup ε q).1 1 = ε q.2 :=
    fun q => ⟨rfl, rfl⟩
  have hqinj : ∀ q : N × N, q.1 ≠ q.2 → Injective (ε ∘ ![q.1, q.2]) := fun q hq => by
    refine hemb.injective.comp fun a b hab => ?_
    fin_cases a <;> fin_cases b <;> simp_all [Ne.symm hq]
  have hgd : ∀ q : N × N, q.1 ≠ q.2 →
      MDifferentiableAt ((𝓡 (m + 1)).prod (𝓡 (m + 1))) 𝓘(ℝ, BlowupSpace D 2) (pairBlowup ε) q :=
    fun q hq => by
    obtain ⟨T, hT, -⟩ := hasMFDerivAt_pairBlowup hε (hqinj q hq)
    exact hT.mdifferentiableAt
  by_cases hcc : c = c'
  swap
  · -- two points apart: pull the form back by the retraction
    set f : BlowupSpace D 2 → N × N := fun z => (ρ (z.1 0), ρ (z.1 1)) with hf
    have hfs : ∀ z : BlowupSpace D 2, z.1 0 ∈ U → z.1 1 ∈ U →
        ContMDiffAt 𝓘(ℝ, BlowupSpace D 2) ((𝓡 (m + 1)).prod (𝓡 (m + 1))) ∞ f z := fun z h0 h1 =>
      ((hρ' _ h0).comp z (hs 0).contMDiff.contMDiffAt).prodMk
        ((hρ' _ h1).comp z (hs 1).contMDiff.contMDiffAt)
    have hev : ∀ᶠ z in 𝓝 z₀, z.1 0 ∈ U ∧ z.1 1 ∈ U ∧ (f z).1 ≠ (f z).2 := by
      have h0 : z₀.1 0 ∈ U := hc ▸ hmem c
      have h1 : z₀.1 1 ∈ U := hc' ▸ hmem c'
      have hfc := (hfs z₀ h0 h1).continuousAt
      refine (hx0.continuousAt.eventually (hU.mem_nhds h0)).and
        ((hx1.continuousAt.eventually (hU.mem_nhds h1)).and ?_)
      refine hfc.eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds ?_)
      show ρ (z₀.1 0) ≠ ρ (z₀.1 1)
      rwa [← hc, ← hc', hinv, hinv]
    obtain ⟨O, hO, hOo, hzO⟩ := eventually_nhds_iff.1 hev
    refine exists_localExpansion_of_eq_pullback hε hemb.injective hOo hzO
      (ζ := fun z => Manifold.pullback 𝓘(ℝ, BlowupSpace D 2)
        ((𝓡 (m + 1)).prod (𝓡 (m + 1))) f η z) (fun z hz => ?_)
      fun q hq hqO => ?_
    · obtain ⟨-, -, hne⟩ := hO z hz
      have h1 := Manifold.contDiffWithinAt_formInChart_pullback (I := 𝓘(ℝ, BlowupSpace D 2))
        (f := f) (x := z) ((hOo.eventually_mem hz).mono fun z' hz' =>
          hfs z' (hO z' hz').1 (hO z' hz').2.1) (hη (f z) hne)
      rw [Manifold.formInChart_modelSpace] at h1
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, range_id] at h1
      exact h1.mono (subset_univ _)
    · have hid : f ∘ pairBlowup ε = id := funext fun q' =>
        Prod.ext ((congrArg ρ (hgmem q').1).trans (hinv _))
          ((congrArg ρ (hgmem q').2).trans (hinv _))
      refine Eq.trans ?_ (Manifold.BoundaryKernel.pullback_comp_apply
        ((hfs _ (hO _ hqO).1 (hO _ hqO).2.1).mdifferentiableAt (by simp)) (hgd q hq) η)
      rw [hid]
      refine ContinuousAlternatingMap.ext fun v => ?_
      rw [Manifold.pullback_apply, mfderiv_id]
      exact congrArg (η q) (funext fun i => (ContinuousLinearMap.id_apply (v i)).symm)
  -- two points at `c`
  subst hcc
  set p := z₀.1 0 with hp
  have hp1 : z₀.1 1 = p := hc'.symm.trans hc
  have hpU : p ∈ U := hc ▸ hmem c
  set G : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) := A.e ∘ ρ with hG
  set L : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) := ε ∘ ρ with hL
  have hGs : ∀ x ∈ U, ContDiffAt ℝ ∞ G x := fun x hx =>
    ((A.contMDiff_e (ρ x)).comp x (hρ' x hx)).contDiffAt
  have hLs : ∀ x ∈ U, ContDiffAt ℝ ∞ L x := fun x hx =>
    ((hε (ρ x)).comp x (hρ' x hx)).contDiffAt
  have hpev : ∀ᶠ x in 𝓝 (p, p), (x : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D)).2 ∈ U :=
    (continuous_snd.tendsto (p, p)).eventually (hU.mem_nhds hpU)
  obtain ⟨HG, WG, hHG, hWGo, haG, hHGq, hHG0⟩ := Hadamard.exists_twoPointQuotient
    (g := fun x : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) => G x.2) (a := p)
    (hpev.mono fun x hx => (hGs x.2 hx).comp x contDiffAt_snd)
  obtain ⟨HL, WL, hHL, hWLo, haL, hHLq, hHL0⟩ := Hadamard.exists_twoPointQuotient
    (g := fun x : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) => L x.2) (a := p)
    (hpev.mono fun x hx => (hLs x.2 hx).comp x contDiffAt_snd)
  set V : BlowupSpace D 2 → EuclideanSpace ℝ (Fin D) :=
    fun z => z.2 Finset.univ 1 - z.2 Finset.univ 0 with hV
  have hVs : ContDiff ℝ ∞ V :=
    (contDiff_pi.1 (contDiff_pi.1 contDiff_snd Finset.univ) 1).sub
      (contDiff_pi.1 (contDiff_pi.1 contDiff_snd Finset.univ) 0)
  set r : BlowupSpace D 2 → ℝ :=
    fun z => ⟪z.1 1 - z.1 0, V z⟫ / ‖V z‖ ^ 2 with hr
  set W : BlowupSpace D 2 → EuclideanSpace ℝ (Fin K) := fun z => HG (z.1 0, r z, V z) with hW
  set φ := extChartAt (𝓡 (m + 1)) c
  set R : BlowupSpace D 2 → ℝ × (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin K)) :=
    fun z => (r z, φ (ρ (z.1 0)), W z) with hR
  have hVne : V z₀ ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le one_pos hV₀)
  have hr₀ : r z₀ = 0 := by simp [hr, hp1, hp]
  have hrs : ∀ z, V z ≠ 0 → ContDiffAt ℝ ∞ r z := fun z hz =>
    (((hs 1).sub (hs 0)).contDiffAt.inner ℝ hVs.contDiffAt).div (hVs.contDiffAt.norm_sq ℝ)
      (pow_ne_zero 2 (norm_ne_zero_iff.2 hz))
  have hWs : ∀ z, V z ≠ 0 → ContDiffAt ℝ ∞ W z := fun z hz =>
    hHG.contDiffAt.comp z ((hs 0).contDiffAt.prodMk ((hrs z hz).prodMk hVs.contDiffAt))
  -- on the image the vector is the normalised difference, so it is tangent at the limit
  have himage : ∀ x : Fin 2 → EuclideanSpace ℝ (Fin D), Injective x →
      r (blowupMap x) = clusterScale x Finset.univ ∧ 0 < r (blowupMap x) ∧
        x 0 + r (blowupMap x) • V (blowupMap x) = x 1 := fun x hx => by
    obtain ⟨hσ, hxd, hle⟩ := blowupMap_pair hx
    have hne : ‖V (blowupMap x)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (lt_of_lt_of_le one_pos hle).ne'
    have hrx : r (blowupMap x) = clusterScale x Finset.univ := by
      show ⟪x 1 - x 0, V (blowupMap x)⟫ / ‖V (blowupMap x)‖ ^ 2 = _
      rw [hxd, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_div_assoc, div_self hne,
        mul_one]
    exact ⟨hrx, hrx ▸ hσ, by rw [hrx, ← hxd, add_sub_cancel]⟩
  have hmemW : ∀ᶠ z in 𝓝 z₀, V z ≠ 0 ∧ ((z.1 0, z.1 0) ∈ WG ∧ (z.1 0, z.1 0 + r z • V z) ∈ WG) ∧
      (z.1 0, z.1 0) ∈ WL ∧ (z.1 0, z.1 0 + r z • V z) ∈ WL := by
    have hc0 : ContinuousAt (fun z : BlowupSpace D 2 => (z.1 0, z.1 0)) z₀ :=
      (hx0.prodMk hx0).continuousAt
    have hc1 : ContinuousAt (fun z : BlowupSpace D 2 => (z.1 0, z.1 0 + r z • V z)) z₀ :=
      hx0.continuousAt.prodMk (hx0.continuousAt.add
        ((hrs z₀ hVne).continuousAt.smul hVs.continuous.continuousAt))
    have e1 : (z₀.1 0, z₀.1 0 + r z₀ • V z₀) = (p, p) := by rw [hr₀, zero_smul, add_zero]
    exact (hVs.continuous.continuousAt.eventually_ne hVne).and
      (((hc0.eventually (hWGo.mem_nhds haG)).and
        (hc1.eventually (by dsimp only; rw [e1]; exact hWGo.mem_nhds haG))).and
      ((hc0.eventually (hWLo.mem_nhds haL)).and
        (hc1.eventually (by dsimp only; rw [e1]; exact hWLo.mem_nhds haL))))
  have hlimit : fderiv ℝ L p (V z₀) = V z₀ := by
    have hlim : HL (z₀.1 0, r z₀, V z₀) = V z₀ := by
      obtain ⟨O', hO', hO'o, hzO'⟩ := eventually_nhds_iff.1 hmemW
      by_contra hne
      have hc' : ContinuousAt (fun z : BlowupSpace D 2 => HL (z.1 0, r z, V z) - V z) z₀ :=
        (hHL.continuous.continuousAt.comp (hx0.continuousAt.prodMk
          ((hrs z₀ hVne).continuousAt.prodMk hVs.continuous.continuousAt))).sub
          hVs.continuous.continuousAt
      obtain ⟨z, ⟨hzne, hzO⟩, y, hy, rfl⟩ := mem_closure_iff_nhds.1 hz₀ _
        (inter_mem (hc'.eventually_ne (sub_ne_zero.2 hne)) (hO'o.mem_nhds hzO'))
      obtain ⟨-, -, hW0, hW1⟩ := hO' _ hzO
      obtain ⟨-, hpos', hadd⟩ := himage (ε ∘ y) (hemb.injective.comp hy)
      refine hzne (sub_eq_zero.2 (smul_right_injective (EuclideanSpace ℝ (Fin D)) hpos'.ne' ?_))
      refine (hHLq _ _ _ hW0 hW1).trans ?_
      show L (ε (y 0) + r (blowupMap (ε ∘ y)) • V (blowupMap (ε ∘ y))) - L (ε (y 0)) = _
      rw [show ε (y 0) + _ = ε (y 1) from hadd]
      simp only [hL, comp_apply, hinv]
      rw [← sub_eq_iff_eq_add'.2 hadd.symm]
      rfl
    rwa [← hp, hr₀, hHL0 p _ haL] at hlim
  have hproj : A.proj (ρ p) (W z₀) ≠ 0 := by
    have hρd := (hρ' p hpU).mdifferentiableAt (by simp)
    have hGd : fderiv ℝ G p (V z₀) = derivAt (𝓡 (m + 1)) A.e (ρ p)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) (𝓡 (m + 1)) ρ p (V z₀)) := by
      rw [← mfderiv_eq_fderiv, hG, mfderiv_comp p (A.contMDiff_e.mdifferentiableAt (by simp)) hρd]
      rfl
    have hLd : fderiv ℝ L p (V z₀) = mfderiv (𝓡 (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε (ρ p)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) (𝓡 (m + 1)) ρ p (V z₀)) := by
      rw [← mfderiv_eq_fderiv, hL, mfderiv_comp p (hε.mdifferentiableAt (by simp)) hρd]
      rfl
    have hv : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) (𝓡 (m + 1)) ρ p (V z₀) ≠ 0 := fun h0 => by
      refine hVne (hlimit.symm.trans (hLd.trans ?_))
      rw [h0]
      exact map_zero _
    show A.proj (ρ p) (HG (z₀.1 0, r z₀, V z₀)) ≠ 0
    rw [← hp, hr₀, hHG0 p _ haG, hGd]
    exact fun h0 => hv (A.injective_mfderiv (ρ p)
      (((A.proj_mfderiv (ρ p) _).symm.trans h0).trans (map_zero _).symm))
  have hev : ∀ᶠ z in 𝓝 z₀, (V z ≠ 0 ∧ ((z.1 0, z.1 0) ∈ WG ∧ (z.1 0, z.1 0 + r z • V z) ∈ WG) ∧
      (z.1 0, z.1 0) ∈ WL ∧ (z.1 0, z.1 0 + r z • V z) ∈ WL) ∧ z.1 0 ∈ U ∧ z.1 1 ∈ U ∧
      ρ (z.1 0) ∈ φ.source ∧ A.proj (ρ (z.1 0)) (W z) ≠ 0 ∧
      ‖G (z.1 1) - G (z.1 0)‖ < δ := by
    have hρc : ContinuousAt (fun z : BlowupSpace D 2 => ρ (z.1 0)) z₀ :=
      ((hρ' p hpU).continuousAt).comp (f := fun z : BlowupSpace D 2 => z.1 0) hx0.continuousAt
    have hρp : ρ p = c := by rw [← hc, hinv]
    have h1 : ∀ᶠ z in 𝓝 z₀, ρ (z.1 0) ∈ φ.source :=
      hρc.eventually (extChartAt_source_mem_nhds'
        (by show ρ p ∈ _; rw [hρp]; exact mem_extChartAt_source c))
    have h2 : ∀ᶠ z in 𝓝 z₀, A.proj (ρ (z.1 0)) (W z) ≠ 0 :=
      ((A.contMDiff_proj.continuous.continuousAt.comp hρc).clm_apply
        (hWs z₀ hVne).continuousAt).eventually_ne hproj
    have h3 : ∀ᶠ z in 𝓝 z₀, ‖G (z.1 1) - G (z.1 0)‖ < δ := by
      have hcont : ContinuousAt (fun z : BlowupSpace D 2 => ‖G (z.1 1) - G (z.1 0)‖) z₀ :=
        (((hGs _ (show z₀.1 1 ∈ U by rwa [hp1])).continuousAt.comp
          (f := fun z : BlowupSpace D 2 => z.1 1) hx1.continuousAt).sub
            ((hGs p hpU).continuousAt.comp
              (f := fun z : BlowupSpace D 2 => z.1 0) hx0.continuousAt)).norm
      refine hcont.tendsto.eventually (Iio_mem_nhds ?_)
      show ‖G (z₀.1 1) - G (z₀.1 0)‖ < δ
      rw [hp1, ← hp, sub_self, norm_zero]
      exact hδ
    exact hmemW.and ((hx0.continuousAt.eventually (hU.mem_nhds hpU)).and
      ((hx1.continuousAt.eventually (hU.mem_nhds (show z₀.1 1 ∈ U by rwa [hp1]))).and
        (h1.and (h2.and h3))))
  obtain ⟨O, hO, hOo, hzO⟩ := eventually_nhds_iff.1 hev
  have hRdom : ∀ z ∈ O, R z ∈ A.polarDomain c := fun z hz => by
    obtain ⟨-, -, -, hsrc, hpne, -⟩ := hO z hz
    exact ⟨φ.map_source hsrc, by rwa [φ.left_inv hsrc]⟩
  have hρx : ∀ z ∈ O, ContMDiffAt 𝓘(ℝ, BlowupSpace D 2) (𝓡 (m + 1)) ∞
      (fun z : BlowupSpace D 2 => ρ (z.1 0)) z := fun z hz =>
    (hρ' _ (hO z hz).2.1).comp z (hs 0).contMDiff.contMDiffAt
  have hRs : ∀ z ∈ O, ContDiffAt ℝ ∞ R z := fun z hz => by
    obtain ⟨⟨hVz, -⟩, -, -, hsrc, -⟩ := hO z hz
    refine (hrs z hVz).prodMk (ContDiffAt.prodMk ?_ (hWs z hVz))
    exact ((contMDiffAt_extChartAt' (by rwa [← extChartAt_source (I := 𝓡 (m + 1))])).comp z
      (hρx z hz)).contDiffAt
  refine exists_localExpansion_of_eq_pullback hε hemb.injective hOo hzO
    (ζ := fun z => (-1 : ℝ) • (A.polar c (R z)).compContinuousLinearMap (fderiv ℝ R z)) ?_
    fun q hq hqO => ?_
  · intro z hz
    have h1 : ContDiffAt ℝ ∞ (fun z => A.polar c (R z)) z :=
      ((A.contDiffOn_polar c).contDiffAt ((isOpen_polarDomain A c).mem_nhds (hRdom z hz))).comp z
        (hRs z hz)
    exact ((Manifold.contDiff_alternating_compContinuousLinearMap.contDiffAt.comp z
      (h1.prodMk ((hRs z hz).fderiv_right (m := ∞) (by simp)))).const_smul (-1 : ℝ)
      ).contDiffWithinAt
  · obtain ⟨-, -, -, hsrc, -, hsmall⟩ := hO _ hqO
    obtain ⟨-, hrpos, -⟩ := himage (ε ∘ ![q.1, q.2]) (hqinj q hq)
    set F : BlowupSpace D 2 → N × EuclideanSpace ℝ (Fin K) :=
      fun z => (ρ (z.1 0), (R z).1 • (R z).2.2) with hF
    have hpol := pullback_angular_eq_polar A (R := R) (f := fun z : BlowupSpace D 2 => ρ (z.1 0))
      (z := pairBlowup ε q) (c := c)
      ((hOo.eventually_mem hqO).mono fun z hz => ⟨(hO z hz).2.2.2.1, rfl⟩)
      ((hρx _ hqO).mdifferentiableAt (by simp)) ((hRs _ hqO).differentiableAt (by simp))
      (hRdom _ hqO) hrpos
    have hFd : MDifferentiableAt 𝓘(ℝ, BlowupSpace D 2)
        ((𝓡 (m + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin K))) F (pairBlowup ε q) :=
      ((hρx _ hqO).mdifferentiableAt (by simp)).prodMk (mdifferentiableAt_iff_differentiableAt.2
        ((((hRs _ hqO).differentiableAt (by simp)).fst).smul
          ((hRs _ hqO).differentiableAt (by simp)).snd.snd))
    have heq : F ∘ pairBlowup ε =ᶠ[𝓝 q] basedDifference A.e := by
      filter_upwards [(hgd q hq).continuousAt.eventually (hOo.mem_nhds hqO),
        (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hq] with q' hq'O hq'
      obtain ⟨⟨-, ⟨hW0, hW1⟩, -⟩, -⟩ := hO _ hq'O
      have hadd : ε q'.1 + r (pairBlowup ε q') • V (pairBlowup ε q') = ε q'.2 :=
        (himage (ε ∘ ![q'.1, q'.2]) (hqinj q' hq')).2.2
      refine Prod.ext (hinv q'.1) ((hHGq _ _ _ hW0 hW1).trans ?_)
      show G (ε q'.1 + r (pairBlowup ε q') • V (pairBlowup ε q')) - G (ε q'.1) = _
      rw [hadd]
      simp only [hG, comp_apply, hinv]
      rfl
    have hd : ‖A.e q.2 - A.e q.1‖ < δ := by
      simpa only [(hgmem q).1, (hgmem q).2, hG, comp_apply, hinv] using hsmall
    rw [hnear q hd]
    refine ContinuousAlternatingMap.ext fun v => ?_
    show (-1 : ℝ) * _ = (-1 : ℝ) * _
    refine congrArg ((-1 : ℝ) * ·) ?_
    have hcomp := Manifold.BoundaryKernel.pullback_comp_apply hFd (hgd q hq) A.angular
    rw [hpol]
    refine Eq.trans ?_ (DFunLike.congr_fun hcomp v)
    refine Eq.trans ?_ (Manifold.pullback_apply _ _ _ v).symm
    rw [heq.mfderiv_eq, heq.self_of_nhds]
    rfl

end Corners

section Parametrix

variable [IsManifold (𝓡 (m + 1)) ∞ N] [T2Space N] [CompactSpace N]

/-- **The parametrix.** -/
theorem exists_parametrixKernel (oN : Manifold.Orientation (𝓡 (m + 1)) N) :
    ∃ (η : (x : N × N) → TangentSpace ((𝓡 (m + 1)).prod (𝓡 (m + 1))) x [⋀^Fin m]→L[ℝ] ℝ)
      (D : (x : N × N) → TangentSpace ((𝓡 (m + 1)).prod (𝓡 (m + 1))) x [⋀^Fin (m + 1)]→L[ℝ] ℝ),
      IsLogForm (pairReading η) ∧
      Manifold.IsSmoothForm ((𝓡 (m + 1)).prod (𝓡 (m + 1))) D ∧
      Manifold.extDeriv ((𝓡 (m + 1)).prod (𝓡 (m + 1))) D = 0 ∧
      (∀ x : N × N, x.1 ≠ x.2 →
        Manifold.extDeriv ((𝓡 (m + 1)).prod (𝓡 (m + 1))) η x = D x) ∧
      ∀ y, Manifold.integral (𝓡 (m + 1)) oN (fun z =>
        (D (y, z)).compContinuousLinearMap
          (show EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
              TangentSpace ((𝓡 (m + 1)).prod (𝓡 (m + 1))) (y, z) from
            ContinuousLinearMap.inr ℝ _ _)) ≠ 0 := by
  classical
  obtain ⟨K, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 (m + 1)) (M := N)
  -- the radius does not depend on the bump
  let bump : ∀ ε : ℝ, 0 < ε → Data (𝓡 (m + 1)) N K := fun ε hε =>
    let f : ContDiffBump (0 : EuclideanSpace ℝ (Fin K)) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
    { e := e
      s := 0
      contMDiff_e := he
      contMDiff_s := contMDiff_const
      injective_mfderiv := hde
      orientation := oN
      g := f.normed volume
      contDiff_g := f.contDiff_normed
      ε := ε
      support_g := fun x hx => by
        have h : x ∈ support (f.normed volume) := hx
        rw [f.support_normed_eq, mem_ball_zero_iff] at h
        exact h.le
      integral_g := f.integral_normed }
  obtain ⟨δ, hδ, hrad⟩ := exists_radius (bump 1 one_pos) hemb.injective
  set d : N × N → EuclideanSpace ℝ (Fin K) := fun q => e q.2 - e q.1 with hd
  have hdc : Continuous d :=
    (he.continuous.comp continuous_snd).sub (he.continuous.comp continuous_fst)
  obtain ⟨ε, hε, hεle⟩ := ((isClosed_Icc.preimage hdc.norm).isCompact
      (s := (fun q => ‖d q‖) ⁻¹' Icc (δ / 2) δ)).exists_forall_le'
    (f := fun q : N × N => ‖(bump 1 one_pos).proj q.1 (d q)‖)
    (((bump 1 one_pos).contMDiff_proj.continuous.comp continuous_fst).clm_apply
      hdc).norm.continuousOn (a := 0) fun q hq => norm_pos_iff.2 ((hrad q hq.2).1 fun h => by
      have h0 : ‖d q‖ = 0 := by simp [hd, h]
      linarith [hq.1])
  set A := bump (ε / 2) (half_pos hε) with hA
  have hAd : ∀ q : N × N, ‖d q‖ ≤ δ → (q.1 ≠ q.2 → A.proj q.1 (d q) ≠ 0) ∧
      0 < A.chartSign q.1 * A.chartSign q.2 *
        LinearMap.det ((AngularForm.leftInv (derivAt (𝓡 (m + 1)) A.e q.1)).comp
          (derivAt (𝓡 (m + 1)) A.e q.2)).toLinearMap := hrad
  set II := (𝓡 (m + 1)).prod (𝓡 (m + 1))
  set J := (𝓡 (m + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin K))
  set Ψ := Manifold.pullback II J (basedDifference A.e) A.angular with hΨ
  set T := Manifold.pullback II J (basedDifference A.e) A.thom with hT
  set η : (x : N × N) → TangentSpace II x [⋀^Fin m]→L[ℝ] ℝ :=
    fun q => if ‖d q‖ < δ then (-1 : ℝ) • Ψ q else 0 with hη
  set D : (x : N × N) → TangentSpace II x [⋀^Fin (m + 1)]→L[ℝ] ℝ :=
    fun q => if ‖d q‖ < δ then T q else 0 with hD
  set O₁ : Set (N × N) := {q | ‖d q‖ < δ}
  set O₂ : Set (N × N) := {q | δ / 2 < ‖d q‖}
  have hO₁ : IsOpen O₁ := isOpen_lt hdc.norm continuous_const
  have hO₂ : IsOpen O₂ := isOpen_lt continuous_const hdc.norm
  have hcover : ∀ q, q ∈ O₁ ∨ q ∈ O₂ := fun q => (lt_or_ge ‖d q‖ δ).imp_right fun h =>
    lt_of_lt_of_le (half_lt_self hδ) h
  have hfar : ∀ q ∈ O₂, q ∈ O₁ → Ψ q = 0 ∧ T q = 0 := fun q hq hq' => by
    have hlow : ε ≤ ‖A.proj q.1 (d q)‖ := hεle q ⟨le_of_lt hq, le_of_lt hq'⟩
    have hnot : ∀ ρ : ℝ, 1 ≤ ρ →
        ¬‖ρ • A.proj q.1 (d q) - A.proj q.1 (A.s q.1)‖ ≤ A.ε := fun ρ hρ h => by
      rw [show A.s q.1 = 0 from rfl, map_zero, sub_zero, norm_smul,
        Real.norm_of_nonneg (le_trans zero_le_one hρ), show A.ε = ε / 2 from rfl] at h
      nlinarith
    have ha : A.angular (q.1, d q) = 0 := by
      by_contra h
      obtain ⟨ρ, hρ, hle⟩ := A.angular_ne_zero h
      exact hnot ρ hρ hle
    have ht : A.thom (q.1, d q) = 0 := by
      by_contra h
      exact hnot 1 le_rfl (by rw [one_smul]; exact A.thom_ne_zero h)
    constructor
    · rw [hΨ, Manifold.BoundaryKernel.pullback_eq_zero_apply]
      exact ha
    · rw [hT, Manifold.BoundaryKernel.pullback_eq_zero_apply]
      exact ht
  have hη₂ : ∀ q ∈ O₂, η q = 0 := fun q hq => by
    by_cases h : ‖d q‖ < δ
    · rw [hη]
      simp only [h, if_true, (hfar q hq h).1, smul_zero]
    · simp [hη, h]
  have hD₂ : ∀ q ∈ O₂, D q = 0 := fun q hq => by
    by_cases h : ‖d q‖ < δ
    · rw [hD]
      simp only [h, if_true, (hfar q hq h).2]
    · simp [hD, h]
  have hη₁ : ∀ q ∈ O₁, η q = ((-1 : ℝ) • Ψ) q := fun q hq => if_pos hq
  have hD₁ : ∀ q ∈ O₁, D q = T q := fun q hq => if_pos hq
  have hTs : Manifold.IsSmoothForm II T :=
    A.isSmoothForm_thom.pullback (contMDiff_basedDifference A)
  have hTd : Manifold.extDeriv II T = 0 := by
    rw [hT, Manifold.extDeriv_pullback A.isSmoothForm_thom (contMDiff_basedDifference A),
      A.extDeriv_thom, Manifold.pullback_zero]
  have hne : IsOpen {q : N × N | q.1 ≠ q.2} := isOpen_ne_fun continuous_fst continuous_snd
  have hΨs : Manifold.IsSmoothFormOn II (O₁ ∩ {q | q.1 ≠ q.2}) Ψ :=
    Manifold.IsSmoothFormOn.pullback (W := A.domain) (fun q hq => A.contDiffWithinAt_angular hq)
      (hO₁.inter hne) (fun q _ => contMDiff_basedDifference A q)
      fun q hq => (hAd q (le_of_lt hq.1)).1 hq.2
  have hηs : Manifold.IsSmoothFormOn II {q : N × N | q.1 ≠ q.2} η := fun q hq =>
    (hcover q).elim
      (fun h => (hΨs.smul (-1)).congr (hO₁.inter hne) (fun q' h' => hη₁ q' h'.1) q ⟨h, hq⟩)
      (fun h => Manifold.isSmoothFormOn_zero.congr hO₂ hη₂ q h)
  have hDs : Manifold.IsSmoothForm II D := Manifold.IsSmoothFormOn.isSmoothForm fun q _ =>
    (hcover q).elim
      (fun h => (hTs.isSmoothFormOn O₁).congr hO₁ hD₁ q h)
      (fun h => Manifold.isSmoothFormOn_zero.congr hO₂ hD₂ q h)
  have hlog : (formTerm (pairReading η)).HasLogarithmicCorners :=
    hasLogarithmicCorners_of_angular A hηs hδ fun q hq => hη₁ q hq
  refine ⟨η, D, ⟨isSmooth_of_hasLogarithmicCorners hlog, hlog⟩, hDs, funext fun q => ?_,
    fun q hq => ?_, fun y => integral_slice_thom_ne_zero A rfl
      (fun x => ContDiffBump.nonneg_normed _ _) ?_ hDs (fun q => ?_) (fun y => hD₁ _ ?_) y⟩
  · rcases hcover q with h | h
    · rw [Manifold.extDeriv_congr_of_eqOn hO₁ hD₁ h, hTd]
    · rw [Manifold.extDeriv_congr_of_eqOn (η' := 0) hO₂ hD₂ h]
      exact Manifold.LocalCohomology.extDeriv_zero_apply q
  · rcases hcover q with h | h
    · have hdom : A.proj q.1 (d q) ≠ 0 := (hAd q (le_of_lt h)).1 hq
      rw [Manifold.extDeriv_congr_of_eqOn hO₁ hη₁ h, Manifold.extDeriv_smul, Pi.smul_apply,
        hD₁ q h, hΨ, Manifold.extDeriv_pullback_apply
          (Eventually.of_forall fun q' => contMDiff_basedDifference A q')
          ((A.contDiffWithinAt_angular (q := basedDifference A.e q) hdom).differentiableWithinAt
            (by simp))]
      refine ContinuousAlternatingMap.ext fun v => ?_
      show (-1 : ℝ) * Manifold.extDeriv _ A.angular (basedDifference A.e q)
          (fun i => mfderiv II J (basedDifference A.e) q (v i)) =
        A.thom (basedDifference A.e q) fun i => mfderiv II J (basedDifference A.e) q (v i)
      rw [A.extDeriv_angular (q := basedDifference A.e q) hdom]
      show (-1 : ℝ) * -(A.thom (basedDifference A.e q) _) = _
      ring
    · rw [hD₂ q h, Manifold.extDeriv_congr_of_eqOn (η' := 0) hO₂ hη₂ h]
      exact Manifold.LocalCohomology.extDeriv_zero_apply q
  · have h : (0 : EuclideanSpace ℝ (Fin K)) ∈ support (A.g) := by
      show (0 : EuclideanSpace ℝ (Fin K)) ∈ support (ContDiffBump.normed _ volume)
      rw [ContDiffBump.support_normed_eq]
      exact Metric.mem_ball_self (half_pos hε)
    exact h
  · by_cases h : ‖d q‖ < δ
    · exact Or.inr ⟨hD₁ q h, (hAd q h.le).2⟩
    · exact Or.inl (if_neg h)
  · show ‖d (y, y)‖ < δ
    simp [hd, hδ]

end Parametrix

end QuantisationTheory.BVBFV.RegularPrimitive

end
