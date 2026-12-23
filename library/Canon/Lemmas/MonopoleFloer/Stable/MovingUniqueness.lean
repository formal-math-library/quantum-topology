/-
Monopoles near a non-degenerate one are unique when the metric moves.
-/
import Canon.Lemmas.MonopoleFloer.Levels.TimeDerivative
import Canon.Lemmas.MonopoleFloer.Levels.TransferLimits
import Canon.Lemmas.MonopoleFloer.Push.GlobalGauge
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.PairJets
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.CoclosedEstimate
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.OrbitEstimate
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Suitable
import Canon.Lemmas.SeibergWitten.FrameForm
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.FrameTransport.Family

/-!
# Monopoles near a non-degenerate one, for a path of metrics

In the variables of one frame the equations for the frames of a path of data are a smooth family of
polynomials on the configurations of class `L²_1`.  At a non-degenerate monopole their derivative
bounds the variations in the global gauge.  So the stationary pairs near it at near times are unique
up to gauge transformations.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.eventually_exists_gaugeField_eq`
-/

open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology
open Filter Set Manifold MeasureTheory MonopoleFloer SeibergWitten SeibergWitten.FlowAsymptotics

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A family of maps is injective near a point, for near parameters, on the differences which its
derivative bounds. -/
theorem exists_eq_of_hasStrictFDerivAt {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {V : ℝ × X → Z} {D : ℝ × X →L[ℝ] Z} {t : ℝ} {c : X}
    (hV : HasStrictFDerivAt V D (t, c)) {C : ℝ} (hC : 0 ≤ C) :
    ∃ r > 0, ∀ s, |s - t| < r → ∀ y z, ‖y - c‖ < r → ‖z - c‖ < r → V (s, y) = V (s, z) →
      ‖y - z‖ ≤ C * ‖D (0, y - z)‖ → y = z := by
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1
    (hV.isLittleO.def (c := 1 / (2 * (C + 1))) (by positivity))
  refine ⟨r, hr, fun s hs y z hy hz hyz h => ?_⟩
  have h1 := hr' (y := ((s, y), (s, z))) (max_lt (max_lt ((Real.dist_eq _ _).trans_lt hs)
    ((dist_eq_norm _ _).trans_lt hy)) (max_lt ((Real.dist_eq _ _).trans_lt hs)
      ((dist_eq_norm _ _).trans_lt hz)))
  have h2 : ‖((0 : ℝ), y - z)‖ = ‖y - z‖ := by simp
  rw [hyz, sub_self, zero_sub, norm_neg, Prod.mk_sub_mk, sub_self, h2] at h1
  have h3 : C * (1 / (2 * (C + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  refine sub_eq_zero.1 (norm_le_zero_iff.1 ?_)
  linarith [mul_le_mul_of_nonneg_left h1 hC, mul_le_mul_of_nonneg_right h3 (norm_nonneg (y - z))]

section Frames

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The jet of a pair in another frame. -/
theorem doubledJet_mulVec {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (y : Y) :
    doubledJet e' (fun y => frameMatrix he e' y *ᵥ x.1 y, x.2) y =
      transportJet he e' y (doubledJet e x y) := by
  have h1 : IsSmoothField ((fun y => frameMatrix he e' y *ᵥ x.1 y, x.2) : MonopoleFloer.Field Y) :=
    ⟨contMDiff_mulVec he he' hx.1, hx.2⟩
  rw [doubledJet_eq hx, doubledJet_eq h1]
  refine Prod.ext rfl (funext fun i => Prod.ext ?_ (funext fun j => ?_))
  · simp only [transportJet, frameDeriv_eq_sum_frameMatrix_smul he e' i x.2 y, Finset.smul_sum,
      smul_comm (2 : ℝ)]
  · exact frameDeriv_mulVec he he' hx.1 i j y

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

/-- The linearised equations at a non-degenerate monopole bound the differences of pairs in its
global gauge, for a constant perturbation. -/
theorem exists_norm_pairJet_sub_le {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) (hu0 : ∀ x, u x ≠ 0)
    {c x : MonopoleFloer.Field Y} (hq : IsTame he u fun _ => c)
    (hx : IsMonopole he u (fun _ => c) x)
    (hN : MonopoleFloer.IsNondegenerate he u (fun _ => c) (blowUp e x))
    {D : Configuration he →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hD : ∀ h, ⇑(D h) =ᵐ[frameVolume e] fun p => tripleToPair (linearizationSymbol he u p
      (doubledPair x p).1 (doubledPair x p).2 (pairJetToTriple (h.1 p)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y z (hy : IsSmoothField y) (hz : IsSmoothField z),
      (orbitAdjoint he u 0 (y.1 - x.1, 0) = 0 ∧
        ∫ p, ⟪spinorSMul (direction he u p) Complex.I (x.2 p), y.2 p⟫ ∂frameVolume e = 0) →
      (orbitAdjoint he u 0 (z.1 - x.1, 0) = 0 ∧
        ∫ p, ⟪spinorSMul (direction he u p) Complex.I (x.2 p), z.2 p⟫ ∂frameVolume e = 0) →
      ‖pairJet he hy - pairJet he hz‖ ≤ C * ‖D (pairJet he hy - pairJet he hz)‖ := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨π, hπ⟩ := exists_phaseFunctional (he := he) hn hx.smooth
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_linearization (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
    ⟨hu, hu0⟩ (contMDiff_doubledPair hx.smooth) (π := π) hD fun w hw hwc hDw hπw => by
      obtain ⟨k, hk, rfl⟩ := exists_eq_doubledPair hw
      change D (pairJet he hk) = 0 at hDw
      change π (pairJet he hk) = 0 at hπw
      change pairJet he hk ∈ coclosedSlice he at hwc
      rw [hπ, integral_inner_pairJet] at hπw
      rw [hx.isInjectiveAt hn hq hN k hk ?_ ?_ (by linarith), doubledPair_zero]
      · have := isOpenPosMeasure_frameVolume he
        refine doubledPair_injective ((((contMDiff_doubledPair (isSmoothField_fieldDerivative
          (isSmoothMap_gradient hn hq.isSmoothMap) hx.smooth hk)).continuous.ae_eq_iff_eq
            (frameVolume e) continuous_const).1 ?_).trans doubledPair_zero.symm)
        filter_upwards [hD (pairJet he hk), coeFn_pairJet (he := he) hk,
          Lp.eq_zero_iff_ae_eq_zero.1 hDw] with p h1 h2 h3
        rw [h3, h2] at h1
        have h4 : fieldDerivative (gradient he u fun _ => c) ![k] x =
            fieldDerivative (gradient he u (exactPerturbation he 0)) ![k] x := by
          simp [fieldDerivative, gradient_eq_add he u (fun _ => c),
            gradient_eq_add he u (exactPerturbation he 0), exactPerturbation]
        rw [h4]
        exact neg_eq_zero.1 ((linearizationSymbol_doubledJet hx.smooth hk p).symm.trans h1.symm)
      · filter_upwards [hwc, coeFn_pairJet (he := he) hk] with p h1 h2
        rwa [h2, doubledJet_eq hk] at h1
  have h1 {y : MonopoleFloer.Field Y} (hy : IsSmoothField y)
      (h : orbitAdjoint he u 0 (y.1 - x.1, 0) = 0) :
      pairJet he hy - pairJet he hx.smooth ∈ coclosedSlice he := by
    rw [pairJet_sub]
    refine (pairJet_mem_coclosedSlice (u := u) (isSmoothField_sub hy hx.smooth)).2 (.trans ?_ h)
    exact funext fun p => by simp only [MonopoleFloer.orbitAdjoint_zero, Prod.fst_sub]
  refine ⟨C, hC0, fun y z hy hz h2 h3 => hC _ ?_ ?_⟩
  · rw [← sub_sub_sub_cancel_right _ _ (pairJet he hx.smooth)]
    exact sub_mem (h1 hy h2.1) (h1 hz h3.1)
  · rw [map_sub, hπ, hπ, integral_inner_pairJet, integral_inner_pairJet, h2.2, h3.2, sub_self]

variable {f : ℝ → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (hf : ∀ s, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f s) univ)
  {u : ℝ → (x : Y) → TangentSpace (𝓡 3) x} {t : ℝ}
  (hdet : ∀ s y, 0 < (frameMatrix (hf t) (f s) y).det)
  (hA : ∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
    fun p : ℝ × Y => frameMatrix (hf t) (f p.1) p.2 i j)
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    fun x => (⟨x, u t x⟩ : TangentBundle (𝓡 3) Y)) (hu0 : ∀ x, u t x ≠ 0)
  (hdir : ∀ s, direction (hf s) (u s) = direction (hf t) (u t)) {b : ℝ → Y → Fin 3 → ℝ}
  {x : MonopoleFloer.Field Y}

include hdet hA hu hu0 hdir

omit [ConnectedSpace Y] in
/-- The equations of a path of frames in the variables of one frame, without their constant part. -/
theorem exists_contDiff_equations :
    ∃ V : ℝ × Configuration (hf t) → Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume (f t)),
      ContDiff ℝ ∞ V ∧ ∀ s c (η : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 2]→L[ℝ] ℝ),
        ∀ᵐ p ∂frameVolume (f t), V (s, c) p + seibergWittenAt (hf t) (u t) η p 0 =
          (frameRatio (hf t) (f s) p • (seibergWittenAt (hf s) (u s) η p
              (transportJet (hf t) (f s) p (c.1 p))).1,
            fun l => frameRatio (hf t) (f s) p * ∑ k, frameMatrix (hf t) (f s) p k l *
              (seibergWittenAt (hf s) (u s) η p (transportJet (hf t) (f s) p (c.1 p))).2 k) := by
  obtain ⟨L, Q, ⟨hL, hQ⟩, hLe, hQe, -⟩ := exists_monopoleFamily (hf t) hf
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) (hdet · ·) hA hu hu0 hdir
  refine ⟨fun p => L p.1 p.2 + Q p.1 p.2 p.2, ContDiff.add ?_ ?_, fun s c η => ?_⟩
  · exact (hL.comp contDiff_fst).clm_apply contDiff_snd
  · exact hQ.comp (f := fun p : ℝ × Configuration (hf t) => (p.1, p.2, p.2))
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_snd))
  · have h1 := hLe s c
    have h2 := hQe s c c
    have h3 := Lp.coeFn_add (L s c) (Q s c c)
    filter_upwards [h1, h2, h3] with p h1 h2 h3
    refine Eq.trans ?_
      (transported_seibergWittenAt (hf t) (hf s) (hdir s) η p (hdet s p) (c.1 p)).symm
    rw [add_assoc, ← h1, ← h2, add_comm]
    exact congrArg _ h3

/-- **Stationary pairs at near times agree** if they are in the global gauge of a non-degenerate
monopole and near it. -/
theorem exists_eq_of_coclosed (hq : IsTame (hf t) (u t) fun _ => (b t, 0))
    (hx : IsMonopole (hf t) (u t) (fun _ => (b t, 0)) x)
    (hN : MonopoleFloer.IsNondegenerate (hf t) (u t) (fun _ => (b t, 0)) (blowUp (f t) x)) :
    ∃ r > 0, ∀ s, |s - t| < r → ∀ y z, IsSmoothField y → IsSmoothField z →
      fieldNorm (f t) 1 (y - x) < r → fieldNorm (f t) 1 (z - x) < r →
      gradient (hf s) (u s) (fun _ => (b s, 0))
        (fun p => frameMatrix (hf t) (f s) p *ᵥ y.1 p, y.2) = 0 →
      gradient (hf s) (u s) (fun _ => (b s, 0))
        (fun p => frameMatrix (hf t) (f s) p *ᵥ z.1 p, z.2) = 0 →
      (orbitAdjoint (hf t) (u t) 0 (y.1 - x.1, 0) = 0 ∧ ∫ p, ⟪spinorSMul
        (direction (hf t) (u t) p) Complex.I (x.2 p), y.2 p⟫ ∂frameVolume (f t) = 0) →
      (orbitAdjoint (hf t) (u t) 0 (z.1 - x.1, 0) = 0 ∧ ∫ p, ⟪spinorSMul
        (direction (hf t) (u t) p) Complex.I (x.2 p), z.2 p⟫ ∂frameVolume (f t) = 0) →
      y = z := by
  have hE := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)
  obtain ⟨V, hV, hVe⟩ := exists_contDiff_equations hf hdet hA hu hu0 hdir
  obtain ⟨Q, D, -, hDe, hF⟩ := exists_monopoleMap hE (hf t) hu hu0
  obtain ⟨F, hF0, hFd, -⟩ := hF 0 MemLp.zero'
  set c := pairJet (hf t) hx.smooth
  have hVF (h : Configuration (hf t)) : V (t, h) = F h - F 0 := by
    refine Lp.ext ?_
    filter_upwards [hVe t h 0, (hF0 h).1, (hF0 0).1, Lp.coeFn_sub (F h) (F 0),
      Lp.coeFn_zero ((ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) 2
        (frameVolume (f t))] with p h2 h3 h4 h5 h6
    rw [h5, Pi.sub_apply, h3, h4, show (0 : Configuration (hf t)).1 p = 0 from h6]
    refine eq_sub_of_add_eq (h2.trans ?_)
    simp [frameRatio, frameMatrix_self (hf t) p, Matrix.one_apply, transportJet_self]
  have hD (h : Configuration (hf t)) : fderiv ℝ V (t, c) (0, h) = D c h :=
    DFunLike.congr_fun (((hV.differentiable (by simp) (t, c)).hasFDerivAt.comp c
      (hasFDerivAt_prodMk_right t c)).unique (((hFd c).1.sub_const (F 0)).congr_of_eventuallyEq
        (.of_forall hVF))) h
  obtain ⟨C, hC0, hC⟩ := exists_norm_pairJet_sub_le hu hu0 hq hx hN (D := D c) fun h => by
    filter_upwards [hDe c h, coeFn_pairJet (he := hf t) hx.smooth] with p h1 h2
    rw [h1, h2]
    rfl
  have hVs {s : ℝ} {y : MonopoleFloer.Field Y} (hy : IsSmoothField y)
      (h : gradient (hf s) (u s) (fun _ => (b s, 0))
        (fun p => frameMatrix (hf t) (f s) p *ᵥ y.1 p, y.2) = 0) :
      ∀ᵐ p ∂frameVolume (f t), V (s, pairJet (hf t) hy) p =
        -seibergWittenAt (hf t) (u t) (frameTwoForm (hf s) (b s)) p 0 := by
    have h0 : IsSmoothField ((fun p => frameMatrix (hf t) (f s) p *ᵥ y.1 p, y.2) :
      MonopoleFloer.Field Y) := ⟨contMDiff_mulVec (hf t) (hf s) hy.1, hy.2⟩
    filter_upwards [hVe s (pairJet (hf t) hy) (frameTwoForm (hf s) (b s)),
      coeFn_pairJet (he := hf t) hy] with p h1 h2
    refine eq_neg_of_add_eq_zero_left (h1.trans ?_)
    rw [h2, ← doubledJet_mulVec (hf t) (hf s) hy, seibergWittenAt_frameTwoForm (b s) h0 p, h,
      doubledPair_zero]
    simp
    rfl
  obtain ⟨r, hr, hr'⟩ := exists_eq_of_hasStrictFDerivAt
    ((hV.contDiffAt (x := (t, c))).hasStrictFDerivAt (by simp)) hC0
  refine ⟨r / 2, half_pos hr, fun s hst y z hy hz hyx hzx hy0 hz0 hyf hzf => ?_⟩
  have h2 {w : MonopoleFloer.Field Y} (hw : IsSmoothField w)
      (h : fieldNorm (f t) 1 (w - x) < r / 2) : ‖pairJet (hf t) hw - c‖ < r := by
    rw [pairJet_sub hw hx.smooth]
    exact (norm_pairJet_le _).trans_lt (by linarith)
  have h3 : V (s, pairJet (hf t) hy) = V (s, pairJet (hf t) hz) := by
    refine Lp.ext ?_
    filter_upwards [hVs hy hy0, hVs hz hz0] with p h1 h2
    rw [h1, h2]
  have h4 := hr' s (by linarith) _ _ (h2 hy hyx) (h2 hz hzx) h3
    ((hC y z hy hz hyf hzf).trans_eq (by rw [hD]))
  have := isOpenPosMeasure_frameVolume (hf t)
  refine doubledPair_injective (((contMDiff_doubledPair hy).continuous.ae_eq_iff_eq
    (frameVolume (f t)) (contMDiff_doubledPair hz).continuous).1 ?_)
  filter_upwards [coeFn_pairJet (he := hf t) hy, coeFn_pairJet (he := hf t) hz] with p h5 h6
  exact congrArg Prod.fst (h5.symm.trans ((congrArg (fun h => h.1 p) h4).trans h6))

end Frames

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y) {t₀ : ℝ}
  {x : MonopoleFloer.Field Y}
  (hx : IsMonopole (P.datum t₀).isLocalFrameOn (P.datum t₀).field (P.datum t₀).perturbation x ∧
    MonopoleFloer.IsNondegenerate (P.datum t₀).isLocalFrameOn (P.datum t₀).field
      (P.datum t₀).perturbation (blowUp (P.datum t₀).frame x)) {t : ℕ → ℝ}
  (ht : Tendsto t atTop (𝓝 t₀))

include hx ht

/-- Stationary pairs at near times have gauge transforms in the global gauge of a monopole. -/
private theorem exists_gaugeField_transfer [MeasurableSpace Y] [BorelSpace Y]
    {y : ℕ → MonopoleFloer.Field Y}
    (hy : ∀ n, IsStationary (P.isLocalFrameOn (t n)) (P.datum (t n)).field
      (P.datum (t n)).perturbation (y n))
    (hyx : ∀ k, Tendsto (fun n => fieldNorm (P.frame 0) k (y n - x)) atTop (𝓝 0)) :
    ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧ ∃ w : ℕ → MonopoleFloer.Field Y,
      (∀ n, P.transfer t₀ (t n) (w n) =
        gaugeField (P.isLocalFrameOn (t n)) (P.datum (t n)).field (g n) (y n)) ∧
      (∀ n, IsSmoothField (w n)) ∧
      Tendsto (fun n => fieldNorm (P.frame t₀) 1 (w n - x)) atTop (𝓝 0) ∧
      ∀ n, orbitAdjoint (P.isLocalFrameOn t₀) (P.datum t₀).field 0 ((w n).1 - x.1, 0) = 0 ∧
        ∫ p, ⟪spinorSMul (SeibergWitten.direction (P.isLocalFrameOn t₀)
          (P.datum t₀).field p) Complex.I (x.2 p), (w n).2 p⟫ ∂frameVolume (P.frame t₀) = 0 := by
  have hu := (P.datum t₀).contMDiff_field
  have hu0 := (P.datum t₀).field_ne_zero
  have hY (n : ℕ) : IsSmoothField (P.transfer (t n) t₀ (y n)) :=
    isSmoothField_transfer (hy n).smooth
  have h1 (k : ℕ) : Tendsto (fun n => fieldNorm (P.frame t₀) k
      (P.transfer (t n) t₀ (y n) - x)) atTop (𝓝 0) := by
    have h := P.tendsto_fieldNorm_transfer (P.isLocalFrameOn t₀) ht (tendsto_const_nhds (x := t₀))
      (fun n => (hy n).smooth) hx.1.smooth (tendsto_fieldNorm_of_frame (P.isLocalFrameOn 0)
        (P.isLocalFrameOn t₀) (fun n => (hy n).smooth) hx.1.smooth hyx) k
    rwa [transfer_self] at h
  obtain ⟨g, hg, hg1, hg2⟩ := exists_gaugeField_fixed (he := P.isLocalFrameOn t₀) hu hu0 hx.1.smooth
    le_rfl hY (h1 2) (integral_norm_sq_pos (P.isLocalFrameOn t₀) hx.1.smooth.2.continuous
      hx.1.spinor_ne_zero)
  refine ⟨g, hg, _, fun n => ?_, fun n => isSmoothField_gaugeField
    (SeibergWitten.contMDiff_direction _ _ hu hu0) (hg n) (hY n),
      squeeze_zero (fun n => Real.sqrt_nonneg _) (fun n => fieldNorm_mono one_le_two _) hg1, hg2⟩
  refine (transfer_gaugeField (P := P) (g n)).trans ?_
  rw [transfer_transfer, transfer_self]

/-- **Monopoles near a non-degenerate one** at near times are unique up to gauge transformations. -/
theorem eventually_exists_gaugeField_eq {y z : ℕ → MonopoleFloer.Field Y}
    (hy : ∀ n, IsStationary (P.isLocalFrameOn (t n)) (P.datum (t n)).field
      (P.datum (t n)).perturbation (y n))
    (hz : ∀ n, IsStationary (P.isLocalFrameOn (t n)) (P.datum (t n)).field
      (P.datum (t n)).perturbation (z n))
    (hyx : ∀ k, Tendsto (fun n => fieldNorm (P.datum 0).frame k (y n - x)) atTop (𝓝 0))
    (hzx : ∀ k, Tendsto (fun n => fieldNorm (P.datum 0).frame k (z n - x)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∃ g ∈ gaugeGroup Y,
      gaugeField (P.isLocalFrameOn (t n)) (P.datum (t n)).field g (y n) = z n := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have hyx' (k : ℕ) : Tendsto (fun n => fieldNorm (P.frame 0) k (y n - x)) atTop (𝓝 0) := hyx k
  have hzx' (k : ℕ) : Tendsto (fun n => fieldNorm (P.frame 0) k (z n - x)) atTop (𝓝 0) := hzx k
  obtain ⟨g, hg, v, hgv, hv, hvx, hv0⟩ := P.exists_gaugeField_transfer hx ht hy hyx'
  obtain ⟨g', hg', w, hgw, hw, hwx, hw0⟩ := P.exists_gaugeField_transfer hx ht hz hzx'
  obtain ⟨r, hr, h⟩ := exists_eq_of_coclosed (b := P.form) P.isLocalFrameOn
    (u := fun s => (P.datum s).field) (t := t₀) (P.det_frameMatrix_pos · t₀)
    (P.contMDiff_frameMatrix t₀) (P.datum t₀).contMDiff_field (P.datum t₀).field_ne_zero
    (fun s => funext fun y => (direction_datum s y).trans (direction_datum t₀ y).symm)
    (P.isTame t₀) hx.1 hx.2
  filter_upwards [Metric.tendsto_nhds.1 ht r hr, hvx.eventually_lt_const hr,
    hwx.eventually_lt_const hr] with n h1 h2 h3
  have hn := SeibergWitten.contMDiff_direction (P.isLocalFrameOn (t n)) _
    (P.datum (t n)).contMDiff_field (P.datum (t n)).field_ne_zero
  have h4 := h (t n) h1 (v n) (w n) (hv n) (hw n) h2 h3
    ((congrArg _ (hgv n)).trans ((hy n).gaugeField (P.isTame (t n)) (P.datum (t n)).field_ne_zero hn
      (hg n)).gradient_eq_zero)
    ((congrArg _ (hgw n)).trans ((hz n).gaugeField (P.isTame (t n)) (P.datum (t n)).field_ne_zero hn
      (hg' n)).gradient_eq_zero) (hv0 n) (hw0 n)
  have hg1 := inv_mem_gaugeGroup (hg' n)
  refine ⟨_, mul_mem_gaugeGroup (hg n) hg1, (gaugeField_gaugeField (he := P.isLocalFrameOn (t n))
    (P.datum (t n)).field_ne_zero hg1 (hg n) (y n)).symm.trans ?_⟩
  rw [← hgv n, h4, hgw n]
  exact gaugeField_inv_gaugeField (P.datum (t n)).field_ne_zero (hg' n) (z n)

end DataPath

end FurtherProofs.MonopoleKnot
