/-
The spectral flow between extended Hessians and the Chern-Simons functional.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Gauge
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.ComparableDegree
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.MassFlow
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.TurnedHessian

/-!
# The flow against the functional

Consider pairs of a one-form and a spinor on a closed three-manifold whose curvatures are at most
`r²` and whose spinors are at most `r`.  The spectral flow from the extended Hessian at zero to that
at such a pair is the Chern-Simons functional of its one-form, up to an error which is small if the
pair is close to a vacuum with the spinor `r h`.

## Main result

* `SeibergWitten.FlowAsymptotics.exists_abs_boundedFlow_sub_le_of_mem_gaugeGroup`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed FurtherProofs.MonopoleKnot SpectralFlow
  SpectralFlow.CompactResolvent
open SeibergWitten.VortexLine (massTerm inner_massTerm norm_massTerm_sq sliceSymbol_massTerm)

noncomputable section

namespace SeibergWitten.FlowAsymptotics

/-- The transforms of close operators are close. -/
theorem norm_add_conjOp_sub_le {𝓗 𝓗' : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    [NormedAddCommGroup 𝓗'] [InnerProductSpace ℝ 𝓗'] (U : 𝓗 ≃ₗᵢ[ℝ] 𝓗') (S : 𝓗 →L[ℝ] 𝓗)
    {T Z : 𝓗' →L[ℝ] 𝓗'} {K : ℝ} (h : ‖T - Z‖ ≤ K) :
    ‖S + conjOp U T - (S + conjOp U Z)‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans h) fun v => ?_
  rw [add_sub_add_left_eq_sub, _root_.sub_apply, conjOp_apply, conjOp_apply, ← map_sub,
    LinearIsometryEquiv.norm_map, ← _root_.sub_apply, ← U.norm_map v]
  exact (T - Z).le_of_opNorm_le h _

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} (e : InstantonFloer.Closed.OrientedFrame o)

/-- The square of a sum of five terms. -/
theorem sq_add_sum_add_le (C b : ℝ) (a : Fin 3 → ℝ) :
    (C + ∑ k, a k + b) ^ 2 ≤ 5 * (C ^ 2 + (∑ k, a k ^ 2 + b ^ 2)) := by
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (C - a 0), sq_nonneg (C - a 1), sq_nonneg (C - a 2), sq_nonneg (C - b),
    sq_nonneg (a 0 - a 1), sq_nonneg (a 0 - a 2), sq_nonneg (a 0 - b), sq_nonneg (a 1 - a 2),
    sq_nonneg (a 1 - b), sq_nonneg (a 2 - b)]

/-- The mass one is an isometry. -/
theorem norm_massTerm_one (v : SpinorPair) : ‖massTerm 1 v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_massTerm_sq, norm_one, one_pow, one_mul]

/-- The mass anticommutes with the symbol. -/
theorem massTerm_sliceSymbol (k : Fin 3) (v : SpinorPair) :
    massTerm 1 (sliceSymbol k v) = -sliceSymbol k (massTerm 1 v) := by
  rw [sliceSymbol_massTerm, neg_neg]

/-- The flow from a bounded term to a transform of a zero part, in terms of the difference from the
mass. -/
private theorem exists_abs_boundedFlow_turned_le (K : ℝ) :
    ∃ C : ℝ, ∀ {e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ),
      IsComparable e.isFrame he' K → ∀ r ≥ C, ∀ g : M → ℝ, Continuous g →
        (∀ y, 0 ≤ g y ∧ g y ≤ K * r) → ∀ Z₀ ∈ symmOps (Lp SpinorPair 2 (frameVolume e')),
        (∀ v, ∀ᵐ y ∂frameVolume e', ‖(Z₀ v : M → SpinorPair) y‖ ≤ K * ‖v y‖) →
        ∀ Z ∈ symmOps (Lp SpinorPair 2 (frameVolume e')), ∀ {G G' : M → SpinorPair →L[ℝ] SpinorPair}
          (hG : IsGaugeField (I := 𝓡 3) sliceSymbol G G'),
          (∀ v, ∀ᵐ y ∂frameVolume e',
            ‖((gaugeTerm he' isFrameChange_one hG + conjOp (gaugeIsometry he' hG) Z) v :
              M → SpinorPair) y - r • massTerm 1 (v y)‖ ≤ g y * ‖v y‖) →
          ∀ T ∈ symmOps (Lp SpinorPair 2 (frameVolume e')), ‖T - Z‖ ≤ K →
            |(boundedFlow (SeibergWitten.jetValue he' SpinorPair)
              (diracL he' sliceSymbol _ isFrameChange_one) Z₀ T : ℝ) +
                gaugeFlow he' isFrameChange_one hG| ≤
              C * (1 + r * ∫ y, g y ^ 2 ∂frameVolume e') := by
  obtain ⟨C, hC⟩ := exists_abs_boundedFlow_le_integral isCliffordSystem_sliceSymbol
    (inner_massTerm 1) massTerm_sliceSymbol norm_massTerm_one e.isFrame K
  refine ⟨C, fun {e'} he' hh r hr g hg hg0 Z₀ hZ₀ hZ₀1 Z hZ {G G'} hG h T hT hTZ => ?_⟩
  have hcr := compactResolvent_diracL isCliffordSystem_sliceSymbol he'
    (isFrameChange_one (I := 𝓡 3) (M := M))
  have hs := (intertwines_fieldIsometry isCliffordSystem_sliceSymbol he' isFrameChange_one
    hG).mem_symmOps hcr hcr
  rw [← Int.cast_add, boundedFlow_add_gaugeFlow isCliffordSystem_sliceSymbol hZ₀ hT hG]
  refine hC he' hh r hr g hg hg0 Z₀ hZ₀ hZ₀1 _ (add_mem_symmOps hs (conjOp_mem_symmOps _ hZ)) h _
    (add_mem_symmOps hs (conjOp_mem_symmOps _ hT)) (norm_add_conjOp_sub_le _ _ hTZ)

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The derivatives of a function along comparable frames are bounded. -/
theorem exists_norm_frameDeriv_le_of_isComparable {n : M → ℍ[ℝ]}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n) (K : ℝ) :
    ∃ C ≥ K, ∀ {e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ},
      IsComparable e.isFrame he' K → ∀ y k, ‖frameDeriv e' k n y‖ ≤ C := by
  obtain ⟨N, hN0, hN⟩ := exists_norm_frameDeriv_le e.isFrame hn
  refine ⟨max K (3 * (|K| * N)), le_max_left _ _,
    fun {e' he'} h y k => le_trans ?_ (le_max_right _ _)⟩
  rw [frameDeriv_eq_sum_frameMatrix_smul e.isFrame e' k]
  exact (norm_sum_le_of_le _ fun j _ => (norm_smul _ _).trans_le (mul_le_mul
    ((h.matrix_le y k j).trans (le_abs_self K)) (hN j y) (norm_nonneg _) (abs_nonneg K))).trans_eq
      (by simp)

omit [T2Space M] in
/-- The integral of the square of the difference from a mass. -/
private theorem integral_sq_le_mul {e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) {C V : ℝ}
    (hV : (frameVolume e').real univ ≤ V) {T : Fin 3 → M → ℝ} (hT : ∀ k, Continuous (T k))
    {b : M → ℝ} (hb : Continuous b) : ∫ y, (C + ∑ k, T k y + b y) ^ 2 ∂frameVolume e' ≤
      5 * (C ^ 2 * V + ∫ y, (∑ k, T k y ^ 2 + b y ^ 2) ∂frameVolume e') := by
  have := isFiniteMeasure_frameVolume he'
  have h1 : Integrable (fun y => ∑ k, T k y ^ 2 + b y ^ 2) (frameVolume e') :=
    integrable_frameVolume he' ((continuous_finsetSum _ fun k _ => (hT k).pow 2).add (hb.pow 2))
  refine (integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _)
    (((integrable_const (C ^ 2)).add h1).const_mul 5)
      (ae_of_all _ fun y => sq_add_sum_add_le C (b y) (T · y))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (integrable_const _) h1, integral_const, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hV (sq_nonneg C)]

private theorem mul_le_mul_add_one {r I J A V C : ℝ} (hr : 1 ≤ r) (hI : 0 ≤ I) (hJ0 : 0 ≤ J)
    (hJ : J ≤ 5 * (A ^ 2 * V + I)) :
    C * (1 + r * J) ≤ (|C| * (1 + 5 * (A ^ 2 * |V| + 1)) + 1 + |C|) * (r * (1 + I)) := by
  have hr0 : 0 ≤ r := by linarith
  have h1 : J ≤ 5 * (A ^ 2 * |V| + I) := hJ.trans (by gcongr; exact le_abs_self V)
  have h2 : 1 + r * J ≤ (1 + 5 * (A ^ 2 * |V| + 1)) * (r * (1 + I)) := by
    have h3 := mul_le_mul_of_nonneg_left h1 hr0
    have h4 : 0 ≤ A ^ 2 * |V| * (r * I) := by positivity
    have h5 : 0 ≤ r * I := by positivity
    linarith
  refine (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
    ((mul_le_mul_of_nonneg_left h2 (abs_nonneg C)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C]) (by positivity)

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The difference from a mass is at most the mass. -/
private theorem add_sum_add_le {e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
    {u : (y : M) → TangentSpace (𝓡 3) y} {y : M} (hu0 : u y ≠ 0) {φ h : ℍ[ℝ]} (hh : ‖h‖ = 1)
    {r K C L : ℝ} (hr : 1 ≤ r) (hC : 0 ≤ C) (hL : C + 4 * |K| + 1 ≤ L) (hφ : ‖φ‖ ≤ K * r)
    {T : Fin 3 → ℝ} (hT : ∀ k, T k ≤ K * r) :
    C + ∑ k, T k + ‖φ * imQ (direction he' u y) - r • h‖ ≤ L * r := by
  have h1 := norm_imQ_direction he' hu0
  have h2 : ‖φ * imQ (direction he' u y) - r • h‖ ≤ K * r + r := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, h1, mul_one, norm_smul, hh, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith
  have h3 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hT k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at h3
  have h4 := mul_le_mul_of_nonneg_right hL (by linarith : 0 ≤ r)
  have h5 := mul_le_mul_of_nonneg_left hr hC
  have h6 := mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith : 0 ≤ r)
  linarith

/-- The flow from the pair zero to a pair near a vacuum is the degree of the vacuum. -/
private theorem exists_abs_boundedFlow_add_gaugeDegree_le {n : M → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (K : ℝ) :
    ∃ C : ℝ, ∀ e' : InstantonFloer.Closed.OrientedFrame o, IsComparable e.isFrame e'.isFrame K →
      ∀ u : (x : M) → TangentSpace (𝓡 3) x,
        ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
          (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) → (∀ x, u x ≠ 0) →
        ∀ hu : direction e'.isFrame u = n, ∀ h0 : IsSmoothField (0 : MonopoleFloer.Field M),
      ∀ r ≥ C, ∀ x (hx : IsSmoothField x), (∀ y, ‖x.2 y‖ ≤ K * r) →
        ∀ h ∈ InstantonFloer.Closed.gaugeGroup M, (∀ k y, ‖twistedDeriv e'.toFun
          (fun y => imQ (n y)) (fun k y => x.1 y k / 2) k h y‖ ≤ K * r) →
        ∀ Z₀ Z, IsZeroPart sliceSymbol Z₀
            (sliceOperator (he := e'.isFrame) (hu ▸ hn) isSmoothMap_zero h0) →
          IsZeroPart sliceSymbol Z
            (sliceOperator (he := e'.isFrame) (hu ▸ hn) isSmoothMap_zero hx) →
          ∀ T ∈ symmOps _, ‖T - Z‖ ≤ K →
          |(boundedFlow (SeibergWitten.jetValue e'.isFrame SpinorPair)
              (diracL e'.isFrame sliceSymbol _ isFrameChange_one) Z₀ T : ℝ) +
            InstantonFloer.Closed.gaugeDegree e' h| ≤
              C * (r * (1 + ∫ y, (∑ k, ‖twistedDeriv e'.toFun (fun y => imQ (n y))
                (fun k y => x.1 y k / 2) k h y‖ ^ 2 + ‖x.2 y * imQ (n y) - r • h y‖ ^ 2)
                  ∂frameVolume e'.toFun)) := by
  obtain ⟨L₁, hKL₁, hd⟩ := exists_norm_frameDeriv_le_of_isComparable e (imQCLM.contMDiff.comp hn) K
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_ae_norm_turned_sub_le (Y := M) L₁
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_ae_norm_zeroPart_le (Y := M) L₁
  obtain ⟨L, hL, hKL, hC₂L, hC₁L⟩ : ∃ L, 0 ≤ L ∧ K ≤ L ∧ C₂ ≤ L ∧ C₁ + 4 * |K| + 1 ≤ L :=
    ⟨C₁ + 4 * |K| + 1 + C₂, by positivity, by linarith [le_abs_self K, abs_nonneg K],
      by linarith [abs_nonneg K], by linarith⟩
  obtain ⟨C₃, hC₃⟩ := exists_abs_boundedFlow_turned_le e L
  obtain ⟨V, hV⟩ : ∃ V, ∀ {e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ},
      IsComparable e.isFrame he' K → (frameVolume e').real univ ≤ V :=
    ⟨_, fun {e' he'} h => frameVolume_real_univ_le he' e.isFrame hL (h.mono hKL).matrix_symm_le⟩
  refine ⟨|C₃| * (1 + 5 * (C₁ ^ 2 * |V| + 1)) + 1 + |C₃|, ?_⟩
  intro e' he u hu1 hu0 hu h0 r hr x hx hxr h hh hhd Z₀ Z hZ₀ hZ T hT hTZ
  subst hu
  have hP : 0 ≤ |C₃| * (1 + 5 * (C₁ ^ 2 * |V| + 1)) := by positivity
  have hr1 : 1 ≤ r := by linarith [abs_nonneg C₃]
  have hr3 : C₃ ≤ r := by linarith [le_abs_self C₃]
  obtain ⟨G, G', hG, hGh, hflow⟩ := exists_isGaugeField_sliceSymbol e' hh
  have hs := isGradientOf_chernSimonsDirac e'.isFrame u hu1 hu0
  have hK1 (y : M) (i j k : Fin 3) := (he.structureFunction_le y i j k).trans hKL₁
  have h1 := hC₁ e'.isFrame hu0 hK1 (hd he) hn hx hZ h hh hG (fun y v => hGh y v.fst v.snd)
    fun _ => r
  have h2 := hC₂ e'.isFrame hu0 hK1 (hd he) hn h0 hZ₀
  have h3 (k : Fin 3) := (continuous_twistedDeriv e'.isFrame (imQCLM.continuous.comp hn.continuous)
    hh.1 (a := fun k y => x.1 y k / 2) (k := k)
      ((contMDiff_pi_space.1 hx.1 k).continuous.div_const 2)).norm
  have h4 := ((hx.2.continuous.mul (imQCLM.continuous.comp hn.continuous)).sub
    (hh.1.continuous.const_smul r)).norm
  have key := hC₃ e'.isFrame (he.mono hKL) r hr3 _
    ((continuous_const.add (continuous_finsetSum _ fun k _ => h3 k)).add h4)
    (fun y => ⟨add_nonneg (add_nonneg hC₁0 (Finset.sum_nonneg fun k _ => norm_nonneg _))
      (norm_nonneg _), add_sum_add_le (hu0 y) (hh.2 y) hr1 hC₁0 hC₁L (hxr y) (hhd · y)⟩) Z₀
    (hZ₀.mem_symmOps isCliffordSystem_sliceSymbol
      (isSymmetric_sliceOperator hn isSmoothMap_zero h0 hs))
    (fun v => (h2 v).mono fun y h => h.trans (mul_le_mul_of_nonneg_right hC₂L (norm_nonneg _))) Z
    (hZ.mem_symmOps isCliffordSystem_sliceSymbol
      (isSymmetric_sliceOperator hn isSmoothMap_zero hx hs))
    hG h1 T hT (hTZ.trans hKL)
  have h5 := integral_sq_le_mul e'.isFrame (C := C₁) (hV he) h3 h4
  rw [hflow] at key
  exact key.trans (mul_le_mul_add_one hr1 (integral_nonneg fun y => by positivity)
    (integral_nonneg fun y => sq_nonneg _) h5)

omit [T2Space M] in
private theorem abs_sub_le_integral {e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) {S T : Fin 3 → M → ℝ}
    {b : M → ℝ} (hS : ∀ k, Continuous (S k)) (hT : ∀ k, Continuous (T k)) (hb : Continuous b)
    (hS0 : ∀ k y, 0 ≤ S k y) {p f d c r C₁ C₂ : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (h₁ : |f + d| ≤ C₁ * (r * (1 + ∫ y, (∑ k, T k y ^ 2 + b y ^ 2) ∂frameVolume e')))
    (h₂ : |p * d + c| ≤ C₂ * (r * (1 + ∫ y, ∑ k, (S k y + T k y ^ 2) ∂frameVolume e'))) :
    |p * f - c| ≤ (p * |C₁| + |C₂| + |C₁| + 1) *
      (r * (1 + ∫ y, (∑ k, (S k y + T k y ^ 2) + b y ^ 2) ∂frameVolume e')) := by
  have h3 : Integrable (fun y => ∑ k, (S k y + T k y ^ 2) + b y ^ 2) (frameVolume e') :=
    integrable_frameVolume he' ((continuous_finsetSum _ fun k _ => (hS k).add ((hT k).pow 2)).add
      (hb.pow 2))
  have h4 : ∫ y, (∑ k, T k y ^ 2 + b y ^ 2) ∂frameVolume e' ≤
      ∫ y, (∑ k, (S k y + T k y ^ 2) + b y ^ 2) ∂frameVolume e' :=
    integral_mono_of_nonneg (ae_of_all _ fun y => by positivity) h3 (ae_of_all _ fun y =>
      add_le_add_left (Finset.sum_le_sum fun k _ => le_add_of_nonneg_left (hS0 k y)) _)
  have h5 : ∫ y, ∑ k, (S k y + T k y ^ 2) ∂frameVolume e' ≤
      ∫ y, (∑ k, (S k y + T k y ^ 2) + b y ^ 2) ∂frameVolume e' :=
    integral_mono_of_nonneg (ae_of_all _ fun y => Finset.sum_nonneg fun k _ =>
      add_nonneg (hS0 k y) (sq_nonneg _)) h3
        (ae_of_all _ fun y => le_add_of_nonneg_right (sq_nonneg _))
  have h6 : 0 ≤ ∫ y, (∑ k, T k y ^ 2 + b y ^ 2) ∂frameVolume e' :=
    integral_nonneg fun y => by positivity
  have h7 : 0 ≤ ∫ y, ∑ k, (S k y + T k y ^ 2) ∂frameVolume e' :=
    integral_nonneg fun y => Finset.sum_nonneg fun k _ => add_nonneg (hS0 k y) (sq_nonneg _)
  generalize ∫ y, (∑ k, (S k y + T k y ^ 2) + b y ^ 2) ∂frameVolume e' = I at h4 h5 ⊢
  have h8 : |f + d| ≤ |C₁| * (r * (1 + I)) := h₁.trans (mul_le_mul (le_abs_self _) (by gcongr)
    (by positivity) (abs_nonneg _))
  have h9 : |p * d + c| ≤ |C₂| * (r * (1 + I)) := h₂.trans (mul_le_mul (le_abs_self _)
    (by gcongr) (by positivity) (abs_nonneg _))
  have h10 := mul_le_mul_of_nonneg_left h8 hp
  have h11 : 0 ≤ (|C₁| + 1) * (r * (1 + I)) :=
    mul_nonneg (by positivity) (mul_nonneg hr (by linarith))
  rw [show p * f - c = p * (f + d) - (p * d + c) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hp]
  linarith

/-- **The flow against the functional** for pairs near a given vacuum. -/
theorem exists_abs_boundedFlow_sub_le_of_mem_gaugeGroup {n : M → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (K : ℝ) :
    ∃ C : ℝ, ∀ e' : InstantonFloer.Closed.OrientedFrame o, IsComparable e.isFrame e'.isFrame K →
      ∀ u : (x : M) → TangentSpace (𝓡 3) x,
        ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
          (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) → (∀ x, u x ≠ 0) →
        ∀ hu : direction e'.isFrame u = n, ∀ h0 : IsSmoothField (0 : MonopoleFloer.Field M),
      ∀ r ≥ C, ∀ q (ht : IsTame e'.isFrame u q) x (hx : IsSmoothField x),
        (∀ k y, |frameCurl e'.isFrame (fun k y => x.1 y k) k y| ≤ K * r ^ 2) →
        (∀ y, ‖x.2 y‖ ≤ K * r) →
        (∀ v, ‖perturbationOperator (he := e'.isFrame) ht.smooth hx v‖ ≤ K * ‖v‖) →
        ∀ h ∈ InstantonFloer.Closed.gaugeGroup M, (∀ k y, ‖twistedDeriv e'.toFun
          (fun y => imQ (n y)) (fun k y => x.1 y k / 2) k h y‖ ≤ K * r) →
        ∀ Z₀ Z, IsZeroPart sliceSymbol Z₀
            (sliceOperator (he := e'.isFrame) (hu ▸ hn) isSmoothMap_zero h0) →
          IsZeroPart sliceSymbol Z (sliceOperator (he := e'.isFrame) (hu ▸ hn) ht.smooth hx) →
          ∀ T ∈ symmOps _, ‖T - Z‖ ≤ K →
          |2 * Real.pi ^ 2 * boundedFlow (SeibergWitten.jetValue e'.isFrame SpinorPair)
              (diracL e'.isFrame sliceSymbol _ isFrameChange_one) Z₀ T -
            chernSimonsDirac e'.isFrame u (x.1, 0)| ≤
              C * (r * (1 + ∫ y, (∑ k, (|frameCurl e'.isFrame (fun k y => x.1 y k) k y| +
                ‖twistedDeriv e'.toFun (fun y => imQ (n y)) (fun k y => x.1 y k / 2) k h y‖ ^ 2) +
                  ‖x.2 y * imQ (n y) - r • h y‖ ^ 2) ∂frameVolume e'.toFun)) := by
  obtain ⟨C₁, hC₁⟩ := exists_abs_boundedFlow_add_gaugeDegree_le e hn (2 * |K|)
  obtain ⟨C₂, hC₂⟩ := exists_abs_gaugeDegree_add_le_of_isComparable e hn K
  refine ⟨2 * Real.pi ^ 2 * |C₁| + |C₂| + |C₁| + 1, ?_⟩
  intro e' he u hu1 hu0 hu h0 r hr q ht x hx hxc hxr hP h hh hhd Z₀ Z hZ₀ hZ T hT hTZ
  subst hu
  have hK : K ≤ 2 * |K| := by linarith [le_abs_self K, abs_nonneg K]
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hTZ
  have hp : 0 ≤ 2 * Real.pi ^ 2 * |C₁| := by positivity
  have hr1 : 1 ≤ r := by linarith [abs_nonneg C₁, abs_nonneg C₂]
  have hr0 : 0 ≤ r := by linarith
  obtain ⟨Z', hZ'⟩ := exists_isZeroPart (P := 0) (C := 0)
    (contMDiff_sliceTerm (he := e'.isFrame) hu1 hu0 hx).continuous (coe_sliceOperator_zero hn hx)
      fun v => by simp
  rw [add_zero] at hZ'
  have h1 := hZ.norm_sub_le hZ' hK0 fun v => by
    rw [sliceOperator_eq_add hn ht.smooth hx, LinearMap.add_apply, add_sub_cancel_left]
    exact hP v
  have h2 := hC₁ e' (he.mono hK) u hu1 hu0 rfl h0 r (by linarith [le_abs_self C₁, abs_nonneg C₂]) x
    hx (fun y => (hxr y).trans (mul_le_mul_of_nonneg_right hK hr0)) h hh
    (fun k y => (hhd k y).trans (mul_le_mul_of_nonneg_right hK hr0)) Z₀ Z' hZ₀ hZ' T hT (by
      have h3 := norm_add_le (T - Z) (Z - Z')
      rw [sub_add_sub_cancel] at h3
      rw [abs_of_nonneg hK0]
      linarith)
  have h3 := hC₂ e' he u hu0 rfl r hr1 x.1 hx.1 hxc h hh hhd
  exact abs_sub_le_integral e'.isFrame
    (fun k => (continuous_pi_iff.1 (FrameHodge.contMDiff_frameCurl_pi e'.isFrame
      hx.1).continuous k).abs)
    (fun k => (continuous_twistedDeriv e'.isFrame (imQCLM.continuous.comp hn.continuous)
      hh.1 (a := fun k y => x.1 y k / 2) (k := k)
        ((contMDiff_pi_space.1 hx.1 k).continuous.div_const 2)).norm)
    ((hx.2.continuous.mul (imQCLM.continuous.comp hn.continuous)).sub
      (hh.1.continuous.const_smul r)).norm (fun k y => abs_nonneg _) (by positivity) hr0 h2 h3

end SeibergWitten.FlowAsymptotics
