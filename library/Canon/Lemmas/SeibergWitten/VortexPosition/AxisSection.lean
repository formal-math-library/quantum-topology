/-
Solutions of the Seiberg-Witten equations in coordinates along holomorphic curves.
-/
import Canon.Lemmas.SeibergWitten.LargeField.WindingFormExists
import Canon.Lemmas.SeibergWitten.VortexPosition.Box
import Canon.Lemmas.SeibergWitten.VortexPosition.BoxChange
import Canon.Lemmas.SeibergWitten.VortexPosition.Change
import Canon.Lemmas.SeibergWitten.VortexPosition.Constants
import Canon.Lemmas.SeibergWitten.VortexPosition.ThickBox
import Canon.Lemmas.SeibergWitten.VortexPosition.TimeMove

/-!
# Solutions in coordinates along surfaces

In coordinates along a holomorphic curve the first part of a solution with bounded mass is a vortex
section, with bounds that depend only on the bounds of the coordinates.

## Main result

* `SeibergWitten.VortexPosition.exists_isVortexSection_of_isAxisChart`
-/

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold MeasureTheory Metric Set
open SeibergWitten.LargeField FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexPosition

open VortexSurface (leftMul)

/-- A unit vector makes the quaternions a complex vector space. -/
theorem exists_complexFrame {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) : ∃ M : ℂ × ℂ →L[ℝ] ℍ[ℝ],
    ∀ x, M (I • x) = imQ v * M x ∧ ‖M x‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  have hn : ![1, 0, 0] ⬝ᵥ ![1, 0, 0] = (1 : ℝ) := by simp
  obtain ⟨q, hq⟩ := exists_alphaPart_ne_zero v ![1, 0, 0]
  set g := ‖alphaPart v ![1, 0, 0] q‖⁻¹ • alphaPart v ![1, 0, 0] q
  have hg : ‖g‖ = 1 := norm_smul_inv_norm hq
  have hgv : imQ v * g = g * imQ ![1, 0, 0] := by
    rw [mul_smul_comm, smul_mul_assoc, imQ_mul_alphaPart hv hn]
  let F : ℂ × ℂ →ₗ[ℝ] ℍ[ℝ] :=
    { toFun x := ⟨x.1.re, x.1.im, x.2.re, x.2.im⟩
      map_add' _ _ := rfl
      map_smul' c x := by ext <;> simp <;> rfl }
  have hF (x : ℂ × ℂ) : (F x).re = x.1.re ∧ (F x).imI = x.1.im ∧ (F x).imJ = x.2.re ∧
    (F x).imK = x.2.im := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨(ContinuousLinearMap.mul ℝ ℍ[ℝ] g).comp F.toContinuousLinearMap, fun x => ⟨?_, ?_⟩⟩
  · have h : F (I • x) = imQ ![1, 0, 0] * F x := by
      ext <;> simp [hF, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    exact (congrArg (g * ·) h).trans (by rw [← mul_assoc, ← hgv, mul_assoc]; rfl)
  · change ‖g * F x‖ ^ 2 = _
    rw [norm_mul, hg, one_mul, sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
      ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [hF]
    ring

/-- The mass of the zeros in other coordinates. -/
theorem IsChange.integral_norm_windingForm_le {K : ℝ} {ψ : ℂ × ℂ → ℂ × ℂ} (h : IsChange ψ K)
    {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (hw : ContDiffOn ℝ ∞ w (ball 0 1))
    (hA : ContDiffOn ℝ ∞ A (ball 0 1))
    (hi : IntegrableOn (fun p => ‖windingForm w A p‖) (ball 0 1)) :
    ∫ p in ball 0 2, ‖windingForm (fun p => w (ψ p)) (fun p => (A (ψ p)).comp (fderiv ℝ ψ p)) p‖ ≤
      K ^ 6 * ∫ p in ball 0 1, ‖windingForm w A p‖ := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hK := h.one_le
  have hψm : ψ '' ball 0 2 ⊆ ball 0 1 := image_subset_iff.2 fun p hp => h.mem_ball hp
  have hd (p) (hp : p ∈ ball (0 : ℂ × ℂ) 2) : HasFDerivWithinAt ψ (fderiv ℝ ψ p) (ball 0 2) p :=
    ((h.contDiffAt hp).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have h1 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_ball hd
    h.injOn _).1 (hi.mono_set hψm)
  have h2 := setIntegral_mono_set hi (ae_of_all _ fun _ => norm_nonneg _) hψm.eventuallyLE
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball hd h.injOn] at h2
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (h1.const_mul (K ^ 6))
    (ae_restrict_of_forall_mem measurableSet_ball fun p hp => ?_)).trans
    ((integral_const_mul _ _).trans_le (by gcongr))
  obtain ⟨e, he, he'⟩ := h.exists_equiv hp
  have h3 : 1 ≤ K ^ 4 * |(fderiv ℝ ψ p).det| := by
    have h4 : (e.symm : ℂ × ℂ →L[ℝ] ℂ × ℂ).det * (fderiv ℝ ψ p).det = 1 := by
      rw [he]
      exact e.toLinearEquiv.det_symm_mul_det
    have h5 := abs_det_le_pow (e.symm : ℂ × ℂ →L[ℝ] ℂ × ℂ) (by linarith) he'
    rw [show Module.finrank ℝ (ℂ × ℂ) = 4 by simp] at h5
    rw [← abs_one (α := ℝ), ← h4, abs_mul]
    gcongr
  beta_reduce
  rw [windingForm_comp isOpen_ball hw hA (h.contDiffAt hp) (h.mem_ball hp)]
  refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans ?_
  calc ‖windingForm w A (ψ p)‖ * ‖fderiv ℝ ψ p‖ ^ Fintype.card (Fin 2) ≤
        ‖windingForm w A (ψ p)‖ * K ^ 2 * 1 := by
          rw [mul_one, Fintype.card_fin]
          gcongr
          exact h.norm_fderiv_le hp
    _ ≤ ‖windingForm w A (ψ p)‖ * K ^ 2 * (K ^ 4 * |(fderiv ℝ ψ p).det|) := by gcongr
    _ = _ := by
      rw [smul_eq_mul]
      ring

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb

/-- Solutions in coordinates along a surface with values in one box. -/
theorem exists_isVortexSection_of_forall_mem {Φ : ℂ × ℂ → ℝ × Y}
    {J₀ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {C : ℝ} {s : Y → ℍ[ℝ]} {M : Y → ℂ × ℂ →L[ℝ] ℍ[ℝ]}
    (hΦ : IsBox (leftMul he v) (ball 0 3) Φ J₀) (hJ : IsNearlyStandard J₀ C (ball 0 1))
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    (hs1 : ∀ p ∈ ball (0 : ℂ × ℂ) 3, ‖s (Φ p).2‖ = 1 ∧
      imQ (v (Φ p).2) * s (Φ p).2 = s (Φ p).2 * imQ (direction he u (Φ p).2))
    (hM : ∀ y x, M y (I • x) = imQ (v y) * M y x ∧ ‖M y x‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2)
    (E K : ℝ) : ∃ C', ∀ K', C' ≤ K' → ∀ r, K' ≤ r → ∀ z Z Ψ J a, IsThickPath he u v b E r z →
      IsAxisChart he v K Z Ψ J → (∀ p ∈ ball 0 2, ∃ q ∈ ball 0 (1 / 2), raise a (Φ q) = Ψ p) →
        let q := fun p => s (Ψ p).2
        let w := lineCoordinate he u v z Ψ q
        let A := lineConnection he u (fun t => (z t).1) Ψ q
        (∀ p ∈ ball (0 : ℂ × ℂ) 2, ‖q p‖ = 1 ∧
          imQ (v (Ψ p).2) * q p = q p * imQ (direction he u (Ψ p).2)) ∧
        IsVortexSection J K' r (ball 0 2) w A ∧ HasSmallTorsion J K' r (ball 0 2) w A ∧
          HasVortexTrace (fun p => (boxQuaternion he Ψ p).inverse.comp (M (Ψ p).2)) K' r (ball 0 2)
            w A ∧ ∫ p in ball 0 2, ‖windingForm w A p‖ ≤ K' := by
  have hUV : closure (ball (0 : ℂ × ℂ) 1) ⊆ ball 0 3 :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))
  have hUc : IsCompact (closure (ball (0 : ℂ × ℂ) 1)) :=
    (isCompact_closedBall 0 1).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hq : ContDiffOn ℝ ∞ (fun p => s (Φ p).2) (ball 0 3) := contMDiffOn_iff_contDiffOn.1
    (hs.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hΦ.contMDiffOn))
  obtain ⟨K₁, h1⟩ := exists_isVortexSection_of_isThickPath hdir hn hv hv1 hb hUc hUV isOpen_ball hΦ
    hq hs1 hJ E
  obtain ⟨K₂, h2⟩ := exists_isVortexSection_of_box hdir hn hv hv1 hb hUc hUV isOpen_ball isOpen_ball
    hΦ hq hs1 hJ E
  obtain ⟨K₃, h3⟩ := exists_isChange hΦ K
  obtain ⟨K₄, hK₁, hK₃, hK, hC, hK₄⟩ :
      ∃ K₄, 2 * |K₁| ≤ K₄ ∧ K₃ ≤ K₄ ∧ K ≤ K₄ ∧ C ≤ K₄ ∧ 1 ≤ K₄ :=
    ⟨max (2 * |K₁|) (max K₃ (max K (max C 1))), by simp⟩
  obtain ⟨C₁, hC₁⟩ := exists_hasSmallTorsion_comp K₄
  obtain ⟨C', hC', hC'₁, hC'₂, hC'₃, hC'₄⟩ : ∃ C', C₁ ≤ C' ∧ 16 * K₄ ^ 8 ≤ C' ∧ K₁ ≤ C' ∧ K₂ ≤ C' ∧
      K₄ ^ 6 * K₂ ≤ C' :=
    ⟨max C₁ (max (16 * K₄ ^ 8) (max K₁ (max K₂ (K₄ ^ 6 * K₂)))), by simp⟩
  refine ⟨C', fun K' hK' r hr z Z Ψ J a hz hΨ hm => ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) (hC'₁.trans (hK'.trans hr))
  obtain ⟨h4, h5, h6⟩ := h1 r (hC'₂.trans (hK'.trans hr)) _ (hz.comp_add_const a)
  obtain ⟨-, h7⟩ := h2 r (hC'₃.trans (hK'.trans hr)) _ (hz.comp_add_const a)
  set w₀ := lineCoordinate he u v (fun t => z (t + a)) Φ fun p => s (Φ p).2
  set A₀ := lineConnection he u (fun t => (z (t + a)).1) Φ fun p => s (Φ p).2
  obtain ⟨ψ, hψ, hψΦ⟩ := h3 hΨ hm
  have hc : IsChange ψ K₄ := hψ.of_le hK₃
  have hψ3 (p) (hp : p ∈ ball (0 : ℂ × ℂ) 2) : ψ p ∈ ball (0 : ℂ × ℂ) 3 :=
    ball_subset_ball (by norm_num) (hψ.mem_ball hp)
  have h8 (q) (hq : q ∈ ball (0 : ℂ × ℂ) 3) :=
    isInvertible_boxQuaternion he (hΦ.injective_boxDeriv q hq)
  have h9 (q) (hq : q ∈ ball (0 : ℂ × ℂ) 3) (x) :
      boxQuaternion he Φ q ((boxQuaternion he Φ q).inverse x) = x :=
    DFunLike.congr_fun (h8 q hq).self_comp_inverse x
  have h10 (p) (hp : p ∈ ball (0 : ℂ × ℂ) 2) : (Ψ p).2 = (Φ (ψ p)).2 :=
    (congrArg Prod.snd (hψΦ p hp).1).symm
  have h11 (p) (hp : p ∈ ball (0 : ℂ × ℂ) 2) (x) :
      fderiv ℝ ψ p (J p x) = J₀ (ψ p) (fderiv ℝ ψ p x) := by
    refine (h8 _ (hψ3 p hp)).injective ?_
    rw [boxQuaternion_apply hΦ (hψ3 p hp), ← h10 p hp]
    have h12 := boxQuaternion_apply hΨ.isBox hp x
    rwa [(hψΦ p hp).2] at h12
  have hK₁0 : 0 ≤ K₁ := h4.nonneg hr0 (mem_ball_self one_pos)
  have hK₁4 : K₁ ≤ K₄ := by linarith [le_abs_self K₁]
  have h12 := h6 (fun q => (boxQuaternion he Φ q).inverse.comp (M (Φ q).2)) fun q hq x => by
    have hq3 := ball_subset_ball (by norm_num : (1 : ℝ) ≤ 3) hq
    refine ⟨(h8 q hq3).injective ?_, ?_⟩
    · rw [boxQuaternion_apply hΦ hq3]
      simp only [ContinuousLinearMap.comp_apply, h9 q hq3, (hM _ x).1]
    · rw [ContinuousLinearMap.comp_apply, h9 q hq3, (hM _ x).2]
  have h13 (p) (hp : p ∈ ball (0 : ℂ × ℂ) 2) (x) :
      fderiv ℝ ψ p ((boxQuaternion he Ψ p).inverse.comp (M (Ψ p).2) x) =
        (boxQuaternion he Φ (ψ p)).inverse.comp (M (Φ (ψ p)).2) x := by
    refine (h8 _ (hψ3 p hp)).injective ?_
    have h14 := DFunLike.congr_fun (isInvertible_boxQuaternion he
      (hΨ.isBox.injective_boxDeriv p hp)).self_comp_inverse (M (Ψ p).2 x)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h9 _ (hψ3 p hp), ← h10 p hp]
    nth_rewrite 1 [(hψΦ p hp).2] at h14
    exact h14
  have hw : EqOn (lineCoordinate he u v z Ψ fun p => s (Ψ p).2) (fun p => w₀ (ψ p)) (ball 0 2) := by
    intro p hp
    simp only [w₀, lineCoordinate, alphaPath, ← (hψΦ p hp).1]
    rfl
  have hA : EqOn (lineConnection he u (fun t => (z t).1) Ψ fun p => s (Ψ p).2)
      (fun p => (A₀ (ψ p)).comp (fderiv ℝ ψ p)) (ball 0 2) := by
    intro p hp
    have h14 : Ψ =ᶠ[𝓝 p] fun p => raise a (Φ (ψ p)) :=
      eventually_of_mem (isOpen_ball.mem_nhds hp) fun q hq => (hψΦ q hq).1.symm
    have h15 := lineConnection_comp (he := he) (u := u) (a := fun t => (z (t + a)).1)
      ((hΦ.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds (hψ3 p hp))).of_le (by simp))
      ((hψ.contDiffAt hp).differentiableAt (by simp))
      ((hq.contDiffAt (isOpen_ball.mem_nhds (hψ3 p hp))).differentiableAt (by simp))
    have h16 : lineConnection he u (fun t => (z t).1) (fun p => raise a (Φ (ψ p)))
        (fun p => s (Φ (ψ p)).2) p = lineConnection he u (fun t => (z (t + a)).1)
          (fun p => Φ (ψ p)) (fun p => s (Φ (ψ p)).2) p := by
      simp only [lineConnection, LargeField.boxDeriv_raise]
      rfl
    exact (lineConnection_congr h14 (h14.fun_comp fun x => s x.2)).trans (h16.trans h15)
  have h14 := h4.of_le hr0 hK₁
  have h15 := hC'₁.trans hK'
  refine ⟨fun p hp => ?_,
    (hc.isVortexSection_comp (hΨ.isAlongAxis.isNearlyStandard.of_le hK) h11 h15 hr h14).congr
      (by linarith) isOpen_ball hw hA,
    (hC₁ (hC'.trans hK') hr hc (hJ.of_le hC) h11 h14
      (h5.of_le h4.contDiffOn.continuousOn hr0 hK₁0 hK₁4)).congr isOpen_ball hw hA,
    (hc.hasVortexTrace_comp h13 h15 hr h14 (h12.of_le hr0.le hK₁4)).congr isOpen_ball hw hA, ?_⟩
  · beta_reduce
    rw [h10 p hp]
    exact hs1 _ (hψ3 p hp)
  · have h16 := (hz.comp_add_const a).smooth
    have h17 := contDiffOn_windingForm isOpen_ball
      (contDiffOn_lineCoordinate (he := he) hdir hΦ.contMDiffOn hq hv h16)
      (contDiffOn_lineConnection (a := fun t => (z (t + a)).1) hdir isOpen_ball hΦ.contMDiffOn hq
        h16.1)
    have h18 := hc.integral_norm_windingForm_le h4.contDiffOn h4.contDiffOn_form
      (((h17.continuousOn.norm.mono hUV).integrableOn_compact hUc).mono_set subset_closure)
    rw [setIntegral_congr_fun measurableSet_ball fun p hp => congrArg norm (windingForm_congr
      (hw.eventuallyEq_of_mem (isOpen_ball.mem_nhds hp))
      (hA.eventuallyEq_of_mem (isOpen_ball.mem_nhds hp)))]
    exact h18.trans ((mul_le_mul_of_nonneg_left h7 (by positivity)).trans (hC'₄.trans hK'))

/-- **Solutions in coordinates along a surface** are vortex sections. -/
theorem exists_isVortexSection_of_isAxisChart (E : ℝ) : ∃ c > 0, ∀ K, ∃ K', ∀ r, K' ≤ r → ∀ z Z Ψ J,
    IsThickPath he u v b E r z → IsAxisChart he v K Z Ψ J →
    (∀ p ∈ ball (0 : ℂ × ℂ) 2, ∀ x, ‖boxQuaternion he Ψ p x‖ ≤ c * ‖x‖) →
      ∃ (q : ℂ × ℂ → ℍ[ℝ]) (L : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ), ContDiffOn ℝ ∞ q (ball 0 2) ∧
        (∀ p ∈ ball (0 : ℂ × ℂ) 2, ‖q p‖ = 1 ∧
          imQ (v (Ψ p).2) * q p = q p * imQ (direction he u (Ψ p).2)) ∧
        (∀ ζ x, ‖ζ‖ < 2 → L (ζ, 0) (I • x) = I • L (ζ, 0) x ∧
          ‖boxQuaternion he Ψ (ζ, 0) (L (ζ, 0) x)‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) ∧
        let w := lineCoordinate he u v z Ψ q
        let A := lineConnection he u (fun t => (z t).1) Ψ q
        IsVortexSection J K' r (ball 0 2) w A ∧ HasSmallTorsion J K' r (ball 0 2) w A ∧
          HasVortexTrace L K' r (ball 0 2) w A ∧ ∫ p in ball 0 2, ‖windingForm w A p‖ ≤ K' := by
  have hX := Flat.isInvariantStructure_leftMul_of_dotProduct (he := he) hv hv1
  choose M hM using fun y => exists_complexFrame (hv1 y)
  have h1 (y : Y) : ∃ (Φ : ℂ × ℂ → ℝ × Y) (J₀ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (C : ℝ) (s : Y → ℍ[ℝ]),
      IsBox (leftMul he v) (ball 0 3) Φ J₀ ∧ IsNearlyStandard J₀ C (ball 0 1) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s ∧ (∀ p ∈ ball (0 : ℂ × ℂ) 3, ‖s (Φ p).2‖ = 1 ∧
        imQ (v (Φ p).2) * s (Φ p).2 = s (Φ p).2 * imQ (direction he u (Φ p).2)) ∧ (Φ 0).2 = y := by
    obtain ⟨s, hs, hs1⟩ := exists_unit_section (he := he) (u := u) hdir hn hv hv1 y
    obtain ⟨-, Φ, J, hΦ, hΦW, hΦ0, -, hJ, -⟩ :=
      hX.exists_isBox_volume_le he ((0 : ℝ), y) (prod_mem_nhds univ_mem hs1)
    obtain ⟨C, hC⟩ := hΦ.exists_isNearlyStandard_of_lt hX (s := 1) (by norm_num) fun q hq v =>
      (hJ q hq v).trans (by gcongr; norm_num)
    exact ⟨Φ, J, C, s, hΦ, hC, hs, fun p hp => (hΦW hp).2, by rw [hΦ0]⟩
  choose Φ J₀ C s hΦ hJ hs hs1 hΦ0 using h1
  have h2 (y : Y) : {y' | ∃ p ∈ ball 0 (1 / 2), (Φ y p).2 = y'} ∈ 𝓝 y := by
    have h3 : Φ y '' ball 0 (1 / 2) ∈ 𝓝 (Φ y 0) := by
      rw [← (hΦ y).map_nhds isOpen_ball (mem_ball_self (by norm_num))]
      exact image_mem_map (ball_mem_nhds _ (by norm_num))
    have h4 := isOpenMap_snd.image_mem_nhds h3
    rwa [hΦ0, image_image] at h4
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover _ h2
  obtain ⟨c, hc, h3⟩ := exists_forall_mem_image (he := he) (κ := t) (Φ := fun y => Φ y)
    (U := fun _ => ball 0 (1 / 2)) (fun _ => isOpen_ball) (fun y => by
      have h4 : ball (0 : ℂ × ℂ) (1 / 2) ⊆ ball 0 3 := ball_subset_ball (by norm_num)
      exact ⟨(hΦ y).contMDiffOn.mono h4, (hΦ y).injOn.mono h4,
        fun p hp => (hΦ y).injective_boxDeriv p (h4 hp)⟩) fun y => by
      obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht.ge (mem_univ y))
      exact ⟨⟨x, hx⟩, hxy⟩
  refine ⟨c, hc, fun K => ?_⟩
  choose C' hC' using fun y => exists_isVortexSection_of_forall_mem hdir hn hv hv1 hb (hΦ y) (hJ y)
    (hs y) (hs1 y) hM E K
  obtain ⟨K', hK'⟩ := (t.image C').exists_le
  refine ⟨K', fun r hr z Z Ψ J hz hΨ hd => ?_⟩
  obtain ⟨y, a, h4⟩ := h3 Ψ hΨ.isBox.contMDiffOn hd
  obtain ⟨h5, h6⟩ := hC' y K' (hK' _ (Finset.mem_image_of_mem C' y.2)) r hr z Z Ψ J a hz hΨ h4
  refine ⟨_, _, contMDiffOn_iff_contDiffOn.1 ((hs y).comp_contMDiffOn
    (contMDiff_snd.comp_contMDiffOn hΨ.isBox.contMDiffOn)), h5, fun ζ x hζ => ?_, h6⟩
  have hp : (ζ, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) 2 := by simpa [Prod.norm_def] using hζ
  have h7 := isInvertible_boxQuaternion he (hΨ.isBox.injective_boxDeriv _ hp)
  have h8 (x) : boxQuaternion he Ψ (ζ, 0) ((boxQuaternion he Ψ (ζ, 0)).inverse x) = x :=
    DFunLike.congr_fun h7.self_comp_inverse x
  refine ⟨h7.injective ?_, ?_⟩
  · refine Eq.trans ?_ (congrArg (boxQuaternion he Ψ (ζ, 0)) (hΨ.isAlongAxis.apply_eq ζ hζ _))
    rw [boxQuaternion_apply hΨ.isBox hp]
    simp only [ContinuousLinearMap.comp_apply, h8, (hM _ x).1]
  · rw [ContinuousLinearMap.comp_apply, h8, (hM _ x).2]

end SeibergWitten.VortexPosition
