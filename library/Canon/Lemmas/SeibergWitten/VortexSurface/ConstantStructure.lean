/-
Holomorphic curves in coordinates where the almost complex structure is constant.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameCoordinates
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisChartExists
import Canon.Lemmas.SeibergWitten.VortexSurface.AntilinearModes
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartChange
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartOperator
import Canon.Lemmas.SeibergWitten.VortexSurface.ZeroGraph

/-!
# Curves for a constant almost complex structure

The spinor `B` of a normal section gives the term in the linearised equation of a holomorphic curve
that is not complex linear. We show that it vanishes on the curve where the almost complex structure
is constant in some coordinates. We choose them such that the curve is a part of a complex line.

## Main result

* `SeibergWitten.VortexSurface.IsCurveSetting.spinor_eq_zero`
-/

open Complex EmbeddedContact Filter Function Manifold SeibergWitten.DiscSurface
open SeibergWitten.LargeField SeibergWitten.VortexPosition Set Topology
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The projection between the complex lines of near directions is injective. -/
private theorem eq_zero_of_alphaPart_eq_zero {v n v' n' : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (hv' : v' ⬝ᵥ v' = 1) (hn' : n' ⬝ᵥ n' = 1) (h : ‖imQ v - imQ v'‖ + ‖imQ n - imQ n'‖ < 2)
    {w : ℍ[ℝ]} (hw : imQ v' * w = w * imQ n') (h0 : alphaPart v n w = 0) : w = 0 := by
  have h1 : w = imQ v * w * imQ n := by
    rw [← sub_eq_zero]
    simpa [alphaPart] using h0
  have h2 : w = -(imQ v' * w * imQ n') := by
    rw [hw, mul_assoc, imQ_mul_self_of_dotProduct_self hn']
    simp
  have h3 : (2 : ℝ) • w = (imQ v - imQ v') * w * imQ n + imQ v' * w * (imQ n - imQ n') := by
    rw [two_smul]
    nth_rw 1 [h1]
    nth_rw 2 [h2]
    noncomm_ring
  have h4 : 2 * ‖w‖ ≤ (‖imQ v - imQ v'‖ + ‖imQ n - imQ n'‖) * ‖w‖ := by
    have h5 := congrArg norm h3
    rw [norm_smul, Real.norm_of_nonneg zero_le_two] at h5
    refine h5.trans_le ((norm_add_le _ _).trans_eq ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_imQ hn, norm_imQ hv']
    ring
  by_contra hw0
  exact absurd (le_of_mul_le_mul_right h4 (norm_pos_iff.2 hw0)) (not_le.2 h)

/-- Near an injective linear map the linear maps have common bounds. -/
private theorem exists_eventually_norm_le {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {M : X → E →L[ℝ] F} {x : X} (hM : ContinuousAt M x) (hx : Injective (M x)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ y in 𝓝 x, ∀ a, ‖a‖ ≤ K * ‖M y a‖ ∧ ‖M y a‖ ≤ K * ‖a‖ := by
  obtain ⟨c, hc, h⟩ := (M x).injective_iff_antilipschitz.1 hx
  have hc0 : (0 : ℝ) < c := hc
  refine ⟨max 1 (max (2 * c) (‖M x‖ + (2 * c)⁻¹)), le_max_left _ _, ?_⟩
  filter_upwards [(hM.sub_const (M x)).norm.eventually_lt_const (u := (2 * c : ℝ)⁻¹)
    (by rw [sub_self, norm_zero]; positivity)] with y hy a
  have h1 : ‖a‖ ≤ c * ‖M x a‖ := ZeroHomClass.bound_of_antilipschitz (M x) h a
  have h2 : ‖(M y - M x) a‖ ≤ (2 * c : ℝ)⁻¹ * ‖a‖ := (M y - M x).le_of_opNorm_le hy.le a
  rw [sub_apply] at h2
  have h3 := norm_sub_norm_le (M x a) (M y a)
  rw [norm_sub_rev] at h3
  have h4 := norm_sub_norm_le (M y a) (M x a)
  have h5 := (M x).le_opNorm a
  have h6 : c * ((2 * c : ℝ)⁻¹ * ‖a‖) = ‖a‖ / 2 := by field_simp
  have h7 := mul_le_mul_of_nonneg_left (h3.trans h2) hc0.le
  rw [h6, mul_sub] at h7
  constructor
  · refine (show ‖a‖ ≤ 2 * c * ‖M y a‖ by linarith).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
  · refine (show ‖M y a‖ ≤ (‖M x‖ + (2 * c : ℝ)⁻¹) * ‖a‖ by linarith).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- The spinor `B` vanishes at a zero of the section if the linearised equation of the curve is
complex linear on one field there. -/
private theorem IsNormalSection.spinor_eq_zero (hσ : IsNormalSection he u v Ω σ P B)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hd : IsRetraction e σ d foot R) {η : ℝ → Y → ℍ[ℝ]}
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η p.1 p.2) {p : ℝ × Y}
    (hηv : imQ (v p.1 p.2) * η p.1 p.2 = η p.1 p.2 * imQ (direction he u p.2))
    (hη0 : η p.1 p.2 ≠ 0) (h0 : σ p.1 p.2 = 0) (hp : p ∈ Ω)
    (h : curveOperator he u P B σ (normalField he u v σ d foot fun s z =>
      η s z * imQ (direction he u z)) p.1 p.2 =
        curveOperator he u P B σ (normalField he u v σ d foot η) p.1 p.2 *
          imQ (direction he u p.2)) : B p.1 p.2 = 0 := by
  have h1 := curveOperator_normalField_mul (P := P) (B := 0) hn hn1 hv hσ.contMDiff hd hη hηv h0 rfl
  have hN (η : ℝ → Y → ℍ[ℝ])
      (hηv : imQ (v p.1 p.2) * η p.1 p.2 = η p.1 p.2 * imQ (direction he u p.2)) :
      normalField he u v σ d foot η p.1 p.2 = η p.1 p.2 := by
    rw [normalField, spread_of_eq_zero hd h0]
    exact (isProj_alphaMap (hv1 _ _) (hn1 _)).map_id _ hηv
  have h2 := hσ.normalVector_mul_imQ hn hn1 hv hv1 h0 hp hηv
  simp only [curveOperator, Pi.zero_apply, mul_zero, sub_zero] at h1
  rw [curveOperator, curveOperator, h1, hN η hηv, hN _ (by rw [← mul_assoc, hηv]), h2, sub_mul,
    sub_right_inj, star_neg, star_mul, star_imQ, mul_neg, neg_neg, mul_assoc, mul_assoc,
    hσ.imQ_mul_spinor, mul_neg] at h
  have h3 : star (normalVector e σ p.1 p.2 (η p.1 p.2)) * (B p.1 p.2 * imQ (direction he u p.2)) =
      0 := (smul_eq_zero.1 (show (2 : ℝ) • _ = (0 : ℍ[ℝ]) by
        rw [two_smul]
        nth_rw 1 [← h]
        exact neg_add_cancel _)).resolve_left two_ne_zero
  have h4 : normalVector e σ p.1 p.2 (η p.1 p.2) ≠ 0 := by
    rwa [← norm_ne_zero_iff, hσ.norm_normalVector h0 hp hηv, norm_ne_zero_iff]
  have h5 : imQ (direction he u p.2) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_imQ (hn1 _)]
    exact one_ne_zero
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (star_ne_zero.2 h4))).resolve_right h5

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {N : Set (ℂ × ℂ)}
  {G : ℂ × ℂ → ℝ × Y}

/-- The spinor `B` vanishes on the first complex line if the curve contains it. -/
private theorem IsComplexChart.spinor_eq_zero
    (hG : IsComplexChart he v N G fun _ => I • .id ℝ (ℂ × ℂ))
    (hS : IsCurveSetting he u v Ω σ P B d foot R) {K : ℝ} (hK : 1 ≤ K) {U : Set ℂ} (hU : IsOpen U)
    (hUN : ∀ z ∈ U, (z, 0) ∈ N) (hGi : InjOn (fun z => G (z, 0)) U) (hGK : ∀ z ∈ U, ∀ a : ℂ × ℂ,
      ‖a‖ ≤ K * ‖boxQuaternion he G (z, 0) a‖ ∧ ‖boxQuaternion he G (z, 0) a‖ ≤ K * ‖a‖)
    (h0 : ∀ z ∈ U, G (z, 0) ∈ interior Ω ∧ σ (G (z, 0)).1 (G (z, 0)).2 = 0) {z : ℂ} (hz : z ∈ U) :
    B (G (z, 0)).1 (G (z, 0)).2 = 0 := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  obtain ⟨k', hk, -⟩ := (hG.isSurfaceChart hU hUN hGi hGK).exists_isCurveChart hS.contMDiff_field
    hS.field_ne_zero hS.contMDiff hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le hK h0
  have hp (x : ℂ) (hx : x ∈ U) : IsCurvePoint (v (G (x, 0)).1 (G (x, 0)).2)
      (direction he u (G (x, 0)).2) (derivMap e σ (G (x, 0))) (boxQuaternion he G (x, 0)) K :=
    hG.isCurvePoint hS.contMDiff_field hS.field_ne_zero hS.contMDiff hS.dotProduct_self
      hS.isNormalSection (hUN x hx) (hGK x hx) (eventually_of_mem (hU.mem_nhds hx) h0)
  have hI (x : ℂ) (hx : x ∈ U) (b : ℂ) :
      chartNormal (derivMap e σ (G (x, 0))) (boxQuaternion he G (x, 0)) (-(I * b)) =
        chartNormal (derivMap e σ (G (x, 0))) (boxQuaternion he G (x, 0)) b *
          imQ (direction he u (G (x, 0)).2) := by
    have h1 := hG.boxQuaternion_apply (hUN x hx) (0, b)
    have h2 := (hp x hx).apply_imQ_mul (boxQuaternion he G (x, 0) (0, b))
    rw [← h1, (hp x hx).imQ_mul] at h2
    rw [map_neg, neg_eq_iff_eq_neg]
    simpa [chartNormal] using h2
  obtain ⟨f, hf, hfc, hfs, -, hfz⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hU.mem_nhds hz)
  have hg : IsPlaneTest U fun x => (f x : ℂ) :=
    ⟨ofRealCLM.contDiff.comp hfs, hfc.comp_left (g := ofReal) ofReal_zero,
      (closure_mono fun x (hx : (f x : ℂ) ≠ 0) => ofReal_ne_zero.1 hx).trans hf⟩
  obtain ⟨η, w, hη, -, hηv, -, hηU, -, hηs⟩ := hk.exists_field _ hg
  have hηs := hηs univ fun _ _ _ => mem_univ _
  have hη' : IsTestField univ fun t y => η t y * imQ (direction he u y) :=
    hη.of_eq_zero (contMDiff_bilin (.mul ℝ ℍ[ℝ]) hη.1 ((imQCLM.contMDiff.comp hn).comp
      contMDiff_snd)) fun t y h => by rw [h, zero_mul]
  have hηs' : IsTestField univ (spread σ d foot fun t y => η t y * imQ (direction he u y)) :=
    hηs.of_eq_zero (contMDiff_spread hS.isNormalSection.contMDiff hS.isRetraction hη'.1)
      fun t y h => by
        rw [spread, ← smul_mul_assoc, show _ • η _ _ = 0 from h, zero_mul]
  have hJ : curveLead (fun _ => I • .id ℝ (ℂ × ℂ)) = fun _ => .mul ℝ ℂ I := funext fun z => by
    ext; simp [curveLead]
  have hJ' : curveTurn (fun _ => I • .id ℝ (ℂ × ℂ)) = fun _ => -.id ℝ ℂ := funext fun z => by
    ext; simp [curveTurn]
  have hJ₀ : curveTerm (fun _ => I • .id ℝ (ℂ × ℂ)) = fun _ => 0 := funext fun z => by
    ext; simp [curveTerm]
  have h1 := curveOperator_chart hG hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.dotProduct_self hS.isNormalSection (hUN z hz) (hGK z hz)
    (eventually_of_mem (hU.mem_nhds hz) h0) hS.isRetraction (hg.contDiff.contDiffAt) hη.1 hηv hηs
    (eventually_of_mem (hU.mem_nhds hz) fun x hx => (hηU x hx).1)
  have h2 := curveOperator_chart hG hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.dotProduct_self hS.isNormalSection (hUN z hz) (hGK z hz)
    (eventually_of_mem (hU.mem_nhds hz) h0) hS.isRetraction
    (g := fun x => -(I * f x)) (contDiffAt_const.mul hg.contDiff.contDiffAt).neg hη'.1
    (fun t y => by rw [← mul_assoc, hηv]) hηs'
    (eventually_of_mem (hU.mem_nhds hz) fun x hx => by rw [(hηU x hx).1, hI x hx]; rfl)
  rw [hJ, hJ', hJ₀] at h1 h2
  have h3 : fderiv ℝ (fun x => -(I * (f x : ℂ))) z =
      -(I • fderiv ℝ (fun x => (f x : ℂ)) z) := by
    rw [fderiv_fun_neg, fderiv_const_mul (hg.contDiff.contDiffAt.differentiableAt (by simp))]
  refine hS.isNormalSection.spinor_eq_zero hn hn1 hS.contMDiff hS.dotProduct_self hS.isRetraction
    hη.1 (hηv _ _) ?_ (h0 z hz).2 (interior_subset (h0 z hz).1) ?_
  · rw [(hηU z hz).1]
    exact (map_ne_zero_iff _ (hp z hz).injective_chartNormal).2 (by simp [hfz])
  · have h4 : planeOperator (fun _ => .mul ℝ ℂ I) (fun _ => -.id ℝ ℂ) (fun _ => 0)
        (fun x => -(I * (f x : ℂ))) z = -(I * planeOperator (fun _ => .mul ℝ ℂ I)
          (fun _ => -.id ℝ ℂ) (fun _ => 0) (fun x => (f x : ℂ)) z) := by
      simp only [planeOperator, h3]
      simp
      ring
    rw [h1]
    refine h2.trans ?_
    rw [h4]
    simp only [chartConormal, smul_apply, ContinuousLinearMap.comp_apply, hI z hz,
      ContinuousLinearMap.mul_apply', smul_mul_assoc, mul_assoc]

/-- The spinor `B` vanishes at a zero where the second coordinate is transverse to the curve. -/
private theorem IsComplexChart.spinor_eq_zero_of_transverse
    (hG : IsComplexChart he v N G fun _ => I • .id ℝ (ℂ × ℂ))
    (hS : IsCurveSetting he u v Ω σ P B d foot R) (hGi : InjOn G N)
    (hGd : ∀ x ∈ N, Injective (boxQuaternion he G x)) {x : ℂ × ℂ} (hx : x ∈ N)
    (hΩ : G x ∈ interior Ω) (h0 : σ (G x).1 (G x).2 = 0)
    (hi : ∀ b, derivMap e σ (G x) (boxQuaternion he G x (0, b)) = 0 → b = 0) :
    B (G x).1 (G x).2 = 0 := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have hv := hS.contMDiff
  have hv1 := hS.dotProduct_self
  have hσ := hS.isNormalSection
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ = v (G x).1 (G x).2 := ⟨_, rfl⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ = direction he u (G x).2 := ⟨_, rfl⟩
  have hv₀1 : v₀ ⬝ᵥ v₀ = 1 := hv₀ ▸ hv1 _ _
  have hn₀1 : n₀ ⬝ᵥ n₀ = 1 := hn₀ ▸ hn1 _
  -- the section as a function with values in one line
  let α := (alphaMap v₀ n₀).codRestrict (lineSpace v₀ n₀) (isProj_alphaMap hv₀1 hn₀1).map_mem
  let f (y : ℂ × ℂ) : lineSpace v₀ n₀ := α (σ (G y).1 (G y).2)
  let N₁ := N ∩ G ⁻¹' (interior Ω ∩ {q | ‖imQ v₀ - imQ (v q.1 q.2)‖ +
    ‖imQ n₀ - imQ (direction he u q.2)‖ < 2})
  have hN₁ : IsOpen N₁ := by
    refine hG.contMDiffOn.continuousOn.isOpen_inter_preimage hG.isOpen (isOpen_interior.inter
      (isOpen_lt (Continuous.add ?_ ?_) continuous_const))
    · exact (continuous_const.sub (imQCLM.continuous.comp hv.continuous)).norm
    · exact (continuous_const.sub (imQCLM.continuous.comp
        (hn.continuous.comp continuous_snd))).norm
  have hα {y : ℂ × ℂ} (hy : y ∈ N₁) {w : ℍ[ℝ]} (hw : imQ (v (G y).1 (G y).2) * w =
      w * imQ (direction he u (G y).2)) (h : α w = 0) : w = 0 :=
    eq_zero_of_alphaPart_eq_zero hn₀1 (hv1 _ _) (hn1 _) hy.2.2 hw (congrArg Subtype.val h)
  have hd (y : ℂ × ℂ) (hy : y ∈ N) : HasFDerivAt (fun y => σ (G y).1 (G y).2)
      ((derivMap e σ (G y)).comp (boxQuaternion he G y)) y := by
    have h1 := hσ.contMDiff.mdifferentiableAt (x := G y) (by simp)
    have h2 := (hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
    refine (h1.comp y h2).differentiableAt.hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun a => ?_)
    have h3 := (boxDeriv_eq_mfderiv h2 a).symm.trans
      (tangentVector_boxQuaternion (he := he) G y a).symm
    rw [ContinuousLinearMap.comp_apply, derivMap_apply, pathDeriv_eq_mfderiv_apply h1,
      ← mfderiv_eq_fderiv]
    exact (DFunLike.congr_fun (_root_.mfderiv_comp y h1 h2) a).trans (congrArg _ h3)
  have hf : ContDiffOn ℝ ∞ f N₁ := α.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1
    (hσ.contMDiff.comp_contMDiffOn (hG.contMDiffOn.mono inter_subset_left)))
  have hf' {y : ℂ × ℂ} (hy : y ∈ N) (a : ℂ × ℂ) :
      fderiv ℝ f y a = α (derivMap e σ (G y) (boxQuaternion he G y a)) :=
    DFunLike.congr_fun (α.hasFDerivAt.comp y (hd y hy)).fderiv a
  have hf0 {y : ℂ × ℂ} (hy : y ∈ N₁) (h : f y = 0) : σ (G y).1 (G y).2 = 0 :=
    hα hy (hσ.imQ_mul _ _) h
  have hker {y : ℂ × ℂ} (hy : y ∈ N₁) (h : f y = 0) {a : ℂ × ℂ} (ha : fderiv ℝ f y a = 0) :
      derivMap e σ (G y) (boxQuaternion he G y a) = 0 :=
    hα hy (hσ.imQ_mul_derivMap hn hv (hf0 hy h) _) ((hf' hy.1 a).symm.trans ha)
  have hx₁ : x ∈ N₁ := ⟨hx, hΩ, by simp [← hv₀, ← hn₀]⟩
  have hfx : f x = 0 := by simp only [f, h0, map_zero]
  obtain ⟨U, ψ, hU, hxU, hψ, hψx, h⟩ := exists_zero_graph (finrank_lineSpace hv₀1 hn₀1) hN₁ hf hx₁
    hfx (fun b hb => hi b (hker hx₁ hfx hb)) fun y hy h a ha => by
      rw [hf' hy.1, show I • a = (I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) a from rfl,
        hG.boxQuaternion_apply hy.1, hσ.derivMap_imQ_mul hn hn1 hv hv1 (hf0 hy h)
          (interior_subset hy.2.1), hker hy h ha]
      simp
  -- coordinates in which the curve is a part of the first complex line
  let g (y : ℂ × ℂ) : ℂ × ℂ := (y.1, ψ y.1 + y.2)
  have hg : ContDiffOn ℝ ∞ g (U ×ˢ univ) :=
    contDiffOn_fst.prodMk ((hψ.comp contDiffOn_fst fun y hy => hy.1).add contDiffOn_snd)
  have hg' {y : ℂ × ℂ} (hy : y.1 ∈ U) (a : ℂ × ℂ) :
      fderiv ℝ g y a = (a.1, fderiv ℝ ψ y.1 a.1 + a.2) :=
    DFunLike.congr_fun (hasFDerivAt_fst.prodMk ((((hψ.contDiffAt (hU.mem_nhds hy)).differentiableAt
      (by simp)).hasFDerivAt.comp y hasFDerivAt_fst).add hasFDerivAt_snd)).fderiv a
  have hU₂ := hg.continuousOn.isOpen_inter_preimage (hU.prod isOpen_univ) hN₁
  have hG₂ := hG.comp (J' := fun _ => I • .id ℝ (ℂ × ℂ)) hU₂ (hg.mono inter_subset_left)
    (fun y hy => hy.2.1) contDiffOn_const fun y hy a => by
      rw [hg' hy.1.1, hg' hy.1.1]
      simp [(h _ hy.1.1).2.2, mul_add]
  have hgx : g (x.1, 0) = x := by simp [g, hψx]
  have hx₂ : (x.1, (0 : ℂ)) ∈ (U ×ˢ univ) ∩ g ⁻¹' N₁ :=
    ⟨⟨hxU, mem_univ _⟩, by rw [mem_preimage, hgx]; exact hx₁⟩
  have hM := (continuousOn_boxQuaternion (he := he) hU₂ hG₂.contMDiffOn).continuousAt
    (hU₂.mem_nhds hx₂)
  have hMi : Injective (boxQuaternion he (fun y => G (g y)) (x.1, 0)) := by
    rw [boxQuaternion_comp
      ((hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds hx₂.2.1)).of_le (by simp))
      ((hg.contDiffAt ((hU.prod isOpen_univ).mem_nhds hx₂.1)).differentiableAt (by simp))]
    refine (hGd _ hx₂.2.1).comp ((injective_iff_map_eq_zero (fderiv ℝ g (x.1, 0))).2
      fun a ha => ?_)
    rw [hg' hx₂.1.1] at ha
    obtain ⟨h1, h2⟩ := Prod.mk.inj ha
    rw [h1, map_zero, zero_add] at h2
    exact Prod.ext h1 h2
  obtain ⟨K, hK, hKU⟩ := exists_eventually_norm_le hM hMi
  obtain ⟨U', hU', hU'o, hxU'⟩ := mem_nhds_iff.1 (((Continuous.prodMk_left (0 : ℂ)).tendsto' x.1
    (x.1, 0) rfl).eventually (hKU.and (hU₂.mem_nhds hx₂)))
  have h1 := hG₂.spinor_eq_zero hS hK hU'o (fun z hz => (hU' hz).2) (fun z hz w hw hzw => ?_)
    (fun z hz => (hU' hz).1) (fun z hz => ⟨(hU' hz).2.2.2.1, ?_⟩) hxU'
  · rwa [hgx] at h1
  · exact congrArg Prod.fst (hGi (hU' hz).2.2.1 (hU' hw).2.2.1 hzw)
  · have h1 := (h z (hU' hz).2.1.1).2.1
    have h2 : g (z, 0) = (z, ψ z) := by simp [g]
    rw [h2]
    exact hf0 (h z (hU' hz).2.1.1).1 h1

/-- The spinor `B` vanishes at all zeros in the coordinates. -/
private theorem IsComplexChart.spinor_eq_zero_of_injOn
    (hG : IsComplexChart he v N G fun _ => I • .id ℝ (ℂ × ℂ))
    (hS : IsCurveSetting he u v Ω σ P B d foot R) (hGi : InjOn G N)
    (hGd : ∀ x ∈ N, Injective (boxQuaternion he G x)) {x : ℂ × ℂ} (hx : x ∈ N)
    (hΩ : G x ∈ interior Ω) (h0 : σ (G x).1 (G x).2 = 0) : B (G x).1 (G x).2 = 0 := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have hK {a : ℂ × ℂ} (ha : derivMap e σ (G x) (boxQuaternion he G x a) = 0) (c : ℂ) :
      derivMap e σ (G x) (boxQuaternion he G x (c • a)) = 0 := by
    have h1 : c • a = c.re • a + c.im • (I • .id ℝ (ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ) a := by
      have h2 (w : ℂ) : c * w = c.re • w + c.im • (I * w) := by
        rw [real_smul, real_smul, ← mul_assoc, ← add_mul, re_add_im]
      exact Prod.ext (h2 _) (h2 _)
    rw [h1, map_add, map_smul, map_smul, hG.boxQuaternion_apply hx, map_add, map_smul, map_smul,
      hS.isNormalSection.derivMap_imQ_mul hn hn1 hS.contMDiff hS.dotProduct_self h0
        (interior_subset hΩ), ha]
    simp
  by_cases hi : ∀ b, derivMap e σ (G x) (boxQuaternion he G x (0, b)) = 0 → b = 0
  · exact hG.spinor_eq_zero_of_transverse hS hGi hGd hx hΩ h0 hi
  push Not at hi
  obtain ⟨b, hb, hb0⟩ := hi
  have hs (y : ℂ × ℂ) : HasFDerivAt (Prod.swap : ℂ × ℂ → ℂ × ℂ)
      (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ : ℂ × ℂ →L[ℝ] ℂ × ℂ) y :=
    (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).hasFDerivAt
  have hM {y : ℂ × ℂ} (hy : y.swap ∈ N) (a : ℂ × ℂ) :
      boxQuaternion he (fun y => G y.swap) y a = boxQuaternion he G y.swap a.swap := by
    rw [boxQuaternion_comp ((hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds hy)).of_le (by simp))
      (hs y).differentiableAt, (hs y).fderiv]
    rfl
  have hG' : IsComplexChart he v (Prod.swap ⁻¹' N) (fun y => G y.swap)
      fun _ => I • .id ℝ (ℂ × ℂ) := hG.comp (hG.isOpen.preimage continuous_swap)
    (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).contDiff.contDiffOn (mapsTo_preimage _ _)
    contDiffOn_const fun y _ a => by
      rw [ContinuousLinearEquiv.fderiv]
      rfl
  have h1 := hG'.spinor_eq_zero_of_transverse (x := x.swap) hS
    (fun y hy z hz h => Prod.swap_injective (hGi hy hz h))
    (fun y hy => (injective_iff_map_eq_zero _).2 fun a ha => Prod.swap_injective
      ((injective_iff_map_eq_zero _).1 (hGd _ hy) _ ((hM hy a).symm.trans ha)))
    (by simpa using hx) (by simpa using hΩ) (by simpa using h0) fun a ha => ?_
  · simpa using h1
  · by_contra ha0
    -- the derivative of the section would vanish
    rw [hM (by simpa using hx), Prod.swap_swap, Prod.swap_prod_mk] at ha
    obtain ⟨w, hw⟩ := @exists_ne (lineSpace (v (G x).1 (G x).2) (direction he u (G x).2))
      (Module.nontrivial_of_finrank_pos (R := ℝ)
        (by rw [finrank_lineSpace (hS.dotProduct_self _ _) (hn1 _)]; exact two_pos)) 0
    obtain ⟨q, hq⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (boxQuaternion he G x).toLinearMap) (by simp [Quaternion.finrank_eq_four])).1 (hGd x hx)
      (normalVector e σ (G x).1 (G x).2 w)
    refine hw (Subtype.ext ((hS.isNormalSection.derivMap_normalVector hn hS.contMDiff h0
      (interior_subset hΩ) w.2).symm.trans ?_))
    have h2 : q = (q.1 / a) • (a, 0) + (q.2 / b) • (0, b) := by
      ext <;> simp [ha0, hb0]
    rw [← hq, ContinuousLinearMap.coe_coe, h2, map_add, map_add, hK ha, hK hb, add_zero]
    rfl

/-- **The spinor `B`** vanishes at the zeros of the section near which the almost complex structure
is constant in coordinates. -/
theorem IsCurveSetting.spinor_eq_zero (hS : IsCurveSetting he u v Ω σ P B d foot R)
    {e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ} {w : Y → Fin 3 → ℝ}
    {V : Set (ℂ × ℂ)} {Φ : ℂ × ℂ → ℝ × Y} (hV : IsOpen V)
    (hΦ : IsBox (leftMul he' w) V Φ fun _ => I • .id ℝ (ℂ × ℂ)) {x : ℂ × ℂ} (hx : x ∈ V)
    (hv : ∀ᶠ p in 𝓝 (Φ x), v p.1 p.2 = w p.2 ∧ ∀ k, e k p.2 = e' k p.2)
    (hΩ : Φ x ∈ interior Ω) (h0 : σ (Φ x).1 (Φ x).2 = 0) : B (Φ x).1 (Φ x).2 = 0 := by
  let O := {p : ℝ × Y | v p.1 p.2 = w p.2 ∧ ∀ k, e k p.2 = e' k p.2}
  have hd {y : ℂ × ℂ} (hy : y ∈ V) : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ y :=
    (hΦ.contMDiffOn.contMDiffAt (hV.mem_nhds hy)).mdifferentiableAt (by simp)
  have hG : IsComplexChart he v (V ∩ Φ ⁻¹' interior O) Φ fun _ => I • .id ℝ (ℂ × ℂ) := by
    refine ⟨hΦ.contMDiffOn.continuousOn.isOpen_inter_preimage hV isOpen_interior,
      hΦ.contMDiffOn.mono inter_subset_left, contDiffOn_const, fun y hy a => ?_⟩
    obtain ⟨h1, h2⟩ := interior_subset (s := O) hy.2
    rw [Flat.leftMul_congr (he := he') h2 h1, ← boxDeriv_eq_mfderiv (hd hy.1),
      ← boxDeriv_eq_mfderiv (hd hy.1)]
    exact (hΦ.boxDeriv_apply y hy.1 a).symm
  refine hG.spinor_eq_zero_of_injOn hS (hΦ.injOn.mono inter_subset_left) (fun y hy =>
    (injective_iff_map_eq_zero _).2 fun a ha => ?_) ⟨hx, mem_interior_iff_mem_nhds.2 hv⟩ hΩ h0
  refine (injective_iff_map_eq_zero (boxDeriv Φ y)).1 (hΦ.injective_boxDeriv y hy.1) a ?_
  rw [← tangentVector_boxQuaternion (he := he), ha]
  simp only [tangentVector, Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero,
    Quaternion.imK_zero, zero_smul, add_zero]
  rfl

end SeibergWitten.VortexSurface
