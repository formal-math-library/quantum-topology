/-
The closed two-form of the zeros of a section of a complex line bundle of spinors.
-/
import Canon.Lemmas.SeibergWitten.LargeField.LineCovariant
import Canon.Lemmas.SeibergWitten.LargeField.VacuumCurvature

/-!
# The zeros of a section of a line bundle of spinors

Let `v` be a field on `ℝ × Y`, which may depend on the time. At the points where it is a unit vector
the spinors `q` with `v q = q n` are a complex line. In coordinates and for a unit section `q` each
field of spinors has a coordinate along this line, and the zeros of the coordinate are described by
a closed two-form. The two-form does not depend on `q`, and it is natural. So it is a two-form on
`ℝ × Y`.

## Main results

* `SeibergWitten.LargeField.exists_section_near`: unit sections.
* `SeibergWitten.LargeField.windingForm_spinorInner_eq`: another unit section.
* `SeibergWitten.LargeField.exists_boxForm_eq_windingForm`: the two-form.
-/

open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology
open Filter Set Manifold FurtherProofs.MonopoleKnot EmbeddedContact

noncomputable section

namespace SeibergWitten.LargeField

/-- The product with another unit spinor of the line. -/
theorem spinorInner_eq_spinorQuotient_mul {v n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {q q' : ℍ[ℝ]}
    (hq1 : ‖q‖ = 1) (hq : imQ v * q = q * imQ n) (hq' : imQ v * q' = q' * imQ n) (ψ : ℍ[ℝ]) :
    spinorInner n ψ q' = spinorQuotient n q' q * spinorInner n ψ q := by
  have h1 := inner_mul_imQ n ψ q
  have h2 := inner_mul_imQ n (ψ * imQ n) q
  rw [mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg_one, inner_neg_left] at h2
  have h3 (φ : ℍ[ℝ]) : ⟪φ, q'⟫ = ⟪q', q⟫ * ⟪φ, q⟫ - ⟪q' * imQ n, q⟫ * ⟪φ, q * imQ n⟫ := by
    conv_lhs => rw [eq_inner_smul_sub hn hq1 hq hq']
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  rw [spinorInner_eq, spinorInner_eq, h3, h3, spinorQuotient]
  refine Complex.ext ?_ ?_
  · simp only [Complex.mul_re]
    linear_combination -⟪q' * imQ n, q⟫ * h1
  · simp only [Complex.mul_im]
    linear_combination -⟪q' * imQ n, q⟫ * h2

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {a : ℝ → Y → Fin 3 → ℝ}
  {W : Set (ℂ × ℂ)} {Φ : ℂ × ℂ → ℝ × Y} {m : ℂ × ℂ → Fin 3 → ℝ} {q q' : ℂ × ℂ → ℍ[ℝ]} {p : ℂ × ℂ}

/-- The connection depends on the coordinates and the section near the point. -/
theorem lineConnection_congr {Φ' : ℂ × ℂ → ℝ × Y} (hΦ : Φ =ᶠ[𝓝 p] Φ') (hq : q =ᶠ[𝓝 p] q') :
    lineConnection he u a Φ q p = lineConnection he u a Φ' q' p := by
  have h1 : boxDeriv Φ p = boxDeriv Φ' p := by
    have h2 : (fun r => (Φ r).1) =ᶠ[𝓝 p] fun r => (Φ' r).1 := hΦ.fun_comp Prod.fst
    have h3 : (fun r => (Φ r).2) =ᶠ[𝓝 p] fun r => (Φ' r).2 := hΦ.fun_comp Prod.snd
    exact congrArg₂ ContinuousLinearMap.prod h2.fderiv_eq h3.mfderiv_eq
  refine ContinuousLinearMap.ext fun x => ?_
  rw [lineConnection_apply, lineConnection_apply, h1, hΦ.eq_of_nhds, hq.eq_of_nhds, hq.fderiv_eq]

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn

section Sections

variable (hW : IsOpen W) (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W)

include hW hΦ

/-- **Unit sections** near a point: the part of a constant spinor in the line, divided by its
length. -/
theorem exists_section_near (hm : ContDiffOn ℝ ∞ m W) (hp : p ∈ W) :
    ∃ (V : Set (ℂ × ℂ)) (q : ℂ × ℂ → ℍ[ℝ]), IsOpen V ∧ p ∈ V ∧ V ⊆ W ∧ ContDiffOn ℝ ∞ q V ∧
      ∀ p ∈ V, ‖q p‖ = 1 ∧
        (m p ⬝ᵥ m p = 1 → imQ (m p) * q p = q p * imQ (direction he u (Φ p).2)) := by
  obtain ⟨q₀, hq₀⟩ := exists_alphaPart_ne_zero (m p) (direction he u (Φ p).2)
  let α p := alphaPart (m p) (direction he u (Φ p).2) q₀
  have hα : ContDiffOn ℝ ∞ α W :=
    (contDiffOn_const.sub (((imQCLM.contDiff.comp_contDiffOn hm).mul contDiffOn_const).mul
      (contDiffOn_imQ_direction hdir hΦ))).const_smul _
  refine ⟨W ∩ α ⁻¹' {0}ᶜ, fun p => ‖α p‖⁻¹ • α p,
    hα.continuousOn.isOpen_inter_preimage hW isOpen_compl_singleton, ⟨hp, hq₀⟩, inter_subset_left,
    (((hα.mono inter_subset_left).norm ℝ fun p hp => hp.2).inv fun p hp =>
      norm_ne_zero_iff.2 hp.2).smul (hα.mono inter_subset_left),
    fun p hp => ⟨norm_smul_inv_norm hp.2, fun h => ?_⟩⟩
  rw [mul_smul_comm, smul_mul_assoc, imQ_mul_alphaPart h (hn _)]

variable (hq : ContDiffOn ℝ ∞ q W) (hq' : ContDiffOn ℝ ∞ q' W)
  (hq1 : ∀ p ∈ W, ‖q p‖ = 1 ∧ imQ (m p) * q p = q p * imQ (direction he u (Φ p).2))
  (hq1' : ∀ p ∈ W, ‖q' p‖ = 1 ∧ imQ (m p) * q' p = q' p * imQ (direction he u (Φ p).2))

include hq hq' hq1 hq1'

/-- The connection for another unit section. -/
theorem lineConnection_eq_sub (hp : p ∈ W) (x : ℂ × ℂ) :
    lineConnection he u a Φ q' p x = lineConnection he u a Φ q p x -
      (conj (spinorQuotient (direction he u (Φ p).2) (q' p) (q p)) *
        fderiv ℝ (fun p => spinorQuotient (direction he u (Φ p).2) (q' p) (q p)) p x).im := by
  have hWp := hW.mem_nhds hp
  have hd {q : ℂ × ℂ → ℍ[ℝ]} (hq : ContDiffOn ℝ ∞ q W) : DifferentiableAt ℝ q p :=
    (hq.contDiffAt hWp).differentiableAt (by simp)
  have h1 {q' : ℂ × ℂ → ℍ[ℝ]} (hq' : ContDiffOn ℝ ∞ q' W)
      (hq1' : ∀ p ∈ W, ‖q' p‖ = 1 ∧ imQ (m p) * q' p = q' p * imQ (direction he u (Φ p).2)) :=
    covariantDeriv_spinorInner (v := fun _ => m p) (a := a) (f := fun _ _ => q p) hdir hn
      contMDiff_const (hq1 p hp).2 ((hΦ.contMDiffAt hWp).mdifferentiableAt (by simp)) (hd hq')
      (eventually_of_mem hWp fun p hp => (hq1' p hp).1) (hq1' p hp).2 x
  have h2 := h1 hq hq1
  have h3 := h1 hq' hq1'
  set c := fun p => spinorQuotient (direction he u (Φ p).2) (q' p) (q p) with hc
  have hcd : DifferentiableAt ℝ c p := ((contDiffOn_spinorQuotient hdir hΦ hq' hq).contDiffAt
    hWp).differentiableAt (by simp)
  set s := fun r => spinorInner (direction he u (Φ r).2) (q p) (q r) with hs
  have hsd : DifferentiableAt ℝ s p := by
    simp only [hs, spinorInner_eq_spinorQuotient]
    exact ((contDiffOn_spinorQuotient hdir hΦ hq contDiffOn_const).contDiffAt hWp).differentiableAt
      (by simp)
  have h4 : (fun r => spinorInner (direction he u (Φ r).2) (q p) (q' r)) =ᶠ[𝓝 p]
      fun r => c r * s r := eventually_of_mem hWp fun r hr =>
    spinorInner_eq_spinorQuotient_mul (hn _) (hq1 r hr).1 (hq1 r hr).2 (hq1' r hr).2 _
  have h5 : s p = 1 := by
    have h6 := inner_mul_imQ (direction he u (Φ p).2) (q p) (q p)
    refine (spinorInner_eq _ _ _).trans (Complex.ext ?_ ?_)
    · exact (real_inner_self_eq_norm_sq _).trans (by rw [(hq1 p hp).1, one_pow]; rfl)
    · change ⟪q p * _, q p⟫ = 0
      linarith [real_inner_comm (q p) (q p * imQ (direction he u (Φ p).2))]
  have h6 : conj (c p) * c p = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc, norm_spinorQuotient (hn _)
      (hq1' p hp).2 (hq1 p hp).2 (hq1' p hp).1, (hq1 p hp).1]
    simp
  rw [spinorInner_eq_spinorQuotient_mul (hn _) (hq1 p hp).1 (hq1 p hp).2 (hq1' p hp).2, ← h2,
    covariantDeriv, covariantDeriv, h4.fderiv_eq, h4.eq_of_nhds, fderiv_fun_mul hcd hsd, h5] at h3
  have h7 : conj (c p) * fderiv ℝ c p x =
      Complex.I * (lineConnection he u a Φ q p x - lineConnection he u a Φ q' p x : ℝ) := by
    simp only [add_apply, smul_apply, smul_eq_mul, mul_one, one_mul] at h3
    push_cast
    linear_combination conj (c p) * h3 +
      Complex.I * (lineConnection he u a Φ q p x - lineConnection he u a Φ q' p x) * h6
  have h8 := congrArg Complex.im h7
  rw [Complex.I_mul_im, Complex.ofReal_re] at h8
  change _ = _ - (conj (c p) * _).im
  linarith

/-- **The two-form of the zeros** does not depend on the unit section. -/
theorem windingForm_spinorInner_eq {f : ℂ × ℂ → ℍ[ℝ]} (hf : ContDiffOn ℝ ∞ f W)
    (ha : IsSmoothFunctionFamily a) (hp : p ∈ W) :
    windingForm (fun p => spinorInner (direction he u (Φ p).2) (f p) (q' p))
        (lineConnection he u a Φ q') p =
      windingForm (fun p => spinorInner (direction he u (Φ p).2) (f p) (q p))
        (lineConnection he u a Φ q) p := by
  have h1 : ContDiffOn ℝ ∞ (fun p => spinorInner (direction he u (Φ p).2) (f p) (q p)) W :=
    (contDiffOn_spinorQuotient hdir hΦ hq hf).congr fun _ _ => spinorInner_eq_spinorQuotient _ _ _
  rw [← windingForm_mul hW h1 (contDiffOn_lineConnection hdir hW hΦ hq ha)
    (contDiffOn_spinorQuotient hdir hΦ hq' hq) (fun p hp => by
      rw [norm_spinorQuotient (hn _) (hq1' p hp).2 (hq1 p hp).2 (hq1' p hp).1, (hq1 p hp).1])
    (fun p hp x => lineConnection_eq_sub hdir hn hW hΦ hq hq' hq1 hq1' hp x) hp]
  exact windingForm_congr (eventually_of_mem (hW.mem_nhds hp) fun p hp =>
    spinorInner_eq_spinorQuotient_mul (hn _) (hq1 p hp).1 (hq1 p hp).2 (hq1' p hp).2 _) .rfl

end Sections

/-- Linear coordinates of the product of the line with Euclidean space. -/
private def boxEquiv : (ℂ × ℂ) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- **The two-form of the zeros** of a field of spinors `f` along the line of the field `v`. Only
the points where `v` is a unit vector matter. -/
theorem exists_boxForm_eq_windingForm (ha : IsSmoothFunctionFamily a) {O : Set (ℝ × Y)}
    (hO : IsOpen O) {v : ℝ × Y → Fin 3 → ℝ} {f : ℝ × Y → ℍ[ℝ]}
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ v O)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ f O) :
    ∃ τ : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ,
      ∀ (Φ : ℂ × ℂ → ℝ × Y) (q : ℂ × ℂ → ℍ[ℝ]) (W : Set (ℂ × ℂ)), IsOpen W → MapsTo Φ W O →
        ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W → ContDiffOn ℝ ∞ q W →
        (∀ p ∈ W, ‖q p‖ = 1 ∧ imQ (v (Φ p)) * q p = q p * imQ (direction he u (Φ p).2)) →
          ∀ p ∈ W, boxForm Φ τ p =
            windingForm (fun p => spinorInner (direction he u (Φ p).2) (f (Φ p)) (q p))
              (lineConnection he u a Φ q) p := by
  let Φ₀ (y : Y) (x : ℂ × ℂ) : ℝ × Y :=
    ((boxEquiv x).1, (extChartAt (𝓡 3) y).symm (boxEquiv x).2)
  let Ψ₀ (y : Y) (r : ℝ × Y) : ℂ × ℂ := boxEquiv.symm (r.1, extChartAt (𝓡 3) y r.2)
  let κ (y : Y) : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ :=
    (boxEquiv.symm : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ).comp
      (.prodMap (.id ℝ ℝ) (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (extChartAt (𝓡 3) y) y))
  -- unit sections in the coordinates of `ℝ × Y`
  have hs (r : ℝ × Y) (hr : r ∈ O) : ∃ (U : Set (ℂ × ℂ)) (s : ℂ × ℂ → ℍ[ℝ]), IsOpen U ∧
      Ψ₀ r.2 r ∈ U ∧ ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (Φ₀ r.2) U ∧
      MapsTo (Φ₀ r.2) U O ∧ ContDiffOn ℝ ∞ s U ∧ ∀ x ∈ U, ‖s x‖ = 1 ∧
        (v (Φ₀ r.2 x) ⬝ᵥ v (Φ₀ r.2 x) = 1 →
          imQ (v (Φ₀ r.2 x)) * s x = s x * imQ (direction he u (Φ₀ r.2 x).2)) := by
    set U := boxEquiv ⁻¹' (univ ×ˢ (extChartAt (𝓡 3) r.2).target) with hU
    have hUo : IsOpen U :=
      (isOpen_univ.prod (isOpen_extChartAt_target r.2)).preimage boxEquiv.continuous
    have hΦ₀ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (Φ₀ r.2) U :=
      (contDiff_fst.comp boxEquiv.contDiff).contMDiff.contMDiffOn.prodMk
        ((contMDiffOn_extChartAt_symm r.2).comp
          (contDiff_snd.comp boxEquiv.contDiff).contMDiff.contMDiffOn fun x hx => hx.2)
    have hr1 : Φ₀ r.2 (Ψ₀ r.2 r) = r := by simp [Φ₀, Ψ₀]
    have hr2 : Ψ₀ r.2 r ∈ U ∩ Φ₀ r.2 ⁻¹' O := ⟨by simp [hU, Ψ₀], by rwa [mem_preimage, hr1]⟩
    obtain ⟨V, s, hV, hrV, hVU, hs, hs1⟩ := exists_section_near hdir hn
      (hΦ₀.continuousOn.isOpen_inter_preimage hUo hO) (hΦ₀.mono inter_subset_left)
      (contMDiffOn_iff_contDiffOn.1 (hv.comp (hΦ₀.mono inter_subset_left) fun x hx => hx.2)) hr2
    exact ⟨V, s, hV, hrV, hΦ₀.mono (hVU.trans inter_subset_left), fun x hx => (hVU hx).2, hs, hs1⟩
  choose! U s hU hUr hΦ₀ hUO hsU hs1 using hs
  let A₀ (r : ℝ × Y) := lineConnection he u a (Φ₀ r.2) (s r)
  let c₀ (r : ℝ × Y) (x : ℂ × ℂ) :=
    spinorInner (direction he u (Φ₀ r.2 x).2) (f (Φ₀ r.2 x)) (s r x)
  refine ⟨fun r => (windingForm (c₀ r) (A₀ r) (Ψ₀ r.2 r)).compContinuousLinearMap (κ r.2),
    fun Φ q W hW hWO hΦ hq hq1 p hp => ?_⟩
  have hr := hWO hp
  set r := Φ p with hrp
  let Ψ (x : ℂ × ℂ) : ℂ × ℂ := Ψ₀ r.2 (Φ x)
  have hΦ2 : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓡 3) ∞ (fun x => (Φ x).2) W :=
    contMDiff_snd.comp_contMDiffOn hΦ
  -- the part of `W` in the chart
  set W₁ := W ∩ (fun x => (Φ x).2) ⁻¹' (extChartAt (𝓡 3) r.2).source with hW₁
  have hW₁o : IsOpen W₁ := hΦ2.continuousOn.isOpen_inter_preimage hW (isOpen_extChartAt_source r.2)
  have hp₁ : p ∈ W₁ := ⟨hp, mem_extChartAt_source r.2⟩
  have hc1 : ContDiffOn ℝ ∞ (fun x => (Φ x).1) W₁ :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiff_fst.comp_contMDiffOn hΦ).mono inter_subset_left)
  have hc2 : ContDiffOn ℝ ∞ (fun x => extChartAt (𝓡 3) r.2 (Φ x).2) W₁ :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_extChartAt.comp (hΦ2.mono inter_subset_left)
      fun x hx => by simpa using hx.2)
  have hΨ : ContDiffOn ℝ ∞ Ψ W₁ := boxEquiv.symm.contDiff.comp_contDiffOn (hc1.prodMk hc2)
  have hΨΦ : ∀ x ∈ W₁, Φ₀ r.2 (Ψ x) = Φ x := fun x hx => by
    have h1 := (extChartAt (𝓡 3) r.2).left_inv hx.2
    simp only [Φ₀, Ψ, Ψ₀, boxEquiv.apply_symm_apply, h1]
  have hΨd : fderiv ℝ Ψ p = (κ r.2).comp (boxDeriv Φ p) := by
    have hd1 := ((hc1.contDiffAt (hW₁o.mem_nhds hp₁)).differentiableAt (by simp)).hasFDerivAt
    have hd2 := ((hc2.contDiffAt (hW₁o.mem_nhds hp₁)).differentiableAt (by simp)).hasFDerivAt
    refine (boxEquiv.symm.hasFDerivAt.comp p (hd1.prodMk hd2)).fderiv.trans ?_
    have hd3 := mfderiv_comp p ((contMDiffAt_extChartAt (n := 1)).mdifferentiableAt one_ne_zero)
      ((hΦ2.contMDiffAt (hW.mem_nhds hp)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hd3
    refine ContinuousLinearMap.ext fun x => congrArg boxEquiv.symm (Prod.ext rfl ?_)
    exact congrArg (fun L => L x) hd3
  -- the part of `W` with a unit section
  have hW₂ : IsOpen (W₁ ∩ Ψ ⁻¹' U r) := hΨ.continuousOn.isOpen_inter_preimage hW₁o (hU r hr)
  have hp₂ : p ∈ W₁ ∩ Ψ ⁻¹' U r := ⟨hp₁, hUr r hr⟩
  set W₂ := W₁ ∩ Ψ ⁻¹' U r
  have hW₂W : W₂ ⊆ W := inter_subset_left.trans inter_subset_left
  have hsΨ : ContDiffOn ℝ ∞ (fun x => s r (Ψ x)) W₂ :=
    (hsU r hr).comp (hΨ.mono inter_subset_left) fun x hx => hx.2
  have hfΦ : ContDiffOn ℝ ∞ (fun x => f (Φ x)) W₂ :=
    contMDiffOn_iff_contDiffOn.1 (hf.comp (hΦ.mono hW₂W) fun x hx => hWO (hW₂W hx))
  have h1 := windingForm_spinorInner_eq hdir hn hW₂ (hΦ.mono hW₂W) hsΨ (hq.mono hW₂W)
    (m := fun x => v (Φ x)) (fun x hx => ?_) (fun x hx => hq1 x (hW₂W hx)) hfΦ ha hp₂
  swap
  · have h2 := hs1 r hr (Ψ x) hx.2
    rw [hΨΦ x hx.1] at h2
    exact ⟨h2.1, h2.2 (dotProduct_self_eq_one_of_mul_eq (hn _) (hq1 x (hW₂W hx)).1
      (hq1 x (hW₂W hx)).2)⟩
  have hc₀ : ContDiffOn ℝ ∞ (c₀ r) (U r) :=
    (contDiffOn_spinorQuotient hdir (hΦ₀ r hr) (hsU r hr) (contMDiffOn_iff_contDiffOn.1
      (hf.comp (hΦ₀ r hr) (hUO r hr)))).congr fun _ _ => spinorInner_eq_spinorQuotient _ _ _
  have hA₀ : ContDiffOn ℝ ∞ (A₀ r) (U r) :=
    contDiffOn_lineConnection hdir (hU r hr) (hΦ₀ r hr) (hsU r hr) ha
  have h2 := windingForm_comp (hU r hr) hc₀ hA₀ (hΨ.contDiffAt (hW₁o.mem_nhds hp₁)) (hUr r hr)
  have h3 : windingForm (fun x => spinorInner (direction he u (Φ x).2) (f (Φ x)) (s r (Ψ x)))
      (lineConnection he u a Φ fun x => s r (Ψ x)) p =
      windingForm (fun x => c₀ r (Ψ x)) (fun x => (A₀ r (Ψ x)).comp (fderiv ℝ Ψ x)) p := by
    refine windingForm_congr ?_ ?_
    · filter_upwards [hW₁o.mem_nhds hp₁] with x hx
      simp only [c₀, hΨΦ x hx]
    · filter_upwards [hW₂.mem_nhds hp₂] with x hx
      have hUx := (hU r hr).mem_nhds hx.2
      rw [← lineConnection_comp (((hΦ₀ r hr).contMDiffAt hUx).of_le (by simp))
        ((hΨ.contDiffAt (hW₁o.mem_nhds hx.1)).differentiableAt (by simp))
        (((hsU r hr).contDiffAt hUx).differentiableAt (by simp))]
      exact lineConnection_congr (eventually_of_mem (hW₁o.mem_nhds hx.1) fun x hx =>
        (hΨΦ x hx).symm) .rfl
  rw [h1, h3, h2, hΨd]
  rfl

end SeibergWitten.LargeField
