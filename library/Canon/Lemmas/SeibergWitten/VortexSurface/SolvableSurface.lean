/-
The linearised equation along a regular holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.NormalTube
import Canon.Lemmas.SeibergWitten.VortexSurface.Conormal
import Canon.Lemmas.SeibergWitten.VortexSurface.ConormalFunction
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphCutoff
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceCutoff
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceField
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceIntegral

/-!
# The linearised equation along a regular surface

Near a regular holomorphic curve we have a surface of zeros of a section `σ`, given by a function in
the normal discs of the curve. If the linear equation of the curve is regular there, the linearised
equation of the surface can be solved up to a small error, with supports in a larger part of it.

## Main results

* `SeibergWitten.VortexSurface.exists_forall_isSolvable_of_cutoff`: the solution with slow cut-offs.
* `SeibergWitten.VortexSurface.exists_isSolvable_graph`: the solution where a current is simple.
-/

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.InstantonKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

universe u

namespace SeibergWitten.VortexSurface

/-- The constants of the solution. -/
private theorem le_sq_mul_of_le {a b c A κ K K' : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hc0 : 0 ≤ c) (ha : a ≤ K * (κ ^ 2 * b)) (hb : b ≤ K' * c) (hc : c ≤ κ ^ 4 * (K * A)) :
    a ≤ (1 + K ^ 2 * κ ^ 6 * |K'|) ^ 2 * A := by
  have h1 : b ≤ |K'| * (κ ^ 4 * (K * A)) := hb.trans
    (mul_le_mul (le_abs_self K') hc hc0 (abs_nonneg _))
  have h2 : 0 ≤ K ^ 2 * κ ^ 6 * |K'| := by positivity
  calc a ≤ K * (κ ^ 2 * (|K'| * (κ ^ 4 * (K * A)))) := ha.trans (by gcongr)
    _ = K ^ 2 * κ ^ 6 * |K'| * A := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) hA

/-- The constants of the error. -/
private theorem le_sq_mul_of_le_add {a b c A κ K K' M δ : ℝ} (hκ : 0 < κ) (hK : 0 < K) (hA : 0 ≤ A)
    (hc0 : 0 ≤ c) (hM : M = K ^ 2 * κ ^ 8) (ha : a ≤ K * (κ ^ 4 * b))
    (hb : b ≤ (δ ^ 2 / (2 * M) + K' * (κ * (δ / (κ * (2 * M * |K'| + 1)))) ^ 2) * c)
    (hc : c ≤ κ ^ 4 * (K * A)) : a ≤ δ ^ 2 * A := by
  have hM0 : 0 < M := hM ▸ by positivity
  set x := M * |K'|
  have hx : 0 ≤ x := by positivity
  have h1 : κ * (δ / (κ * (2 * M * |K'| + 1))) = δ / (2 * x + 1) := by
    rw [show 2 * M * |K'| = 2 * x by ring]
    field_simp
  rw [h1] at hb
  have h2 : b ≤ (δ ^ 2 / (2 * M) + |K'| * (δ / (2 * x + 1)) ^ 2) * (κ ^ 4 * (K * A)) :=
    hb.trans (mul_le_mul (by gcongr; exact le_abs_self K') hc hc0 (by positivity))
  have h3 : x / (2 * x + 1) ^ 2 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  calc a ≤ K * (κ ^ 4 * ((δ ^ 2 / (2 * M) + |K'| * (δ / (2 * x + 1)) ^ 2) *
        (κ ^ 4 * (K * A)))) := ha.trans (by gcongr)
    _ = M * (δ ^ 2 / (2 * M) + |K'| * (δ / (2 * x + 1)) ^ 2) * A := by rw [hM]; ring
    _ = δ ^ 2 * (1 / 2 + x / (2 * x + 1) ^ 2) * A := by
        simp only [x]
        field_simp
    _ ≤ δ ^ 2 * 1 * A := by
        gcongr
        linarith
    _ = _ := by ring

/-- The integral over a part of a space is smaller than a larger integral over the space. -/
private theorem setIntegral_le_mul_integral {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {Q : Set S} (hQ : MeasurableSet Q) {φ F : S → ℝ} {c : ℝ} (hφ : ∀ z, 0 ≤ φ z)
    (hF : Integrable F μ) (hF0 : ∀ z, 0 ≤ F z) (hc : 0 ≤ c) (h : ∀ z ∈ Q, φ z ≤ c * F z) :
    ∫ z in Q, φ z ∂μ ≤ c * ∫ z, F z ∂μ := by
  rw [← integral_const_mul]
  refine (integral_mono_of_nonneg (.of_forall hφ) (hF.const_mul c).restrict
    (ae_restrict_of_forall_mem hQ h)).trans ?_
  exact setIntegral_le_integral (hF.const_mul c) (.of_forall fun z => mul_nonneg hc (hF0 z))

/-- The integral of a function with support in a part of the space. -/
private theorem integral_le_mul_setIntegral {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {Q : Set S} (hQ : MeasurableSet Q) {φ F : S → ℝ} {c : ℝ} (hF0 : ∀ z, 0 ≤ F z)
    (hFQ : ∀ z ∉ Q, F z = 0) (hφ : IntegrableOn φ Q μ) (h : ∀ z ∈ Q, F z ≤ c * φ z) :
    ∫ z, F z ∂μ ≤ c * ∫ z in Q, φ z ∂μ := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hFQ, ← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall hF0) (hφ.const_mul c) (ae_restrict_of_forall_mem hQ h)

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {C : Parametrisation Y}
  [T2Space C.Domain] {ς : C.Domain → ℤˣ} {q : C.Domain → ℤ} {b : C.Domain → ℝ × Space}
  {X : C.Domain → ℂ} {T₀ : C.Domain → ℂ →L[ℝ] ℂ} {A₀ : C.Domain → ℝ → ℂ →L[ℝ] ℂ}
  {E : TangentBundle (𝓡 3) Y → Y} (hC : IsFramedCurve α J C ς q b X T₀ A₀) {r₁ : ℝ} {n : ℕ}
  {x₀ : Fin n → Y} {κ : Fin n → ℂ → C.Domain} {U : Fin n → Set ℂ}
  (hbox : ∀ j, IsNormalBox α J E C b X r₁ (x₀ j) (κ j) (U j))
  (hcover : C.interior ⊆ ⋃ j, κ j '' U j) {f : C.Domain → ℂ}
  (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f C.interior)
  {W : C.Domain → ℝ × Y} (hW : W = (moved E C (frameSection α J C b f ())).map)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Where the spinor on the zeros is not zero, the function on the normal discs is not zero. -/
private theorem mem_tsupport_spread {σ η : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y}
    {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hd : IsRetraction e σ d foot R) {t : ℝ} {y : Y}
    (h0 : σ t y = 0) (h : η t y ≠ 0) :
    (t, y) ∈ tsupport fun p : ℝ × Y => spread σ d foot η p.1 p.2 :=
  subset_tsupport _ (by
    show spread σ d foot η t y ≠ 0
    rwa [spread_of_eq_zero hd h0])

section Pointwise

variable {r' : ℝ} (hr' : r' < r₁) (hfr : ∀ z ∈ C.interior, ‖fieldJet X f z‖ ≤ r')
  {K κ₀ : ℝ} (hK : ∀ z ∈ C.interior, ∀ (x : ℂ × ℂ) (h : ℍ[ℝ]), normalDeriv α J E C b X z (f z) x =
      tangentVector e (W z) h → ‖h‖ ≤ K * ‖x‖ ∧ ‖x‖ ≤ K * ‖h‖)

include hbox hcover hf hfr hr' hW hK hC

include he in
/-- The derivatives of a function of the time on the surface. -/
private theorem abs_le_of_eventually_eq_fst {β : ℝ × Y → ℝ} {φ : ℝ → ℝ} {c : ℝ} {z : C.Domain}
    (hz : z ∈ C.interior) (hφ : ContDiff ℝ ∞ φ) (hφc : ∀ t, |deriv φ t| ≤ c)
    (hβ : ∀ᶠ q in 𝓝 (W z), β q = φ q.1) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (β ∘ W) z ∧ ∀ D : ℂ →L[ℝ] ℝ,
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (β ∘ W) z D →
        |D (X z)| ≤ |K| * (1 + 2 * r') * c ∧ |D (I * X z)| ≤ |K| * (1 + 2 * r') * c := by
  obtain ⟨-, -, -, -, hCs, -⟩ := hC.isCurve
  have hr0 : 0 ≤ r' := (norm_nonneg _).trans (hfr z hz)
  have hc : 0 ≤ c := (abs_nonneg _).trans (hφc 0)
  have hfn (z : C.Domain) (hz : z ∈ C.interior) : ‖f z‖ < r₁ :=
    (norm_fst_le (fieldJet X f z)).trans_lt ((hfr z hz).trans_lt hr')
  have hWs : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ W z := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ W C.interior :=
      hW ▸ contMDiffOn_moved hbox hcover hCs hf hfn
    exact h1.contMDiffAt (isOpen_punctured.mem_nhds hz)
  have h1 : β ∘ W =ᶠ[𝓝 z] fun z => φ (W z).1 := hWs.continuousAt.eventually hβ
  refine ⟨(hφ.contMDiff.contMDiffAt.comp z hWs.fst).congr_of_eventuallyEq h1, fun D hD => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : ℂ →L[ℝ] ℝ × Space, A = mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z :=
    ⟨_, rfl⟩
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z A :=
    hA ▸ (hWs.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 : D = deriv φ (W z).1 • (ContinuousLinearMap.fst ℝ ℝ Space ∘L A) := by
    have h4 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z => φ (W z).1) z
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv φ (W z).1)) ∘L
          (ContinuousLinearMap.fst ℝ ℝ Space ∘L A)) :=
      ((hφ.differentiable (by simp) (W z).1).hasDerivAt.hasFDerivAt.hasMFDerivAt).comp z
        ((hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (W z)).comp z h2)
    have h5 := hasMFDerivAt_unique (hD.congr_of_eventuallyEq h1.symm) h4
    exact h5.trans (ContinuousLinearMap.ext fun a => mul_comm (A a).1 (deriv φ (W z).1))
  have h4 (a : ℂ) (ha : ‖a‖ = 1) : |D (X z * a)| ≤ |K| * (1 + 2 * r') * c := by
    obtain ⟨h, hh⟩ := surjective_tangentVector (he := he) (p := W z)
      (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z (X z * a))
    have h5 := (norm_le_of_mfderiv_field_eq hbox hcover hCs hf hr' hfr hW hz (hK z hz) hh.symm).1
    have h6 : (A (X z * a)).1 = h.re := by
      rw [hA]
      exact (congrArg Prod.fst hh).symm
    have h7 : |h.re| ≤ ‖h‖ := by
      have h6 := abs_real_inner_le_norm (1 : ℍ[ℝ]) h
      simpa [Quaternion.inner_def] using h6
    rw [ha, mul_one] at h5
    rw [h3]
    show |deriv φ (W z).1 * (A (X z * a)).1| ≤ _
    rw [h6, abs_mul, mul_comm]
    exact mul_le_mul (h7.trans h5) (hφc _) (abs_nonneg _) (by positivity)
  exact ⟨by simpa using h4 1 (by simp), by rw [mul_comm]; exact h4 I (by simp)⟩

variable {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} (hσ : IsNormalSection he u (fun _ => v) Ω σ P B)
  (hκ : 1 + |K| * (1 + 2 * r') ≤ κ₀)

include hu hu0 hv hv1 hσ hκ

/-- The derivative along the normal discs and the tangent vectors at a point of the surface. -/
private theorem norm_le_and_norm_le {z : C.Domain} (hz : z ∈ C.interior)
    (hΩ : W z ∈ Ω) (h0 : ∀ᶠ z' in 𝓝 z, σ (W z').1 (W z').2 = 0) :
    (∀ x, discDeriv α J E C b σ f z x ∈ lineSpace (v (W z).2) (direction he u (W z).2) ∧
      ‖discDeriv α J E C b σ f z x‖ ≤ κ₀ * ‖x‖ ∧ ‖x‖ ≤ κ₀ * ‖discDeriv α J E C b σ f z x‖) ∧
      ∀ h : ℍ[ℝ], mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z (X z) = tangentVector e (W z) h →
        ‖h‖ ≤ κ₀ ∧ 1 ≤ κ₀ * ‖h‖ := by
  obtain ⟨-, -, -, -, hCs, -⟩ := hC.isCurve
  have hr0 : 0 ≤ r' := (norm_nonneg _).trans (hfr z hz)
  obtain ⟨h1, h2, -⟩ := norm_discDeriv_le hbox hcover hCs hf (contMDiff_direction he u hu hu0)
    (fun y => dotProduct_direction_self he u (hu0 y)) (hv.comp contMDiff_snd) (fun _ => hv1) hσ hr'
    hfr hW hz (hK z hz) hΩ h0
  have h3 : K ≤ κ₀ := by nlinarith [le_abs_self K, abs_nonneg K]
  have h4 : K * (1 + 2 * r') ≤ κ₀ := by nlinarith [le_abs_self K, abs_nonneg K]
  refine ⟨fun x => ⟨h1 x, (h2 x).1.trans (by gcongr), (h2 x).2.trans (by gcongr)⟩, fun h hh => ?_⟩
  have h5 := norm_le_of_mfderiv_field_eq hbox hcover hCs hf hr' hfr hW hz (hK z hz) (c := 1)
    (h := h) (by simpa using hh)
  rw [norm_one, mul_one] at h5
  exact ⟨h5.1.trans (by linarith), h5.2.trans (by gcongr)⟩

/-- The size of a function that is given by a conormal spinor. -/
private theorem norm_le_of_forall_mul_eq {z : C.Domain} (hz : z ∈ C.interior) (hΩ : W z ∈ Ω)
    (h0 : ∀ᶠ z' in 𝓝 z, σ (W z').1 (W z').2 = 0) {w : ℍ[ℝ]} {c : ℂ}
    (hw : ∀ h : ℍ[ℝ], mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z (X z) = tangentVector e (W z) h →
      imQ (v (W z).2) * discDeriv α J E C b σ f z (I * c) = h * w) : ‖c‖ ≤ κ₀ ^ 2 * ‖w‖ := by
  obtain ⟨h1, h2⟩ := norm_le_and_norm_le hu hu0 hv hv1 hC hbox hcover hf hW hr' hfr hK hσ hκ hz hΩ
    h0
  have hr0 : 0 ≤ r' := (norm_nonneg _).trans (hfr z hz)
  have hκ0 : 0 ≤ κ₀ := le_trans (by positivity) hκ
  obtain ⟨h, hh⟩ := surjective_tangentVector (he := he) (p := W z)
    (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z (X z))
  have h3 := congrArg norm (hw h hh.symm)
  rw [norm_mul, norm_mul, norm_imQ (hv1 _), one_mul] at h3
  calc ‖c‖ = ‖I * c‖ := by rw [norm_mul, norm_I, one_mul]
    _ ≤ κ₀ * (‖h‖ * ‖w‖) := h3 ▸ (h1 (I * c)).2.2
    _ ≤ κ₀ * (κ₀ * ‖w‖) := by
        gcongr
        exact (h2 h hh.symm).1
    _ = _ := by ring

variable [T2Space Y] {d : ℝ} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hd : IsRetraction e σ d foot R)

include hd

/-- The equation at a point of the surface. -/
private theorem norm_curveOperator_sub_le
    (hWJ : HasComplexPlanes (leftMul he v) (moved E C (frameSection α J C b f ())))
    {g : C.Domain → ℂ} (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g C.interior) {η : ℝ → Y → ℍ[ℝ]}
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η p.1 p.2)
    (hηs : IsTestField Ω (spread σ d foot η))
    (hηv : ∀ t y, imQ (v y) * η t y = η t y * imQ (direction he u y))
    (hηg : ∀ z ∈ C.interior, σ (W z).1 (W z).2 = 0 →
      η (W z).1 (W z).2 = discDeriv α J E C b σ f z (g z)) {z : C.Domain}
    (hz : z ∈ C.interior) (hΩ : W z ∈ interior Ω)
    (h0 : ∀ᶠ z' in 𝓝 z, σ (W z').1 (W z').2 = 0) {w : ℍ[ℝ]} {c : ℂ}
    (hw : ∀ h : ℍ[ℝ], mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z (X z) = tangentVector e (W z) h →
      imQ (v (W z).2) * discDeriv α J E C b σ f z (I * c) = h * w) :
    ‖curveOperator he u P B σ (normalField he u (fun _ => v) σ d foot η) (W z).1 (W z).2 - w‖ ≤
      κ₀ ^ 2 * ‖surfaceOperator C X 0 g z - fderiv ℝ (graphTerm α J (leftMul he v) E C b X z)
        (fieldJet X f z) (fieldJet X g z) - c‖ := by
  obtain ⟨-, -, -, -, hCs, -⟩ := hC.isCurve
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.2 :=
    hv.comp contMDiff_snd
  have hr0 : 0 ≤ r' := (norm_nonneg _).trans (hfr z hz)
  have hfn (z : C.Domain) (hz : z ∈ C.interior) : ‖f z‖ < r₁ :=
    (norm_fst_le (fieldJet X f z)).trans_lt ((hfr z hz).trans_lt hr')
  have hWs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ W C.interior :=
    hW ▸ contMDiffOn_moved hbox hcover hCs hf hfn
  obtain ⟨h1, h2⟩ := norm_le_and_norm_le hu hu0 hv hv1 hC hbox hcover hf hW hr' hfr hK hσ hκ hz
    (interior_subset hΩ) h0
  obtain ⟨h, hh⟩ := surjective_tangentVector (he := he) (p := W z)
    (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z (X z))
  set N := normalField he u (fun _ => v) σ d foot η
  have hN := isTestField_normalField (v := fun _ => v) hn hv' hηs
  have hNv (t : ℝ) (y : Y) : imQ (v y) * N t y = N t y * imQ (direction he u y) :=
    imQ_mul_alphaPart (hv1 y) (hn1 y)
  have hNg : ∀ᶠ z' in 𝓝 z, N (W z').1 (W z').2 = discDeriv α J E C b σ f z' (g z') := by
    filter_upwards [h0, isOpen_punctured.mem_nhds hz] with z' h3 h4
    rw [← hηg z' h4 h3]
    show alphaPart (v (W z').2) (direction he u (W z').2) (spread σ d foot η (W z').1 (W z').2) = _
    rw [spread_of_eq_zero hd h3]
    exact (isProj_alphaMap (hv1 _) (hn1 _)).map_id _ (hηv _ _)
  refine norm_sub_le_of_mul_eq (hv1 (W z).2) (D := discDeriv α J E C b σ f z)
    (le_trans (by positivity) hκ) (fun x => (h1 x).2.1) (h2 h hh.symm).2
    (mul_eq_of_inner_eq (V := lineSpace (v (W z).2) (direction he u (W z).2)) ?_
      (imQ_mul_mem_lineSpace (h1 _).1) fun w hw => ?_) (hw h hh.symm)
  · exact (isConormal_curveOperator hn hn1 hv' (fun _ => hv1) hσ hd hη hηs hηv).mul_mem_lineSpace hn
      hn1 hv' (fun _ => hv1) hσ h0.self_of_nhds (interior_subset hΩ)
      (derivMap_eq_zero_of_mfderiv_eq ((hWs.contMDiffAt (isOpen_punctured.mem_nhds
        hz)).mdifferentiableAt (by simp)) hσ.contMDiff h0 hh.symm)
  · exact inner_curveOperator_eq_discDeriv hu hu0 hv hv1 hσ hC hbox hcover hf ⟨r', hr', hfr⟩ hW hWJ
      hz hΩ h0 (hg.contMDiffAt (isOpen_punctured.mem_nhds hz)) hN.1 hNv hNg hh.symm hw

variable {Z : Set (ℝ × Y)} (hZ : ∀ z ∈ C.interior, W z ∈ Z →
    W z ∈ interior Ω ∧ ∀ᶠ z' in 𝓝 z, σ (W z').1 (W z').2 = 0)

include hZ

omit hκ in
/-- **Conormal spinors with compact support** as functions on the surface. -/
theorem exists_function_of_isTestField [IsManifold 𝓘(ℂ) ω C.Domain] {w : ℝ → Y → ℍ[ℝ]}
    (hw : IsTestField univ w) (hws : IsTestField (curveRegion σ d foot Z) (spread σ d foot w))
    (hwc : IsConormal he u (fun _ => v) σ w) : ∃ (Q : Set C.Domain) (G : C.Domain → ℂ),
      IsCompact Q ∧ (∀ z ∈ Q, z ∈ C.interior ∧ W z ∈ Z) ∧ Continuous G ∧ tsupport G ⊆ Q ∧
      (∀ z ∈ C.interior, σ (W z).1 (W z).2 = 0 → w (W z).1 (W z).2 ≠ 0 → z ∈ Q) ∧
      ∀ z ∈ C.interior, W z ∈ interior Ω → (∀ᶠ z' in 𝓝 z, σ (W z').1 (W z').2 = 0) → ∀ h : ℍ[ℝ],
        mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z (X z) = tangentVector e (W z) h →
          imQ (v (W z).2) * discDeriv α J E C b σ f z (I * G z) = h * w (W z).1 (W z).2 := by
  obtain ⟨-, -, -, -, hCs, -⟩ := hC.isCurve
  have hfn (z : C.Domain) (hz : z ∈ C.interior) : ‖f z‖ < r₁ :=
    (norm_fst_le (fieldJet X f z)).trans_lt ((hfr z hz).trans_lt hr')
  have hWs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ W C.interior :=
    hW ▸ contMDiffOn_moved hbox hcover hCs hf hfn
  set V : Set C.Domain := (C.interior ∩ W ⁻¹' interior Ω) ∩
    {z | ∀ᶠ z' in 𝓝 z, σ (W z').1 (W z').2 = 0}
  have hV : IsOpen V := (hWs.continuousOn.isOpen_inter_preimage isOpen_punctured
    isOpen_interior).inter isOpen_setOfPred_eventually_nhds
  have hV0 (z : C.Domain) (hz : z ∈ V) : σ (W z).1 (W z).2 = 0 := hz.2.self_of_nhds
  set S := tsupport (fun p : ℝ × Y => spread σ d foot w p.1 p.2) ∩ {p : ℝ × Y | σ p.1 p.2 = 0}
  have hS : IsCompact S :=
    hws.2.1.isCompact.inter_right (isClosed_eq hσ.contMDiff.continuous continuous_const)
  set Q : Set C.Domain := {z ∈ C.interior | W z ∈ S}
  have hQ : IsCompact Q := isCompact_setOf_mem hW he hC.isCurve hWs.continuousOn
    (fun z hz => (norm_fst_le (fieldJet X f z)).trans (hfr z hz)) hK hS
  have hQZ (z : C.Domain) (hz : z ∈ Q) : W z ∈ Z :=
    mem_of_tsupport_spread hd hws.2.2 hz.2.2 hz.2.1
  obtain ⟨G, hG, hGs, hGw⟩ := exists_function_of_isConormal (contMDiff_direction he u hu hu0)
    (fun y => dotProduct_direction_self he u (hu0 y)) (hv.comp contMDiff_snd) (fun _ => hv1) hσ hbox
    hcover hCs hf hr' hfr hW hC.isSurfaceField hK hw.1.continuous hwc hQ.isClosed hV
    (fun z hz => hz.1.1) (fun z hz => ⟨interior_subset hz.1.2, hV0 z hz⟩)
    (fun z hz => ⟨⟨hz.1, (hZ z hz.1 (hQZ z hz)).1⟩, (hZ z hz.1 (hQZ z hz)).2⟩) fun z hz hzQ => by
      rw [← spread_of_eq_zero (η := w) hd (hV0 z hz)]
      exact image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => spread σ d foot w p.1 p.2)
        fun h => hzQ ⟨hz.1.1, h, hV0 z hz⟩
  exact ⟨Q, G, hQ, fun z hz => ⟨hz.1, hQZ z hz⟩, hG, hGs, fun z hz h0 h => ⟨hz,
    mem_tsupport_spread hd h0 h, h0⟩, fun z hz hΩ h0 => hGw z ⟨⟨hz, hΩ⟩, h0⟩⟩

/-- The normal field of a function on the surface, and the equation for it. -/
private theorem exists_field [CompactSpace C.Domain] [CompactSpace Y]
    (hWJ : HasComplexPlanes (leftMul he v) (moved E C (frameSection α J C b f ())))
    (hWi : InjOn W C.interior) (hdc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t y h‖ +
      ‖alphaPart (v y) (direction he u y) (pathDeriv e σ t y h)‖))
    (hZΩ : ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → foot p ∈ Z → p ∈ Ω) {g : C.Domain → ℂ}
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g C.interior) (hgs : tsupport g ⊆ C.interior)
    (hgZ : ∀ z ∈ tsupport g, W z ∈ Z) : ∃ η w' : ℝ → Y → ℍ[ℝ], IsTestField univ η ∧
      IsTestField (curveRegion σ d foot Z) (spread σ d foot η) ∧
      (∀ t y, imQ (v y) * η t y = η t y * imQ (direction he u y)) ∧ IsTestField univ w' ∧
      (∀ t y, σ t y = 0 →
        w' t y = curveOperator he u P B σ (normalField he u (fun _ => v) σ d foot η) t y) ∧
      (∀ t y, σ t y = 0 → η t y ≠ 0 → (t, y) ∈ W '' tsupport g) ∧
      (∀ t y, σ t y = 0 → w' t y ≠ 0 → (t, y) ∈ W '' tsupport g) ∧
      ∀ z ∈ C.interior, W z ∈ interior Ω → (∀ᶠ z' in 𝓝 z, σ (W z').1 (W z').2 = 0) →
        ‖η (W z).1 (W z).2‖ ≤ κ₀ * ‖g z‖ ∧ ∀ (w : ℍ[ℝ]) (c : ℂ), (∀ h : ℍ[ℝ],
          mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z (X z) = tangentVector e (W z) h →
            imQ (v (W z).2) * discDeriv α J E C b σ f z (I * c) = h * w) →
          ‖w' (W z).1 (W z).2 - w‖ ≤ κ₀ ^ 2 * ‖surfaceOperator C X 0 g z -
            fderiv ℝ (graphTerm α J (leftMul he v) E C b X z) (fieldJet X f z) (fieldJet X g z) -
              c‖ := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.2 :=
    hv.comp contMDiff_snd
  obtain ⟨-, -, -, -, hCs, -⟩ := hC.isCurve
  have hfn (z : C.Domain) (hz : z ∈ C.interior) : ‖f z‖ < r₁ :=
    (norm_fst_le (fieldJet X f z)).trans_lt ((hfr z hz).trans_lt hr')
  have hWs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ W C.interior :=
    hW ▸ contMDiffOn_moved hbox hcover hCs hf hfn
  obtain ⟨D, hD0, hD⟩ := exists_norm_le_discMap (v := fun _ => v) hdc
  have hgσ (z : C.Domain) (hz : z ∈ tsupport g) := hZ z (hgs hz) (hgZ z hz)
  obtain ⟨η, hη, hηv, hηg, hη0⟩ := exists_isTestField_discDeriv hu hu0 hv hv1 hσ hd hC hf hW hbox
    hcover hfn hWi hg hgs hgσ
  set N := W '' tsupport g
  have hN : IsCompact N :=
    (isClosed_tsupport g).isCompact.image_of_continuousOn (hWs.continuousOn.mono hgs)
  have hNZ : N ⊆ Z := image_subset_iff.2 hgZ
  have hηN (t : ℝ) (y : Y) (h0 : σ t y = 0) (h : η t y ≠ 0) : (t, y) ∈ N := by
    by_contra h1
    exact h (hη0 t y h0 h1)
  have hηs {Ω' : Set (ℝ × Y)} (h : ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → foot p ∈ N → p ∈ Ω') :
      IsTestField Ω' (spread σ d foot η) :=
    isTestField_spread hσ.contMDiff hσ.imQ_mul hn hn1 hv' (fun _ => hv1) hd hD0 hD hη.1 hN
      (image_subset_iff.2 fun z hz => hσ.mem_regularSet hn1 (fun _ => hv1)
        (interior_subset (hgσ z hz).1) (hgσ z hz).2.self_of_nhds) hηN h
  obtain ⟨w', hw'e⟩ : ∃ w', w' = curveOperator he u P B σ
    (normalField he u (fun _ => v) σ d foot η) := ⟨_, rfl⟩
  have hw' : IsTestField (curveRegion σ d foot N) w' := hw'e ▸ isTestField_curveOperator hn
    hσ.contMDiff hσ.contMDiff_form hσ.contMDiff_spinor (isTestField_normalField (v := fun _ => v) hn
      hv' (hηs fun p hp h _ => h))
  have hw'N (t : ℝ) (y : Y) (h0 : σ t y = 0) (h : w' t y ≠ 0) : (t, y) ∈ N := by
    have h1 : (t, y) ∈ Function.support fun p : ℝ × Y => w' p.1 p.2 := h
    have h1 : ‖σ t y‖ < d → foot (t, y) ∈ N := hw'.2.2 (subset_tsupport _ h1)
    rw [h0, norm_zero, hd.eq_self (t, y) h0] at h1
    exact h1 hd.pos
  refine ⟨η, w', hη, hηs fun p hp h _ => hNZ h, hηv, ⟨hw'.1, hw'.2.1, subset_univ _⟩,
    fun t y _ => by rw [hw'e], hηN, hw'N, fun z hz hΩ h0 => ⟨?_, fun w c hw => ?_⟩⟩
  · rw [hηg z hz h0.self_of_nhds]
    exact ((norm_le_and_norm_le hu hu0 hv hv1 hC hbox hcover hf hW hr' hfr hK hσ hκ hz
      (interior_subset hΩ) h0).1 (g z)).2.1
  · rw [hw'e]
    exact norm_curveOperator_sub_le hu hu0 hv hv1 hC hbox hcover hf hW hr' hfr hK hσ hκ hd hWJ hg
      hη.1 (hηs fun p hp h => hZΩ p hp (hNZ h)) hηv hηg hz hΩ h0 hw

end Pointwise

variable [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℂ) ω C.Domain] [MeasurableSpace Y]
  [BorelSpace Y] (hfr : ∃ r' < r₁, ∀ z ∈ C.interior, ‖fieldJet X f z‖ ≤ r')
  (hWi : InjOn W C.interior)

include hu hu0 hv hv1 hC hbox hcover hf hfr hW hWi

/-- Integrals over the zeros and functions on the surface. -/
private theorem exists_forall_curveIntegral_le_mul : ∃ K > 0,
    ∀ {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y}
      {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {φ : ℝ → Y → ℝ} {Q : Set C.Domain} {F : surface C → ℝ} {c : ℝ},
      IsNormalSection he u (fun _ => v) Ω σ P B → IsRetraction e σ d foot R → IsCompact Q →
      Q ⊆ C.interior →
      (∀ z ∈ Q, W z ∈ interior Ω ∧ ∀ᶠ z' in 𝓝 z, σ (W z').1 (W z').2 = 0) →
      Continuous (fun p : ℝ × Y => φ p.1 p.2) → (∀ t y, 0 ≤ φ t y) →
      (∀ t y, σ t y = 0 → φ t y ≠ 0 → (t, y) ∈ W '' Q) → (∀ z, 0 ≤ F z) → 0 ≤ c →
        0 ≤ curveIntegral e σ foot φ ∧
        (Integrable F (surfaceMetric hC.isSurfaceField).volume →
          (∀ z : surface C, ↑z ∈ Q → φ (W z).1 (W z).2 ≤ c * F z) →
            curveIntegral e σ foot φ ≤
              K * (c * ∫ z, F z ∂(surfaceMetric hC.isSurfaceField).volume)) ∧
        ((∀ z : surface C, ↑z ∉ Q → F z = 0) →
          (∀ z : surface C, ↑z ∈ Q → F z ≤ c * φ (W z).1 (W z).2) →
            ∫ z, F z ∂(surfaceMetric hC.isSurfaceField).volume ≤
              c * (K * curveIntegral e σ foot φ)) := by
  obtain ⟨-, -, -, -, hCs, -⟩ := hC.isCurve
  obtain ⟨K, hK, hI⟩ := exists_forall_curveIntegral_le (he := he) hu hu0 hv hv1 hC hbox hcover hf
    hfr hW hWi
  obtain ⟨r', hr', hfr'⟩ := hfr
  have hWs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ W C.interior :=
    hW ▸ contMDiffOn_moved hbox hcover hCs hf fun z hz =>
      (norm_fst_le (fieldJet X f z)).trans_lt ((hfr' z hz).trans_lt hr')
  refine ⟨K, hK, ?_⟩
  intro Ω σ P B d foot R φ Q F c hσ hd hQ hQC hQσ hφ hφ0 hφQ hF hc
  obtain ⟨h1, h2⟩ := hI Ω σ P B d foot R φ Q hσ hd hQ hQC hQσ hφ hφ0 hφQ
  have hm : IsCompact {z : surface C | ↑z ∈ Q} :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff (hQC.trans_eq
      Subtype.range_coe.symm)).2 hQ
  refine ⟨nonneg_of_mul_nonneg_right ((integral_nonneg fun z => hφ0 _ _).trans h1) hK,
    fun hFi h => h2.trans (mul_le_mul_of_nonneg_left (setIntegral_le_mul_integral hm.measurableSet
      (fun z => hφ0 _ _) hFi hF hc h) hK.le), fun h0 h => (integral_le_mul_setIntegral
        hm.measurableSet hF h0 ?_ h).trans (mul_le_mul_of_nonneg_left h1 hc)⟩
  exact (hφ.comp_continuousOn (hWs.continuousOn.comp continuous_subtype_val.continuousOn
    fun z _ => z.2)).integrableOn_compact hm

variable [CompactSpace C.Domain]
  (hWJ : HasComplexPlanes (leftMul he v) (moved E C (frameSection α J C b f ())))
  {θ : C.Domain → ℂ} (hθ : Continuous θ) (hθs : tsupport θ ⊆ C.interior)
  (hR : IsRegularTerm hC.isSurfaceField θ fun z =>
    fderiv ℝ (graphTerm α J (leftMul he v) E C b X z) (fieldJet X f z))

include hWJ hθ hθs hR

/-- **The equation along a regular surface** with slow cut-off functions. -/
theorem exists_forall_isSolvable_of_cutoff : ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → ∃ c > 0,
    ∀ {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y}
      {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {Z Z' : Set (ℝ × Y)} {β : ℝ × Y → ℝ},
      IsNormalSection he u (fun _ => v) Ω σ P B → IsRetraction e σ d foot R →
      (∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t y h‖ +
        ‖alphaPart (v y) (direction he u y) (pathDeriv e σ t y h)‖)) →
      (∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → foot p ∈ Z' → p ∈ Ω) → Z ⊆ Z' → Z' ⊆ W '' C.interior →
      (∀ z ∈ C.interior, W z ∈ Z' →
        W z ∈ interior Ω ∧ ∀ᶠ z' in 𝓝 z, σ (W z').1 (W z').2 = 0) →
      (∀ p, β p ∈ Icc 0 1) → (∀ p ∈ Z, β p = 1) →
      (∀ z ∈ C.interior, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, |deriv φ t| ≤ c) ∧
        ∀ᶠ q in 𝓝 (W z), β q = φ q.1) →
      (∀ z ∈ C.interior, W z ∉ Z' → ∀ᶠ q in 𝓝 (W z), β q = 0) →
        IsSolvable he u (fun _ => v) σ P B d foot (curveRegion σ d foot Z) (curveRegion σ d foot Z')
          K δ := by
  obtain ⟨-, -, -, -, hCs, -⟩ := hC.isCurve
  obtain ⟨hLc, K₁, hK₁⟩ := exists_norm_graphTerm_le (he := he) hv hC.isSurfaceField hbox hcover hf
    hfr
  obtain ⟨K₂, hK₂⟩ := exists_forall_exists_tsupport_subset hC.isSurfaceField hLc hθ hθs
    ⟨K₁, fun z hz => (hK₁ z hz).1⟩ hR
  obtain ⟨K₃, hK₃, hI⟩ := exists_forall_curveIntegral_le_mul (he := he) hu hu0 hv hv1 hC hbox
    hcover hf hW hfr hWi
  obtain ⟨r', hr', hfr'⟩ := hfr
  have hK (z : C.Domain) (hz : z ∈ C.interior) (x : ℂ × ℂ) (h : ℍ[ℝ])
      (hh : normalDeriv α J E C b X z (f z) x = tangentVector e (W z) h) :
      ‖h‖ ≤ K₁ * ‖x‖ ∧ ‖x‖ ≤ K₁ * ‖h‖ := (hK₁ z hz).2 x h (by rw [hh, hW]; rfl)
  have hfn (z : C.Domain) (hz : z ∈ C.interior) : ‖f z‖ < r₁ :=
    (norm_fst_le (fieldJet X f z)).trans_lt ((hfr' z hz).trans_lt hr')
  have hWs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ W C.interior :=
    hW ▸ contMDiffOn_moved hbox hcover hCs hf hfn
  set κ₀ := 1 + |K₁| * (1 + 2 * |r'|)
  have hκ1 : 1 ≤ κ₀ := le_add_of_nonneg_right (by positivity)
  have hκ : 1 + |K₁| * (1 + 2 * r') ≤ κ₀ := by
    simp only [κ₀]
    gcongr
    exact le_abs_self r'
  set M := K₃ ^ 2 * κ₀ ^ 8
  refine ⟨1 + K₃ ^ 2 * κ₀ ^ 6 * |K₂|, fun δ hδ => ?_⟩
  set c := δ / (κ₀ * (2 * M * |K₂| + 1)) with hcd
  have hc : 0 < c := by positivity
  refine ⟨c, hc, ?_⟩
  intro Ω σ P B d foot R Z Z' β hσ hd hdc hZΩ hZZ hZW hZσ hβ hβ1 hβc hβ0 w hw hws hwc
  set μ := (surfaceMetric hC.isSurfaceField).volume
  -- the right-hand side as a function
  obtain ⟨Q, G, hQ, hQZ, hG, hGs, hwQ, hGw⟩ := exists_function_of_isTestField hu hu0 hv hv1 hC hbox
    hcover hf hW hr' hfr' hK hσ hd (Z := Z) (fun z hz h => hZσ z hz (hZZ h)) hw hws hwc
  have hQC : Q ⊆ C.interior := fun z hz => (hQZ z hz).1
  replace hQZ (z : C.Domain) (hz : z ∈ Q) : W z ∈ Z := (hQZ z hz).2
  replace hwQ (t : ℝ) (y : Y) (h0 : σ t y = 0) (h : w t y ≠ 0) : (t, y) ∈ W '' Q := by
    obtain ⟨z, hz, hzt⟩ := hZW (hZZ (mem_of_tsupport_spread hd hws.2.2 h0
      (mem_tsupport_spread hd h0 h)))
    exact ⟨z, hwQ z hz (by rwa [hzt]) (by rwa [hzt]), hzt⟩
  -- the approximate solution
  have hβs (z : C.Domain) (hz : z ∈ C.interior) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (β ∘ W) z ∧
      ∀ D : ℂ →L[ℝ] ℝ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (β ∘ W) z D →
        |D (X z)| ≤ κ₀ * c ∧ |D (I * X z)| ≤ κ₀ * c := by
    obtain ⟨φ, h1, h2, h3⟩ := hβc z hz
    obtain ⟨h4, h5⟩ := abs_le_of_eventually_eq_fst (he := he) hC hbox hcover hf hW hr' hfr' hK hz h1
      h2 h3
    have h6 : |K₁| * (1 + 2 * r') * c ≤ κ₀ * c := by
      gcongr
      linarith
    exact ⟨h4, fun D hD => ⟨(h5 D hD).1.trans h6, (h5 D hD).2.trans h6⟩⟩
  obtain ⟨g, hg, hgs, hg1, hg2⟩ := hK₂ (δ ^ 2 / (2 * M)) (κ₀ * c) G (β ∘ W) (by positivity) hG
    (hGs.trans hQC) (fun z => hβ (W z)) (fun z hz => hβ1 _ (hQZ z (hGs (subset_tsupport G hz))))
    (fun z hz => (hβs z hz).1.contMDiffWithinAt) (fun z hz => (hβs z hz).2)
  have hgZ (z : C.Domain) (hz : z ∈ tsupport g) : W z ∈ Z' := by
    by_contra h
    exact notMem_tsupport_iff_eventuallyEq.2 ((hWs.contMDiffAt (isOpen_punctured.mem_nhds
      (hgs hz).1)).continuousAt.eventually (hβ0 z (hgs hz).1 h)) (hgs hz).2
  have hgC : tsupport g ⊆ C.interior := hgs.trans inter_subset_left
  obtain ⟨η, w', hη, hηs, hηv, hw', hw'e, hηN, hw'N, hηw⟩ := exists_field hu hu0 hv hv1 hC hbox
    hcover hf hW hr' hfr' hK hσ hκ hd hZσ hWJ hWi hdc hZΩ hg hgC hgZ
  -- the integrals
  have hQσ (z : C.Domain) (hz : z ∈ Q) := hZσ z (hQC hz) (hZZ (hQZ z hz))
  have hgσ (z : C.Domain) (hz : z ∈ tsupport g) := hZσ z (hgC hz) (hgZ z hz)
  have hgc : IsCompact (tsupport g) := (isClosed_tsupport g).isCompact
  set A := curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2
  obtain ⟨hA, -, hGA⟩ := hI (φ := fun t y => ‖w t y‖ ^ 2)
    (F := fun z : surface C => ‖G z‖ ^ 2) (c := κ₀ ^ 4) hσ hd hQ hQC hQσ
    (hw.1.continuous.norm.pow 2) (fun t y => sq_nonneg _)
    (fun t y h0 h => hwQ t y h0 fun h1 => h (by simp [h1])) (fun z => sq_nonneg _) (by positivity)
  have hGA := hGA (fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hz (hGs h), norm_zero, zero_pow two_ne_zero])
    fun z hz => by
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_le_of_forall_mul_eq hu hu0 hv hv1 hC hbox
        hcover hf hW hr' hfr' hK hσ hκ z.2 (interior_subset (hQσ z hz).1) (hQσ z hz).2
        (hGw z z.2 (hQσ z hz).1 (hQσ z hz).2)) 2).trans_eq ?_
      ring
  have hG0 : 0 ≤ ∫ z : surface C, ‖G z‖ ^ 2 ∂μ := integral_nonneg fun z => sq_nonneg _
  refine ⟨η, w', hη, hηs, hηv, hw', hw'e, ?_, ?_⟩
  · have h1 := (hI (φ := fun t y => ‖η t y‖ ^ 2) (F := fun z : surface C => ‖g z‖ ^ 2)
      (c := κ₀ ^ 2) hσ hd hgc hgC hgσ (hη.1.continuous.norm.pow 2) (fun t y => sq_nonneg _)
      (fun t y h0 h => hηN t y h0 fun h1 => h (by simp [h1])) (fun z => sq_nonneg _)
      (by positivity)).2.1
      ((memLp_of_tsupport_subset hC.isSurfaceField (hg.continuousOn.continuous_of_tsupport_subset
        isOpen_punctured hgC) hgC 2).integrable_norm_pow two_ne_zero) fun z hz => by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hηw z z.2 (hgσ z hz).1 (hgσ z hz).2).1 2
    exact le_sq_mul_of_le hK₃.le hA hG0 h1 hg1 hGA
  · have hσ' (z : C.Domain) (hz : z ∈ Q ∪ tsupport g) : W z ∈ interior Ω ∧
        ∀ᶠ z' in 𝓝 z, σ (W z').1 (W z').2 = 0 := hz.elim (hQσ z) (hgσ z)
    have h1 := (hI (φ := fun t y => ‖w' t y - w t y‖ ^ 2) (F := fun z : surface C =>
      ‖surfaceOperator C X 0 g z - fderiv ℝ (graphTerm α J (leftMul he v) E C b X z)
        (fieldJet X f z) (fieldJet X g z) - G z‖ ^ 2) (c := κ₀ ^ 4) hσ hd (hQ.union hgc)
      (union_subset hQC hgC) hσ' ((hw'.1.continuous.sub hw.1.continuous).norm.pow 2)
      (fun t y => sq_nonneg _) (fun t y h0 h => by
        rw [image_union]
        by_cases h2 : w t y = 0
        · exact .inr (hw'N t y h0 fun h3 => h (by simp [h2, h3]))
        · exact .inl (hwQ t y h0 h2)) (fun z => sq_nonneg _) (by positivity)).2.1
      (integrable_norm_surfaceOperator_sub_sq hC.isSurfaceField hLc hG (hGs.trans hQC) hg hgC)
      fun z hz => by
        refine (pow_le_pow_left₀ (norm_nonneg _) ((hηw z z.2 (hσ' z hz).1 (hσ' z hz).2).2 _ _
          (hGw z z.2 (hσ' z hz).1 (hσ' z hz).2)) 2).trans_eq ?_
        ring
    exact le_sq_mul_of_le_add (by positivity) hK₃ hA hG0 rfl h1 hg2 hGA

variable {ι : Type*} [Finite ι] {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
  (hTd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
  (hk : ∀ i, 1 < k i → 1 < m i ∧ 1 < m' i)

include hTd hk

/-- **The equation along a regular surface** where a current is simple. -/
theorem exists_isSolvable_graph {S₀ : ℝ} (hWT : ∀ z ∈ C.interior, S₀ < |(W z).1| →
      ∃ i, (W z).2 ∈ (T i).image ((T i).radius / 4)) :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → ∃ l₀ : ℝ, ∀ {S l r d : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}
      {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, S₀ ≤ S → l₀ ≤ l →
      VortexEnd.IsNormalTube he u v T k m m' ν a a' S l r d σ P B foot R →
      let Z : Set (ℝ × Y) := W '' C.interior
      (∀ p ∈ simpleRegion T k m m' (S + 2 * l) r (1 / 2), p ∈ Z → σ p.1 p.2 = 0) →
      (∀ p ∈ Z, |p.1| ≤ S + 2 * l → ∀ i, 1 < k i → p.2 ∉ (T i).image (2 * r)) →
        IsSolvable he u (fun _ => v) σ P B d foot
          (curveRegion σ d foot (Z ∩ simpleRegion T k m m' (S + l) r (1 / 2)))
          (curveRegion σ d foot (Z ∩ simpleRegion T k m m' (S + 2 * l - 1) r (1 / 2))) K δ := by
  obtain ⟨K, hK⟩ := exists_forall_isSolvable_of_cutoff (he := he) hu hu0 hv hv1 hC hbox hcover hf hW
    hfr hWi hWJ hθ hθs hR
  refine ⟨K, fun δ hδ => ?_⟩
  obtain ⟨c, hc, h⟩ := hK δ hδ
  refine ⟨4 + 2 / c + |S₀|, ?_⟩
  intro S l r d σ P B foot R hS hl hN Z hσZ hZr
  have hc2 : 0 < 2 / c := by positivity
  have hl4 : 4 ≤ l := by linarith [abs_nonneg S₀]
  have hSl : 0 < S + l := by linarith [neg_abs_le S₀]
  have hcl : 2 / (l - 3) ≤ c := by
    rw [div_le_iff₀ (by linarith), mul_comm, ← div_le_iff₀ hc]
    linarith [abs_nonneg S₀]
  have hZ (p : ℝ × Y) (hp : p ∈ Z) (hpS : S₀ < |p.1|) :
      ∃ i, p.2 ∈ (T i).image ((T i).radius / 4) := by
    obtain ⟨z, hz, rfl⟩ := hp
    exact hWT z hz hpS
  obtain ⟨-, -, -, -, hCs, -⟩ := hC.isCurve
  obtain ⟨r', hr', hfr'⟩ := hfr
  have hWs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ W C.interior :=
    hW ▸ contMDiffOn_moved hbox hcover hCs hf fun z hz =>
      (norm_fst_le (fieldJet X f z)).trans_lt ((hfr' z hz).trans_lt hr')
  obtain ⟨β, hβ, hβφ, hβ1, hβ0⟩ := exists_slowCutoff he hTd hk hZ hN.pos hN.lt_radius hS hSl hZr hl4
  refine h (β := β) hN.isNormalSection hN.isRetraction hN.exists_norm_le (fun p hp hpZ => ?_)
    (inter_subset_inter_right _ fun p hp i => ⟨(hp i).1, fun h1 h2 => (hp i).2.1 h1 (by linarith),
      fun h1 h2 => (hp i).2.2 h1 (by linarith)⟩) inter_subset_left (fun z hz hzZ => ?_) hβ
    (fun p hp => hβ1 p hp.1 hp.2) (fun z hz => ?_) fun z hz hzZ => hβ0 _ ⟨z, hz, rfl⟩ fun h1 =>
      hzZ ⟨⟨z, hz, rfl⟩, h1⟩
  · have h1 := (hN.mem_simpleRegion p (2 * l - 1) hp ⟨by linarith, le_rfl⟩).2
    rw [← add_sub_assoc, sub_add_cancel] at h1
    exact h1 hpZ.2
  · have h1 := mem_interior_simpleRegion he hTd hk hZ hN.pos hN.lt_radius hS hSl hZr (by linarith)
      hzZ.1 hzZ.2
    refine ⟨h1, ?_⟩
    filter_upwards [isOpen_punctured.mem_nhds hz, (hWs.contMDiffAt (isOpen_punctured.mem_nhds
      hz)).continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds h1)] with z' h2 h3
    exact hσZ _ (interior_subset h3) ⟨z', h2, rfl⟩
  · obtain ⟨φ, h1, h2, h3⟩ := hβφ _ ⟨z, hz, rfl⟩
    exact ⟨φ, h1, fun t => (h2 t).trans hcl, h3⟩

end SeibergWitten.VortexSurface
