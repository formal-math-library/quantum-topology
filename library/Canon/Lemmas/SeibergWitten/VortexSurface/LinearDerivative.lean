/-
Sections of a line bundle whose derivative at the zeros becomes complex linear.
-/
import Canon.Lemmas.SeibergWitten.SpinorFlow.UnitSpinors
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedRules
import Canon.Lemmas.SeibergWitten.VortexSurface.Conormal
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalMap
import Canon.Lemmas.SeibergWitten.VortexSurface.Steady

/-!
# Complex linear derivatives

Let the zeros of a section of a line bundle on `ℝ × Y` be a complex curve that the section meets
positively. After a linear change of the section its derivative at the zeros is complex linear.

## Main results

* `SeibergWitten.VortexSurface.exists_le_normalVector_apply`: linear changes keep the zeros
  transverse.
* `SeibergWitten.VortexSurface.exists_defect_eq_zero`: derivatives become complex linear.
-/

open SeibergWitten.LargeField Set
open SeibergWitten.SpinorFlow (exists_unit_spinor)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

section Algebra

variable {v n : Fin 3 → ℝ}

private theorem imQ_mul_imQ_mul (hv : v ⬝ᵥ v = 1) (w : ℍ[ℝ]) : imQ v * (imQ v * w) = -w := by
  rw [← mul_assoc, imQ_mul_self_of_dotProduct_self hv, neg_one_mul]

private theorem mul_norm_le {m : ℝ} {a b : ℍ[ℝ]} (h : m * ‖a‖ ^ 2 ≤ ⟪b, a⟫) : m * ‖a‖ ≤ ‖b‖ := by
  rcases (norm_nonneg a).eq_or_lt with h0 | h0
  · simp [← h0]
  · refine le_of_mul_le_mul_right ?_ h0
    rw [mul_assoc, ← sq]
    exact h.trans (real_inner_le_norm _ _)

/-- On the line bundle the skew maps are the multiples of the complex structure. -/
private theorem exists_eq_smul_imQ_mul (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) {K : ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hK : ∀ w, ⟪K w, w⟫ = 0) (hKn : ∀ w, imQ v * K w = K w * imQ n) :
    ∃ δ : ℝ, ∀ w, imQ v * w = w * imQ n → K w = δ • (imQ v * w) := by
  obtain ⟨a, ha1, ha⟩ := exists_unit_spinor hv hn
  have h1 := hK (a + imQ v * a)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hK, hK, zero_add, add_zero] at h1
  have h2 := eq_inner_smul_add hn ha (hKn a) ha1
  have h3 := eq_inner_smul_add hn ha (hKn (imQ v * a)) ha1
  rw [real_inner_comm, hK, zero_smul, zero_add, real_inner_comm] at h2
  rw [real_inner_comm _ (imQ v * a), hK, zero_smul, add_zero, real_inner_comm,
    eq_neg_of_add_eq_zero_right h1] at h3
  refine ⟨⟪K a, imQ v * a⟫, fun w hw => ?_⟩
  generalize ⟪K a, imQ v * a⟫ = δ at h2 h3 ⊢
  rw [eq_inner_smul_add hn ha hw ha1, map_add, map_smul, map_smul, h2, h3, mul_add, mul_smul_comm,
    mul_smul_comm, imQ_mul_imQ_mul hv]
  module

/-- The map of the line bundle after which the derivative `D` is complex linear. -/
private def turn (v n : Fin 3 → ℝ) (D : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  .mul ℝ ℍ[ℝ] (imQ v) ∘L alphaCLM v n ∘L D ∘L
    (.mul ℝ ℍ[ℝ] (imQ v) ∘L adjointMap D - adjointMap D ∘L .mul ℝ ℍ[ℝ] (imQ v)) ∘L alphaCLM v n

variable {D : ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

private theorem turn_apply (w : ℍ[ℝ]) : turn v n D w = imQ v * alphaCLM v n
    (D (imQ v * D.adjoint (alphaCLM v n w) - D.adjoint (imQ v * alphaCLM v n w))) := rfl

private theorem le_inner_turn (hn : n ⬝ᵥ n = 1) {w : ℍ[ℝ]} (hw : imQ v * w = w * imQ n) :
    -⟪imQ v * w, D (imQ v * D.adjoint w)⟫ ≤ ⟪turn v n D w, w⟫ := by
  have h1 : imQ v * (imQ v * w) = imQ v * w * imQ n := by rw [mul_assoc, ← hw]
  have h2 : ⟪D (D.adjoint (imQ v * w)), imQ v * w⟫ = ‖D.adjoint (imQ v * w)‖ ^ 2 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  rw [turn_apply, alphaCLM_eq_self hn hw, inner_imQ_mul v (alphaCLM v n _), inner_alphaCLM,
    alphaCLM_eq_self hn h1, map_sub, inner_sub_left, h2, real_inner_comm (imQ v * w)]
  linarith [sq_nonneg ‖D.adjoint (imQ v * w)‖]

/-- The derivative after the change. -/
private theorem turn_comp (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (hD : ∀ h, imQ v * D h = D h * imQ n) (hker : ∀ a, D a = 0 → D (imQ v * a) = 0) {δ : ℝ}
    (h0 : δ ≠ 0)
    (hδ : ∀ w, imQ v * w = w * imQ n → D (imQ v * D.adjoint w) = δ • (imQ v * w)) (h : ℍ[ℝ]) :
    turn v n D (D h) = -δ • (D h + imQ v * D (imQ v * h)) := by
  have h1 : imQ v * (imQ v * D h) = imQ v * D h * imQ n := by rw [mul_assoc, ← hD]
  have h2 : D (D.adjoint (imQ v * D h)) = δ • D (imQ v * h) := by
    set q := imQ v * h - δ⁻¹ • D.adjoint (imQ v * D h) with hq
    have h3 : D (imQ v * q) = 0 := by
      rw [hq, mul_sub, mul_smul_comm, map_sub, map_smul, hδ _ h1, imQ_mul_imQ_mul hv,
        imQ_mul_imQ_mul hv, inv_smul_smul₀ h0, map_neg, sub_self]
    have h4 := hker _ h3
    rw [imQ_mul_imQ_mul hv, map_neg, neg_eq_zero, hq, map_sub, map_smul, sub_eq_zero] at h4
    rw [h4, smul_inv_smul₀ h0]
  rw [turn_apply, alphaCLM_eq_self hn (hD _), alphaCLM_eq_self hn (hD _), map_sub, hδ _ (hD h), h2,
    mul_sub, mul_smul_comm, mul_smul_comm, imQ_mul_imQ_mul hv]
  module

/-- The length of a complex linear derivative. -/
private theorem sum_norm_sq_eq (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (hD : ∀ h, imQ v * D h = D h * imQ n) (hDv : ∀ h, D (imQ v * h) = -(imQ v * D h)) {δ : ℝ}
    (hδ : ∀ w, imQ v * w = w * imQ n → D (imQ v * D.adjoint w) = δ • (imQ v * w)) :
    ∑ k, ‖D (unit k)‖ ^ 2 = -2 * δ := by
  obtain ⟨a, ha1, ha⟩ := exists_unit_spinor hv hn
  have h1 : imQ v * (imQ v * a) = imQ v * a * imQ n := by rw [mul_assoc, ← ha]
  have h2 {w : ℍ[ℝ]} (hw : imQ v * w = w * imQ n) (hw1 : ‖w‖ = 1) :
      ∑ k, ⟪w, D (unit k)⟫ ^ 2 = -δ := by
    have h3 := congrArg (imQ v * ·) ((hDv _).symm.trans (hδ w hw))
    simp only [mul_neg, imQ_mul_imQ_mul hv, neg_neg, mul_smul_comm] at h3
    have h4 := unitBasis.sum_inner_mul_inner (D.adjoint w) (D.adjoint w)
    simp only [unitBasis_apply] at h4
    rw [ContinuousLinearMap.adjoint_inner_left, h3, inner_smul_right, inner_neg_right,
      real_inner_self_eq_norm_sq, hw1] at h4
    refine (Finset.sum_congr rfl fun k _ => ?_).trans (h4.trans (by ring))
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm w, sq]
  have h3 (h : ℍ[ℝ]) : ‖D h‖ ^ 2 = ⟪a, D h⟫ ^ 2 + ⟪imQ v * a, D h⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 1 [eq_inner_smul_add hn ha (hD h) ha1]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    ring
  simp only [h3, Finset.sum_add_distrib]
  rw [h2 ha ha1, h2 h1 (by rw [norm_mul, norm_imQ hv, ha1, one_mul])]
  ring

end Algebra

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ}

include he in
/-- The inverse of a function, where it is not small. -/
private theorem exists_inv {τ : ℝ → Y → ℝ} (hτ : IsSteady e τ) (h0 : ∀ t y, 0 ≤ τ t y) {c : ℝ}
    (hc : 0 < c) : ∃ g : ℝ → Y → ℝ, IsSteady e g ∧ (∃ m > 0, ∀ t y, m ≤ g t y) ∧
      ∀ t y, c ≤ τ t y → g t y * τ t y = 1 := by
  obtain ⟨M, hM⟩ := hτ.exists_norm_le []
  let r (x : ℝ) : ℝ := x + c * (1 - Real.smoothTransition (x / c))
  have hr : ContDiff ℝ ∞ r := contDiff_id.add (contDiff_const.mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (by fun_prop))))
  have hr1 (x : ℝ) : 0 ≤ c * (1 - Real.smoothTransition (x / c)) :=
    mul_nonneg hc.le (sub_nonneg.2 (Real.smoothTransition.le_one _))
  have hr0 {x : ℝ} (hx : 0 ≤ x) : 0 < r x := by
    rcases hx.eq_or_lt with rfl | hx
    · simpa [r] using hc
    · exact add_pos_of_pos_of_nonneg hx (hr1 x)
  refine ⟨fun t y => (r (τ t y))⁻¹, hτ.comp he (Φ := fun x => (r x)⁻¹)
    (isOpen_ne_fun hr.continuous continuous_const) (hr.contDiffOn.inv fun x hx => hx)
    (isCompact_Icc (a := 0) (b := M)) (fun x hx => (hr0 hx.1).ne')
    fun t y => ⟨h0 t y, (le_abs_self _).trans (hM t y)⟩,
    ⟨(|M| + c)⁻¹, by positivity, fun t y => inv_anti₀ (hr0 (h0 t y)) ?_⟩, fun t y h => ?_⟩
  · refine add_le_add ((le_abs_self _).trans ((hM t y).trans (le_abs_self M))) ?_
    exact mul_le_of_le_one_right hc.le (sub_le_self _ (Real.smoothTransition.nonneg _))
  · have h1 : r (τ t y) = τ t y := by
      simp [r, Real.smoothTransition.one_of_one_le ((one_le_div hc).2 h)]
    exact (congrArg (·⁻¹ * τ t y) h1).trans (inv_mul_cancel₀ (hc.trans_le h).ne')

private theorem isSteady_turn (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : IsSteady e v) {σ : ℝ → Y → ℍ[ℝ]} (hσ : IsSteady e σ) :
    IsSteady e fun t y => turn (v t y) (direction he u y) (derivMap e σ (t, y)) := by
  have h0 {L L' : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (h : IsSteady e L) (h' : IsSteady e L') :
      IsSteady e fun t y => L t y ∘L L' t y := h.bilin he h' (.compL ℝ ℍ[ℝ] ℍ[ℝ] ℍ[ℝ])
  have h1 : IsSteady e fun t y => ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (v t y)) :=
    (hv.clm he imQCLM).clm he (.mul ℝ ℍ[ℝ])
  have h2 : IsSteady e fun t y => derivMap e σ (t, y) := .sum he Finset.univ fun k =>
    (hσ.pathDeriv he k).clm he (.smulRightL ℝ ℍ[ℝ] ℍ[ℝ] (innerSL ℝ (unit k)))
  have h3 : IsSteady e fun t y => alphaCLM (v t y) (direction he u y) :=
    .smul he (.const he contMDiff_const) (.sub he (.const he contMDiff_const) (h0 h1 (.const he
      (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip ∘L imQCLM).contMDiff.comp hn))))
  have h4 := h2.clm (G := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) he adjointMap
  exact h0 h1 (h0 h3 (h0 h2 (h0 ((h0 h1 h4).sub he (h0 h4 h1)) h3)))

omit [T2Space Y] [CompactSpace Y] in
/-- **Linear changes** of a section keep its zeros transverse, uniformly on the set `A`. -/
theorem exists_le_normalVector_apply {σ : ℝ → Y → ℍ[ℝ]} (hσ : IsSteady e σ)
    {S : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hS : IsSteady e S) {A : Set (ℝ × Y)} {m : ℝ} (hm : 0 < m)
    (hSm : ∀ p ∈ A, m * ‖σ p.1 p.2‖ ≤ ‖S p.1 p.2 (σ p.1 p.2)‖ ∧ ∀ w : ℍ[ℝ],
      imQ (v p.1 p.2) * w = w * imQ (direction he u p.2) → ∃ w' : ℍ[ℝ],
        imQ (v p.1 p.2) * w' = w' * imQ (direction he u p.2) ∧ m * ‖w‖ ≤ ‖w'‖ ∧
          ∀ x, ⟪x, w'⟫ = ⟪S p.1 p.2 x, w⟫)
    (h : ∃ c > 0, ∀ p ∈ A, ‖σ p.1 p.2‖ < c → ∀ w : ℍ[ℝ],
      imQ (v p.1 p.2) * w = w * imQ (direction he u p.2) →
        c * ‖w‖ ≤ ‖normalVector e σ p.1 p.2 w‖) :
    ∃ c > 0, ∀ p ∈ A, ‖S p.1 p.2 (σ p.1 p.2)‖ < c → ∀ w : ℍ[ℝ],
      imQ (v p.1 p.2) * w = w * imQ (direction he u p.2) →
        c * ‖w‖ ≤ ‖normalVector e (fun t y => S t y (σ t y)) p.1 p.2 w‖ := by
  obtain ⟨c, hc, h⟩ := h
  choose C hC using fun k : Fin 4 => hS.exists_norm_le [k]
  set K := ∑ k, |C k|
  have hK : 0 ≤ K := by positivity
  set r := min c (c * m / (2 * (K + 1)))
  refine ⟨min (m * r) (c * m / 2), by positivity, fun p hp hσp w hw => ?_⟩
  have h2 : ‖σ p.1 p.2‖ < r := lt_of_mul_lt_mul_left
    ((hSm p hp).1.trans_lt (hσp.trans_le (min_le_left _ _))) hm.le
  obtain ⟨w', hw', h5, h4⟩ := (hSm p hp).2 w hw
  have h6 : ‖normalVector e (fun t y => S t y (σ t y)) p.1 p.2 w - normalVector e σ p.1 p.2 w'‖ ≤
      K * ‖σ p.1 p.2‖ * ‖w‖ := by
    rw [normalVector, normalVector, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun k _ => ?_
    have h7 := hS.pathDeriv_bilin (t := p.1) (y := p.2) hσ.1 (.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ])) (unit k)
    have h8 : ⟪pathDeriv e (fun t y => S t y (σ t y)) p.1 p.2 (unit k), w⟫ -
        ⟪pathDeriv e σ p.1 p.2 (unit k), w'⟫ =
          ⟪pathDeriv e S p.1 p.2 (unit k) (σ p.1 p.2), w⟫ := by
      rw [h4, sub_eq_iff_eq_add, ← inner_add_left]
      exact congrArg (⟪·, w⟫) h7
    rw [← sub_smul, h8, norm_smul, norm_unit, mul_one]
    refine (norm_inner_le_norm _ _).trans ?_
    gcongr
    exact (pathDeriv e S p.1 p.2 (unit k)).le_of_opNorm_le ((hC k _ _).trans (le_abs_self _)) _
  have h7 := h p hp (h2.trans_le (min_le_left _ _)) w' hw'
  have h8 : K * ‖σ p.1 p.2‖ ≤ c * m / 2 := by
    have h8 := h2.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h8
    nlinarith [norm_nonneg (σ p.1 p.2)]
  linarith [norm_le_norm_add_norm_sub (normalVector e (fun t y => S t y (σ t y)) p.1 p.2 w)
    (normalVector e σ p.1 p.2 w'), mul_le_mul_of_nonneg_left h5 hc.le,
    mul_le_mul_of_nonneg_right h8 (norm_nonneg w),
    mul_le_mul_of_nonneg_right (min_le_right (m * r) (c * m / 2)) (norm_nonneg w)]

/-- **Derivatives become complex linear** after a linear change of the section, if the zeros are a
complex curve that the section meets positively.  Where the zeros were uniformly transverse, they
remain so. -/
theorem exists_defect_eq_zero (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv : IsSteady e v)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {σ : ℝ → Y → ℍ[ℝ]} (hσ : IsSteady e σ)
    (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y)) {χ : ℝ → Y → ℝ}
    (hχ : IsSteady e χ) (hχ01 : ∀ t y, χ t y ∈ Icc 0 1) {c : ℝ} (hc : 0 < c)
    (h : ∀ t y, χ t y ≠ 0 → ‖σ t y‖ < c → ∀ w : ℍ[ℝ],
      imQ (v t y) * w = w * imQ (direction he u y) → c * ‖w‖ ^ 2 ≤
        -⟪imQ (v t y) * w, pathDeriv e σ t y (imQ (v t y) * normalVector e σ t y w)⟫)
    (hJ : ∀ t y, χ t y = 1 → σ t y = 0 → ∀ a, pathDeriv e σ t y a = 0 →
      pathDeriv e σ t y (imQ (v t y) * a) = 0) :
    ∃ σ' : ℝ → Y → ℍ[ℝ], IsSteady e σ' ∧
      (∀ t y, imQ (v t y) * σ' t y = σ' t y * imQ (direction he u y)) ∧
      (∃ C, ∀ t y, ‖σ t y‖ ≤ C * ‖σ' t y‖ ∧ ‖σ' t y‖ ≤ C * ‖σ t y‖) ∧
      (∀ t y, χ t y = 0 ∨ c ≤ ‖σ t y‖ → σ' t y = σ t y) ∧
      (∀ t y, χ t y = 1 → σ' t y = 0 → ∀ a, defect e (v t) σ' t y a = 0) ∧
      (∀ t y, σ t y = 0 → (∀ a, defect e (v t) σ t y a = 0) →
        ∀ a, pathDeriv e σ' t y a = pathDeriv e σ t y a) ∧
      ∀ A : Set (ℝ × Y), (∃ c > 0, ∀ p ∈ A, ‖σ p.1 p.2‖ < c → ∀ w : ℍ[ℝ],
        imQ (v p.1 p.2) * w = w * imQ (direction he u p.2) →
          c * ‖w‖ ≤ ‖normalVector e σ p.1 p.2 w‖) →
        ∃ c > 0, ∀ p ∈ A, ‖σ' p.1 p.2‖ < c → ∀ w : ℍ[ℝ],
          imQ (v p.1 p.2) * w = w * imQ (direction he u p.2) →
            c * ‖w‖ ≤ ‖normalVector e σ' p.1 p.2 w‖ := by
  set n := direction he u
  let D (t : ℝ) (y : Y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := derivMap e σ (t, y)
  have hD (t : ℝ) (y : Y) (a : ℍ[ℝ]) : pathDeriv e σ t y a = D t y a :=
    (derivMap_apply σ (t, y) a).symm
  simp only [hD] at hJ ⊢
  simp only [hD, normalVector_eq_adjoint (σ := σ) (_, _)] at h
  let T (t : ℝ) (y : Y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := turn (v t y) (n y) (D t y)
  have hT : IsSteady e T := isSteady_turn hn hv hσ
  have hTn (t : ℝ) (y : Y) (w : ℍ[ℝ]) : imQ (v t y) * T t y w = T t y w * imQ (n y) := by
    rw [turn_apply, mul_assoc, ← imQ_mul_alphaCLM (hv1 t y) (hn1 y)]
  -- the derivative at the zeros
  have hDn {t : ℝ} {y : Y} (h0 : σ t y = 0) (a : ℍ[ℝ]) :
      imQ (v t y) * D t y a = D t y a * imQ (n y) := by
    have h1 := pathDeriv_line hn hv.contMDiff hσ.contMDiff hσv (t, y) a
    rwa [h0, mul_zero, zero_mul, zero_add, add_zero, hD] at h1
  have hδ {t : ℝ} {y : Y} (hχ0 : χ t y ≠ 0) (h0 : σ t y = 0) : ∃ δ ≤ -c,
      ∀ w, imQ (v t y) * w = w * imQ (n y) →
        D t y (imQ (v t y) * (D t y).adjoint w) = δ • (imQ (v t y) * w) := by
    have hK (w : ℍ[ℝ]) : ⟪D t y (imQ (v t y) * (D t y).adjoint w), w⟫ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      linarith [inner_imQ_mul (v t y) ((D t y).adjoint w) ((D t y).adjoint w),
        real_inner_comm (imQ (v t y) * (D t y).adjoint w) ((D t y).adjoint w)]
    obtain ⟨δ, hδ⟩ := exists_eq_smul_imQ_mul (hv1 t y) (hn1 y)
      (K := D t y ∘L .mul ℝ ℍ[ℝ] (imQ (v t y)) ∘L adjointMap (D t y)) hK fun w => hDn h0 _
    obtain ⟨a, ha1, ha⟩ := exists_unit_spinor (hv1 t y) (hn1 y)
    have h1 := h t y hχ0 (by rwa [h0, norm_zero]) a ha
    have h2 : D t y (imQ (v t y) * (D t y).adjoint a) = δ • (imQ (v t y) * a) := hδ a ha
    rw [h2, inner_smul_right, real_inner_self_eq_norm_sq, norm_mul, norm_imQ (hv1 t y), ha1] at h1
    exact ⟨δ, by linarith, hδ⟩
  -- the factor
  let τ (t : ℝ) (y : Y) : ℝ := ∑ k, ‖D t y (unit k)‖ ^ 2
  have hτ : IsSteady e τ := by
    have h1 := IsSteady.sum he Finset.univ fun k =>
      (hσ.pathDeriv he k).inner he (hσ.pathDeriv he k)
    simpa only [hD, real_inner_self_eq_norm_sq] using! h1
  obtain ⟨g, hg, ⟨m, hm, hmg⟩, hgτ⟩ := exists_inv (he := he) hτ (fun t y => by positivity) hc
  -- the cut-off
  let ρ (t : ℝ) (y : Y) : ℝ := χ t y * Real.smoothTransition (1 - ⟪σ t y, σ t y⟫ / c ^ 2)
  have hρ : IsSteady e ρ := by
    obtain ⟨M, hM⟩ := (hσ.inner he hσ).exists_norm_le []
    exact hχ.smul he ((hσ.inner he hσ).comp he
      (Φ := fun x => Real.smoothTransition (1 - x / c ^ 2)) isOpen_univ
      (Real.smoothTransition.contDiff.comp (by fun_prop)).contDiffOn
      (isCompact_closedBall (0 : ℝ) M) (subset_univ _) fun t y =>
        mem_closedBall_zero_iff.2 (hM t y))
  have hρ0 (t : ℝ) (y : Y) (h : χ t y = 0 ∨ c ≤ ‖σ t y‖) : ρ t y = 0 := by
    rcases h with h | h
    · simp [ρ, h]
    · refine mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ?_))
      rw [real_inner_self_eq_norm_sq, one_le_div (by positivity)]
      gcongr
  have hρσ {t : ℝ} {y : Y} (h0 : σ t y = 0) : ρ t y = χ t y := by
    simp [ρ, h0]
  have hρ01 (t : ℝ) (y : Y) : 0 ≤ ρ t y ∧ ρ t y ≤ 1 :=
    ⟨mul_nonneg (hχ01 t y).1 (Real.smoothTransition.nonneg _),
      mul_le_one₀ (hχ01 t y).2 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
  -- the new section
  let S (t : ℝ) (y : Y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := .id ℝ ℍ[ℝ] + ρ t y • (g t y • T t y - .id ℝ ℍ[ℝ])
  have hSw (t : ℝ) (y : Y) (w : ℍ[ℝ]) : S t y w = w + ρ t y • (g t y • T t y w - w) := rfl
  have hid : IsSteady e fun (_ : ℝ) (_ : Y) => ContinuousLinearMap.id ℝ ℍ[ℝ] :=
    .const he contMDiff_const
  have hS : IsSteady e S := hid.add he (hρ.smul he ((hg.smul he hT).sub he hid))
  have hd {t : ℝ} {y : Y} (h0 : σ t y = 0) (a : ℍ[ℝ]) :
      pathDeriv e (fun t y => S t y (σ t y)) t y a = S t y (D t y a) := by
    rw [← hD]
    exact hS.pathDeriv_bilin_of_eq_zero hσ.1 (.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ])) h0 a
  have hle (t : ℝ) (y : Y) {w : ℍ[ℝ]} (hw : imQ (v t y) * w = w * imQ (n y)) :
      min 1 (m * c) * ‖w‖ ^ 2 ≤ ⟪S t y w, w⟫ := by
    have h1 : ρ t y * (min 1 (m * c) * ‖w‖ ^ 2) ≤ ρ t y * (g t y * ⟪T t y w, w⟫) := by
      rcases eq_or_ne (ρ t y) 0 with h0 | h0
      · simp [h0]
      have h1 := (h t y (fun h2 => h0 (hρ0 t y (.inl h2)))
        (lt_of_not_ge fun h2 => h0 (hρ0 t y (.inr h2))) w hw).trans (le_inner_turn (hn1 y) hw)
      refine mul_le_mul_of_nonneg_left ?_ (hρ01 t y).1
      calc min 1 (m * c) * ‖w‖ ^ 2 ≤ m * (c * ‖w‖ ^ 2) := by
            rw [← mul_assoc]
            gcongr
            exact min_le_right _ _
        _ ≤ g t y * ⟪T t y w, w⟫ := mul_le_mul (hmg t y) h1 (by positivity) (hm.le.trans (hmg t y))
    have h2 : (1 - ρ t y) * (min 1 (m * c) * ‖w‖ ^ 2) ≤ (1 - ρ t y) * ‖w‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) (min_le_left _ _))
        (sub_nonneg.2 (hρ01 t y).2)
    rw [hSw, inner_add_left, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    linarith
  have hm0 : 0 < min 1 (m * c) := lt_min one_pos (by positivity)
  have hle' (t : ℝ) (y : Y) : min 1 (m * c) * ‖σ t y‖ ≤ ‖S t y (σ t y)‖ :=
    mul_norm_le (hle t y (hσv t y))
  obtain ⟨B, hB⟩ := hS.exists_norm_le []
  refine ⟨fun t y => S t y (σ t y), hS.apply he hσ, fun t y => ?_, ?_, fun t y h0 => ?_,
    fun t y h1 h0 a => ?_, fun t y h0 h1 a => ?_, fun A => ?_⟩
  · simp only [hSw, mul_add, mul_smul_comm, mul_sub, hTn, hσv, add_mul, smul_mul_assoc, sub_mul]
  · refine ⟨max (min 1 (m * c))⁻¹ B, fun t y => ⟨?_, ?_⟩⟩
    · refine ((le_inv_mul_iff₀ hm0).2 (hle' t y)).trans ?_
      gcongr
      exact le_max_left _ _
    · refine ((S t y).le_of_opNorm_le (hB t y) _).trans ?_
      gcongr
      exact le_max_right _ _
  · simp [hSw, hρ0 t y h0]
  · have hσ0 : σ t y = 0 := by
      have h2 := hle' t y
      rw [show S t y (σ t y) = 0 from h0, norm_zero] at h2
      exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h2 hm0)
    obtain ⟨δ, hδc, hδ⟩ := hδ (h1 ▸ one_ne_zero) hσ0
    have h2 (x : ℍ[ℝ]) : T t y (D t y x) = _ :=
      turn_comp (hv1 t y) (hn1 y) (hDn hσ0) (hJ t y h1 hσ0) (by linarith) hδ x
    rw [defect, hd hσ0, hd hσ0, hSw, hSw, hρσ hσ0, h1, h2, h2, imQ_mul_imQ_mul (hv1 t y), map_neg]
    simp only [one_smul, add_sub_cancel, mul_smul_comm, mul_add, imQ_mul_imQ_mul (hv1 t y), mul_neg]
    module
  · rw [hd h0, hSw, hρσ h0]
    rcases eq_or_ne (χ t y) 0 with h2 | h2
    · simp [h2]
    obtain ⟨δ, hδc, hδ⟩ := hδ h2 h0
    have h3 (a : ℍ[ℝ]) : D t y (imQ (v t y) * a) = -(imQ (v t y) * D t y a) := by
      rw [← hD, ← hD]
      exact eq_neg_of_add_eq_zero_left (h1 a)
    have h4 : τ t y = -2 * δ := sum_norm_sq_eq (hv1 t y) (hn1 y) (hDn h0) h3 hδ
    have h5 : T t y (D t y a) = _ := turn_comp (hv1 t y) (hn1 y) (hDn h0)
      (fun a ha => by rw [h3, ha, mul_zero, neg_zero]) (by linarith) hδ a
    have h6 := hgτ t y (by linarith)
    rw [h4] at h6
    rw [h5, h3, mul_neg, imQ_mul_imQ_mul (hv1 t y), neg_neg, ← two_smul ℝ, smul_smul, smul_smul,
      show g t y * -δ * 2 = 1 by linarith, one_smul, sub_self, smul_zero, add_zero]
  · refine exists_le_normalVector_apply hσ hS hm0 fun p _ => ⟨hle' p.1 p.2, fun w hw => ?_⟩
    have h1 (x : ℍ[ℝ]) : ⟪x, alphaCLM (v p.1 p.2) (n p.2) ((S p.1 p.2).adjoint w)⟫ =
        ⟪S p.1 p.2 x, w⟫ := by
      have h2 : T p.1 p.2 (alphaCLM (v p.1 p.2) (n p.2) x) = T p.1 p.2 x := by
        rw [turn_apply, turn_apply,
          alphaCLM_eq_self (hn1 _) (imQ_mul_alphaCLM (hv1 p.1 p.2) (hn1 _) x)]
      have h3 : ⟪alphaCLM (v p.1 p.2) (n p.2) x, w⟫ = ⟪x, w⟫ := by
        rw [inner_alphaCLM, alphaCLM_eq_self (hn1 _) hw]
      rw [← inner_alphaCLM, ContinuousLinearMap.adjoint_inner_right, hSw, hSw, h2]
      simp only [inner_add_left, real_inner_smul_left, inner_sub_left, h3]
    exact ⟨_, imQ_mul_alphaCLM (hv1 _ _) (hn1 _) _, mul_norm_le ((hle _ _ hw).trans_eq
      ((h1 w).symm.trans (real_inner_comm _ _))), h1⟩

end SeibergWitten.VortexSurface
