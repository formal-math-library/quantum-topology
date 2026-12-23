/-
Bordered equations on surfaces near holomorphic curves.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderedApproximation
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedHessian
import Canon.Lemmas.SeibergWitten.VortexSurface.FunctionBorder
import Canon.Lemmas.SeibergWitten.VortexSurface.FunctionVectors
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphsEquation

/-!
# Bordered equations on surfaces near holomorphic curves

Let finitely many disjoint surfaces near holomorphic curves carry the zeros of a normal section. If
the deformed linearised equation on these surfaces, with finitely many further unknowns and
equations, is invertible, then the corresponding equations of normal fields can be solved
approximately. The bound for the solutions depends on the surfaces, not on the section.

## Main result

* `SeibergWitten.VortexSurface.exists_forall_isBorderedSolvable`.
-/

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold MeasureTheory
open MonopoleFloer Set SeibergWitten.LargeField Topology
open scoped ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

universe u

namespace SeibergWitten.VortexSurface

/-- Products with the values of an approximate solution. -/
private theorem le_two_mul_setIntegral_add {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {Q : Set S} (hQ : MeasurableSet Q) {c r : S → ℂ} {F F' : S → ℝ} {n : ℕ} {y t : Fin n → ℝ}
    {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 < ε) (hεM : ε * (M ^ 3 * (M ^ 3 + n + 1)) ≤ 1 / 2)
    (hc : Integrable (fun z => ‖c z‖ ^ 2) μ) (hr : Integrable (fun z => ‖r z‖ ^ 2) μ)
    (hF : IntegrableOn F Q μ) (hF' : IntegrableOn F' Q μ) (hcQ : ∀ z ∉ Q, c z = 0)
    (h : ∀ z ∈ Q, ‖c z‖ ^ 2 ≤ M ^ 3 * F z ∧ |F' z - F z| ≤ M ^ 3 * (‖c z‖ * ‖r z‖)) :
    let A := ∫ z, ‖c z‖ ^ 2 ∂μ + ∑ j, y j ^ 2
    let N := ∫ z in Q, F z ∂μ + ∑ j, y j ^ 2
    ∫ z, ‖r z‖ ^ 2 ∂μ ≤ ε ^ 2 * A → (∀ j, t j ^ 2 ≤ ε ^ 2 * A) →
      A ≤ M ^ 3 * N ∧ N ≤ 2 * (∫ z in Q, F' z ∂μ + ∑ j, y j * (y j + t j)) := by
  intro A N hrA ht
  have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ hM
  have hy : 0 ≤ ∑ j, y j ^ 2 := by positivity
  have hcA : ∫ z, ‖c z‖ ^ 2 ∂μ ≤ A := le_add_of_nonneg_right hy
  have hyA : ∑ j, y j ^ 2 ≤ A := le_add_of_nonneg_left (by positivity)
  have hA0 : 0 ≤ A := hy.trans hyA
  have h1 : A ≤ M ^ 3 * N := by
    have h2 : ∫ z, ‖c z‖ ^ 2 ∂μ ≤ M ^ 3 * ∫ z in Q, F z ∂μ := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q) fun z hz => by simp [hcQ z hz],
        ← integral_const_mul]
      exact setIntegral_mono_on hc.integrableOn (hF.const_mul _) hQ fun z hz => (h z hz).1
    show _ + _ ≤ M ^ 3 * (_ + _)
    nlinarith
  refine ⟨h1, ?_⟩
  have h2 : ∫ z in Q, F z ∂μ - M ^ 3 * (ε * A) ≤ ∫ z in Q, F' z ∂μ := by
    have h3 : ∫ z in Q, F z - F' z ∂μ ≤
        ∫ z, M ^ 3 * (ε / 2 * ‖c z‖ ^ 2 + (2 * ε)⁻¹ * ‖r z‖ ^ 2) ∂μ := by
      have h4 := ((hc.const_mul (ε / 2)).add (hr.const_mul (2 * ε)⁻¹)).const_mul (M ^ 3)
      refine (setIntegral_mono_on (hF.sub hF') h4.integrableOn hQ fun z hz => ?_).trans
        (setIntegral_le_integral h4 (.of_forall fun z => by
          simp only [Pi.add_apply, Pi.zero_apply]
          positivity))
      have h5 := abs_le.1 (h z hz).2
      have h6 : ‖c z‖ * ‖r z‖ ≤ ε / 2 * ‖c z‖ ^ 2 + (2 * ε)⁻¹ * ‖r z‖ ^ 2 := by
        have h7 := sq_nonneg (ε * ‖c z‖ - ‖r z‖)
        have h8 : ε / 2 * ‖c z‖ ^ 2 + (2 * ε)⁻¹ * ‖r z‖ ^ 2 - ‖c z‖ * ‖r z‖ =
            (2 * ε)⁻¹ * (ε * ‖c z‖ - ‖r z‖) ^ 2 := by
          field_simp
          ring
        have h9 : 0 ≤ (2 * ε)⁻¹ * (ε * ‖c z‖ - ‖r z‖) ^ 2 := by positivity
        linarith
      have h7 := mul_le_mul_of_nonneg_left h6 (zero_le_one.trans hM3)
      simp only [Pi.sub_apply, Pi.add_apply]
      linarith
    rw [integral_sub hF hF', integral_const_mul, integral_add (hc.const_mul _) (hr.const_mul _),
      integral_const_mul, integral_const_mul] at h3
    have h4 : ε / 2 * ∫ z, ‖c z‖ ^ 2 ∂μ + (2 * ε)⁻¹ * ∫ z, ‖r z‖ ^ 2 ∂μ ≤ ε * A := by
      have h5 : (2 * ε)⁻¹ * ∫ z, ‖r z‖ ^ 2 ∂μ ≤ (2 * ε)⁻¹ * (ε ^ 2 * A) := by gcongr
      have h6 : (2 * ε)⁻¹ * (ε ^ 2 * A) = ε / 2 * A := by field_simp
      nlinarith
    nlinarith
  have h3 : ∑ j, y j ^ 2 - (n + 1) * (ε * A) ≤ ∑ j, y j * (y j + t j) := by
    have h4 (j : Fin n) : y j ^ 2 - (ε / 2 * y j ^ 2 + ε / 2 * A) ≤ y j * (y j + t j) := by
      have h5 : (2 * ε)⁻¹ * t j ^ 2 ≤ ε / 2 * A := by
        have h6 : (2 * ε)⁻¹ * (ε ^ 2 * A) = ε / 2 * A := by field_simp
        rw [← h6]
        gcongr
        exact ht j
      have h8 : ε / 2 * y j ^ 2 + (2 * ε)⁻¹ * t j ^ 2 + y j * t j =
          (2 * ε)⁻¹ * (ε * y j + t j) ^ 2 := by
        field_simp
        ring
      have h9 : 0 ≤ (2 * ε)⁻¹ * (ε * y j + t j) ^ 2 := by positivity
      nlinarith
    have h5 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h4 j
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
    have h6 : ε / 2 * ∑ j, y j ^ 2 ≤ ε / 2 * A := by gcongr
    have h7 : 0 ≤ ε * A := by positivity
    have h8 : (0 : ℝ) ≤ n := by positivity
    nlinarith
  have h4 : (M ^ 3 + n + 1) * (ε * A) ≤ 1 / 2 * N := by
    have hN : 0 ≤ N := by nlinarith
    calc (M ^ 3 + n + 1) * (ε * A) ≤ (M ^ 3 + n + 1) * (ε * (M ^ 3 * N)) := by gcongr
      _ = ε * (M ^ 3 * (M ^ 3 + n + 1)) * N := by ring
      _ ≤ _ := by gcongr
  have h5 : N = ∫ z in Q, F z ∂μ + ∑ j, y j ^ 2 := rfl
  linarith

/-- The size of a solution. -/
private theorem add_le_sq_mul {A N I S M κ : ℝ} {m : ℕ} (hM : 1 ≤ M) (hA0 : 0 ≤ A)
    (hA : A ≤ M ^ 3 * N) (hI : I ≤ 27 * M ^ 5 * (1 + M) ^ 2 * ((4 / κ) ^ 2 * A))
    (hS : S ≤ m * ((4 / κ) ^ 2 * A)) :
    I + S ≤ (4 * (1 + 27 * M ^ 8 * (1 + M) ^ 2 + M ^ 3) * (1 + m) / κ) ^ 2 * N := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hN : 0 ≤ N := nonneg_of_mul_nonneg_right (hA0.trans hA) (by positivity)
  set p := 27 * M ^ 8 * (1 + M) ^ 2
  set q := 1 + p + M ^ 3
  have hp : 0 ≤ p := by positivity
  have hq : 1 ≤ q * (1 + m) := one_le_mul_of_one_le_of_one_le (by
    have : 0 ≤ M ^ 3 := by positivity
    linarith) (by simp)
  calc I + S ≤ (27 * M ^ 5 * (1 + M) ^ 2 + m) * ((4 / κ) ^ 2 * (M ^ 3 * N)) := by
        rw [add_mul]
        gcongr
        · exact hI.trans (by gcongr)
        · exact hS.trans (by gcongr)
    _ = (p + m * M ^ 3) * ((4 / κ) ^ 2 * N) := by ring
    _ ≤ (q * (1 + m)) ^ 2 * ((4 / κ) ^ 2 * N) := by
        gcongr
        refine le_trans ?_ (le_self_pow₀ hq two_ne_zero)
        have h1 : 0 ≤ (m : ℝ) * p := by positivity
        have h2 : 0 ≤ M ^ 3 := by positivity
        have h3 : (0 : ℝ) ≤ m := by positivity
        simp only [q]
        nlinarith
    _ = _ := by ring

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
  {E : TangentBundle (𝓡 3) Y → Y} {n : ℕ} (G : Fin n → NormalGraph α J (leftMul he v) E)
  (hG : Pairwise fun i j => Disjoint ((G i).map '' (G i).curve.interior)
    ((G j).map '' (G j).curve.interior)) [MeasurableSpace Y] [BorelSpace Y]
  (hB : ∀ k, ∃ K, ∀ z ∈ (G k).curve.interior, ‖graphPart α J (leftMul he v) E (G k).curve
    (G k).frame (G k).field (G k).function 0 z‖ ≤ K) (δ : ℝ)

include hu hu0 hv hv1 hG hB

/-- **Bordered equations on surfaces near holomorphic curves**: if the deformed linearised equation
with further unknowns and equations is invertible, the equations of normal fields have approximate
solutions. -/
theorem exists_forall_isBorderedSolvable : ∃ K : ℝ, ∀ {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
    {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {Z Z' : Set (ℝ × Y)}
    {β : ℝ × Y → ℝ} {θ : ℝ → ℝ} {κ : ℝ} {b : FunctionBorder Y} {X : Matrix (Fin b.n) (Fin b.m) ℝ},
      IsNormalSection he u (fun _ => v) Ω σ P B → IsRetraction e σ d foot R →
      (∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t y h‖ +
        ‖alphaPart (v y) (direction he u y) (pathDeriv e σ t y h)‖)) →
      (∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → foot p ∈ Z' → p ∈ Ω) → Z ⊆ Z' →
      (∀ p ∈ Z, σ p.1 p.2 = 0 → ∃ k, p ∈ (G k).map '' (G k).curve.interior) →
      (∀ k, ∀ z ∈ (G k).curve.interior, (G k).map z ∈ Z' → (G k).map z ∈ interior Ω ∧
        ∀ᶠ z' in 𝓝 z, σ ((G k).map z').1 ((G k).map z').2 = 0) →
      (∀ p, β p ∈ Icc 0 1) → (∀ k, ∀ z ∈ (G k).curve.interior,
        ((G k).map z ∈ Z → β ((G k).map z) = 1) ∧
        (∀ j, b.equation j ((G k).map z).1 ((G k).map z).2 ≠ 0 → β ((G k).map z) = 1) ∧
        (∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, |deriv φ t| ≤ 1) ∧
          ∀ᶠ q in 𝓝 ((G k).map z), β q = φ q.1) ∧
        ((G k).map z ∉ Z' → ∀ᶠ q in 𝓝 ((G k).map z), β q = 0)) →
      (∀ i, IsTestField univ (b.unknown i)) → (∀ j, IsTestField univ (b.equation j)) →
      Continuous θ → ∀ h : IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ), 0 < κ →
      let S := b.lift (graphsOperator h) (functionVector G) (functionForm G) X
      S.IsInvertible → (∀ x, κ * ‖x‖ ≤ ‖S x‖) →
        IsBorderedSolvable he u (fun _ => v) σ P B d foot (curveRegion σ d foot Z)
          (curveRegion σ d foot Z') θ δ b.unknown b.equation X (K * (1 + b.m) / κ) := by
  classical
  choose K₁ hK₁ hK using fun k => exists_norm_graphSpinor_le (he := he) hu hu0 hv hv1 (G k)
  choose K₂ hK₂ using hB
  obtain ⟨K₃, hK₃⟩ := Finite.exists_le fun k => |K₁ k| + |K₂ k|
  set M := 1 + |K₃|
  have hM : 1 ≤ M := le_add_of_nonneg_right (abs_nonneg _)
  have hM1 (k : Fin n) : K₁ k ≤ M := by
    linarith [hK₃ k, le_abs_self (K₁ k), abs_nonneg (K₂ k), le_abs_self K₃]
  have hM2 (k : Fin n) : K₂ k ≤ M := by
    linarith [hK₃ k, le_abs_self (K₂ k), abs_nonneg (K₁ k), le_abs_self K₃]
  have hM1' (k : Fin n) {a : ℝ} (ha : 0 ≤ a) : K₁ k * a ≤ M * a :=
    mul_le_mul_of_nonneg_right (hM1 k) ha
  refine ⟨4 * (1 + 27 * M ^ 8 * (1 + M) ^ 2 + M ^ 3), ?_⟩
  intro Ω σ P B d foot R Z Z' β θ κ b X hσ hd hdc hZΩ hZZ hZW hZσ hβ hβ' hbu hbe hθ h hκ S hS hSκ
    x y hx hxs hxc
  set μ := (surfaceMetric (isSurfaceField_graphs G)).volume
  obtain ⟨Q, c, hQ, hQC, hc, hcs, hxQ, hQx⟩ := exists_function_graphs hu hu0 hv hv1 G hσ hd hZW
    (fun k z hz h => hZσ k z hz (hZZ h)) hx hxs hxc
  set ε := (2 * (M ^ 3 * (M ^ 3 + b.n + 1)))⁻¹
  have hε : 0 < ε := by positivity
  have hεM : ε * (M ^ 3 * (M ^ 3 + b.n + 1)) ≤ 1 / 2 := by
    simp only [ε]
    field_simp
    exact le_rfl
  obtain ⟨g, s, hg, hgs, hgi, hg1, hs1, hri, hr1, hy1⟩ := exists_contMDiffOn_border
    (isSurfaceField_graphs G) h hκ hS hSκ
      (fun i => (exists_memLp_graphUnknown hv hv1 G (hbu i)).2.2.2.1)
      (fun j => (exists_memLp_graphUnknown hv hv1 G (hbe j)).2.2.2.2) hc (hcs.trans hQC) y hε
  obtain ⟨η, w, w', Q', F, F', ⟨hη, hηs, hηv, hw, hw', hww⟩, ⟨hQ', hcQ, hF, hF', hFF⟩, hN, hE, hηg,
    hηe⟩ := exists_field_curveIntegral_eq hu hu0 hv hv1 G hσ hd hG hdc hZΩ hZσ hβ
      (fun k z hz => (hβ' k z hz).2.2) hM (fun k z hz => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hK k z hz
        exact ⟨h1.trans (hM1' k (Real.sqrt_nonneg _)), h2.trans (hM1 k),
          fun g => (h3 g).trans (hM1' k (norm_nonneg _)),
          fun a => (h4 a).trans (hM1' k (norm_nonneg _)), (hK₂ k z hz).trans (hM2 k),
          fun hΩ h0 c => ⟨(h5 hσ (interior_subset hΩ) h0 c).1.trans (hM1' k (norm_nonneg _)),
            (h5 hσ (interior_subset hΩ) h0 c).2.1.trans (hM1' k (norm_nonneg _)),
            (h5 hσ (interior_subset hΩ) h0 c).2.2.trans (hM1' k (norm_nonneg _))⟩⟩)
      hx hQ hQC hcs hxQ (fun k z hz => ⟨hZZ (hQx k z hz).1,
        (hβ' k z (toSum_mem_interior.1 (hQC hz))).1 (hQx k z hz).1, (hQx k z hz).2⟩)
      hg hgs hθ δ s hbu rfl fun z => rfl
  refine ⟨η, w, w', s, hη, hηs, hηv, hw, hw', fun t y _ => hww t y, ?_⟩
  obtain ⟨hA, hN'⟩ := le_two_mul_setIntegral_add (y := y) hQ' hM hε hεM
    ((memLp_of_tsupport_subset (isSurfaceField_graphs G) hc (hcs.trans hQC)
      2).integrable_norm_pow two_ne_zero) hri hF hF' hcQ hFF hr1 hy1
  show _ ∧ _
  rw [hN]
  refine ⟨?_, hN'.trans_eq ?_⟩
  · refine add_le_sq_mul hM ?_ hA ((hηg hgi).trans (by gcongr)) ?_
    · exact add_nonneg (integral_nonneg fun z => by positivity) (by positivity)
    · exact (Finset.sum_le_sum fun i _ => hs1 i).trans_eq (by simp)
  · rw [← hE]
    congr 2
    refine Finset.sum_congr rfl fun j _ => congrArg (y j * ·) ?_
    rw [hηe _ (hbe j) fun k z hz => (hβ' k z hz).2.1 j]
    exact add_sub_cancel (y j) _

end SeibergWitten.VortexSurface
