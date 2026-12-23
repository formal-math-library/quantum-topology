/-
The conormal spinors of a surface near a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphProper
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphTurn
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableSurface

/-!
# Conormal spinors of a surface

A surface of zeros of a normal section near a holomorphic curve has conormal spinors, which are
given by complex numbers. We bound them, together with the area of the surface and its linearised
equation, and we see conormal spinors with compact support as functions on the surface.

## Main results

* `SeibergWitten.VortexSurface.exists_norm_graphSpinor_le`: the bounds.
* `SeibergWitten.VortexSurface.exists_function_graphSpinor`: the functions.
-/

open Complex EmbeddedContact FarFloer.Taubes Manifold SeibergWitten.LargeField Set Topology
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

universe u

namespace SeibergWitten.VortexSurface

/-- The area of the parallelogram of two vectors with comparable coordinates. -/
private theorem one_le_and_le_sqrt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {h h' : V} {K : ℝ}
    (H : ∀ a b : ℝ, ‖a • h + b • h'‖ ≤ K * ‖(⟨a, b⟩ : ℂ)‖ ∧ ‖(⟨a, b⟩ : ℂ)‖ ≤ K * ‖a • h + b • h'‖) :
    1 ≤ K ^ 2 * √(‖h‖ ^ 2 * ‖h'‖ ^ 2 - ⟪h, h'⟫ ^ 2) ∧
      √(‖h‖ ^ 2 * ‖h'‖ ^ 2 - ⟪h, h'⟫ ^ 2) ≤ K ^ 2 := by
  have h1 := H 1 0
  have h2 := H 0 1
  rw [one_smul, zero_smul, add_zero, show (⟨1, 0⟩ : ℂ) = 1 from rfl, norm_one, mul_one] at h1
  rw [one_smul, zero_smul, zero_add, show (⟨0, 1⟩ : ℂ) = I from rfl, norm_I, mul_one] at h2
  constructor
  · have h0 : ‖h‖ ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at h1
      linarith [h1.2]
    set t := ⟪h, h'⟫ / ‖h‖ ^ 2 with ht
    have h3 : ‖h‖ ^ 2 * ‖h'‖ ^ 2 - ⟪h, h'⟫ ^ 2 = (‖h‖ * ‖(-t) • h + (1 : ℝ) • h'‖) ^ 2 := by
      rw [mul_pow, norm_add_sq_real, norm_smul, inner_smul_left, inner_smul_right, one_smul,
        mul_pow, Real.norm_eq_abs, sq_abs, ht]
      simp only [conj_trivial]
      field_simp
      ring
    have h4 : 1 ≤ K * ‖(-t) • h + (1 : ℝ) • h'‖ := by
      refine le_trans ?_ (H (-t) 1).2
      simpa using Complex.abs_im_le_norm ⟨-t, 1⟩
    rw [h3, Real.sqrt_sq (by positivity)]
    calc (1 : ℝ) ≤ (K * ‖h‖) * (K * ‖(-t) • h + (1 : ℝ) • h'‖) :=
          one_le_mul_of_one_le_of_one_le h1.2 h4
      _ = _ := by ring
  · rw [Real.sqrt_le_left (by positivity)]
    calc ‖h‖ ^ 2 * ‖h'‖ ^ 2 - ⟪h, h'⟫ ^ 2 ≤ ‖h‖ ^ 2 * ‖h'‖ ^ 2 := sub_le_self _ (sq_nonneg _)
      _ ≤ K ^ 2 * K ^ 2 := by gcongr; exacts [h1.1, h2.1]
      _ = _ := by ring

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
  {E : TangentBundle (𝓡 3) Y → Y} (C : NormalGraph α J (leftMul he v) E)

include hu hu0 hv hv1

/-- **The sizes of the objects on the surface.** -/
theorem exists_norm_graphSpinor_le : ∃ K > 0, ∀ z ∈ C.curve.interior,
    1 ≤ K * graphArea C z ∧ graphArea C z ≤ K ∧
    (∀ g, ‖graphOperator α J (leftMul he v) E C.curve C.frame C.field C.function g z‖ ≤
      K * ‖fieldJet C.field g z‖) ∧
    (∀ a, |(curveDeriv (moved E C.curve (frameSection α J C.curve C.frame C.function ())) z
      (C.field z * a)).1| ≤ K * ‖a‖) ∧
    ∀ {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}, IsNormalSection he u (fun _ => v) Ω σ P B →
      C.map z ∈ Ω → (∀ᶠ z' in 𝓝 z, σ (C.map z').1 (C.map z').2 = 0) → ∀ c : ℂ,
        ‖discDeriv α J E C.curve C.frame σ C.function z c‖ ≤ K * ‖c‖ ∧
        ‖graphSpinor C z σ c‖ ≤ K * ‖c‖ ∧ ‖c‖ ≤ K * ‖graphSpinor C z σ c‖ := by
  have := C.t2Space
  have := C.isManifold
  have hCs := C.isFramedCurve.isCurve.2.2.2.2.1
  obtain ⟨n, x₀, κ, U, hbox, hcover⟩ := C.exists_isNormalBox
  obtain ⟨r, hr, hfr⟩ := C.exists_lt
  obtain ⟨-, K, hK⟩ := exists_norm_graphTerm_le (he := he) hv C.isFramedCurve.isSurfaceField hbox
    hcover C.contMDiffOn ⟨r, hr, hfr⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = 2 + |K| * (1 + 2 * |r|) := ⟨_, rfl⟩
  have hK₀2 : 2 ≤ K₀ := hK₀ ▸ le_add_of_nonneg_right (by positivity)
  have hKK : K + 2 ≤ K₀ := by
    rw [hK₀]
    nlinarith [le_abs_self K, mul_nonneg (abs_nonneg K) (abs_nonneg r)]
  have hK1 : K₀ ≤ K₀ ^ 2 := by nlinarith
  refine ⟨K₀ ^ 2, by positivity, fun z hz => ?_⟩
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hfr z hz)
  have hKr : |K| * (1 + 2 * r) ≤ K₀ := by
    rw [hK₀, abs_of_nonneg hr0]
    linarith
  have h1 (c : ℂ) : let h := components he (C.map z).2 (curveDeriv (moved E C.curve
      (frameSection α J C.curve C.frame C.function ())) z (C.field z * c))
      ‖h‖ ≤ K₀ * ‖c‖ ∧ ‖c‖ ≤ K₀ * ‖h‖ := by
    intro h
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) C.map z :=
      (C.contMDiffOn_map.contMDiffAt (isOpen_punctured.mem_nhds hz)).mdifferentiableAt (by simp)
    have h2 := norm_le_of_mfderiv_field_eq hbox hcover hCs C.contMDiffOn hr hfr rfl hz (hK z hz).2
      (c := c) (h := h) ((mfderiv_map h1 _).trans (tangentVector_components he (C.map z) _).symm)
    exact ⟨h2.1.trans (by gcongr), h2.2.trans (by gcongr; linarith)⟩
  have h2 : ‖graphTangent C z‖ ≤ K₀ ∧ 1 ≤ K₀ * ‖graphTangent C z‖ := by
    simpa [graphTangent] using h1 1
  obtain ⟨h3, h4⟩ : 1 ≤ K₀ ^ 2 * graphArea C z ∧ graphArea C z ≤ K₀ ^ 2 :=
    one_le_and_le_sqrt fun a b => by
      have h3 := h1 ⟨a, b⟩
      rwa [show C.field z * ⟨a, b⟩ = a • C.field z + b • (I * C.field z) by
        apply Complex.ext <;> simp <;> ring, map_add, map_smul, map_smul, components_add,
        components_smul, components_smul] at h3
  refine ⟨h3, h4, fun g => ?_, fun a => ?_, fun {Ω σ P B} hσ hΩ h0 c => ?_⟩
  · rw [graphOperator, surfaceOperator_zero_eq _ _ hz]
    set j := fieldJet C.field g z
    have h5 := (fderiv ℝ (graphTerm α J (leftMul he v) E C.curve C.frame C.field z)
      (fieldJet C.field C.function z)).le_of_opNorm_le (hK z hz).1 j
    have h6 := (norm_fst_le j.2).trans (norm_snd_le j)
    have h7 := (norm_snd_le j.2).trans (norm_snd_le j)
    calc _ ≤ ‖j.2.1‖ + ‖I * j.2.2‖ + K * ‖j‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) h5)
      _ ≤ (K + 2) * ‖j‖ := by
        rw [norm_mul, norm_I, one_mul]
        linarith
      _ ≤ _ := by gcongr; linarith
  · have h5 := h1 a
    set w := curveDeriv (moved E C.curve (frameSection α J C.curve C.frame C.function ())) z
      (C.field z * a)
    have h6 : w.1 = ⟪(1 : ℍ[ℝ]), components he (C.map z).2 w⟫ := by
      simp [Quaternion.inner_def, components, imQ_re]
    rw [h6]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_one, one_mul]
    exact h5.1.trans (by gcongr)
  · obtain ⟨-, h5, -⟩ := norm_discDeriv_le hbox hcover hCs C.contMDiffOn
      (contMDiff_direction he u hu hu0) (fun y => dotProduct_direction_self he u (hu0 y))
      (hv.comp contMDiff_snd) (fun _ => hv1) hσ hr hfr rfl hz (hK z hz).2 hΩ h0
    replace h5 (x : ℂ) : ‖discDeriv α J E C.curve C.frame σ C.function z x‖ ≤ K₀ * ‖x‖ ∧
        ‖x‖ ≤ K₀ * ‖discDeriv α J E C.curve C.frame σ C.function z x‖ :=
      ⟨(h5 x).1.trans (by gcongr; linarith), (h5 x).2.trans (by
        gcongr
        exact (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans hKr)⟩
    have h6 : ‖graphTangent C z‖ * ‖graphSpinor C z σ c‖ =
        ‖discDeriv α J E C.curve C.frame σ C.function z (I * c)‖ := by
      rw [graphSpinor, norm_mul, norm_inv, norm_mul, norm_imQ (hv1 _), one_mul,
        mul_inv_cancel_left₀ (norm_ne_zero_iff.2 (graphTangent_ne_zero C hz))]
    have h7 := h5 (I * c)
    rw [norm_mul, norm_I, one_mul, ← h6] at h7
    refine ⟨(h5 c).1.trans (by gcongr), ?_, ?_⟩
    · calc ‖graphSpinor C z σ c‖ ≤ K₀ * ‖graphTangent C z‖ * ‖graphSpinor C z σ c‖ :=
            le_mul_of_one_le_left (norm_nonneg _) h2.2
        _ ≤ K₀ * (K₀ * ‖c‖) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h7.1 (by positivity)
        _ = _ := by ring
    · calc ‖c‖ ≤ K₀ * (K₀ * ‖graphSpinor C z σ c‖) := h7.2.trans (by gcongr; exact h2.1)
        _ = _ := by ring

/-- **Conormal spinors** with compact support as functions on the surface. -/
theorem exists_function_graphSpinor [T2Space Y] {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
    (hσ : IsNormalSection he u (fun _ => v) Ω σ P B) {d : ℝ} {foot : ℝ × Y → ℝ × Y}
    {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hd : IsRetraction e σ d foot R) {Z : Set (ℝ × Y)}
    (hZ : ∀ z ∈ C.curve.interior, C.map z ∈ Z →
      C.map z ∈ interior Ω ∧ ∀ᶠ z' in 𝓝 z, σ (C.map z').1 (C.map z').2 = 0) {x : ℝ → Y → ℍ[ℝ]}
    (hx : IsTestField univ x) (hxs : IsTestField (curveRegion σ d foot Z) (spread σ d foot x))
    (hxc : IsConormal he u (fun _ => v) σ x) : ∃ (Q : Set C.curve.Domain) (c : C.curve.Domain → ℂ),
      IsCompact Q ∧ (∀ z ∈ Q, z ∈ C.curve.interior ∧ C.map z ∈ Z) ∧ Continuous c ∧ tsupport c ⊆ Q ∧
      (∀ z ∈ C.curve.interior, σ (C.map z).1 (C.map z).2 = 0 → x (C.map z).1 (C.map z).2 ≠ 0 →
        z ∈ Q) ∧ ∀ z ∈ Q, x (C.map z).1 (C.map z).2 = graphSpinor C z σ (c z) := by
  have := C.t2Space
  have := C.isManifold
  obtain ⟨n, x₀, κ, U, hbox, hcover⟩ := C.exists_isNormalBox
  obtain ⟨r, hr, hfr⟩ := C.exists_lt
  obtain ⟨-, K, hK⟩ := exists_norm_graphTerm_le (he := he) hv C.isFramedCurve.isSurfaceField hbox
    hcover C.contMDiffOn ⟨r, hr, hfr⟩
  obtain ⟨Q, c, hQ, hQZ, hc, hcQ, hxQ, h1⟩ := exists_function_of_isTestField hu hu0 hv hv1
    C.isFramedCurve hbox hcover C.contMDiffOn (W := C.map) rfl hr hfr (fun z hz => (hK z hz).2) hσ
    hd hZ hx hxs hxc
  refine ⟨Q, c, hQ, hQZ, hc, hcQ, hxQ, fun z hz => ?_⟩
  obtain ⟨h2, h3⟩ := hQZ z hz
  obtain ⟨h4, h5⟩ := hZ z h2 h3
  have h6 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) C.map z :=
    (C.contMDiffOn_map.contMDiffAt (isOpen_punctured.mem_nhds h2)).mdifferentiableAt (by simp)
  rw [graphSpinor, h1 z h2 h4 h5 (graphTangent C z) ((mfderiv_map h6 _).trans
    (tangentVector_components he (C.map z) _).symm),
    inv_mul_cancel_left₀ (graphTangent_ne_zero C h2)]

end SeibergWitten.VortexSurface
