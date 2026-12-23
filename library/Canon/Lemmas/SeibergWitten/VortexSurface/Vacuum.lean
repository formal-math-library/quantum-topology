/-
The line bundle of the spinors along a unit field, and the vacuum of its sections.
-/
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Canon.Lemmas.SeibergWitten.LargeField.Holomorphic
import Canon.Lemmas.SeibergWitten.VortexSurface.PathCalculus

/-!
# Sections of the line bundle and their vacuum

The spinors `σ` with `v σ = σ n` form a complex line bundle. Near each point it has a unit section,
so its sections are complex functions there. Off its zeros a section `σ` determines a connection,
for which `σ / |σ|` solves the Dirac equation.

## Main results

* `SeibergWitten.VortexSurface.exists_coordinate`: sections as complex functions.
* `SeibergWitten.VortexSurface.vacuumForm_sub`: the connection of a section in comparison with
  another connection.
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The complex lines `v q = q n` are not zero. -/
theorem exists_alphaPart_ne_zero (v n : Fin 3 → ℝ) : ∃ q, alphaPart v n q ≠ 0 := by
  by_contra! h
  have h0 := congrArg QuaternionAlgebra.re (h 1)
  have h1 := congrArg QuaternionAlgebra.imI (h (imQ ![1, 0, 0]))
  have h2 := congrArg QuaternionAlgebra.imJ (h (imQ ![0, 1, 0]))
  have h3 := congrArg QuaternionAlgebra.imK (h (imQ ![0, 0, 1]))
  simp [alphaPart, imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h0 h1 h2 h3
  linarith

/-- The conjugate of a spinor of the complex line. -/
theorem star_mul_imQ {v n : Fin 3 → ℝ} {σ : ℍ[ℝ]} (hσ : imQ v * σ = σ * imQ n) :
    star σ * imQ v = imQ n * star σ := by
  have h := congrArg star hσ
  rw [star_mul, star_mul, star_imQ, star_imQ, mul_neg, neg_mul] at h
  exact neg_inj.1 h

/-- A spinor in terms of another one of the same complex line. -/
theorem norm_sq_smul_eq {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) {τ σ : ℍ[ℝ]}
    (hτ : imQ v * τ = τ * imQ n) (hσ : imQ v * σ = σ * imQ n) :
    ‖τ‖ ^ 2 • σ = (σ * star τ).re • τ + ⟪σ * star τ, imQ v⟫ • (τ * imQ n) ∧
      (σ * star τ).re ^ 2 + ⟪σ * star τ, imQ v⟫ ^ 2 = (‖σ‖ * ‖τ‖) ^ 2 := by
  have h4 : imQ v * (σ * star τ) - σ * star τ * imQ v = 0 := by
    rw [← mul_assoc, hσ, mul_assoc, mul_assoc, star_mul_imQ hτ, sub_self]
  obtain ⟨h5, h6⟩ := norm_sq_eq_add_commutator hv (σ * star τ)
  rw [h4, norm_zero, zero_pow two_ne_zero, zero_div] at h5 h6
  constructor
  · have h7 := sub_eq_iff_eq_add'.1
      (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)))
    have h8 : ‖τ‖ ^ 2 • σ = σ * star τ * τ := by
      rw [mul_assoc, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq,
        Quaternion.mul_coe_eq_smul]
    rw [← hτ, ← smul_mul_assoc, ← Quaternion.coe_mul_eq_smul (σ * star τ).re, ← add_mul, ← h7, h8]
  · rw [norm_mul, norm_star] at h6
    linarith

/-- The two complex lines are orthogonal. -/
theorem re_mul_star_eq_zero {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) {σ β : ℍ[ℝ]}
    (hσ : imQ v * σ = σ * imQ n) (hβ : imQ v * β = -(β * imQ n)) : (β * star σ).re = 0 := by
  have h1 : imQ v * (β * star σ) + β * star σ * imQ v = 0 := by
    rw [← mul_assoc, hβ, mul_assoc, star_mul_imQ hσ, ← mul_assoc, neg_mul, neg_add_cancel]
  have h2 := congrArg QuaternionAlgebra.imI h1
  have h3 := congrArg QuaternionAlgebra.imJ h1
  have h4 := congrArg QuaternionAlgebra.imK h1
  generalize β * star σ = w at h2 h3 h4 ⊢
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h2 h3 h4
  rw [dotProduct, Fin.sum_univ_three] at hv
  linear_combination -w.re * hv + (v 0 / 2) * h2 + (v 1 / 2) * h3 + (v 2 / 2) * h4

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ : ℝ → Y → ℍ[ℝ]}

/-- The projection of a fixed spinor to the line bundle is smooth. -/
theorem contMDiff_alphaPart
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (q : ℍ[ℝ]) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => alphaPart (v p.1 p.2) (direction he u p.2) q := by
  have h1 : IsSmoothFunctionFamily fun t y => imQ (v t y) * q * imQ (direction he u y) :=
    isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) (isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ])
      (IsSmoothFunctionFamily.clm_comp (u := v) hv imQCLM) contMDiff_const)
      (LargeField.isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hn))
  have h2 : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => q := contMDiff_const
  exact (h2.sub h1).const_smul (1 / 2)

/-- A unit section of the line bundle near a point. -/
theorem exists_unitSection
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (p₀ : ℝ × Y) :
    ∃ τ : ℝ × Y → ℍ[ℝ], ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ τ p₀ ∧
      ∀ᶠ p in 𝓝 p₀, ‖τ p‖ = 1 ∧ imQ (v p.1 p.2) * τ p = τ p * imQ (direction he u p.2) := by
  obtain ⟨q, hq⟩ := exists_alphaPart_ne_zero (v p₀.1 p₀.2) (direction he u p₀.2)
  have h1 := contMDiff_alphaPart hn hv q
  have h2 : ContDiffAt ℝ ∞ (fun x : ℍ[ℝ] => ‖x‖⁻¹ • x)
      (alphaPart (v p₀.1 p₀.2) (direction he u p₀.2) q) :=
    ((contDiffAt_norm ℝ hq).inv (norm_ne_zero_iff.2 hq)).smul contDiffAt_id
  refine ⟨(fun x : ℍ[ℝ] => ‖x‖⁻¹ • x) ∘ fun p => alphaPart (v p.1 p.2) (direction he u p.2) q,
    h2.comp_contMDiffAt (x := p₀) (h1 p₀), ?_⟩
  filter_upwards [h1.continuous.continuousAt.eventually_ne hq] with p hp
  exact ⟨norm_smul_inv_norm (𝕜 := ℝ) hp, by
    rw [Function.comp_apply, mul_smul_comm, imQ_mul_alphaPart (hv1 p.1 p.2) (hn1 p.2),
      smul_mul_assoc]⟩

/-- A complex coordinate for the sections of the line bundle near a point. -/
theorem exists_coordinate
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y)) (p₀ : ℝ × Y) :
    ∃ (τ : ℝ × Y → ℍ[ℝ]) (ζ : ℝ → Y → ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ τ p₀ ∧
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × Y => ζ p.1 p.2) p₀ ∧
      ∀ᶠ p : ℝ × Y in 𝓝 p₀, σ p.1 p.2 = (ζ p.1 p.2).re • τ p +
        (ζ p.1 p.2).im • (τ p * imQ (direction he u p.2)) ∧ ‖ζ p.1 p.2‖ = ‖σ p.1 p.2‖ := by
  obtain ⟨τ, hτ, h⟩ := exists_unitSection hn hn1 hv hv1 p₀
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : ℝ × Y => σ p.1 p.2 * star (τ p)) p₀ :=
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).isBoundedBilinearMap.contDiff.contDiffAt.comp_contMDiffAt
      ((hσ p₀).prodMk_space (starQuaternionCLM.contMDiff.contMDiffAt.comp p₀ hτ))
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Y => (σ p.1 p.2 * star (τ p)).re) p₀ := by
    have h2 (q : ℍ[ℝ]) : q.re = innerSL ℝ (1 : ℍ[ℝ]) q := by simp [Quaternion.inner_def]
    simp only [h2]
    exact (innerSL ℝ (1 : ℍ[ℝ])).contMDiff.contMDiffAt.comp p₀ h1
  have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Y => ⟪σ p.1 p.2 * star (τ p), imQ (v p.1 p.2)⟫) p₀ :=
    (innerSL ℝ).isBoundedBilinearMap.contDiff.contDiffAt.comp_contMDiffAt
      (h1.prodMk_space (imQCLM.contMDiff.comp hv p₀))
  refine ⟨τ, fun s z => ⟨(σ s z * star (τ (s, z))).re, ⟪σ s z * star (τ (s, z)), imQ (v s z)⟫⟩, hτ,
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.contMDiff.contMDiffAt.comp p₀
      (h2.prodMk_space h3), ?_⟩
  filter_upwards [h] with p hp
  obtain ⟨h4, h5⟩ := norm_sq_smul_eq (hv1 p.1 p.2) hp.2 (hσv p.1 p.2)
  rw [hp.1, one_pow, one_smul] at h4
  refine ⟨h4, ?_⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  rw [hp.1, mul_one] at h5
  linarith

/-- The connection of the vacuum in comparison with another connection. -/
theorem vacuumForm_sub (P : ℝ → Y → ℍ[ℝ]) {t : ℝ} {y : Y} (h0 : σ t y ≠ 0)
    (hn1 : direction he u y ⬝ᵥ direction he u y = 1) :
    vacuumForm he u v σ t y - P t y = (‖σ t y‖ ^ 2)⁻¹ •
      star (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y) * imQ (v t y) -
        2 * (pathDirac he u P σ t y * imQ (direction he u y) * star (σ t y))) := by
  have h1 : σ t y * star (σ t y) = ((‖σ t y‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]
  have h2 : pathDirac he u 0 σ t y * imQ (direction he u y) * star (σ t y) =
      pathDirac he u P σ t y * imQ (direction he u y) * star (σ t y) -
        (‖σ t y‖ ^ 2 / 2) • star (P t y) := by
    have h3 : star (P t y) * σ t y * imQ (direction he u y) * imQ (direction he u y) *
        star (σ t y) = -(‖σ t y‖ ^ 2 • star (P t y)) := by
      rw [mul_assoc _ (imQ _) (imQ _), imQ_mul_self_of_dotProduct_self hn1, mul_neg_one, neg_mul,
        mul_assoc, h1, Quaternion.mul_coe_eq_smul]
    rw [pathDirac_eq_sub P 0, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, Pi.zero_apply,
      Pi.zero_apply, zero_sub, star_neg, neg_mul, neg_mul, neg_mul, neg_mul, h3]
    module
  have h4 : P t y = (‖σ t y‖ ^ 2)⁻¹ • (‖σ t y‖ ^ 2 • P t y) :=
    (inv_smul_smul₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 h0)) _).symm
  rw [vacuumForm, h2]
  nth_rw 2 [h4]
  rw [← smul_sub]
  congr 1
  rw [mul_sub, two_mul ((_ : ℝ) • _), ← sub_add, star_add, star_add, Quaternion.star_smul,
    star_star]
  module

/-- Off the zeros of the section the connection of the vacuum is the restriction of a smooth one. -/
theorem exists_contMDiff_eq_vacuumForm
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    {p : ℝ × Y} (h0 : σ p.1 p.2 ≠ 0) : ∃ P : ℝ → Y → ℍ[ℝ],
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => P q.1 q.2) ∧
        ∀ᶠ q : ℝ × Y in 𝓝 p, vacuumForm he u v σ q.1 q.2 = P q.1 q.2 := by
  have h1 : IsSmoothFunctionFamily fun t y => ‖σ t y‖ ^ 2 := isSmoothFunctionFamily_norm_sq hσ
  have h2 : IsSmoothFunctionFamily fun t y =>
      star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y) * imQ (v t y) -
        (2 : ℝ) • (pathDirac he u 0 σ t y * imQ (direction he u y) * star (σ t y)) :=
    (isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ])
      (IsSmoothFunctionFamily.clm_comp (contMDiff_pathGradient (c := fun t y => ‖σ t y‖ ^ 2) he h1)
        starQuaternionCLM)
      (IsSmoothFunctionFamily.clm_comp (u := v) hv imQCLM)).sub
    ((isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) (isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ])
      (contMDiff_pathDirac hn contMDiff_const hσ)
      (LargeField.isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hn)))
      (IsSmoothFunctionFamily.clm_comp (u := σ) hσ starQuaternionCLM)).const_smul 2)
  have h3 : ‖σ p.1 p.2‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  obtain ⟨f, hf, h4⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt
    (g := fun x : ℝ => x⁻¹) ((eventually_ne_nhds h3).mono fun x hx => contDiffAt_inv ℝ hx)
  have h5 : IsSmoothFunctionFamily fun t y => f (‖σ t y‖ ^ 2) := hf.comp_contMDiff h1
  refine ⟨fun t y => f (‖σ t y‖ ^ 2) •
    star (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y) * imQ (v t y) -
      (2 : ℝ) • (pathDirac he u 0 σ t y * imQ (direction he u y) * star (σ t y))),
    h5.smul (h2.clm_comp starQuaternionCLM), ?_⟩
  filter_upwards [h1.continuous.continuousAt.eventually h4] with q hq
  rw [hq, vacuumForm, two_mul, ← two_smul ℝ]

end SeibergWitten.VortexSurface
