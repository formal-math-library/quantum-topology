/-
Tests for the blown-up configurations of monopole Floer theory and the gradient on the blow-up.
-/
import Canon.MonopoleFloer.Configuration
import Canon.SeibergWitten.Dirac.Sanity
import Canon.SeibergWitten.Spinor.Sanity
import Canon.Lemmas.Analysis.MulAbs
import Canon.Lemmas.SeibergWitten.GaugeEquivariance
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Canon.Lemmas.SeibergWitten.MonopoleEquations
import Canon.Lemmas.SeibergWitten.Direction
import Canon.Lemmas.SeibergWitten.SmoothGaugeAction
import Canon.Lemmas.SeibergWitten.GaugeRotationField
import Canon.SeibergWitten.MonopoleGaugeEquivalent
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Canon.Lemmas.MonopoleFloer.PillowTorus

/-!
# Tests for the configurations of monopole Floer theory

The Clifford multiplication of the theory has volume element `1`; the gradient is the formal
gradient of the Chern-Simons-Dirac functional for the metric `|Φ|² + |δa|² / 4`, its zeros are
the monopoles of `SeibergWitten.seibergWittenAt` after doubling the spinor, and it is gauge
equivariant.  The vector field on the blow-up lies over the gradient, is tangent to the unit
sphere of spinors and to the boundary, and takes the expected values on the flat torus.
-/

noncomputable section

namespace MonopoleFloer

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ComplexConjugate Real
open Set Manifold MeasureTheory

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

section Symbol

/-- The symbol of the Dirac operator of the theory is minus Clifford multiplication:
`D (f ψ) = f D ψ - c(df) ψ`. -/
theorem diracOperator_smul (a : Y → Fin 3 → ℝ) {f : Y → ℝ} {ψ : Y → ℍ[ℝ]} (y : Y)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y)
    (hψ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ψ y) :
    diracOperator he u a (fun z => f z • ψ z) y = f y • diracOperator he u a ψ y +
      -SeibergWitten.clifford (fun i => frameDeriv e i f y) (ψ y) := by
  have h : (fun i => frameDeriv e i (fun z => f z • ψ z) y) =
      fun i => frameDeriv e i f y • ψ y + f y • frameDeriv e i ψ y := by
    funext i
    rw [frameDeriv_smul e i hf hψ, add_comm]
  simp only [diracOperator, h, SeibergWitten.dirac_leibniz, neg_add, smul_neg]
  abel

/-- The symbols of the three frame directions compose to the identity:
`ρ(e₁) ρ(e₂) ρ(e₃) = 1`. -/
theorem symbol_volume (ψ : ℍ[ℝ]) :
    -SeibergWitten.clifford (Pi.single 0 1) (-SeibergWitten.clifford (Pi.single 1 1)
      (-SeibergWitten.clifford (Pi.single 2 1) ψ)) = ψ := by
  ext <;> simp [SeibergWitten.clifford, SeibergWitten.re_imQ, SeibergWitten.imI_imQ,
    SeibergWitten.imJ_imQ, SeibergWitten.imK_imQ]

end Symbol

section Monopoles

/-- The Seiberg-Witten map of the library at the configuration `(2 Φ, a)` is minus the gradient,
its spinor part doubled: the zeros of the gradient are the monopoles, with the spinor scaled. -/
theorem seibergWittenAt_two_smul (x : Field Y) (y : Y)
    (ha : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) x.1 y)
    (hψ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) x.2 y) :
    SeibergWitten.seibergWittenAt he u 0 y
        (((2 : ℝ) • x.2 y, x.1 y),
          fun i => frameDeriv e i (fun z => ((2 : ℝ) • x.2 z, x.1 z)) y) =
      (-((2 : ℝ) • (gradient he u 0 x).2 y), -(gradient he u 0 x).1 y) := by
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ))
      (fun z => ((2 : ℝ) • x.2 z, x.1 z)) y :=
    MDifferentiableAt.prodMk_space (hψ.const_smul 2) ha
  have h1 : ∀ i, (frameDeriv e i (fun z => ((2 : ℝ) • x.2 z, x.1 z)) y).1 =
      (2 : ℝ) • frameDeriv e i x.2 y := fun i =>
    (frameDeriv_clm_comp e i (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)) hd).symm.trans
      (frameDeriv_clm_comp e i ((2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]) hψ)
  have h2 : ∀ i, (frameDeriv e i (fun z => ((2 : ℝ) • x.2 z, x.1 z)) y).2 =
      fun j => frameDeriv e i (fun z => x.1 z j) y := fun i => by
    funext j
    exact (frameDeriv_clm_comp e i ((ContinuousLinearMap.proj (R := ℝ) j).comp
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))) hd).symm
  refine Prod.ext ?_ (funext fun k => ?_)
  · simp only [SeibergWitten.seibergWittenAt, h1, gradient, diracOperator, Pi.zero_apply,
      Prod.snd_zero, add_zero, smul_neg, neg_neg]
    exact SeibergWitten.dirac_smul he u y (x.1 y) 2 (x.2 y) fun i => frameDeriv e i x.2 y
  · simp only [SeibergWitten.seibergWittenAt, h2, gradient, starCurvature, Pi.neg_apply,
      Pi.zero_apply, Prod.fst_zero, add_zero, SeibergWitten.quadratic_smul]
    norm_num
    ring

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The gradient is the formal gradient of the Chern-Simons-Dirac functional
`-(1/8) ∫ (A - A₀) ∧ (F_A + F_{A₀}) + (1/2) ∫ ⟨D_A Φ, Φ⟩` for the metric `|Φ|² + |δa|² / 4`; the
functional is written through the density of the library at `(2 Φ, a)`. -/
theorem hasDerivAt_chernSimonsDirac [T2Space Y] [CompactSpace Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y)))
    (hu0 : ∀ y, u y ≠ 0) {x h : Field Y} (hx : IsSmoothField x) (hh : IsSmoothField h) :
    HasDerivAt (fun s : ℝ => -(1 / 8 : ℝ) * ∫ y, SeibergWitten.chernSimonsDiracDensity he u 0 y
        ((((2 : ℝ) • x.2 y, x.1 y),
            fun i => frameDeriv e i (fun z => ((2 : ℝ) • x.2 z, x.1 z)) y) +
          s • (((2 : ℝ) • h.2 y, h.1 y),
            fun i => frameDeriv e i (fun z => ((2 : ℝ) • h.2 z, h.1 z)) y)) ∂frameVolume e)
      (∫ y, ⟪(gradient he u 0 x).2 y, h.2 y⟫ +
        (1 / 4) * ∑ k, (gradient he u 0 x).1 y k * h.1 y k ∂frameVolume e) 0 := by
  have hdir := SeibergWitten.contMDiff_direction he u hu hu0
  have hpair : ∀ {z : Field Y}, IsSmoothField z → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) 1
      (fun y => ((2 : ℝ) • z.2 y, z.1 y)) := fun {z} hz =>
    ((((2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hz.2).prodMk_space hz.1).of_le
      (by simp)
  have key := (SeibergWitten.hasDerivAt_integral_chernSimonsDiracDensity (η := 0) he
    (hdir.of_le (by simp))
    (fun i y => SeibergWitten.direction_dotProduct_frameDeriv he u hu0 y i)
    (fun k => by simp) (hpair hx) (hpair hh)).const_mul (-(1 / 4) : ℝ)
  refine (key.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    beta_reduce
    rw [seibergWittenAt_two_smul he u x y (hx.1.mdifferentiableAt (by simp))
      (hx.2.mdifferentiableAt (by simp))]
    simp only [SeibergWitten.configurationPairing, Quaternion.inner_def, dotProduct,
      Fin.sum_univ_three]
    simp
    ring
  · ring

/-- The Chern-Simons-Dirac functional at `(a, Φ)`, through the density of the library at
`(2 Φ, a)`. -/
def functional (x : Field Y) : ℝ :=
  -(1 / 8 : ℝ) * ∫ y, SeibergWitten.chernSimonsDiracDensity he u 0 y
    (((2 : ℝ) • x.2 y, x.1 y), fun i => frameDeriv e i (fun z => ((2 : ℝ) • x.2 z, x.1 z)) y)
    ∂frameVolume e

variable (e) in
/-- The metric `⟨Φ, Ψ⟩ + ⟨a, b⟩ / 4` on fields. -/
def fieldInner (x h : Field Y) : ℝ :=
  ∫ y, ⟪x.2 y, h.2 y⟫ + (1 / 4) * ∑ k, x.1 y k * h.1 y k ∂frameVolume e

/-- The gradient is the gradient of the functional: `d/ds F(x + s h) = ⟨grad F(x), h⟩`. -/
theorem hasDerivAt_functional [T2Space Y] [CompactSpace Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y)))
    (hu0 : ∀ y, u y ≠ 0) {x h : Field Y} (hx : IsSmoothField x) (hh : IsSmoothField h) :
    HasDerivAt (fun s : ℝ => functional he u (x + s • h))
      (fieldInner e (gradient he u 0 x) h) 0 := by
  refine (hasDerivAt_chernSimonsDirac he u hu hu0 hx hh).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => congrArg (-(1 / 8 : ℝ) * ·)
      (integral_congr_ae (ae_of_all _ fun y => congrArg _ (Prod.ext ?_ (funext fun i => ?_)))))
  · exact Prod.ext ((smul_add _ _ _).trans (congrArg _ (smul_comm (2 : ℝ) s (h.2 y)))) rfl
  · have hd : ∀ {z : Field Y}, IsSmoothField z → MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ))
        (fun y => ((2 : ℝ) • z.2 y, z.1 y)) y := fun {z} hz => MDifferentiableAt.prodMk_space
      ((hz.2.mdifferentiableAt (by simp)).const_smul 2) (hz.1.mdifferentiableAt (by simp))
    have h1 := frameDeriv_clm_comp e i (s • ContinuousLinearMap.id ℝ (ℍ[ℝ] × (Fin 3 → ℝ))) (hd hh)
    refine Eq.trans ?_ ((frameDeriv_add e i (hd hx) ((hd hh).const_smul s)).trans
      (congrArg (_ + ·) h1))
    exact congrArg (fun f => frameDeriv e i f y) (funext fun z => Prod.ext
      ((smul_add _ _ _).trans (congrArg _ (smul_comm (2 : ℝ) s (h.2 z)))) rfl)

end Monopoles

section Gauge

attribute [local instance] finrank_real_complex_fact' in
/-- The gauge group consists of the smooth maps to Mathlib's `Circle`, read as complex
functions. -/
theorem gaugeGroup_eq_range :
    gaugeGroup Y = range fun (g : C^∞⟮𝓡 3, Y; 𝓡 1, Circle⟯) (x : Y) => (g x : ℂ) := by
  ext g
  constructor
  · rintro ⟨hg, h1⟩
    exact ⟨⟨_, hg.codRestrict_sphere fun x => mem_sphere_zero_iff_norm.2 (h1 x)⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨contMDiff_coe_sphere.comp g.contMDiff, fun x => Circle.norm_coe _⟩

/-- The product rule for a complex multiple of a spinor, in the complex structure of the
direction of `u`. -/
theorem frameDeriv_spinorSMul (i : Fin 3) {g : Y → ℂ} {ψ : Y → ℍ[ℝ]} (y : Y)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) g y) (hψ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ψ y)
    (hn : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (SeibergWitten.direction he u) y) :
    frameDeriv e i
        (fun z => SeibergWitten.spinorSMul (SeibergWitten.direction he u z) (g z) (ψ z)) y =
      SeibergWitten.spinorSMul (SeibergWitten.direction he u y) (g y) (frameDeriv e i ψ y) -
          (g y).im • (ψ y * frameDeriv e i (fun z => SeibergWitten.imQ
            (SeibergWitten.direction he u z)) y) +
        SeibergWitten.spinorSMul (SeibergWitten.direction he u y) (frameDeriv e i g y) (ψ y) := by
  set n := SeibergWitten.direction he u with hndef
  let N : Y → ℍ[ℝ] := fun z => SeibergWitten.imQ (n z)
  have hN : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) N y :=
    SeibergWitten.imQL.mdifferentiableAt.comp y hn
  have hre : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (g z).re) y :=
    Complex.reCLM.mdifferentiableAt.comp y hg
  have him : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (g z).im) y :=
    Complex.imCLM.mdifferentiableAt.comp y hg
  have hdre : frameDeriv e i (fun z => (g z).re) y = (frameDeriv e i g y).re :=
    frameDeriv_clm_comp e i Complex.reCLM hg
  have hdim : frameDeriv e i (fun z => (g z).im) y = (frameDeriv e i g y).im :=
    frameDeriv_clm_comp e i Complex.imCLM hg
  have h1 := frameDeriv_smul e i hre hψ
  have h2 := frameDeriv_smul e i him (hψ.mul hN)
  have h3 := frameDeriv_mul e i hψ hN
  have heq : (fun z => SeibergWitten.spinorSMul (n z) (g z) (ψ z)) =
      fun z => (g z).re • ψ z + (-1 : ℝ) • ((g z).im • (ψ z * N z)) := by
    funext z
    simp only [SeibergWitten.spinorSMul, N, neg_smul, one_smul, sub_eq_add_neg, mul_add, mul_neg,
      Quaternion.mul_coe_eq_smul, mul_smul_comm]
  have hs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun z => (g z).im • (ψ z * N z)) y :=
    him.smul (hψ.mul hN)
  have hneg : frameDeriv e i (fun z => (-1 : ℝ) • ((g z).im • (ψ z * N z))) y =
      (-1 : ℝ) • frameDeriv e i (fun z => (g z).im • (ψ z * N z)) y :=
    frameDeriv_clm_comp e i ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]) hs
  have hadd := frameDeriv_add e i (f := fun z => (g z).re • ψ z)
    (g := fun z => (-1 : ℝ) • ((g z).im • (ψ z * N z))) (hre.smul hψ)
    ((((-1 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).mdifferentiableAt).comp y hs)
  have h2' : frameDeriv e i (fun z => (g z).im • (ψ z * N z)) y =
      (g y).im • frameDeriv e i (fun z => ψ z * N z) y +
        frameDeriv e i (fun z => (g z).im) y • (ψ y * N y) := h2
  rw [heq, hadd, hneg, h1, h2', hdre, hdim, h3]
  simp only [SeibergWitten.spinorSMul, mul_sub, Quaternion.mul_coe_eq_smul, mul_smul_comm,
    N, neg_smul, one_smul, smul_add]
  abel

/-- The Dirac operator is gauge equivariant. -/
theorem diracOperator_gaugeField (hu0 : ∀ y, u y ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (SeibergWitten.direction he u)) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) {x : Field Y} (hx : IsSmoothField x) (y : Y) :
    diracOperator he u (gaugeField he u g x).1 (gaugeField he u g x).2 y =
      SeibergWitten.spinorSMul (SeibergWitten.direction he u y) (g y)
        (diracOperator he u x.1 x.2 y) := by
  set n := SeibergWitten.direction he u with hndef
  let θ : Fin 3 → ℝ := fun k => (conj (g y) * frameDeriv e k g y).im
  have hinv : (g y)⁻¹ = conj (g y) :=
    inv_eq_of_mul_eq_one_right (by rw [Complex.mul_conj', hg.2 y]; norm_num)
  have hb : (gaugeField he u g x).1 y = x.1 y + fun k => -2 * θ k := by
    funext k
    simp only [gaugeField, hinv, Pi.add_apply, θ]
    ring
  have hd : (fun i => frameDeriv e i (gaugeField he u g x).2 y) =
      (fun i => SeibergWitten.spinorSMul (n y) (g y) (frameDeriv e i x.2 y) -
          (g y).im • (x.2 y * frameDeriv e i (fun z => SeibergWitten.imQ (n z)) y)) +
        fun i => θ i • SeibergWitten.spinorSMul (n y) Complex.I
          (SeibergWitten.spinorSMul (n y) (g y) (x.2 y)) := by
    funext i
    have hdg := SeibergWitten.frameDeriv_eq_I_mul_im_mul (e := e) hg.1 hg.2 i y
    have hn1 := SeibergWitten.direction_dotProduct_self he u y (hu0 y)
    simp only [Pi.add_apply, gaugeField]
    rw [frameDeriv_spinorSMul he u i y (hg.1.mdifferentiableAt (by simp))
      (hx.2.mdifferentiableAt (by simp)) (hn.mdifferentiableAt (by simp))]
    congr 1
    simp only [θ]
    generalize (conj (g y) * frameDeriv e i g y).im = t at hdg ⊢
    rw [hdg, ← hndef]
    rw [← hndef] at hn1
    generalize n y = m at hn1 ⊢
    simp only [dotProduct, Fin.sum_univ_three] at hn1
    ext <;> simp [SeibergWitten.spinorSMul, SeibergWitten.re_imQ, SeibergWitten.imI_imQ,
      SeibergWitten.imJ_imQ, SeibergWitten.imK_imQ]
    · linear_combination (x.2 y).re * (g y).im * t * hn1
    · linear_combination (x.2 y).imI * (g y).im * t * hn1
    · linear_combination (x.2 y).imJ * (g y).im * t * hn1
    · linear_combination (x.2 y).imK * (g y).im * t * hn1
  have hψ : (gaugeField he u g x).2 y =
      SeibergWitten.spinorSMul (n y) (g y) (x.2 y) := rfl
  have key := SeibergWitten.dirac_spinorSMul he u hu0 y (x.1 y) (g y) (x.2 y)
    fun i => frameDeriv e i x.2 y
  have hlin : ∀ (a : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ δ : Fin 3 → ℍ[ℝ]),
      SeibergWitten.dirac he u y a ψ (dψ + δ) = SeibergWitten.dirac he u y a ψ dψ +
        ∑ i, SeibergWitten.clifford (Pi.single i 1) (δ i) := by
    intro a ψ dψ δ
    simp only [SeibergWitten.dirac, SeibergWitten.spinorDeriv, Pi.add_apply,
      SeibergWitten.clifford, ← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    abel
  simp only [← hndef] at key
  simp only [diracOperator, hb, hd, hψ, SeibergWitten.dirac_add_oneForm, hlin, key, ← hndef]
  generalize SeibergWitten.dirac he u y (x.1 y) (x.2 y) (fun i => frameDeriv e i x.2 y) = D
  generalize n y = m
  generalize g y = z
  ext <;> simp [SeibergWitten.clifford, SeibergWitten.spinorSMul, SeibergWitten.re_imQ,
    SeibergWitten.imI_imQ, SeibergWitten.imJ_imQ, SeibergWitten.imK_imQ, Fin.sum_univ_three] <;>
    ring

/-- The unperturbed gradient is gauge equivariant: the one-form part is invariant and the
spinor part is multiplied by `g`. -/
theorem gradient_gaugeField (hu0 : ∀ y, u y ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (SeibergWitten.direction he u)) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) {x : Field Y} (hx : IsSmoothField x) :
    gradient he u 0 (gaugeField he u g x) = ((gradient he u 0 x).1, fun y =>
      SeibergWitten.spinorSMul (SeibergWitten.direction he u y) (g y)
        ((gradient he u 0 x).2 y)) := by
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
  · have hinv : ∀ z, (g z)⁻¹ = conj (g z) := fun z =>
      inv_eq_of_mul_eq_one_right (by rw [Complex.mul_conj', hg.2 z]; norm_num)
    let θ : Fin 3 → Y → ℝ := fun j z => (conj (g z) * frameDeriv e j g z).im
    have hθ : ∀ j, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (θ j) y := fun j =>
      Complex.imCLM.mdifferentiableAt.comp y
        (((Complex.conjCLE : ℂ →L[ℝ] ℂ).mdifferentiableAt.comp y
          (hg.1.mdifferentiableAt (by simp))).mul
        ((contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j) hg.1).mdifferentiableAt
          (by simp)))
    have hc : starCurvature he u (gaugeField he u g x).1 y k = starCurvature he u x.1 y k := by
      have hv : (gaugeField he u g x).1 y = x.1 y + fun j => -2 * θ j y := by
        funext j
        simp only [gaugeField, hinv, Pi.add_apply, θ]
        ring
      have hD : (fun i j => frameDeriv e i (fun z => (gaugeField he u g x).1 z j) y) =
          (fun i j => frameDeriv e i (fun z => x.1 z j) y) +
            fun i j => -2 * frameDeriv e i (θ j) y := by
        funext i j
        simp only [gaugeField, hinv, Pi.add_apply]
        have hxj : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => x.1 z j) y :=
          (ContinuousLinearMap.proj (R := ℝ) j).mdifferentiableAt.comp y
            (hx.1.mdifferentiableAt (by simp))
        have h2 := frameDeriv_clm_comp e i ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (hθ j)
        have hadd := frameDeriv_add e i (f := fun z => x.1 z j)
          (g := fun z => ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (θ j z)) hxj
          ((((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).mdifferentiableAt).comp y (hθ j))
        rw [h2] at hadd
        rw [show (fun z => x.1 z j - 2 * (conj (g z) * frameDeriv e j g z).im) =
          fun z => x.1 z j + ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (θ j z) from
            funext fun z => by simp [θ]; ring, hadd]
        simp
      simp only [starCurvature, hv, hD]
      rw [SeibergWitten.curvature_add_closed he u y _ _ _ _ fun i j => ?_]
      have := SeibergWitten.frameDeriv_im_conj_mul_frameDeriv_sub he hg.1 hg.2 i j y
      simp only [θ, Fin.sum_univ_three] at this ⊢
      linear_combination (-2 : ℝ) * this
    have hn1 : SeibergWitten.direction he u y 0 ^ 2 + SeibergWitten.direction he u y 1 ^ 2 +
        SeibergWitten.direction he u y 2 ^ 2 = 1 := by
      have h := SeibergWitten.direction_dotProduct_self he u y (hu0 y)
      simp only [dotProduct, Fin.sum_univ_three] at h
      linear_combination h
    have hz : (g y).re ^ 2 + (g y).im ^ 2 = 1 := by
      have h := Complex.sq_norm (g y)
      rw [hg.2 y, Complex.normSq_apply] at h
      linear_combination -h
    simp only [gradient, hc]
    simp only [gaugeField, SeibergWitten.quadratic_spinorSMul _ hn1 _ hz, Pi.zero_apply,
      Prod.fst_zero]
  · simp only [gradient, Pi.zero_apply, Prod.snd_zero, add_zero]
    exact diracOperator_gaugeField he u hu0 hn hg hx y

/-- The gauge action is the one of the library on Sobolev configurations, in the doubled spinor
and with the inverse function: the source of `SeibergWitten.GaugeCarries` lets `γ` act by
`γ⁻¹`. -/
theorem gaugeCarries_inv_blowDown [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y)))
    (hu0 : ∀ y, u y ≠ 0) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) (b : BlownUp Y)
    {c c' : SeibergWitten.Configuration he}
    (hc : ∀ᵐ y ∂frameVolume e, (c.1 y).1 = ((2 : ℝ) • b.blowDown.2 y, b.blowDown.1 y))
    (hc' : ∀ᵐ y ∂frameVolume e, (c'.1 y).1 =
      ((2 : ℝ) • (b.gauge he u g).blowDown.2 y, (b.gauge he u g).blowDown.1 y)) :
    SeibergWitten.GaugeCarries he u (fun y => (g y)⁻¹) c c' := by
  have hinv : (fun y => (g y)⁻¹) = fun y => conj (g y) := funext fun y =>
    inv_eq_of_mul_eq_one_right (by rw [Complex.mul_conj', hg.2 y]; norm_num)
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => conj (g y) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hg.1
  rw [hinv]
  refine ⟨⟨memFrameL2Sobolev_of_contMDiff he 2 hs, ae_of_all _ fun y => by simp [hg.2 y]⟩,
    ⟨hu, hu0⟩, fun i => frameDeriv e i fun y => conj (g y),
    fun i => isWeakFrameDeriv_frameDeriv he i (hs.of_le (by simp)), ?_⟩
  filter_upwards [hc, hc'] with y h h'
  have hi : (conj (g y))⁻¹ = g y := by rw [← congrFun hinv y, inv_inv]
  constructor
  · simp only [h, h', hi, BlownUp.blowDown, BlownUp.gauge, gaugeField, BlownUp.radius_mk,
      BlownUp.spinor_mk, Pi.smul_apply, SeibergWitten.spinorSMul, smul_mul_assoc]
  · intro k
    have hd : frameDeriv e k (fun z => conj (g z)) y = conj (frameDeriv e k g y) :=
      frameDeriv_clm_comp e k (Complex.conjCLE : ℂ →L[ℝ] ℂ) (hg.1.mdifferentiableAt (by simp))
    simp only [h, h', hi, hd, BlownUp.blowDown, BlownUp.gauge, gaugeField, BlownUp.form_mk]
    have he' : ∀ z w : ℂ, (z * conj w).im = -((conj z * w).im) := fun z w => by
      simp [Complex.mul_im]; ring
    rw [he', show (g y)⁻¹ = conj (g y) from congrFun hinv y]
    ring

/-- At the doubled spinor, the smooth monopoles of `SeibergWitten.monopoleGaugeEquivalence` are
the zeros of the gradient and its gauge equivalence is the relation of `gaugeGroup`. -/
theorem monopoleGaugeEquivalence_two_smul [T2Space Y] [CompactSpace Y]
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y)))
    (hu0 : ∀ y, u y ≠ 0) {x x' : Field Y} (hx : IsSmoothField x)
    {c c' : SeibergWitten.SmoothConfiguration (𝓡 3) Y}
    (hc : ∀ y, c y = ((2 : ℝ) • x.2 y, x.1 y)) (hc' : ∀ y, c' y = ((2 : ℝ) • x'.2 y, x'.1 y)) :
    ((SeibergWitten.monopoleGaugeEquivalence he u hu hu0 0).1 c ↔ gradient he u 0 x = 0) ∧
      ((SeibergWitten.monopoleGaugeEquivalence he u hu hu0 0).2 c c' ↔
        ∃ g ∈ gaugeGroup Y, x' = gaugeField he u g x) := by
  have key := fun y => seibergWittenAt_two_smul he u x y (hx.1.mdifferentiableAt (by simp))
    (hx.2.mdifferentiableAt (by simp))
  rw [← funext hc] at key
  have two : ∀ v : ℍ[ℝ], (2 : ℝ) • v = 0 ↔ v = 0 := fun v => smul_eq_zero_iff_right two_ne_zero
  constructor
  · simp only [SeibergWitten.monopoleGaugeEquivalence, Prod.ext_iff, funext_iff, Prod.fst_zero,
      Prod.snd_zero, Pi.zero_apply]
    simp only [SeibergWitten.seibergWittenAt, Pi.zero_apply, Prod.ext_iff, funext_iff] at key
    constructor
    · intro h
      refine ⟨fun y k => ?_, fun y => ?_⟩
      · have h1 := (h y).2 k
        have h2 := (key y).2 k
        simp only [hc y] at h1
        simp at h1 h2
        linarith
      · have h2 := (key y).1
        have h1 := (h y).1
        simp only [hc y] at h1
        rw [h1, eq_comm, neg_eq_zero, two] at h2
        exact h2
    · rintro ⟨ha, hb⟩ y
      constructor
      · have h2 := (key y).1
        rw [hb y] at h2
        simpa [hc y] using h2
      · intro k
        have h2 := (key y).2 k
        simp only [Pi.neg_apply, ha y k] at h2
        simp [hc y] at h2 ⊢
        linarith
  · simp only [SeibergWitten.monopoleGaugeEquivalence, hc', hc]
    constructor
    · rintro ⟨γ, hγ, hγ1, h⟩
      have hinv : (fun y => (γ y)⁻¹) = fun y => conj (γ y) := funext fun y =>
        inv_eq_of_mul_eq_one_right (by rw [Complex.mul_conj', hγ1 y]; norm_num)
      refine ⟨fun y => conj (γ y), ⟨(Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hγ,
        fun y => by simp [hγ1 y]⟩, Prod.ext (funext fun y => funext fun k => ?_)
        (funext fun y => ?_)⟩
      · have hd : frameDeriv e k (fun z => conj (γ z)) y = conj (frameDeriv e k γ y) :=
          frameDeriv_clm_comp e k (Complex.conjCLE : ℂ →L[ℝ] ℂ) (hγ.mdifferentiableAt (by simp))
        simp only [gaugeField, hd, (h y).2 k]
        rw [← congrFun hinv y, inv_inv, congrFun hinv y]
        simp [Complex.mul_im]
        ring
      · have h1 := (h y).1
        rw [congrFun hinv y, SeibergWitten.spinorSMul, smul_mul_assoc] at h1
        simpa [gaugeField, SeibergWitten.spinorSMul] using h1
    · rintro ⟨g, hg, rfl⟩
      have hinv : ∀ y, (g y)⁻¹ = conj (g y) := fun y =>
        inv_eq_of_mul_eq_one_right (by rw [Complex.mul_conj', hg.2 y]; norm_num)
      refine ⟨fun y => conj (g y), (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hg.1,
        fun y => by simp [hg.2 y], fun y => ⟨?_, fun k => ?_⟩⟩
      · simp only [gaugeField, SeibergWitten.spinorSMul, ← hinv y, inv_inv, smul_mul_assoc]
      · have hd : frameDeriv e k (fun z => conj (g z)) y = conj (frameDeriv e k g y) :=
          frameDeriv_clm_comp e k (Complex.conjCLE : ℂ →L[ℝ] ℂ)
            (hg.1.mdifferentiableAt (by simp))
        simp only [gaugeField, hd]
        rw [← hinv y, inv_inv, hinv y]
        simp [Complex.mul_im]
        ring

/-- The gauge action is an action: a product acts by the composite and `1` acts trivially. -/
theorem gauge_gauge (hu0 : ∀ y, u y ≠ 0) {g h : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    (hh : h ∈ gaugeGroup Y) (c : BlownUp Y) :
    BlownUp.gauge he u g (BlownUp.gauge he u h c) =
        BlownUp.gauge he u (fun y => g y * h y) c ∧
      BlownUp.gauge he u (fun _ => 1) c = c := by
  refine ⟨BlownUp.ext (funext fun y => funext fun k => ?_) rfl (funext fun y => ?_),
    BlownUp.ext (funext fun y => funext fun k => ?_) rfl (funext fun y => ?_)⟩
  · have hg0 : g y ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.2 y])
    have hh0 : h y ≠ 0 := norm_ne_zero_iff.1 (by simp [hh.2 y])
    have hd : frameDeriv e k (fun z => g z * h z) y =
        g y * frameDeriv e k h y + frameDeriv e k g y * h y :=
      frameDeriv_mul e k (hg.1.mdifferentiableAt (by simp)) (hh.1.mdifferentiableAt (by simp))
    have ha : (g y * h y)⁻¹ * (g y * frameDeriv e k h y + frameDeriv e k g y * h y) =
        (h y)⁻¹ * frameDeriv e k h y + (g y)⁻¹ * frameDeriv e k g y := by
      field_simp
    simp only [BlownUp.gauge, gaugeField, BlownUp.form_mk, hd, ha, Complex.add_im]
    ring
  · simp only [BlownUp.gauge, gaugeField, BlownUp.spinor_mk]
    rw [SeibergWitten.spinorSMul_spinorSMul
      (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)), mul_comm (h y)]
  · simp [BlownUp.gauge, gaugeField, frameDeriv_const]
  · simp [BlownUp.gauge, gaugeField, SeibergWitten.spinorSMul]

/-- The infinitesimal action is the derivative of the gauge action: under `exp (i s f)` the one-form
and the spinor of `c` start with the velocity `gaugeDirection he u c f`. -/
theorem hasDerivAt_gauge_exp (c : BlownUp Y) {f : Y → ℝ} (y : Y)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y) :
    (∀ k, HasDerivAt (fun s : ℝ => (BlownUp.gauge he u
        (fun z => Complex.exp ((s * f z : ℝ) * Complex.I)) c).form y k)
          ((gaugeDirection he u c f).1 y k) 0) ∧
      HasDerivAt (fun s : ℝ => (BlownUp.gauge he u
        (fun z => Complex.exp ((s * f z : ℝ) * Complex.I)) c).spinor y)
          ((gaugeDirection he u c f).2.2 y) 0 := by
  constructor
  · intro k
    have h (s : ℝ) : frameDeriv e k (fun z => Complex.exp ((s * f z : ℝ) * Complex.I)) y =
        frameDeriv e k f y • (Complex.exp ((s * f y : ℝ) * Complex.I) * (s * Complex.I)) := by
      have h1 : HasDerivAt (fun t : ℝ => ((s * t : ℝ) : ℂ) * Complex.I) (s * Complex.I) (f y) := by
        simpa using ((hasDerivAt_id (f y)).const_mul s).ofReal_comp.mul_const Complex.I
      exact congrArg (fun L => L (e k y))
        (h1.cexp.hasFDerivAt.hasMFDerivAt.comp y hf.hasMFDerivAt).mfderiv
    have h1 (s : ℝ) : (BlownUp.gauge he u (fun z => Complex.exp ((s * f z : ℝ) * Complex.I))
        c).form y k = c.form y k + s * (-2 * frameDeriv e k f y) := by
      simp only [BlownUp.gauge, gaugeField, BlownUp.form_mk, h, Complex.real_smul]
      rw [mul_left_comm, inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
      simp
      ring
    simp only [h1, gaugeDirection]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (-2 * frameDeriv e k f y)).const_add (c.form y k)
  · have h := (hasDerivAt_id (0 : ℝ)).mul_const (f y)
    have h1 := (h.cos.smul_const (c.spinor y)).sub (h.sin.smul_const
      (c.spinor y * SeibergWitten.imQ (SeibergWitten.direction he u y)))
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    · simp [gaugeDirection, SeibergWitten.spinorSMul]
    · simp only [BlownUp.gauge, gaugeField, SeibergWitten.spinorSMul, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
      simp [mul_sub, Quaternion.mul_coe_eq_smul]

/-- It does not move the distance from the reducible locus: under `exp (i s f)` the number `r`
starts with the velocity `gaugeDirection he u c f`, so that this vanishes. -/
theorem hasDerivAt_gauge_exp_radius (c : BlownUp Y) (f : Y → ℝ) :
    HasDerivAt (fun s : ℝ => (BlownUp.gauge he u
      (fun z => Complex.exp ((s * f z : ℝ) * Complex.I)) c).radius)
        (gaugeDirection he u c f).2.1 0 :=
  hasDerivAt_const 0 c.radius

/-- The gauge group carries points of the blow-up to points of the blow-up. -/
theorem isConfiguration_gauge [MeasurableSpace Y] [BorelSpace Y] (hu0 : ∀ y, u y ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (SeibergWitten.direction he u)) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) {c : BlownUp Y} (hc : IsConfiguration e c) :
    IsConfiguration e (BlownUp.gauge he u g c) := by
  obtain ⟨⟨ha, hφ⟩, hr, hint⟩ := hc
  refine ⟨⟨?_, ?_⟩, hr, ?_⟩
  · refine contMDiff_pi_space.2 fun k => ?_
    have hconj : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => conj (g y) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hg.1
    have hinv : ∀ z, (g z)⁻¹ = conj (g z) := fun z =>
      inv_eq_of_mul_eq_one_right (by rw [Complex.mul_conj', hg.2 z]; norm_num)
    have hak : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => c.form y k :=
      contMDiff_pi_space.1 ha k
    refine ((hak.add (((-2 : ℝ) • Complex.imCLM).contMDiff.comp
      (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) hconj
        (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hg.1))))).congr
      fun y => ?_
    simp only [BlownUp.gauge, gaugeField, BlownUp.form_mk, Pi.add_apply, Function.comp_apply,
      hinv]
    simp
    ring
  · have hre : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (g y).re :=
      Complex.reCLM.contMDiff.comp hg.1
    have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (g y).im :=
      Complex.imCLM.contMDiff.comp hg.1
    refine ((hre.smul hφ).sub (him.smul (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hφ
      (SeibergWitten.imQL.contMDiff.comp hn)))).congr fun y => ?_
    simp [BlownUp.gauge, gaugeField, SeibergWitten.spinorSMul, mul_sub,
      Quaternion.mul_coe_eq_smul]
    rfl
  · rw [← hint]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [BlownUp.gauge, gaugeField, BlownUp.spinor_mk]
    rw [SeibergWitten.norm_spinorSMul (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y))
      (hg.2 y)]

end Gauge

section BlowUp

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The unperturbed spinor term of the blow-up vanishes. -/
theorem blownPerturbation_zero (c : BlownUp Y) : blownPerturbation 0 c = 0 := by
  funext y
  simp [blownPerturbation]

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- As `r` tends to zero the perturbation term on the blow-up tends to its value at `r = 0`. -/
theorem tendsto_blownPerturbation (q : Field Y → Field Y) (a : Y → Fin 3 → ℝ) (φ : Y → ℍ[ℝ])
    (y : Y) (h0 : (q (a, (0 : ℝ) • φ)).2 y = 0)
    (hd : DifferentiableAt ℝ (fun s : ℝ => (q (a, s • φ)).2 y) 0) :
    Filter.Tendsto (fun r : ℝ => blownPerturbation q ⟨a, r, φ⟩ y) (nhdsWithin 0 {0}ᶜ)
      (nhds (blownPerturbation q ⟨a, 0, φ⟩ y)) := by
  have h := hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt
  rw [show blownPerturbation q ⟨a, 0, φ⟩ y = deriv (fun s : ℝ => (q (a, s • φ)).2 y) 0 by
    simp [blownPerturbation]]
  have h0' : (q (a, 0)).2 y = 0 := by simpa using h0
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp [slope_def_module, blownPerturbation, BlownUp.blowDown, show r ≠ 0 from hr, h0']

variable [MeasurableSpace Y] [BorelSpace Y]

/-- Off the boundary the vector field lies over the gradient: pushed down to `(a, r φ)` it is
the gradient there. -/
theorem blownGradient_blowDown (q : Field Y → Field Y) (c : BlownUp Y) (hr : c.radius ≠ 0)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c.spinor) :
    ((blownGradient he u q c).1, fun y => (blownGradient he u q c).2.1 • c.spinor y +
        c.radius • (blownGradient he u q c).2.2 y) = gradient he u q c.blowDown := by
  refine Prod.ext rfl (funext fun y => ?_)
  have hD : diracOperator he u c.form (c.radius • c.spinor) y =
      c.radius • diracOperator he u c.form c.spinor y := by
    have h : (fun i => frameDeriv e i (c.radius • c.spinor) y) =
        c.radius • fun i => frameDeriv e i c.spinor y := by
      funext i
      exact frameDeriv_clm_comp e i (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ])
        (hφ.mdifferentiableAt (by simp))
    simp only [diracOperator, h, Pi.smul_apply, SeibergWitten.dirac_smul, smul_neg]
  simp only [blownGradient, gradient, spinorGradient, blownPerturbation, BlownUp.blowDown,
    hD, ne_eq, hr, not_false_eq_true, if_true, smul_sub, smul_add, smul_smul,
    mul_inv_cancel₀ hr, one_smul, mul_comm]
  abel

/-- The vector field is tangent to the boundary. -/
theorem blownGradient_radius_of_reducible (q : Field Y → Field Y) (c : BlownUp Y)
    (hr : c.radius = 0) : (blownGradient he u q c).2.1 = 0 := by
  simp [blownGradient, hr]

/-- The vector field is tangent to the unit sphere of spinors. -/
theorem integral_inner_blownGradient (q : Field Y → Field Y) {c : BlownUp Y}
    (hc : IsConfiguration e c)
    (hi : Integrable (fun y => ⟪c.spinor y, spinorGradient he u q c y⟫) (frameVolume e)) :
    ∫ y, ⟪c.spinor y, (blownGradient he u q c).2.2 y⟫ ∂frameVolume e = 0 := by
  have h2 : Integrable (fun y => ‖c.spinor y‖ ^ 2) (frameVolume e) := by
    by_contra h
    exact one_ne_zero (hc.2.2.symm.trans (integral_undef h))
  simp only [blownGradient, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  rw [integral_sub hi (h2.const_mul _), integral_const_mul, hc.2.2]
  simp [rate]

/-- A triple with `r = 0` is a zero of the vector field exactly when the one-form part of the
gradient below it vanishes and `φ` is an eigenvector of the perturbed Dirac operator. -/
theorem blownGradient_eq_zero_iff (q : Field Y → Field Y) {c : BlownUp Y}
    (hc : IsConfiguration e c) (hr : c.radius = 0) :
    blownGradient he u q c = 0 ↔
      (gradient he u q c.blowDown).1 = 0 ∧ ∃ l : ℝ, spinorGradient he u q c = l • c.spinor := by
  refine ⟨fun h => ⟨congrArg Prod.fst h, rate he u q c, funext fun y => ?_⟩,
    fun ⟨h1, l, hl⟩ => ?_⟩
  · exact sub_eq_zero.1 (congrFun (congrArg (fun v : Tangent Y => v.2.2) h) y)
  · have hrate : rate he u q c = l := by
      simp only [rate, hl, Pi.smul_apply, inner_smul_right, real_inner_self_eq_norm_sq,
        integral_const_mul, hc.2.2, mul_one]
    refine Prod.ext h1 (Prod.ext (by simp [blownGradient, hr]) (funext fun y => ?_))
    simp [blownGradient, hrate, hl]

/-- Over a smooth configuration whose spinor does not vanish in `L²` lies exactly one point of
the blow-up off the boundary. -/
theorem existsUnique_blowDown_eq {x : Field Y} (hx : IsSmoothField x)
    (h0 : 0 < ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) :
    ∃! c : BlownUp Y, IsConfiguration e c ∧ 0 < c.radius ∧ c.blowDown = x := by
  set s := ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e with hs
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 h0
  refine ⟨⟨x.1, Real.sqrt s, (Real.sqrt s)⁻¹ • x.2⟩,
    ⟨⟨⟨hx.1, ((Real.sqrt s)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hx.2⟩, hsq.le, ?_⟩,
      hsq,
      by simp [BlownUp.blowDown, smul_smul, hsq.ne']⟩, ?_⟩
  · simp only [BlownUp.spinor_mk, Pi.smul_apply, norm_smul, mul_pow, integral_const_mul, ← hs,
      norm_inv, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt h0.le]
    exact inv_mul_cancel₀ h0.ne'
  · rintro c ⟨⟨-, -, hint⟩, hr, hcx⟩
    have h2 : c.radius • c.spinor = x.2 := congrArg Prod.snd hcx
    have hrs : Real.sqrt s = c.radius := by
      rw [hs, ← h2]
      simp only [Pi.smul_apply, norm_smul, mul_pow, integral_const_mul, hint, mul_one,
        Real.norm_eq_abs, sq_abs, Real.sqrt_sq hr.le]
    refine BlownUp.ext (congrArg Prod.fst hcx) (by simp [hrs]) ?_
    simp [hrs, ← h2, smul_smul, hr.ne']

/-- The unperturbed vector field is gauge equivariant: the one-form part and the number are
invariant and the spinor part is multiplied by `g`. -/
theorem blownGradient_gauge_unperturbed (hu0 : ∀ y, u y ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (SeibergWitten.direction he u)) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) :
    blownGradient he u 0 (BlownUp.gauge he u g c) =
      ((blownGradient he u 0 c).1, (blownGradient he u 0 c).2.1, fun y =>
        SeibergWitten.spinorSMul (SeibergWitten.direction he u y) (g y)
          ((blownGradient he u 0 c).2.2 y)) := by
  have hdown : (BlownUp.gauge he u g c).blowDown = gaugeField he u g c.blowDown := by
    refine Prod.ext rfl (funext fun y => ?_)
    simp [BlownUp.blowDown, BlownUp.gauge, gaugeField, SeibergWitten.spinorSMul_smul]
  have hD : ∀ y, spinorGradient he u 0 (BlownUp.gauge he u g c) y =
      SeibergWitten.spinorSMul (SeibergWitten.direction he u y) (g y)
        (spinorGradient he u 0 c y) := fun y => by
    simp only [spinorGradient, blownPerturbation_zero, Pi.zero_apply, add_zero]
    exact diracOperator_gaugeField he u hu0 hn hg hc y
  have hinner : ∀ y (a b : ℍ[ℝ]),
      ⟪SeibergWitten.spinorSMul (SeibergWitten.direction he u y) (g y) a,
        SeibergWitten.spinorSMul (SeibergWitten.direction he u y) (g y) b⟫ = ⟪a, b⟫ := by
    intro y a b
    have hn1 := SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)
    simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
    rw [← SeibergWitten.spinorSMul_add, SeibergWitten.norm_spinorSMul hn1 (hg.2 y),
      SeibergWitten.norm_spinorSMul hn1 (hg.2 y), SeibergWitten.norm_spinorSMul hn1 (hg.2 y)]
  have hrate : rate he u 0 (BlownUp.gauge he u g c) = rate he u 0 c := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hD]
    exact hinner y _ _
  refine Prod.ext ?_ (Prod.ext (by simp only [blownGradient, hrate]; rfl) (funext fun y => ?_))
  · simp only [blownGradient, hdown]
    rw [gradient_gaugeField he u hu0 hn hg (x := c.blowDown)
      ⟨hc.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.2⟩]
  · simp only [blownGradient]
    rw [hD, hrate]
    simp only [BlownUp.gauge, gaugeField, BlownUp.spinor_mk, sub_eq_add_neg,
      SeibergWitten.spinorSMul_add, ← neg_smul, SeibergWitten.spinorSMul_smul]

end BlowUp

section Torus

open Manifold.FlatTorus

/-- The triple `(t dx₂, r, φ)` with constant `t` and `φ` on the flat torus. -/
def torusPoint (t r : ℝ) (φ : ℍ[ℝ]) : BlownUp (FlatTorus 3) :=
  ⟨fun _ => Pi.single 2 t, r, fun _ => φ⟩

/-- The curvature of a constant one-form on the torus vanishes. -/
theorem starCurvature_torusPoint (t r : ℝ) (φ : ℍ[ℝ]) :
    starCurvature (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) (torusPoint t r φ).form
      = 0 := by
  funext q k
  have h : ∀ i j : Fin 3, frameDeriv (torusFrame (d := 3)) i
      (fun _ : FlatTorus 3 => (Pi.single 2 t : Fin 3 → ℝ) j) q = 0 :=
    fun i j => frameDeriv_torusFrame_const i _ q
  simp [starCurvature, torusPoint, SeibergWitten.curvature_torusFrame, h]

/-- The flat connection exists for the field `∂/∂x₂` of the torus. -/
theorem hasFlatConnection_torus :
    HasFlatConnection (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) :=
  ⟨(torusPoint 0 0 1).form, contMDiff_const, starCurvature_torusPoint 0 0 1⟩

/-- The pillowcase field of the torus has no flat connection: its first Chern class is not
torsion. -/
theorem not_hasFlatConnection_pillowField :
    ¬ HasFlatConnection (isLocalFrameOn_torusFrame (d := 3)) SeibergWitten.pillowField :=
  not_hasFlatConnection_pillow

/-- On the torus the Dirac operator of `t dx₂` has the eigenvalue `-t/2` on the constant `1`:
`ρ(∂/∂x₂)` is `i` there, and the derivative is `i t / 2`. -/
theorem diracOperator_torusPoint (t r : ℝ) (q : FlatTorus 3) :
    diracOperator (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) (torusPoint t r 1).form
      (torusPoint t r 1).spinor q = (-t / 2) • (1 : ℍ[ℝ]) := by
  simp only [diracOperator, torusPoint, BlownUp.form_mk, BlownUp.spinor_mk,
    SeibergWitten.dirac_torusFrame,
    frameDeriv_torusFrame_const, Fin.sum_univ_three]
  ext <;> simp [SeibergWitten.re_imQ, SeibergWitten.imI_imQ, SeibergWitten.imJ_imQ,
    SeibergWitten.imK_imQ]
  ring

/-- The constant spinor `1` on the torus is a point of the blow-up for every `r ≥ 0`. -/
theorem isConfiguration_torusPoint (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    IsConfiguration (torusFrame (d := 3)) (torusPoint t r 1) := by
  refine ⟨⟨contMDiff_const, contMDiff_const⟩, hr, ?_⟩
  simp [torusPoint, frameVolume_torusFrame_eq_haar]

/-- A negative radius or a spinor of norm two gives no point of the blow-up. -/
theorem not_isConfiguration_torusPoint :
    ¬ IsConfiguration (torusFrame (d := 3)) (torusPoint 0 (-1) 1) ∧
      ¬ IsConfiguration (torusFrame (d := 3)) (torusPoint 0 0 2) := by
  constructor
  · rintro ⟨-, h, -⟩
    norm_num [torusPoint] at h
  · rintro ⟨-, -, h⟩
    rw [frameVolume_torusFrame_eq_haar] at h
    simp only [torusPoint, BlownUp.spinor_mk, sq, ← Quaternion.normSq_eq_norm_mul_self] at h
    rw [show (2 : ℍ[ℝ]) = ((2 : ℝ) : ℍ[ℝ]) by norm_cast, Quaternion.normSq_coe] at h
    norm_num at h

/-- The rate at the point `(t dx₂, r, 1)` of the torus is the eigenvalue `-t/2`. -/
theorem rate_torusPoint (t r : ℝ) :
    rate (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) 0 (torusPoint t r 1) = -t / 2 := by
  simp only [rate, spinorGradient, blownPerturbation_zero, Pi.zero_apply, add_zero,
    diracOperator_torusPoint, frameVolume_torusFrame_eq_haar]
  simp [torusPoint, Quaternion.inner_def]

/-- The reducible points `(t dx₂, 0, 1)` of the torus are zeros of the vector field. -/
theorem blownGradient_torusPoint_zero (t : ℝ) :
    blownGradient (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) 0 (torusPoint t 0 1)
      = 0 := by
  refine Prod.ext (funext fun q => funext fun k => ?_) (Prod.ext ?_ (funext fun q => ?_))
  · simp only [blownGradient, gradient, BlownUp.blowDown, starCurvature_torusPoint]
    simp [torusPoint, SeibergWitten.quadratic_zero]
  · simp [blownGradient, torusPoint]
  · simp only [blownGradient, spinorGradient, blownPerturbation_zero, rate_torusPoint,
      diracOperator_torusPoint]
    simp [torusPoint]

/-- Off the boundary the one-form part at `(0, 3, 1)` has the component `-9` along the field
`∂/∂x₂`: minus twice `r²` times `q(1) / i`. -/
theorem blownGradient_torusPoint_three (q : FlatTorus 3) :
    (blownGradient (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) 0
      (torusPoint 0 3 1)).1 q 2 = -9 := by
  simp only [blownGradient, gradient, BlownUp.blowDown, starCurvature_torusPoint,
    SeibergWitten.quadratic_im_torusFrame]
  norm_num [torusPoint, Pi.smul_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- The one-form `sin (2π x₀) dx₁` of the torus has curvature `2π cos (2π x₀) dx₀ ∧ dx₁`: the
gradient at it, with no spinor, has the component `2π` along `∂/∂x₂` at the origin. -/
theorem gradient_torus_wave :
    (gradient (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) 0
      (fun q => Pi.single 1 (torusPhase (Pi.single 0 1) q).im, fun _ => 0)).1 0 2 = 2 * π := by
  have h0 : torusPhase (Pi.single (0 : Fin 3) 1) 0 = 1 := by
    have h := torusPhase_proj (Pi.single (0 : Fin 3) 1) 0
    rw [show proj (0 : EuclideanSpace ℝ (Fin 3)) = (0 : FlatTorus 3) by
      funext i; simp [proj]; rfl] at h
    simpa using h
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (torusPhase (Pi.single (0 : Fin 3) 1)) 0 :=
    ((contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase _)).mdifferentiableAt (by simp)
  have hi : ∀ i : Fin 3, frameDeriv (torusFrame (d := 3)) i
      (fun q => (torusPhase (Pi.single (0 : Fin 3) 1) q).im) 0 =
      2 * π * ((Pi.single (0 : Fin 3) (1 : ℤ) : Fin 3 → ℤ) i : ℝ) := fun i => by
    refine (frameDeriv_clm_comp (torusFrame (d := 3)) i Complex.imCLM hd).trans ?_
    rw [frameDeriv_torusPhase, h0]
    simp
  simp only [gradient, starCurvature, SeibergWitten.curvature_torusFrame,
    SeibergWitten.quadratic_zero]
  have e01 : (2 : Fin 3) + 1 = 0 := rfl
  have e11 : (2 : Fin 3) + 2 = 1 := rfl
  simp [e01, e11, hi, frameDeriv_torusFrame_const]

/-- The constant spinor `1` over the form `0` has the gradient component `-1` along `∂/∂x₂`:
minus twice `q(1) / i = 1/2`. -/
theorem gradient_torus_one :
    (gradient (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) 0
      (fun _ => 0, fun _ => 1)).1 0 2 = -1 := by
  simp only [gradient, starCurvature, SeibergWitten.curvature_torusFrame,
    SeibergWitten.quadratic_im_torusFrame]
  norm_num [frameDeriv_torusFrame_const, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- The functional `(a, Φ) ↦ ‖a‖² / 8` has the gradient `(a, 0)` for the metric `|Φ|² + |δa|² / 4`:
at the flat connection `3 dx₂` with no spinor it perturbs the gradient to `3 dx₂`. -/
theorem gradient_torus_perturbed :
    (gradient (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (fun x : Field (FlatTorus 3) => (x.1, 0))
      (fun _ => Pi.single 2 3, fun _ => 0)).1 0 2 = 3 := by
  have h := congrFun (congrFun (starCurvature_torusPoint 3 0 0) 0) 2
  simp only [torusPoint, BlownUp.form_mk, Pi.zero_apply] at h
  simp [gradient, h, SeibergWitten.quadratic_zero]

/-- The connection part of a perturbation depends on the spinor too.  The functional
`(a, Φ) ↦ ∫ a₂ |Φ|² / 4` has the gradient `(|Φ|² dx₂, a₂ Φ / 2)` for this metric: at the flat
connection `3 dx₂` with the spinor `1` it cancels the term of the spinor. -/
theorem gradient_torus_mixed :
    (gradient (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (fun x : Field (FlatTorus 3) =>
        (fun y => Pi.single 2 (‖x.2 y‖ ^ 2), fun y => (x.1 y 2 / 2) • x.2 y))
      (fun _ => Pi.single 2 3, fun _ => 1)).1 0 2 = 0 := by
  have h := congrFun (congrFun (starCurvature_torusPoint 3 0 0) 0) 2
  simp only [torusPoint, BlownUp.form_mk, Pi.zero_apply] at h
  simp only [gradient, h, SeibergWitten.quadratic_im_torusFrame]
  norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- The constant spinor `1` with radius `1` is a point of the blow-up. -/
theorem isConfiguration_torus_radius :
    IsConfiguration (torusFrame (d := 3)) ⟨fun _ => 0, 1, fun _ => 1⟩ := by
  simpa [torusPoint] using isConfiguration_torusPoint 0 zero_le_one

/-- The unit sphere is that of the `L²` norm: the spinor `√2 cos (2π x₀)` of the torus gives a point
of the blow-up, although the integral of its absolute value is not one. -/
theorem isConfiguration_torus_cosine : IsConfiguration (torusFrame (d := 3))
    ⟨fun _ => 0, 0, fun q => (√2 * (torusPhase (Pi.single 0 1) q).re) • 1⟩ := by
  set p := torusPhase (Pi.single (0 : Fin 3) 1) with hp
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ p :=
    (contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase _)
  have hpp : ∀ q, frameDeriv (torusFrame (d := 3)) 0 (fun q => p q * p q) q =
      (4 * π * Complex.I) * (p q * p q) := fun q => by
    rw [frameDeriv_mul _ _ (hs.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)),
      hp, frameDeriv_torusPhase]
    simp
    ring
  have h0 : ∫ q, p q * p q ∂haar 3 = 0 := by
    have h := integral_frameDeriv_torusFrame (u := fun q => p q * p q)
      (((contDiff_torusPhase _).mul (contDiff_torusPhase _)).of_le (by simp)) (0 : Fin 3)
    simp only [hpp, integral_const_mul] at h
    simpa [Real.pi_ne_zero] using h
  have hi : Integrable (fun q => p q * p q) (haar 3) :=
    (memLp_haar_of_continuous (hs.continuous.mul hs.continuous) 1).integrable le_rfl
  refine ⟨⟨contMDiff_const,
    ((√2 • Complex.reCLM).smulRight (1 : ℍ[ℝ])).contMDiff.comp hs⟩, le_rfl, ?_⟩
  have h1 : ∀ q, ‖(√2 * (p q).re) • (1 : ℍ[ℝ])‖ ^ 2 = 1 + RCLike.re (p q * p q) := fun q => by
    have h2 : (p q).re * (p q).re + (p q).im * (p q).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hp, norm_torusPhase, one_pow]
    rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt two_pos.le]
    simp
    linear_combination h2
  rw [frameVolume_torusFrame_eq_haar]
  simp only [BlownUp.spinor_mk, h1]
  rw [integral_add (integrable_const _) hi.re, integral_re hi, h0]
  simp

/-- The gauge group is closed under the pointwise product and inverse and contains `1`. -/
theorem gaugeGroup_mul_inv :
    (fun _ => 1) ∈ gaugeGroup (FlatTorus 3) ∧ ∀ g ∈ gaugeGroup (FlatTorus 3),
      ∀ h ∈ gaugeGroup (FlatTorus 3), (fun q => g q * h q) ∈ gaugeGroup (FlatTorus 3) ∧
        (fun q => (g q)⁻¹) ∈ gaugeGroup (FlatTorus 3) := by
  refine ⟨⟨contMDiff_const, fun _ => norm_one⟩, fun g hg h hh => ⟨⟨?_, fun q => ?_⟩,
    ⟨?_, fun q => ?_⟩⟩⟩
  · exact contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) hg.1 hh.1
  · rw [norm_mul, hg.2, hh.2, mul_one]
  · refine ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hg.1).congr fun q => ?_
    have h0 := Complex.inv_def (g q)
    rw [Complex.normSq_eq_norm_sq, hg.2 q] at h0
    simpa using h0
  · rw [norm_inv, hg.2, inv_one]

/-- The constants of modulus one belong to the gauge group, and `2` does not. -/
theorem const_mem_gaugeGroup :
    (fun _ => Complex.I) ∈ gaugeGroup (FlatTorus 3) ∧
      (fun _ => (2 : ℂ)) ∉ gaugeGroup (FlatTorus 3) := by
  refine ⟨⟨contMDiff_const, fun _ => by simp⟩, fun h => ?_⟩
  have := h.2 0
  norm_num at this

/-- A character of frequency `n` takes the one-form `0` to `-4π n` and multiplies the spinor. -/
theorem gauge_torusPhase (n : Fin 3 → ℤ) (q : FlatTorus 3) (k : Fin 3) :
    (BlownUp.gauge (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) (torusPhase n)
        (torusPoint 0 0 1)).form q k = -4 * π * n k ∧
      torusPhase n ∈ gaugeGroup (FlatTorus 3) := by
  refine ⟨?_, (contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase n),
    norm_torusPhase n⟩
  have h0 : torusPhase n q ≠ 0 := fun h => by simpa [h] using norm_torusPhase n q
  simp only [BlownUp.gauge, gaugeField, frameDeriv_torusPhase, torusPoint, BlownUp.form_mk]
  rw [mul_comm _ (torusPhase n q), ← mul_assoc, inv_mul_cancel₀ h0]
  simp
  ring

/-- The character of frequency `(0, 0, 1)` takes the form `0` to `-4π dx₂`. -/
theorem gauge_torus_character (q : FlatTorus 3) :
    (BlownUp.gauge (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (torusPhase (Pi.single 2 1)) ⟨fun _ => 0, 0, fun _ => 1⟩).form q 2 = -4 * π := by
  have h := (gauge_torusPhase (Pi.single (2 : Fin 3) 1) q 2).1
  simpa [torusPoint] using h

/-- The Dirac operator of `dx₂` takes the constant `1` to `-1/2`. -/
theorem diracOperator_torus_one :
    diracOperator (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) (fun _ => Pi.single 2 1)
      (fun _ => 1) 0 = (-1 / 2 : ℝ) • (1 : ℍ[ℝ]) :=
  diracOperator_torusPoint 1 0 0

/-- At `(0, 3, 1)` the one-form part of the vector field has the component `-9`. -/
theorem blownGradient_torus_three :
    (blownGradient (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) 0
      ⟨fun _ => 0, 3, fun _ => 1⟩).1 0 2 = -9 := by
  simpa [torusPoint] using blownGradient_torusPoint_three 0

/-- At `(dx₂, 0, 1)` the spinor part of the vector field vanishes. -/
theorem blownGradient_torus_eigenvector :
    (blownGradient (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) 0
      ⟨fun _ => Pi.single 2 1, 0, fun _ => 1⟩).2.2 0 = 0 :=
  congrArg (fun v : Tangent (FlatTorus 3) => v.2.2 0) (blownGradient_torusPoint_zero 1)

/-- On the boundary the perturbation term of the linear map `(a, Φ) ↦ (0, 3 Φ)` is `3 φ`. -/
theorem blownPerturbation_linear :
    blownPerturbation (fun x : Field (FlatTorus 3) => (0, (3 : ℝ) • x.2))
      ⟨fun _ => 0, 0, fun _ => 1⟩ 0 = (3 : ℝ) • (1 : ℍ[ℝ]) := by
  have h : (fun s : ℝ => ((3 : ℝ) • (s • fun _ : FlatTorus 3 => (1 : ℍ[ℝ]))) 0) =
      fun s : ℝ => s • ((3 : ℝ) • (1 : ℍ[ℝ])) := by
    funext s
    simp [smul_smul, mul_comm]
  simp only [blownPerturbation, ne_eq, not_true_eq_false, if_false]
  rw [h, deriv_smul_const differentiableAt_id]
  simp

/-- The infinitesimal action of the constant `3 i` at `(0, 0, 1)` is `(0, 0, -3 n)`, `n` the
direction of the field. -/
theorem gaugeDirection_torusPoint (q : FlatTorus 3) :
    (gaugeDirection (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) (torusPoint 0 0 1)
      fun _ => (3 : ℝ)).2.2 q = -(3 : ℝ) • SeibergWitten.imQ (Pi.single 2 1) := by
  simp only [gaugeDirection, SeibergWitten.direction_torusFrame_two, torusPoint]
  simp [SeibergWitten.spinorSMul]

/-- The function `sin (2π x₀)` of the torus moves the one-form with the velocity
`-4π cos (2π x₀) dx₀`, which is `-4π dx₀` at the origin. -/
theorem gaugeDirection_torus_wave :
    (gaugeDirection (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      ⟨fun _ => 0, 0, fun _ => 1⟩ fun q => (torusPhase (Pi.single 0 1) q).im).1 0 0 = -4 * π := by
  have h : torusPhase (Pi.single 0 1) (0 : FlatTorus 3) = 1 := by
    rw [← proj_zero, torusPhase_proj]
    simp
  simp only [gaugeDirection, frameDeriv_im_torusPhase, h]
  simp
  ring

/-- The constant `i` multiplies the spinor `1` to `-n`, `n` the direction of the field. -/
theorem gauge_torus_const_I :
    (BlownUp.gauge (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) (fun _ => Complex.I)
      ⟨fun _ => 0, 0, fun _ => 1⟩).spinor 0 = -SeibergWitten.imQ (Pi.single 2 1) := by
  simp only [BlownUp.gauge, gaugeField, SeibergWitten.direction_torusFrame_two,
    BlownUp.spinor_mk]
  simp [SeibergWitten.spinorSMul]

/-- The constant `0` does not belong to the gauge group. -/
theorem zero_notMem_gaugeGroup : (fun _ => (0 : ℂ)) ∉ gaugeGroup (FlatTorus 3) := fun h => by
  simpa using h.2 0

/-- The zero spinor gives no point of the blow-up, not even on the boundary. -/
theorem not_isConfiguration_zero_spinor :
    ¬ IsConfiguration (torusFrame (d := 3)) ⟨fun _ => 0, 0, fun _ => 0⟩ := by
  rintro ⟨-, -, h⟩
  simp at h

/-- On the boundary the perturbation `(a, Φ) ↦ (0, Φ j)` gives the vector field the spinor part
`j` at the constant `1` over the form `0`. -/
theorem blownGradient_torus_rotation :
    (blownGradient (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (fun x : Field (FlatTorus 3) => (0, fun y => x.2 y * SeibergWitten.imQ (Pi.single 1 1)))
      ⟨fun _ => 0, 0, fun _ => 1⟩).2.2 0 = SeibergWitten.imQ (Pi.single 1 1) := by
  have hS : ∀ y, spinorGradient (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (fun x : Field (FlatTorus 3) => (0, fun y => x.2 y * SeibergWitten.imQ (Pi.single 1 1)))
      ⟨fun _ => 0, 0, fun _ => 1⟩ y = SeibergWitten.imQ (Pi.single 1 1) := fun y => by
    have hD := diracOperator_torusPoint 0 0 y
    simp only [torusPoint, BlownUp.form_mk, BlownUp.spinor_mk, Pi.single_zero, neg_zero,
      zero_div, zero_smul] at hD
    simp only [spinorGradient, blownPerturbation, BlownUp.form_mk, BlownUp.spinor_mk, hD,
      ne_eq, not_true_eq_false, if_false, Pi.smul_apply, zero_add, smul_mul_assoc, one_mul]
    rw [deriv_smul_const differentiableAt_id]
    simp
  simp only [blownGradient, rate, hS]
  simp [Quaternion.inner_def, SeibergWitten.re_imQ]

/-- The function that is `1` at the origin of the torus and `0` elsewhere is not continuous. -/
private theorem not_continuous_indicator :
    ¬ Continuous (({0} : Set (FlatTorus 3)).indicator fun _ => (1 : ℝ)) := by
  have : ConnectedSpace (FlatTorus 3) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
  intro hf
  let p : FlatTorus 3 := fun _ => ((1 / 2 : ℝ) : UnitAddCircle)
  have hp : p ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 (congrFun h 0)
    rw [zsmul_one] at hn
    have h1 : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have h2 := Int.cast_injective h1
    omega
  obtain ⟨q, hq⟩ := intermediate_value_univ p 0 hf
    (show (1 / 2 : ℝ) ∈ Icc _ _ by simp [hp]; norm_num)
  by_cases h : q = 0 <;> simp [h] at hq

/-- The one-form that is `dx₂` at the origin and zero elsewhere gives no point of the blow-up:
the fields must be smooth. -/
theorem not_isConfiguration_discontinuous :
    ¬ IsConfiguration (torusFrame (d := 3))
      ⟨({0} : Set (FlatTorus 3)).indicator fun _ => Pi.single 2 1, 1, fun _ => 1⟩ := by
  rintro ⟨⟨ha, -⟩, -⟩
  refine not_continuous_indicator
    (((continuous_apply (2 : Fin 3)).comp ha.continuous).congr fun q => ?_)
  by_cases h : q = 0 <;> simp [h]

/-- At the boundary `r = 0` too the unit spinor must be smooth, and not only the configuration below:
the spinor that is `-1` at the origin and `1` elsewhere gives no point there, although `r φ = 0` is
smooth. -/
theorem not_isConfiguration_discontinuous_spinor :
    ¬ IsConfiguration (torusFrame (d := 3))
      ⟨fun _ => 0, 0, fun q => 1 - ({0} : Set (FlatTorus 3)).indicator (fun _ => 2) q⟩ := by
  rintro ⟨⟨-, hφ⟩, -⟩
  refine not_continuous_indicator ((continuous_const (y := (1 / 2 : ℝ)).sub
    ((Quaternion.continuous_re.comp hφ.continuous).div_const 2)).congr fun q => ?_)
  have h2 : (2 : ℍ[ℝ]).re = 2 := rfl
  by_cases h : q = 0
  · simp [h, h2]
    norm_num
  · simp [h]

/-- The function `s ↦ s ^ n * |s|` is not smooth at `0`: its derivative of order `n` is
`(n + 1)! * |s|`. -/
private theorem not_contDiffAt_pow_mul_abs (n : ℕ) :
    ¬ ContDiffAt ℝ ∞ (fun s : ℝ => s ^ n * |s|) 0 := by
  induction n with
  | zero =>
    intro h
    simp only [pow_zero, one_mul] at h
    exact not_differentiableAt_abs_zero (h.differentiableAt (by simp))
  | succ n ih =>
    intro h
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s ^ (n + 1) * |s|) ((n + 2) * (s ^ n * |s|)) s := by
      intro s
      have h := (hasDerivAt_pow n s).mul (Real.hasDerivAt_mul_abs s)
      refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      · rcases n with _ | n
        · simp
        · push_cast
          ring
      · show x ^ (n + 1) * |x| = x ^ n * (x * |x|)
        ring
    have h1 : ContDiffAt ℝ ∞ (fun s : ℝ => fderiv ℝ (fun s : ℝ => s ^ (n + 1) * |s|) s 1) 0 :=
      (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    refine ih (((contDiffAt_const (c := ((n : ℝ) + 2)⁻¹)).mul h1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_))
    have : (n : ℝ) + 2 ≠ 0 := by positivity
    simp only [fderiv_apply_one_eq_deriv, (hd s).deriv]
    field_simp

/-- On the torus the function `s ^ n * |s|` with `s = sin (2π x₀)` is not smooth. -/
private theorem not_contMDiff_pow_mul_abs (n : ℕ) :
    ¬ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun q : FlatTorus 3 =>
      (torusPhase (Pi.single 0 1) q).im ^ n * |(torusPhase (Pi.single 0 1) q).im| := by
  intro h
  have hl : ContDiffAt ℝ ∞ (fun s : ℝ => (Real.arcsin s / (2 * π)) •
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 :=
    ((Real.contDiffAt_arcsin (by norm_num) (by norm_num)).div_const _).smul contDiffAt_const
  refine not_contDiffAt_pow_mul_abs n ((((contMDiff_iff_contDiff_comp_proj _).1 h).contDiffAt.comp
    0 hl).congr_of_eventuallyEq ?_)
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos] with s hs
  have h2 : (torusPhase (Pi.single (0 : Fin 3) 1) (proj ((Real.arcsin s / (2 * π)) •
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))).im = s := by
    have h3 : (2 * π * Complex.I * ∑ j : Fin 3,
        ((Pi.single (0 : Fin 3) (1 : ℤ) : Fin 3 → ℤ) j : ℂ) *
          (((Real.arcsin s / (2 * π)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) j : ℂ) : ℂ) =
        (Real.arcsin s : ℂ) * Complex.I := by
      simp [Fin.sum_univ_three]
      field_simp
    rw [torusPhase_proj, h3, Complex.exp_ofReal_mul_I_im, Real.sin_arcsin hs.1 hs.2]
  simp only [Function.comp_apply, h2]

/-- Fields that are differentiable only finitely often give no point of the blow-up: neither the
one-form `f dx₂` nor the unit spinor `exp (f i)` with `f = s ^ n * |s|`, `s = sin (2π x₀)`. -/
theorem not_isConfiguration_finite_class (n : ℕ) :
    ¬ IsConfiguration (torusFrame (d := 3)) ⟨fun q => Pi.single 2
        ((torusPhase (Pi.single 0 1) q).im ^ n * |(torusPhase (Pi.single 0 1) q).im|),
      1, fun _ => 1⟩ ∧
    ¬ IsConfiguration (torusFrame (d := 3)) ⟨fun _ => 0, 1, fun q =>
      ⟨Real.cos ((torusPhase (Pi.single 0 1) q).im ^ n * |(torusPhase (Pi.single 0 1) q).im|),
       Real.sin ((torusPhase (Pi.single 0 1) q).im ^ n * |(torusPhase (Pi.single 0 1) q).im|),
       0, 0⟩⟩ := by
  constructor
  · rintro ⟨⟨h, -⟩, -⟩
    refine not_contMDiff_pow_mul_abs n ?_
    have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contMDiff
      (n := ∞)).comp h
    simpa [Function.comp_def] using h1
  · rintro ⟨⟨-, h⟩, -⟩
    let f : FlatTorus 3 → ℝ := fun q =>
      (torusPhase (Pi.single 0 1) q).im ^ n * |(torusPhase (Pi.single 0 1) q).im|
    refine not_contMDiff_pow_mul_abs n fun q => ?_
    have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun q => Real.sin (f q) := by
      let i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
      have h1 := (innerSL ℝ i).contMDiff.comp h
      refine h1.congr fun q => Eq.symm ?_
      refine (Quaternion.inner_def _ _).trans ?_
      rw [Quaternion.re_mul]
      simp [f, i]
    have hf : ∀ q, |f q| ≤ 1 := fun q => by
      have h1 : |(torusPhase (Pi.single (0 : Fin 3) 1) q).im| ≤ 1 :=
        (Complex.abs_im_le_norm _).trans (norm_torusPhase _ q).le
      rw [abs_mul, abs_abs, abs_pow]
      exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) h1) (abs_nonneg _) h1
    have hpi := Real.pi_gt_three
    have h1 := abs_le.1 (hf q)
    have h2 : Real.sin (f q) ≠ -1 ∧ Real.sin (f q) ≠ 1 := by
      have h3 := Real.strictMonoOn_sin (a := -(π / 2)) (by constructor <;> linarith)
        (b := f q) (by constructor <;> linarith) (by linarith)
      have h4 := Real.strictMonoOn_sin (a := f q) (by constructor <;> linarith)
        (b := π / 2) (by constructor <;> linarith) (by linarith)
      rw [Real.sin_neg, Real.sin_pi_div_two] at h3
      rw [Real.sin_pi_div_two] at h4
      exact ⟨h3.ne', h4.ne⟩
    have h5 := (Real.contDiffAt_arcsin h2.1 h2.2 (n := ∞)).contMDiffAt.comp q (hs q)
    refine h5.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    have h6 := abs_le.1 (hf q)
    exact (Real.arcsin_sin (by linarith) (by linarith)).symm

/-- A map to the circle that is differentiable only finitely often does not belong to the gauge
group: `exp (f i)` with `f = s ^ n * |s|`, `s = sin (2π x₀)`. -/
theorem notMem_gaugeGroup_finite_class (n : ℕ) :
    (fun q => Complex.exp (((torusPhase (Pi.single 0 1) q).im ^ n *
      |(torusPhase (Pi.single 0 1) q).im| : ℝ) * Complex.I)) ∉ gaugeGroup (FlatTorus 3) := by
  rintro ⟨h, -⟩
  refine not_contMDiff_pow_mul_abs n fun q => ?_
  let f : FlatTorus 3 → ℝ := fun q =>
    (torusPhase (Pi.single 0 1) q).im ^ n * |(torusPhase (Pi.single 0 1) q).im|
  have hf : ∀ q, |f q| ≤ 1 := fun q => by
    have h1 : |(torusPhase (Pi.single (0 : Fin 3) 1) q).im| ≤ 1 :=
      (Complex.abs_im_le_norm _).trans (norm_torusPhase _ q).le
    rw [abs_mul, abs_abs, abs_pow]
    exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) h1) (abs_nonneg _) h1
  have hs : Complex.exp (f q * Complex.I) ∈ Complex.slitPlane := Or.inl (by
    rw [Complex.exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_le_one (hf q))
  refine (((Complex.imCLM.contDiff.contDiffAt.comp _ ((Complex.contDiffAt_log hs).restrict_scalars
    ℝ)).contMDiffAt).comp q (h q)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  have h1 := abs_le.1 (hf q)
  have hpi := Real.pi_gt_three
  show f q = (Complex.log (Complex.exp (f q * Complex.I))).im
  rw [Complex.log_exp (by simp; linarith) (by simp; linarith)]
  simp

end Torus

end MonopoleFloer

end
