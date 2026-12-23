/-
Sections of the line bundle of a basepoint over a compact manifold which contracts to the basepoint.
-/
import Canon.Lemmas.Manifold.CompactFamily
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Lemmas.Manifold.LevelFamily.Basic
import Canon.Lemmas.MonopoleFloer.UnitBall
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.AtlasFunctions
import Canon.Lemmas.SeibergWitten.FrameTransport.Family
import Canon.MonopoleFloer.Count

/-!
# Sections over a ball by parallel transport

Let the compact manifold `X` contract to the point `x`.  A connection carries the spinors along the
paths of the contraction to `x`.  There gauge transformations multiply all of them by the same
number.  So the continuous linear functions of the spinors which are carried to `x` are sections of
the line bundle of `x`.  At each configuration with a spinor they take all values.

## Main results

* `MonopoleFloer.exists_surjective_transport`: the sections.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Metric Function
open SeibergWitten (spinorInner spinorSMul)
open FurtherProofs.MonopoleKnot (spinorInner_spinorSMul)

noncomputable section

namespace MonopoleFloer

/-- The Hermitian product is smooth, also in the complex structure. -/
private theorem contDiff_spinorInner : ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × ℍ[ℝ] × ℍ[ℝ] =>
    spinorInner q.1 q.2.1 q.2.2 := by
  have h : (fun q : (Fin 3 → ℝ) × ℍ[ℝ] × ℍ[ℝ] => spinorInner q.1 q.2.1 q.2.2) = fun q =>
      (⟪q.2.1, q.2.2⟫ : ℂ) + (⟪q.2.1, -(q.2.2 * SeibergWitten.imQ q.1)⟫ : ℂ) * Complex.I :=
    funext fun q => by
      rw [← SeibergWitten.spinorInner_im_eq_inner]
      exact (Complex.re_add_im _).symm
  rw [h]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_snd.fst.inner ℝ contDiff_snd.snd)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.fst.inner ℝ
      (contDiff_snd.snd.mul (SeibergWitten.imQCLM.contDiff.comp contDiff_fst)).neg)).mul
        contDiff_const)

/-- The phase whose angle is half a continuous function depends smoothly on the function. -/
private theorem exists_contDiff_exp {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] :
    ∃ e : C(Z, ℝ) → C(Z, ℂ), ContDiff ℝ ∞ e ∧
      ∀ r z, e r z = Complex.exp ((r z / 2 : ℝ) * Complex.I) := by
  let G : C(Z, ℝ) →L[ℝ] C(Z, ℂ) := ((Complex.I / 2) • Complex.ofRealCLM).compLeftContinuous ℝ Z
  have h : ContDiff ℝ ∞ (NormedSpace.exp : C(Z, ℂ) → C(Z, ℂ)) :=
    contDiff_iff_contDiffAt.2 fun r => (NormedSpace.exp_analytic (𝕂 := ℝ) r).contDiffAt
  refine ⟨fun r => NormedSpace.exp (G r), h.comp G.contDiff, fun r z => ?_⟩
  rw [Complex.exp_eq_exp_ℂ]
  refine (NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ z) (continuous_eval_const z)
    (G r)).trans (congrArg _ ?_)
  change Complex.I / 2 * (r z : ℂ) = _
  push_cast
  ring

variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {f : ι → (x : X) → TangentSpace I x}
  (hf : IsLocalFrameOn I E ∞ f univ)
  {c : ℝ × X → X} (hc : ContMDiff (𝓘(ℝ).prod I) I ∞ c)

include hf hc in
/-- The speed of a smooth family of paths in the frame. -/
private theorem exists_speed : ∃ v : ℝ × X → ι → ℝ, Continuous v ∧ ∀ s y,
    mfderiv 𝓘(ℝ) I (fun s => c (s, y)) s (1 : ℝ) = ∑ i, v (s, y) i • f i (c (s, y)) := by
  have h1 := (contMDiff_frame_coeff_totalSpace hf).comp
    ((hc.contMDiff_tangentMap (m := ∞) le_rfl).comp contMDiff_timeField)
  refine ⟨_, h1.continuous, fun s y => ?_⟩
  have h2 : mfderiv 𝓘(ℝ) I (fun s => c (s, y)) s (1 : ℝ) =
      mfderiv (𝓘(ℝ).prod I) I c (s, y) ((1 : ℝ), (0 : E)) :=
    ((mfderiv_prod_eq_add_apply ((hc (s, y)).mdifferentiableAt (by simp))).trans
      ((congrArg (_ + ·) (map_zero _)).trans (add_zero _))).symm
  rw [h2]
  exact (hf.coeff_sum_eq (fun _ => mfderiv (𝓘(ℝ).prod I) I c (s, y) ((1 : ℝ), (0 : E)))
    (mem_univ _))

variable {n : X → Fin 3 → ℝ} (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n)

include hn hc in
/-- The spinors of a smooth family of configurations, carried along the paths `c` and paired with
the spinors `w`. -/
private theorem exists_contDiff_transport {v : ℝ × X → ι → ℝ} (hv : Continuous v) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {a : P → X → ι → ℝ} {φ : P → X → ℍ[ℝ]}
    (ha : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, ι → ℝ) ∞ fun z : P × X => a z.1 z.2)
    (hφ : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ fun z : P × X => φ z.1 z.2) {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] {y : Z → X} (hy : Continuous y) {w : Z → ℍ[ℝ]}
    (hw : Continuous w) :
    ∃ T : P → C(Z, ℂ), ContDiff ℝ ∞ T ∧ ∀ p z, T p z =
      Complex.exp (((∫ s in (0 : ℝ)..1, ∑ i, v (s, y z) i * a p (c (s, y z)) i) / 2 : ℝ) *
        Complex.I) * spinorInner (n (y z)) (φ p (y z)) (w z) := by
  let J := Icc (0 : ℝ) 1
  have hc' := hc.continuous
  have hap (p : P) : Continuous (a p) := ha.continuous.comp (Continuous.prodMk_right p)
  let A (p : P) : C(Z × J, ι → ℝ) := ⟨fun q => a p (c (q.2, y q.1)), (hap p).comp (by fun_prop)⟩
  have hA : ContDiff ℝ ∞ A := contDiff_of_contMDiff ha (φ := fun q : Z × J => c (q.2, y q.1))
    (by fun_prop) fun _ _ => rfl
  let V (i : ι) : C(Z × J, ℝ) := ⟨fun q => v (q.2, y q.1) i, by fun_prop⟩
  let R (i : ι) : C(Z × J, ι → ℝ) →L[ℝ] C(Z × J, ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).compLeftContinuous ℝ (Z × J)
  have hB : ContDiff ℝ ∞ fun p => ∑ i, V i * R i (A p) :=
    ContDiff.sum fun i _ => contDiff_const.mul ((R i).contDiff.comp hA)
  have hJ (u : C(J, ℝ)) : Continuous fun s : ℝ => u (projIcc 0 1 zero_le_one s) :=
    u.continuous.comp continuous_projIcc
  let L : C(J, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
    ⟨⟨fun u => ∫ s in (0 : ℝ)..1, u (projIcc 0 1 zero_le_one s), fun u u' =>
      intervalIntegral.integral_add ((hJ u).intervalIntegrable 0 1)
        ((hJ u').intervalIntegrable 0 1)⟩, fun r u => intervalIntegral.integral_smul r _⟩ 1
    fun u => (intervalIntegral.norm_integral_le_of_norm_le_const fun s _ =>
      u.norm_coe_le_norm _).trans_eq (by simp)
  let D : C(Z × J, ℝ) →ₗ[ℝ] C(Z, C(J, ℝ)) := ⟨⟨ContinuousMap.curry, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hD (u : C(Z × J, ℝ)) : ‖D u‖ ≤ 1 * ‖u‖ := by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg u)).2 fun z => ?_
    exact (ContinuousMap.norm_le _ (norm_nonneg u)).2 fun s => u.norm_coe_le_norm (z, s)
  let K : C(Z × J, ℝ) →L[ℝ] C(Z, ℝ) :=
    (L.compLeftContinuous ℝ Z).comp ⟨D, AddMonoidHomClass.continuous_of_bound D 1 hD⟩
  obtain ⟨e, he, hez⟩ := exists_contDiff_exp (Z := Z)
  have hi : ContMDiff (𝓘(ℝ, P).prod (I.prod 𝓘(ℝ, ℍ[ℝ]))) 𝓘(ℝ, ℂ) ∞
      fun z : P × X × ℍ[ℝ] => spinorInner (n z.2.1) (φ z.1 z.2.1) z.2.2 :=
    contDiff_spinorInner.contMDiff.comp ((hn.comp (contMDiff_fst.comp contMDiff_snd)).prodMk_space
      ((hφ.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk_space
        (contMDiff_snd.comp contMDiff_snd)))
  let Q (p : P) : C(Z, ℂ) := ⟨fun z => spinorInner (n (y z)) (φ p (y z)) (w z), hi.continuous.comp
    (f := fun z : Z => (p, y z, w z)) (by fun_prop)⟩
  have hQ : ContDiff ℝ ∞ Q := contDiff_of_contMDiff (f := fun p (z : X × ℍ[ℝ]) =>
    spinorInner (n z.1) (φ p z.1) z.2) hi (φ := fun z : Z => (y z, w z)) (by fun_prop)
      fun _ _ => rfl
  refine ⟨fun p => e (K (∑ i, V i * R i (A p))) * Q p, (he.comp (K.contDiff.comp hB)).mul hQ,
    fun p z => (congrArg (· * Q p z) (hez _ z)).trans ?_⟩
  refine congrArg (fun r : ℝ => Complex.exp ((r / 2 : ℝ) * Complex.I) *
    spinorInner (n (y z)) (φ p (y z)) (w z)) ?_
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  refine (ContinuousMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  have h1 : (projIcc 0 1 zero_le_one s : ℝ) = s := congrArg Subtype.val (projIcc_of_mem _ hs)
  exact congrArg (fun r => v (r, y z) i * a p (c (r, y z)) i) h1

/-- The unit quaternions. -/
private def unitSpinor : Module.Basis (Fin 4) ℝ ℍ[ℝ] := QuaternionAlgebra.basisOneIJK _ _ _

/-- The product of a spinor with one of them is not zero. -/
private theorem exists_spinorInner_unitSpinor (m : Fin 3 → ℝ) {ψ : ℍ[ℝ]} (h : ψ ≠ 0) :
    ∃ k, spinorInner m ψ (unitSpinor k) ≠ 0 := by
  by_contra! h0
  let L : ℍ[ℝ] →ₗ[ℝ] ℂ := ⟨⟨spinorInner m ψ, SeibergWitten.spinorInner_add_right m ψ⟩, fun r φ =>
    (SeibergWitten.spinorInner_smul_right m r ψ φ).trans Complex.real_smul.symm⟩
  have h1 : L = 0 := unitSpinor.ext h0
  have h2 := congrArg Complex.re (LinearMap.congr_fun h1 ψ)
  exact h (inner_self_eq_zero.1 h2)

include hf hn hc in
/-- **Sections with all values.**  Over a compact manifold which contracts to the point `x` there is
a Banach space of sections of the line bundle of `x` which take all values at each configuration
with a spinor. -/
theorem exists_surjective_transport [CompactSpace X] {x : X} (h0 : ∀ y, c (0, y) = x)
    (h1 : ∀ y, c (1, y) = y) (hn1 : ∀ y, n y 0 ^ 2 + n y 1 ^ 2 + n y 2 ^ 2 = 1) :
    ∃ L : (X → ι → ℝ) ×' ℝ ×' (X → ℍ[ℝ]) → (C(X × Fin 4, ℂ) →L[ℂ] ℂ) →L[ℝ] ℂ,
      (∀ μ, IsBasepointSection f n x fun c => L c μ) ∧ ∀ c, (ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ c.1 ∧
        ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ c.2.2) → c.2.2 ≠ 0 → Surjective (L c) := by
  obtain ⟨v, hv, hvc⟩ := exists_speed hf hc
  let φ (b : (X → ι → ℝ) ×' ℝ ×' (X → ℍ[ℝ])) (z : X × Fin 4) : ℂ :=
    Complex.exp (((∫ s in (0 : ℝ)..1, ∑ i, v (s, z.1) i * b.1 (c (s, z.1)) i) / 2 : ℝ) *
      Complex.I) * spinorInner (n z.1) (b.2.2 z.1) (unitSpinor z.2)
  have key {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      {F : P → (X → ι → ℝ) ×' ℝ ×' (X → ℍ[ℝ])}
      (ha : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, ι → ℝ) ∞ fun z : P × X => (F z.1).1 z.2)
      (hφ : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ fun z : P × X => (F z.1).2.2 z.2) :
      ∃ T : P → C(X × Fin 4, ℂ), ContDiff ℝ ∞ T ∧ ∀ p, ⇑(T p) = φ (F p) := by
    obtain ⟨T, hT, h⟩ := exists_contDiff_transport hc hn hv (a := fun p => (F p).1)
      (φ := fun p => (F p).2.2) ha hφ (Z := X × Fin 4) continuous_fst
      (w := fun z => unitSpinor z.2) (continuous_of_discreteTopology.comp continuous_snd)
    exact ⟨T, hT, fun p => funext (h p)⟩
  have hφc {b : (X → ι → ℝ) ×' ℝ ×' (X → ℍ[ℝ])} (hb : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ b.1 ∧
      ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ b.2.2) : Continuous (φ b) := by
    obtain ⟨T, -, hT⟩ := key (P := ℝ) (F := fun _ => b) (hb.1.comp contMDiff_snd)
      (hb.2.comp contMDiff_snd)
    exact hT 0 ▸ (T 0).continuous
  classical
  let T (b : (X → ι → ℝ) ×' ℝ ×' (X → ℍ[ℝ])) : C(X × Fin 4, ℂ) :=
    if h : Continuous (φ b) then ⟨φ b, h⟩ else 0
  have hT {b : (X → ι → ℝ) ×' ℝ ×' (X → ℍ[ℝ])} (h : Continuous (φ b)) : ⇑(T b) = φ b := by
    simp only [T, dif_pos h]
    rfl
  refine ⟨fun b => LinearMap.mkContinuous ⟨⟨fun μ => μ (T b), fun _ _ => rfl⟩, fun _ _ => rfl⟩ ‖T b‖
    fun μ => (μ.le_opNorm _).trans_eq (mul_comm _ _),
      fun μ => ⟨fun b g hg hb => ?_, fun k F hF => ?_⟩, fun b hb hb0 => ?_⟩
  · have h2 (z : X × Fin 4) : φ ⟨fun y i => b.1 y i - 2 * ((g y)⁻¹ * frameDeriv f i g y).im, b.2.1,
        fun y => spinorSMul (n y) (g y) (b.2.2 y)⟩ z = g x * φ b z := by
      obtain ⟨h3, h4⟩ := Supplements.UnitBall.circle_map_eq (γ := fun s => c (s, z.1))
        (hc.comp (contMDiff_id.prodMk contMDiff_const)) (fun s => hvc s z.1) hg.1 hg.2
      have h5 : Continuous fun s => ∑ i, v (s, z.1) i * b.1 (c (s, z.1)) i := by
        have h6 := hb.1.continuous
        have h7 := hc.continuous
        fun_prop
      have h6 : ∫ s in (0 : ℝ)..1, ∑ i, v (s, z.1) i * (b.1 (c (s, z.1)) i -
          2 * ((g (c (s, z.1)))⁻¹ * frameDeriv f i g (c (s, z.1))).im) =
          (∫ s in (0 : ℝ)..1, ∑ i, v (s, z.1) i * b.1 (c (s, z.1)) i) - 2 * ∫ s in (0 : ℝ)..1,
            ∑ i, v (s, z.1) i * ((g (c (s, z.1)))⁻¹ * frameDeriv f i g (c (s, z.1))).im := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
          (h5.intervalIntegrable 0 1) ((h3.const_mul 2).intervalIntegrable 0 1)]
        refine intervalIntegral.integral_congr fun s _ => ?_
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [φ, spinorInner_spinorSMul (hn1 z.1)]
      simp only [h0, h1] at h4
      rw [h6, sub_div, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Complex.ofReal_sub, sub_mul,
        Complex.exp_sub, h4]
      field_simp
    have h3 : T ⟨fun y i => b.1 y i - 2 * ((g y)⁻¹ * frameDeriv f i g y).im, b.2.1,
        fun y => spinorSMul (n y) (g y) (b.2.2 y)⟩ = g x • T b := by
      refine ContinuousMap.ext fun z => ?_
      rw [hT (funext h2 ▸ (hφc hb).const_smul (g x)), ContinuousMap.smul_apply, hT (hφc hb)]
      exact h2 z
    exact (congrArg μ h3).trans (μ.map_smul _ _)
  · obtain ⟨G, hG, h2⟩ := key hF.1.1 hF.1.2
    have h3 : (fun p => T (F p)) = G := funext fun p => DFunLike.coe_injective
      ((hT (h2 p ▸ (G p).continuous)).trans (h2 p).symm)
    exact (μ.restrictScalars ℝ).contDiff.comp (h3 ▸ hG)
  · obtain ⟨y, hy⟩ := ne_iff.1 hb0
    obtain ⟨k, hk⟩ := exists_spinorInner_unitSpinor (n y) hy
    have h2 : T b (y, k) ≠ 0 := by
      rw [hT (hφc hb)]
      exact mul_ne_zero (Complex.exp_ne_zero _) hk
    exact fun z => ⟨(z / T b (y, k)) • ContinuousMap.evalCLM ℂ (y, k), div_mul_cancel₀ z h2⟩

end MonopoleFloer
