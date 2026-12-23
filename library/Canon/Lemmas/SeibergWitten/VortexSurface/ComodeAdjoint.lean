/-
The formal adjoint of the linearised equations on the modes of the second type.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ConormalSpinor
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveModes
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowComode

/-!
# The adjoint on the modes of the second type

The formal adjoint of the linearised equations at a vortex along a holomorphic curve takes the mode
of a conormal spinor `w` to a field that is bounded by `w` and its first derivatives on the curve.

## Main results

* `SeibergWitten.VortexSurface.exists_norm_pathHessian_comode_le`: the bound at a point.
* `SeibergWitten.VortexSurface.exists_pathMean_comode_le`: the bound in mean square.
-/

open Asymptotics Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {t : ℝ} {y : Y}

section Components

variable {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair}
  (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2) (t, y))

include hV

/-- The first component of the formal adjoint. -/
private theorem pathHessian_neg_one_fst : (pathHessian he u (-1) A φ V t y).fst =
    (sliceTerm u 0 he y (V t y)).fst -
      ∑ k, star (unit k) * pathDeriv e (fun t y => (V t y).fst) t y (unit k) -
        (V t y).snd * imQ (direction he u y) * star (φ t y) := by
  have h1 (k : Fin 4) : (unit k).im + ((-1 * (unit k).re : ℝ) : ℍ[ℝ]) = -star (unit k) := by
    ext <;> simp
  rw [pathHessian_fst hV]
  simp only [h1]
  simp only [neg_mul, Finset.sum_neg_distrib, star_mul, star_imQ, mul_neg, mul_assoc]
  abel

/-- The second component of the formal adjoint. -/
private theorem pathHessian_neg_one_snd : (pathHessian he u (-1) A φ V t y).snd =
    pathDirac he u 0 (fun t y => (V t y).snd) t y -
      (2 : ℝ) • pathDeriv e (fun t y => (V t y).snd) t y (unit 0) +
        (V t y).fst * φ t y * imQ (direction he u y) +
          (1 / 2 : ℝ) • (A t y * (V t y).snd * imQ (direction he u y)) := by
  have h1 (i : Fin 3) : pathDeriv e (fun t y => (V t y).snd) t y (unit i.succ) =
      frameDeriv e i (fun y => (V t y).snd) y := by
    fin_cases i <;> simp [pathDeriv, unit]
  have h2 : pathDeriv e (fun t y => (V t y).snd) t y (unit 0) =
      deriv (fun s => (V s y).snd) t := by simp [pathDeriv, unit]
  have h3 : (A t y).im - ((-1 * (A t y).re : ℝ) : ℍ[ℝ]) = A t y := by
    ext <;> simp
  rw [pathHessian_snd hV, pathDirac]
  simp only [h1, h2, h3, Pi.zero_apply, star_zero, zero_mul, smul_zero, sub_zero, mul_assoc]
  module

end Components

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The rule of Leibniz for the symbol of the Dirac operator. -/
private theorem sum_star_unit_mul_pathDeriv_smul {c : ℝ → Y → ℝ} {f : ℝ → Y → ℍ[ℝ]}
    (hc : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => c p.1 p.2) (t, y))
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => f p.1 p.2) (t, y)) :
    ∑ k, star (unit k) * pathDeriv e (fun s z => c s z • f s z) t y (unit k) =
      star (pathGradient e c t y) * f t y +
        c t y • ∑ k, star (unit k) * pathDeriv e f t y (unit k) := by
  simp only [pathDeriv_smul hc hf, mul_add, mul_smul_comm, Finset.sum_add_distrib, Finset.smul_sum,
    pathGradient, star_sum, Quaternion.star_smul, Finset.sum_mul, smul_mul_assoc]

/-- The one-forms of the modes of the second type are linear maps with bounded derivatives. -/
private theorem exists_hasBoundedDerivs_comodeForm [CompactSpace Y] {σ : ℝ → Y → ℍ[ℝ]}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hσ : HasBoundedDerivs e σ) :
    ∃ L : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ], HasBoundedDerivs e L ∧
      ∀ t y w, L t y w = comodeForm e (direction he u y) σ t y w := by
  have h1 : HasBoundedDerivs e fun t y =>
      (direction he u y, fun k => pathDeriv e σ t y (unit k)) :=
    (hasBoundedDerivs_const he hn).prodMk he (.pi he fun k => hσ.pathDeriv he k)
  have h2 (p : (Fin 3 → ℝ) × (Fin 4 → ℍ[ℝ])) : IsLinearMap ℝ fun w : ℍ[ℝ] =>
      -(1 / 2 : ℝ) • (∑ k, unit k * w * imQ p.1 * star (p.2 k)).im :=
    ⟨fun a b => by
      simp only [mul_add, add_mul, Finset.sum_add_distrib, Quaternion.im_add, smul_add],
    fun c a => by
      simp only [mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, Quaternion.im_smul]
      rw [smul_comm]⟩
  refine ⟨_, h1.comp he (Φ := fun p => LinearMap.toContinuousLinearMap ((h2 p).mk' _))
    (contDiff_clm_apply_iff.2 fun w => ?_), fun _ _ _ => rfl⟩
  have h3 (q : ℍ[ℝ]) : q.im = (1 / 2 : ℝ) • (q - starQuaternionCLM q) := by
    ext <;> simp [starQuaternionCLM] <;> ring
  have h4 (q : ℍ[ℝ]) : star q = starQuaternionCLM q := rfl
  have h5 (a : Fin 3 → ℝ) : imQ a = imQCLM a := rfl
  simp only [LinearMap.coe_toContinuousLinearMap', IsLinearMap.mk'_apply, h3, h4, h5]
  fun_prop

variable {v : ℝ → Y → Fin 3 → ℝ} {κ ρ d : ℝ} {g : ℂ → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B w : ℝ → Y → ℍ[ℝ]}

section Point

variable (hg : IsProfile κ g) (hκ : 0 < κ)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)

section Formulas

variable (hρ : 0 < ρ)
  (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => w p.1 p.2) (h0 : σ t y ≠ 0)

include hg hn hn1 hv hv1 hσ hρ hw

/-- The modes of the second type are smooth. -/
private theorem contMDiff_comode : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
    fun p : ℝ × Y => comode he u κ g ρ σ w p.1 p.2 :=
  contMDiff_modeValue hg hρ hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul
    (q := fun t y => comodeForm e (direction he u y) σ t y (w t y))
    (contMDiff_comodeForm hn hσ.contMDiff hw) hw

include hκ h0

/-- The first component of the formal adjoint on a mode of the second type. -/
private theorem pathHessian_comode_fst : (pathHessian he u (-1) (vortexForm he u v g ρ P σ)
      (vortexSpinor κ g ρ σ B) (comode he u κ g ρ σ w) t y).fst =
    (sliceTerm u 0 he y (comode he u κ g ρ σ w t y)).fst +
      (ρ * √(κ / 2)) • (massFactor g (ρ * ‖σ t y‖) • (∑ k, star (unit k) * pathDeriv e (fun s z =>
          comodeForm e (direction he u z) σ s z (w s z)) t y (unit k)) -
        (moveFactor g (ρ * ‖σ t y‖) * (massFactor g (ρ * ‖σ t y‖) *
          Real.exp (-g (ρ * ‖σ t y‖ : ℝ)))) • (w t y * imQ (direction he u y) * star (B t y)) -
        (2 * ρ ^ 2 * Real.exp (g (ρ * ‖σ t y‖ : ℝ)) * moveFactor g (ρ * ‖σ t y‖)) •
          (star (normalVector e σ t y (σ t y)) * comodeForm e (direction he u y) σ t y (w t y) +
            w t y * imQ (direction he u y) * star (σ t y))) := by
  have hr : 0 < ρ * ‖σ t y‖ := mul_pos hρ (norm_pos_iff.2 h0)
  have hσ1 := hσ.contMDiff.mdifferentiableAt (x := (t, y)) (by simp)
  have hQ := (contMDiff_comodeForm (he := he) hn hσ.contMDiff hw).mdifferentiableAt (x := (t, y))
    (by simp)
  obtain ⟨f1, f2⟩ := pathGradient_radial (e := e) hσ1 h0
    ((hasDerivAt_massFactor hg hr).const_mul (-(ρ * √(κ / 2))))
  have h1 : (fun s z => (comode he u κ g ρ σ w s z).fst) = fun s z =>
      (-(ρ * √(κ / 2)) * massFactor g (ρ * ‖σ s z‖)) •
        comodeForm e (direction he u z) σ s z (w s z) := by
    funext s z
    rw [comode, modeValue, WithLp.smul_fst, WithLp.toLp_fst, massFactor, ← comodeForm, smul_smul]
    congr 1
    ring
  have e1 : √(2 * κ) = 2 * √(κ / 2) := by
    rw [show 2 * κ = 2 ^ 2 * (κ / 2) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq two_pos.le]
  rw [pathHessian_neg_one_fst ((contMDiff_comode hg hn hn1 hv hv1 hσ hρ hw).mdifferentiableAt
    (by simp)), h1, sum_star_unit_mul_pathDeriv_smul f1 hQ, f2, pathGradient_norm_sq hσ1]
  have h2 : (comode he u κ g ρ σ w t y).snd = (ρ * moveFactor g (ρ * ‖σ t y‖)) • w t y := by
    rw [comode, modeValue, WithLp.smul_snd, WithLp.toLp_snd, moveFactor, smul_smul]
  rw [h2, vortexSpinor, ← massFactor, e1]
  have hσ0 := norm_ne_zero_iff.2 h0
  simp only [star_add, Quaternion.star_smul, smul_mul_assoc, mul_smul_comm, mul_add, smul_add]
  match_scalars <;> field_simp

/-- The second component of the formal adjoint on a mode of the second type. -/
private theorem pathHessian_comode_snd : (pathHessian he u (-1) (vortexForm he u v g ρ P σ)
      (vortexSpinor κ g ρ σ B) (comode he u κ g ρ σ w) t y).snd =
    ρ • (moveFactor g (ρ * ‖σ t y‖) • (pathDirac he u 0 w t y -
        (2 : ℝ) • pathDeriv e w t y (unit 0) +
          (1 / 2 : ℝ) • (P t y * w t y * imQ (direction he u y))) -
      (κ / 2 * massFactor g (ρ * ‖σ t y‖) * (massFactor g (ρ * ‖σ t y‖) *
          Real.exp (-g (ρ * ‖σ t y‖ : ℝ)))) •
        (comodeForm e (direction he u y) σ t y (w t y) * B t y * imQ (direction he u y)) +
      (ρ ^ 2 * slope g (ρ * ‖σ t y‖) * moveFactor g (ρ * ‖σ t y‖)) •
        (imQ (v t y) * (normalVector e σ t y (σ t y) * w t y) * imQ (direction he u y) -
          normalVector e σ t y (σ t y) * w t y) +
      (ρ ^ 2 * κ * massFactor g (ρ * ‖σ t y‖) * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) •
        (normalVector e σ t y (σ t y) * w t y -
          comodeForm e (direction he u y) σ t y (w t y) * σ t y * imQ (direction he u y)) -
      (ρ ^ 2 * slope g (ρ * ‖σ t y‖) * moveFactor g (ρ * ‖σ t y‖)) •
        (σ t y * imQ (direction he u y) * star (pathDirac he u P σ t y) * w t y *
          imQ (direction he u y))) := by
  have hr : 0 < ρ * ‖σ t y‖ := mul_pos hρ (norm_pos_iff.2 h0)
  have hσ1 := hσ.contMDiff.mdifferentiableAt (x := (t, y)) (by simp)
  have hw1 := hw.mdifferentiableAt (x := (t, y)) (by simp)
  obtain ⟨f1, f2⟩ := pathGradient_radial (e := e) hσ1 h0
    ((hasDerivAt_moveFactor hg hr).const_mul ρ)
  have f3 := (pathGradient_radial (e := e) hσ1 h0 (hasDerivAt_profile hg hr)).2
  have h1 : (fun s z => (comode he u κ g ρ σ w s z).snd) = fun s z =>
      (ρ * moveFactor g (ρ * ‖σ s z‖)) • w s z := by
    funext s z
    rw [comode, modeValue, WithLp.smul_snd, WithLp.toLp_snd, moveFactor, smul_smul]
  have h2 : (comode he u κ g ρ σ w t y).fst = (-(ρ * √(κ / 2)) * massFactor g (ρ * ‖σ t y‖)) •
      comodeForm e (direction he u y) σ t y (w t y) := by
    rw [comode, modeValue, WithLp.smul_fst, WithLp.toLp_fst, massFactor, ← comodeForm, smul_smul]
    congr 1
    ring
  have h3 (c : ℝ → Y → ℝ) (x : ℍ[ℝ]) : star (pathGradient e c t y) * x -
      (2 : ℝ) • (pathDeriv e c t y (unit 0) • x) = -(pathGradient e c t y * x) := by
    have h4 : star (pathGradient e c t y) - (2 * pathDeriv e c t y (unit 0) : ℝ) =
        -pathGradient e c t y := by
      rw [pathGradient_eq, show pathDeriv e c t y (unit 0) = deriv (fun s => c s y) t by
        simp [pathDeriv, unit]]
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      ring
    rw [← neg_mul, ← h4, sub_mul, Quaternion.coe_mul_eq_smul, smul_smul]
  have h4 := congrFun (congrFun h1 t) y
  rw [pathHessian_neg_one_snd ((contMDiff_comode hg hn hn1 hv hv1 hσ hρ hw).mdifferentiableAt
    (by simp)), h2, h4, h1, pathDirac_smul f1 hw1, pathDeriv_smul f1 hw1, vortexForm, vortexSpinor,
    ← massFactor, f3]
  have h5 := h3 (fun s z => ρ * moveFactor g (ρ * ‖σ s z‖)) (w t y)
  rw [f2] at h5 ⊢
  have e2 : √(κ / 2) * √(κ / 2) = κ / 2 := Real.mul_self_sqrt (by positivity)
  have e3 : √(κ / 2) * √(2 * κ) = κ := by
    rw [← Real.sqrt_mul (by positivity), show κ / 2 * (2 * κ) = κ ^ 2 by ring, Real.sqrt_sq hκ.le]
  rw [pathGradient_norm_sq hσ1] at h5 ⊢
  have hσ0 := norm_ne_zero_iff.2 h0
  have h6 := hρ.ne'
  clear h1 h2 h3 h4 f1 f2 f3
  generalize massFactor g (ρ * ‖σ t y‖) = M at h5 ⊢
  generalize slope g (ρ * ‖σ t y‖) = L at h5 ⊢
  generalize Real.exp (-g (ρ * ‖σ t y‖ : ℝ)) = E' at h5 ⊢
  generalize Real.exp (g (ρ * ‖σ t y‖ : ℝ)) = E at h5 ⊢
  generalize comodeForm e (direction he u y) σ t y (w t y) = q
  generalize normalVector e σ t y (σ t y) = N at h5 ⊢
  generalize imQ (direction he u y) = n
  generalize imQ (v t y) = m
  have h7 : (-(ρ * √(κ / 2)) * M) • q * ((ρ ^ 2 * √(2 * κ) * E) • σ t y +
      (√(κ / 2) * M * E') • B t y) * n = -(ρ ^ 3 * κ * M * E) • (q * σ t y * n) -
        (ρ * (κ / 2 * M * (M * E'))) • (q * B t y * n) := by
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
    match_scalars
    · linear_combination (-(ρ ^ 3 * M * E)) * e3
    · linear_combination (-(ρ * M ^ 2 * E')) * e2
  rw [h7]
  linear_combination (norm := skip) h5
  simp only [add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, two_mul, ← mul_assoc]
  match_scalars <;> field_simp <;> ring

end Formulas

variable [CompactSpace Y]

include hg hκ hn hn1 hv hv1 hσ

/-- **The adjoint on a mode of the second type**, at a point off the curve. -/
theorem exists_norm_pathHessian_comode_le (K : ℝ) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ ρ, 1 ≤ ρ →
    ∀ w : ℝ → Y → ℍ[ℝ], ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => w p.1 p.2) →
    ∀ t y, (t, y) ∈ Ω → σ t y ≠ 0 → IsNearlyConormal he u v σ K t y (w t y) →
      ‖pathHessian he u (-1) (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B)
          (comode he u κ g ρ σ w) t y‖ ≤
        C * ρ * Real.exp (-(c * ρ * ‖σ t y‖)) *
          (‖w t y‖ + ∑ k, ‖pathDeriv e w t y (unit k)‖) := by
  obtain ⟨C, δ, hC⟩ := hg.exists_radialBounds hκ
  obtain ⟨hσb, hPb, hBb⟩ := hσ.hasBoundedDerivs
  let ι := {x : (ℝ × (ℝ → Y → ℍ[ℝ])) × (ℝ × Y) // 1 ≤ x.1.1 ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => x.1.2 p.1 p.2) ∧ x.2 ∈ Ω ∧
      σ x.2.1 x.2.2 ≠ 0 ∧ IsNearlyConormal he u v σ K x.2.1 x.2.2 (x.1.2 x.2.1 x.2.2)}
  let ρ (i : ι) : ℝ := i.1.1.1
  let w (i : ι) : ℝ → Y → ℍ[ℝ] := i.1.1.2
  let t (i : ι) : ℝ := i.1.2.1
  let y (i : ι) : Y := i.1.2.2
  let r (i : ι) : ℝ := ρ i * ‖σ (t i) (y i)‖
  let D (i : ι) : ℝ := vortexDecay δ (r i)
  let J (i : ι) : ℝ := ‖w i (t i) (y i)‖ + ∑ k, ‖pathDeriv e (w i) (t i) (y i) (unit k)‖
  let W (i : ι) : ℍ[ℝ] := w i (t i) (y i)
  let n (i : ι) : ℍ[ℝ] := imQ (direction he u (y i))
  have hρ (i : ι) : 0 < ρ i := zero_lt_one.trans_le i.2.1
  have hr (i : ι) : 0 ≤ r i := mul_nonneg (hρ i).le (norm_nonneg _)
  have hJ (i : ι) : 0 ≤ J i := by positivity
  have oρ := isBigO_refl ρ ⊤
  have oW : W =O[⊤] J := isBigO_of_le _ fun i => by
    rw [Real.norm_of_nonneg (hJ i)]
    exact le_add_of_nonneg_right (by positivity)
  have oW1 (k : Fin 4) : (fun i => pathDeriv e (w i) (t i) (y i) (unit k)) =O[⊤] J :=
    isBigO_of_le _ fun i => by
      rw [Real.norm_of_nonneg (hJ i)]
      exact (Finset.single_le_sum (f := fun k => ‖pathDeriv e (w i) (t i) (y i) (unit k)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ k)).trans (le_add_of_nonneg_left
          (norm_nonneg _))
  have on : n =O[⊤] fun _ => (1 : ℝ) := isBigO_of_le _ fun i => by
    rw [norm_imQ (hn1 _), norm_one]
  have oB := hBb.isBigO ⊤ t y
  have oP := hPb.isBigO ⊤ t y
  obtain ⟨m1, m2⟩ := isBigO_massFactor hC (l := ⊤) hr
  obtain ⟨f1, f2⟩ := isBigO_moveFactor hC (l := ⊤) hr
  obtain ⟨b1, b2, b3⟩ := isBigO_radius hC (l := ⊤) hr
  obtain ⟨L, hL, hL1⟩ := exists_hasBoundedDerivs_comodeForm (he := he) hn hσb
  have oL {A : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {x : ι → ℍ[ℝ]} (hA : HasBoundedDerivs e A)
      (hx : x =O[⊤] J) : (fun i => A (t i) (y i) (x i)) =O[⊤] J := by
    obtain ⟨C, hC⟩ := hA.exists_norm_le []
    exact (isBigO_of_le' ⊤ (c := C) fun i => ((A _ _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC _ _) (norm_nonneg _))).trans hx
  have oq : (fun i => comodeForm e (direction he u (y i)) σ (t i) (y i) (W i)) =O[⊤] J :=
    (oL hL oW).congr_left fun i => hL1 _ _ _
  have oX : (∑ k : Fin 4, fun i => star (unit k) * pathDeriv e (fun s z =>
      comodeForm e (direction he u z) σ s z (w i s z)) (t i) (y i) (unit k)) =O[⊤] J := by
    refine IsBigO.sum fun k _ => ((isBigO_of_le _ fun i => (by
      rw [norm_star, norm_unit, norm_one] : ‖star (unit k)‖ ≤ ‖(1 : ℝ)‖)).mul
        ((oL (hL.pathDeriv he k) oW).add (oL hL (oW1 k)))).congr (fun i => ?_) fun i => one_mul _
    simp only [← hL1]
    exact congrArg _ (pathDeriv_clm_apply (p := (t i, y i))
      (hL.contMDiff.mdifferentiableAt (by simp)) (i.2.2.1.mdifferentiableAt (by simp)) _).symm
  have oV : (fun i => comode he u κ g (ρ i) σ (w i) (t i) (y i)) =O[⊤]
      fun i => ρ i * (D i * J i) := by
    refine ModePoint.isBigO_pair ?_ ?_
    · refine (((oρ.const_mul_left (-√(κ / 2))).mul m1).smul oq).congr (fun i => ?_) fun i => ?_
      · simp only [r]
        rw [comode, modeValue, WithLp.smul_fst, WithLp.toLp_fst, massFactor, ← comodeForm]
        module
      · rw [smul_eq_mul, mul_assoc]
    · refine (oρ.smul (f1.smul oW)).congr_left fun i => ?_
      rw [comode, modeValue, WithLp.smul_snd, WithLp.toLp_snd, moveFactor]
  have oS : (fun i => sliceTerm u 0 he (y i) (comode he u κ g (ρ i) σ (w i) (t i) (y i))) =O[⊤]
      fun i => ρ i * (D i * J i) := by
    have h1 : HasBoundedDerivs e fun _ => sliceTerm u 0 he := hasBoundedDerivs_const he
      (contMDiff_sliceTerm_of_direction hn ⟨contMDiff_const, contMDiff_const⟩)
    exact (isBigO_of_le _ fun i => (ContinuousLinearMap.le_opNorm _ _).trans_eq (by
      rw [norm_mul, norm_norm, norm_norm])).trans (((h1.isBigO ⊤ t y).norm_left.mul
        oV.norm_left).congr_right fun i => one_mul _)
  -- terms of the second order in the distance from the curve
  have o2 {a : ι → ℝ} {x : ι → ℍ[ℝ]} (ha : (fun i => r i ^ 2 * a i) =O[⊤] D)
      (hx : x =O[⊤] fun i => ‖σ (t i) (y i)‖ ^ 2 * ‖W i‖) :
      (fun i => (ρ i ^ 2 * a i) • x i) =O[⊤] fun i => D i * J i :=
    (((isBigO_refl (fun i => ρ i ^ 2 * a i) ⊤).smul hx).congr_right fun i => by
      simp only [r, smul_eq_mul]; ring).trans (ha.mul oW.norm_left)
  have oK {x : ι → ℍ[ℝ]} (hx : ∀ i, ‖x i‖ ≤ K * (‖σ (t i) (y i)‖ ^ 2 * ‖W i‖)) :
      x =O[⊤] fun i => ‖σ (t i) (y i)‖ ^ 2 * ‖W i‖ :=
    isBigO_of_le' ⊤ (c := K) fun i => (hx i).trans_eq (by
      rw [Real.norm_of_nonneg (by positivity)])
  have oσ : (fun i => σ (t i) (y i)) =O[⊤] fun i => ‖σ (t i) (y i)‖ :=
    isBigO_of_le _ fun i => (norm_norm _).ge
  have oW0 : W =O[⊤] fun i => ‖W i‖ := isBigO_of_le _ fun i => (norm_norm _).ge
  have oD := hσ.isBigO_pathDirac ⊤ (t := t) (y := y) fun i => i.2.2.2.1
  have x1 := (m1.smul oX).congr_right (g₂ := fun i => D i * J i) fun i => smul_eq_mul _ _
  have x2 := ((f1.mul b3).smul ((oW.mul on).mul (isBigO_star oB))).congr_right
    (g₂ := fun i => D i * J i) fun i => by simp [D]
  have x3 := o2 (a := fun i => 2 * (Real.exp (g (r i : ℝ)) * moveFactor g (r i)))
    (((b1.mul f2).const_mul_left 2).congr (fun i => by ring) fun i => one_mul _)
      (oK fun i => i.2.2.2.2.2.star_normalVector_mul_le)
  have h1 : (fun i => (pathHessian he u (-1) (vortexForm he u v g (ρ i) P σ)
      (vortexSpinor κ g (ρ i) σ B) (comode he u κ g (ρ i) σ (w i)) (t i) (y i)).fst) =O[⊤]
        fun i => ρ i * (D i * J i) := by
    refine (((isBigO_of_le _ fun i => WithLp.norm_fst_le _ _).trans oS).add
      ((oρ.const_mul_left (√(κ / 2))).smul ((x1.sub x2).sub x3))).congr_left fun i => ?_
    rw [pathHessian_comode_fst hg hκ hn hn1 hv hv1 hσ (hρ i) i.2.2.1 i.2.2.2.2.1]
    simp only [r, Finset.sum_apply, W, n]
    congr 1
    module
  obtain ⟨C', -, hC'⟩ := exists_norm_pathDirac_le hn
  have oW2 : (fun i => pathDirac he u 0 (w i) (t i) (y i)) =O[⊤] J := by
    refine isBigO_of_le' ⊤ (c := |C'| + 1) fun i => (hC' _ _ _).trans ?_
    rw [Real.norm_of_nonneg (hJ i), add_one_mul]
    exact add_le_add (mul_le_mul (le_abs_self C') (le_add_of_nonneg_right (by positivity))
      (norm_nonneg _) (abs_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have y1 := (f1.smul ((oW2.sub ((oW1 0).const_smul_left (2 : ℝ))).add
    ((((oP.mul oW).mul on).congr_right fun i => by ring).const_smul_left
      (1 / 2 : ℝ)))).congr_right (g₂ := fun i => D i * J i) fun i => smul_eq_mul _ _
  have y2 := (((m1.const_mul_left (κ / 2)).mul b3).smul ((oq.mul oB).mul on)).congr_right
    (g₂ := fun i => D i * J i) fun i => by simp [D]
  have y3 := o2 (a := fun i => slope g (r i) * moveFactor g (r i))
    ((b2.mul f1).congr (fun i => by ring) fun i => one_mul _)
      (oK fun i => i.2.2.2.2.2.imQ_mul_le)
  have y4 := o2 (a := fun i => κ * (massFactor g (r i) * Real.exp (g (r i : ℝ))))
    (((m2.mul b1).const_mul_left κ).congr (fun i => by ring) fun i => mul_one _)
      (oK fun i => i.2.2.2.2.2.comodeForm_mul_le)
  have y5 := o2 (a := fun i => slope g (r i) * moveFactor g (r i))
    ((b2.mul f1).congr (fun i => by ring) fun i => one_mul _)
      (((((oσ.mul on).mul (isBigO_star oD)).mul oW0).mul on).congr_right fun i => by ring)
  have h2 : (fun i => (pathHessian he u (-1) (vortexForm he u v g (ρ i) P σ)
      (vortexSpinor κ g (ρ i) σ B) (comode he u κ g (ρ i) σ (w i)) (t i) (y i)).snd) =O[⊤]
        fun i => ρ i * (D i * J i) := by
    refine (oρ.smul ((((y1.sub y2).add y3).add y4).sub y5)).congr_left fun i => ?_
    rw [pathHessian_comode_snd hg hκ hn hn1 hv hv1 hσ (hρ i) i.2.2.1 i.2.2.2.2.1]
    simp only [r, W, n, Pi.smul_apply]
    module
  obtain ⟨A, hA, h3⟩ := (ModePoint.isBigO_pair h1 h2).exists_nonneg
  rw [isBigOWith_top] at h3
  refine ⟨A, δ, hA, hC.pos, fun ρ₀ hρ₀ x hx s z hz h0 hxK => ?_⟩
  let i : ι := ⟨((ρ₀, x), (s, z)), hρ₀, hx, hz, h0, hxK⟩
  have h4 : D i ≤ Real.exp (-(δ * ρ₀ * ‖σ s z‖)) := by
    rw [mul_assoc]
    exact div_le_self (Real.exp_pos _).le (le_add_of_nonneg_right (hr i))
  have h5 : 0 ≤ D i := div_nonneg (Real.exp_pos _).le (add_nonneg zero_le_one (hr i))
  refine (h3 i).trans ?_
  rw [Real.norm_of_nonneg (mul_nonneg (hρ i).le (mul_nonneg h5 (hJ i))), ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (mul_nonneg hA (hρ i).le)) (hJ i)

end Point

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B) (hg : IsProfile κ g)
  (hκ : 0 < κ) (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h : ℍ[ℝ],
    ‖h‖ ≤ C * (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
  (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)

include hu hu0 hv hvl hv1 hσ hg hκ hd hc hΩ

/-- **The adjoint on the modes of the second type** is bounded by the conormal spinor and its first
derivatives on the curve. -/
theorem exists_pathMean_comode_le : ∃ C ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ w : ℝ → Y → ℍ[ℝ],
    IsTestField Set.univ w → IsTestField Ω (spread σ d foot w) → IsConormal he u v σ w →
      pathMean e (pathHessian he u (-1) (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B)
        (comode he u κ g ρ σ (spread σ d foot w))) ≤ C * curveMeanOne e σ d foot w := by
  have := isFiniteMeasure_frameVolume he
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨K, -, hK⟩ := exists_isNearlyConormal hn hn1 hv hv1 hσ hvl hd hc
  obtain ⟨M, hM⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  obtain ⟨C₁, c, hC₁, hc0, h1⟩ :=
    exists_norm_pathHessian_comode_le (Ω := Ω) hg hκ hn hn1 hv hv1 hσ K
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_spread_le hd hσ.contMDiff hM.norm_deriv_le
  obtain ⟨C₃, ρ₃, hC₃, h3⟩ := exists_integral_exp_mul_curveJet_le hn hn1 hv hvl hv1 hσ hd hΩ hc hc0
  refine ⟨C₁ * (5 * √C₂) * C₃, max 1 ρ₃, fun ρ hρ w hw hW hwc => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le ((le_max_left _ _).trans hρ)
  obtain ⟨hJ, hJ1⟩ := h3 ρ ((le_max_right _ _).trans hρ) w hw hW
  set J := spread σ d foot (curveJet e σ d foot w)
  have hJ0 (t : ℝ) (y : Y) : 0 ≤ J t y := mul_nonneg tubeCutoff_mem_Icc.1
    (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ => sq_nonneg _))
  have hm0 := curveMeanOne_nonneg (e := e) (σ := σ) hd.pos foot w
  have hE : Continuous fun p : ℝ × Y => Real.exp (-(c * ρ * ‖σ p.1 p.2‖)) :=
    Real.continuous_exp.comp (continuous_const.mul hσ.contMDiff.continuous.norm).neg
  have hD : ∀ᵐ p : ℝ × Y ∂(volume.prod (frameVolume e)),
      ‖pathHessian he u (-1) (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B)
        (comode he u κ g ρ σ (spread σ d foot w)) p.1 p.2‖ ^ 2 ≤ (C₁ * (5 * √C₂) * ρ) ^ 2 *
          (Real.exp (-(c * ρ * ‖σ p.1 p.2‖)) * J p.1 p.2) := by
    filter_upwards [ae_ne_zero hn hn1 hv hv1 hσ] with p hp
    by_cases hpΩ : p ∈ Ω
    · have h4 := h1 ρ ((le_max_left _ _).trans hρ) _ hW.1 p.1 p.2 hpΩ (hp hpΩ)
        (hK w hW hwc p.1 p.2)
      have h5 := h2 w hw.1 p.1 p.2
      have h6 {x : ℝ} (hx : x ^ 2 ≤ C₂ * J p.1 p.2) : x ≤ √C₂ * √(J p.1 p.2) := by
        rw [← Real.sqrt_mul hC₂]
        exact Real.le_sqrt_of_sq_le hx
      have h7 (k : Fin 4) : ‖pathDeriv e (spread σ d foot w) p.1 p.2 (unit k)‖ ≤
          √C₂ * √(J p.1 p.2) :=
        h6 ((Finset.single_le_sum (f := fun k =>
          ‖pathDeriv e (spread σ d foot w) p.1 p.2 (unit k)‖ ^ 2) (fun k _ => sq_nonneg _)
            (Finset.mem_univ k)).trans ((le_add_of_nonneg_left (sq_nonneg _)).trans h5))
      have h8 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h7 k
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h8
      push_cast at h8
      have h9 := h6 ((le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => sq_nonneg _)).trans h5)
      have hE0 := Real.exp_pos (-(c * ρ * ‖σ p.1 p.2‖))
      have hE1 : Real.exp (-(c * ρ * ‖σ p.1 p.2‖)) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
      calc _ ≤ (C₁ * ρ * Real.exp (-(c * ρ * ‖σ p.1 p.2‖)) * (5 * √C₂ * √(J p.1 p.2))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (h4.trans (by gcongr; linarith)) 2
        _ = (C₁ * (5 * √C₂) * ρ) ^ 2 * (Real.exp (-(c * ρ * ‖σ p.1 p.2‖)) *
              (Real.exp (-(c * ρ * ‖σ p.1 p.2‖)) * √(J p.1 p.2) ^ 2)) := by ring
        _ ≤ _ := by
          rw [Real.sq_sqrt (hJ0 _ _)]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
            (mul_nonneg hE0.le (hJ0 _ _)) hE1 |>.trans_eq' (by ring)) (sq_nonneg _)
    · have h4 := contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ0 hn hn1 hv hv1 hσ.contMDiff
        hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
      have h5 := (isTestField_comode (κ := κ) hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul
        hW).pathHessian (he := he) hu hu0 h4.1 h4.2 (-1)
      rw [image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => pathHessian he u (-1)
        (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B)
          (comode he u κ g ρ σ (spread σ d foot w)) p.1 p.2) fun h => hpΩ (h5.2.2 h), norm_zero,
        zero_pow two_ne_zero]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (Real.exp_pos _).le (hJ0 _ _))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [pathMean_sq]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (((hE.mul hJ.1).integrable_of_hasCompactSupport hJ.2.mul_left).const_mul _) hD).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hJ1 (sq_nonneg _)).trans_eq ?_
  field_simp

end SeibergWitten.VortexSurface
