/-
The spectrum of the operator of Dirac type of the three-sphere in its quaternion frame.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.GaugeSymbol
import Canon.Lemmas.InstantonFloer.Closed.SphereFrame
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.Manifold.RoundSphereQuaternionFrame
import Canon.Lemmas.SeibergWitten.Generic.UniqueContinuation
import Canon.Lemmas.SeibergWitten.Generic.UniqueContinuation.Basic
import Canon.Lemmas.InstantonFloer.ConstantCylinder
import Canon.Lemmas.Manifold.FrameDiffeomorph
import Canon.Manifold.Orientation.ModelChange
import Mathlib.Geometry.Manifold.Sheaf.Basic

/-!
# The operator of Dirac type of the three-sphere

In the frame `X a = p u_a` of the three-sphere the brackets are `[X a, X (a + 1)] = 2 X (a + 2)`
and the divergences vanish.  So for `D = ∑ a, σ a (X a)` with `σ a σ (a + 1) = σ (a + 2)` one has
`D² - 2 D = -∑ a, X a X a`, and a function of mean zero with `D φ = μ φ` is an eigenfunction of the
Laplace operator for `μ (μ - 2)`.  By the identity of Bochner that eigenvalue is at least three,
so `2 ≤ |μ - 1|`.

## Main results

* `FarTopology.InstantonClosed.frameDeriv_sphereModel_comm`: the brackets.
* `FarTopology.InstantonClosed.two_le_abs_sub_one`: the gap.
-/

open Set Filter MeasureTheory Manifold Module
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

/-- The quaternion frame has no divergence. -/
@[simp]
theorem frameDivergence_sphereModel (i : Fin 3) (p : RoundThree) :
    frameDivergence sphereModel.isFrame i p = 0 := by
  unfold frameDivergence
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [show structureFunction sphereModel.isFrame j i j p =
    2 * epsVec i j j from structureFunction_quatFrame j i j p]
  fin_cases i <;> fin_cases j <;> simp [epsVec]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The brackets of the quaternion frame. -/
theorem frameDeriv_sphereModel_comm (a : Fin 3) {f : RoundThree → V}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) (p : RoundThree) :
    frameDeriv sphereModel.toFun a (frameDeriv sphereModel.toFun (a + 1) f) p -
        frameDeriv sphereModel.toFun (a + 1) (frameDeriv sphereModel.toFun a f) p =
      (2 : ℝ) • frameDeriv sphereModel.toFun (a + 2) f p := by
  have hs : ∀ k, structureFunction sphereModel.isFrame a (a + 1) k p = 2 * epsVec (a + 1) k a :=
    fun k => structureFunction_quatFrame a (a + 1) k p
  rw [frameDeriv_frameDeriv_sub sphereModel.isFrame a (a + 1) hf p]
  simp only [Fin.sum_univ_three, hs]
  fin_cases a <;> simp [epsVec]

/-- The derivative of a smooth function is smooth. -/
theorem contMDiff_frameDeriv_sphereModel (a : Fin 3) {f : RoundThree → V}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) :
    ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (frameDeriv sphereModel.toFun a f) :=
  contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn sphereModel.isFrame a) hf

/-- A continuous function is integrable. -/
theorem integrable_sphereModel {f : RoundThree → ℝ} (hf : Continuous f) :
    Integrable f (frameVolume sphereModel.toFun) :=
  have := SeibergWitten.isFiniteMeasure_frameVolume sphereModel.isFrame
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Integration by parts on the three-sphere. -/
theorem integral_inner_frameDeriv_sphereModel (a : Fin 3) {f g : RoundThree → F}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ g) :
    ∫ p, ⟪frameDeriv sphereModel.toFun a f p, g p⟫ ∂frameVolume sphereModel.toFun =
      -∫ p, ⟪f p, frameDeriv sphereModel.toFun a g p⟫ ∂frameVolume sphereModel.toFun := by
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun p => ⟪f p, g p⟫ :=
    contDiff_inner.comp_contMDiff (hf.prodMk_space hg)
  have h := integral_frameDeriv_add_frameDivergence_smul sphereModel.isFrame a
    (hh.of_le (by simp)) (HasCompactSupport.of_compactSpace _)
  have hd : ∀ p, frameDeriv sphereModel.toFun a (fun q => ⟪f q, g q⟫) p =
      ⟪frameDeriv sphereModel.toFun a f p, g p⟫ + ⟪f p, frameDeriv sphereModel.toFun a g p⟫ :=
    fun p => frameDeriv_fun_bilin sphereModel.toFun a (innerSL ℝ)
      (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
  simp only [hd, frameDivergence_sphereModel, zero_smul, add_zero] at h
  rw [integral_add
    (integrable_sphereModel ((contMDiff_frameDeriv_sphereModel a hf).continuous.inner
      hg.continuous))
    (integrable_sphereModel (hf.continuous.inner (contMDiff_frameDeriv_sphereModel a
      hg).continuous))]
    at h
  linarith

/-- The symbol is a representation of the quaternions. -/
theorem hessianSymbol_succ (a : Fin 3) (v : PairSpace) :
    hessianSymbol a (hessianSymbol (a + 1) v) = hessianSymbol (a + 2) v := by
  ext k : 1
  fin_cases a <;> fin_cases k <;> simp [hessianSymbol]

/-- Opposite products of the symbol. -/
theorem hessianSymbol_succ_swap (a : Fin 3) (v : PairSpace) :
    hessianSymbol (a + 1) (hessianSymbol a v) = -hessianSymbol (a + 2) v := by
  ext k : 1
  fin_cases a <;> fin_cases k <;> simp [hessianSymbol]

/-- **The gap.**  A smooth eigenfunction of mean zero which is not zero has its eigenvalue at
distance at least two from one. -/
theorem two_le_abs_sub_one {φ : RoundThree → PairSpace} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, PairSpace) ∞ φ)
    {μ : ℝ}
    (hD : ∀ p, ∑ a, hessianSymbol a (frameDeriv sphereModel.toFun a φ p) = μ • φ p)
    (hmean : ∀ c : PairSpace, ∫ p, ⟪c, φ p⟫ ∂frameVolume sphereModel.toFun = 0)
    (hne : 0 < ∫ p, ⟪φ p, φ p⟫ ∂frameVolume sphereModel.toFun) : 2 ≤ |μ - 1| := by
  set e := sphereModel.toFun
  set ν := frameVolume e
  set X : Fin 3 → RoundThree → PairSpace := fun a => frameDeriv e a φ
  set Y : Fin 3 → Fin 3 → RoundThree → PairSpace := fun a b => frameDeriv e a (X b)
  have hX : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, PairSpace) ∞ (X a) := fun a =>
    contMDiff_frameDeriv_sphereModel a hφ
  have hY : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ, PairSpace) ∞ (Y a b) := fun a b =>
    contMDiff_frameDeriv_sphereModel a (hX b)
  have hcomm : ∀ a p, Y a (a + 1) p - Y (a + 1) a p = (2 : ℝ) • X (a + 2) p := fun a p =>
    frameDeriv_sphereModel_comm a hφ p
  have hmd : ∀ {f : RoundThree → PairSpace}, ContMDiff (𝓡 3) 𝓘(ℝ, PairSpace) ∞ f →
      ∀ p, MDifferentiableAt (𝓡 3) 𝓘(ℝ, PairSpace) f p :=
    fun hf p => hf.mdifferentiableAt (by simp)
  have hmdc : ∀ (L : PairSpace →L[ℝ] PairSpace) {f : RoundThree → PairSpace},
      ContMDiff (𝓡 3) 𝓘(ℝ, PairSpace) ∞ f →
      ∀ p, MDifferentiableAt (𝓡 3) 𝓘(ℝ, PairSpace) (fun q => L (f q)) p :=
    fun L _ hf p => hmd (L.contMDiff.comp hf) p
  -- the Laplace equation
  set lam := μ * (μ - 2) with hlam
  have hd : ∀ a p, (∑ b, hessianSymbol b (Y a b p)) = μ • X a p := fun a p => by
    have h1 : (fun q => ∑ b, hessianSymbol b (X b q)) =
        fun q => (μ • ContinuousLinearMap.id ℝ PairSpace) (φ q) := funext hD
    have h2 : frameDeriv e a (fun q => ∑ b, hessianSymbol b (X b q)) p =
        frameDeriv e a (fun q => (μ • ContinuousLinearMap.id ℝ PairSpace) (φ q)) p :=
      congrArg (fun f => frameDeriv e a f p) h1
    rw [frameDeriv_finsetSum e a Finset.univ (fun b _ =>
      hmdc (hessianSymbol b) (hX b) p),
      frameDeriv_clm_apply e a _ (hmd hφ p)] at h2
    simpa only [frameDeriv_clm_apply e a _ (hmd (hX _) p), _root_.smul_apply,
      ContinuousLinearMap.id_apply] using h2
  have hlap : ∀ p, ∑ a, Y a a p = (-lam) • φ p := fun p => by
    have h1 : ∑ a, hessianSymbol a (∑ b, hessianSymbol b (Y a b p)) = (μ * μ) • φ p := by
      simp only [hd, map_smul, ← Finset.smul_sum, X, hD, smul_smul]
    have h2 := hD p
    simp only [Fin.sum_univ_three, map_add] at h1 h2
    have hsq : ∀ a v, hessianSymbol a (hessianSymbol a v) = -v := fun a v => by
      have := hessianSymbol_clifford a a v
      rw [if_pos rfl, ← two_smul ℝ, neg_smul, ← smul_neg] at this
      exact smul_right_injective PairSpace (two_ne_zero' ℝ) this
    have e01 : hessianSymbol 0 (hessianSymbol 1 (Y 0 1 p)) = hessianSymbol 2 (Y 0 1 p) :=
      hessianSymbol_succ 0 _
    have e12 : hessianSymbol 1 (hessianSymbol 2 (Y 1 2 p)) = hessianSymbol 0 (Y 1 2 p) :=
      hessianSymbol_succ 1 _
    have e20 : hessianSymbol 2 (hessianSymbol 0 (Y 2 0 p)) = hessianSymbol 1 (Y 2 0 p) :=
      hessianSymbol_succ 2 _
    have e10 : hessianSymbol 1 (hessianSymbol 0 (Y 1 0 p)) = -hessianSymbol 2 (Y 1 0 p) :=
      hessianSymbol_succ_swap 0 _
    have e21 : hessianSymbol 2 (hessianSymbol 1 (Y 2 1 p)) = -hessianSymbol 0 (Y 2 1 p) :=
      hessianSymbol_succ_swap 1 _
    have e02 : hessianSymbol 0 (hessianSymbol 2 (Y 0 2 p)) = -hessianSymbol 1 (Y 0 2 p) :=
      hessianSymbol_succ_swap 2 _
    have c2 : hessianSymbol 2 (Y 0 1 p) - hessianSymbol 2 (Y 1 0 p) =
        (2 : ℝ) • hessianSymbol 2 (X 2 p) := by
      rw [← map_sub, ← map_smul]; exact congrArg _ (hcomm 0 p)
    have c0 : hessianSymbol 0 (Y 1 2 p) - hessianSymbol 0 (Y 2 1 p) =
        (2 : ℝ) • hessianSymbol 0 (X 0 p) := by
      rw [← map_sub, ← map_smul]; exact congrArg _ (hcomm 1 p)
    have c1 : hessianSymbol 1 (Y 2 0 p) - hessianSymbol 1 (Y 0 2 p) =
        (2 : ℝ) • hessianSymbol 1 (X 1 p) := by
      rw [← map_sub, ← map_smul]; exact congrArg _ (hcomm 2 p)
    rw [hsq, hsq, hsq, e01, e12, e20, e10, e21, e02] at h1
    simp only [Fin.sum_univ_three, hlam]
    linear_combination (norm := module) -h1 + c0 + c1 + c2 + (2 : ℝ) • h2
  -- the first derivatives
  set n := ∫ p, ⟪φ p, φ p⟫ ∂ν
  have hint : ∀ {f g : RoundThree → PairSpace}, Continuous f → Continuous g →
      Integrable (fun p => ⟪f p, g p⟫) ν := fun hf hg => integrable_sphereModel (hf.inner hg)
  have hgrad : ∑ b, ∫ p, ⟪X b p, X b p⟫ ∂ν = lam * n := by
    have h1 : ∀ b, ∫ p, ⟪X b p, X b p⟫ ∂ν = -∫ p, ⟪φ p, Y b b p⟫ ∂ν := fun b =>
      integral_inner_frameDeriv_sphereModel b hφ (hX b)
    simp only [h1, Finset.sum_neg_distrib,
      ← integral_finsetSum _ fun b _ => hint hφ.continuous (hY b b).continuous, ← inner_sum, hlap,
      real_inner_smul_right, integral_const_mul]
    ring
  have hgrad0 : 0 ≤ lam * n := hgrad ▸ Finset.sum_nonneg fun b _ =>
    integral_nonneg fun p => real_inner_self_nonneg
  have hlam0 : 0 < lam := by
    refine (nonneg_of_mul_nonneg_left hgrad0 hne).lt_of_ne fun h0 => ?_
    have h1 : ∀ b p, X b p = 0 := fun b => by
      have h2 : ∀ b, ∫ p, ⟪X b p, X b p⟫ ∂ν = 0 := fun b =>
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ => integral_nonneg fun p =>
          real_inner_self_nonneg).1 (by rw [hgrad, ← h0, zero_mul]) b (Finset.mem_univ b)
      have h3 := (integral_eq_zero_iff_of_nonneg (fun p => real_inner_self_nonneg)
        (hint (hX b).continuous (hX b).continuous)).1 (h2 b)
      have := isOpenPosMeasure_frameVolume sphereModel.isFrame
      intro p
      exact inner_self_eq_zero.1 (congrFun (Continuous.ae_eq_iff_eq ν
        ((hX b).continuous.inner (hX b).continuous) continuous_const |>.1 h3) p)
    have : PreconnectedSpace RoundThree := Subtype.preconnectedSpace
      (isPreconnected_sphere
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ _)
    have hc := eq_of_frameDeriv_eq_zero sphereModel.isFrame
      (fun p => hmd hφ p) (fun b p => h1 b p)
    obtain ⟨p₀⟩ : Nonempty RoundThree := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    have h4 := hmean (φ p₀)
    rw [show (fun p => ⟪φ p₀, φ p⟫) = fun p => ⟪φ p, φ p⟫ from funext fun p => by rw [hc p p₀]]
      at h4
    exact hne.ne' h4
  -- the second derivatives
  have hYsum : ∑ b, ∑ a, ∫ p, ⟪Y a b p, Y a b p⟫ ∂ν = lam * lam * n := by
    have hswap : ∀ b p, (∑ a, frameDeriv e a (Y a b) p) = (-lam) • X b p := fun b p => by
      have hYc : ∀ c a, frameDeriv e c (Y a (a + 1)) p =
          frameDeriv e c (Y (a + 1) a) p + (2 : ℝ) • Y c (a + 2) p := fun c a => by
        have h1 : Y a (a + 1) = fun q => Y (a + 1) a q +
            ((2 : ℝ) • ContinuousLinearMap.id ℝ PairSpace) (X (a + 2) q) := funext fun q => by
          rw [_root_.smul_apply, ContinuousLinearMap.id_apply, ← hcomm a q, add_sub_cancel]
        conv_lhs => rw [h1]
        rw [frameDeriv_fun_add e c (hmd (hY _ _) p)
          (hmdc ((2 : ℝ) • ContinuousLinearMap.id ℝ PairSpace) (hX _) p), frameDeriv_clm_apply e c
            _ (hmd (hX _) p)]
        rfl
      have hZ : ∀ a i, frameDeriv e a (Y (a + 1) i) p =
          frameDeriv e (a + 1) (Y a i) p + (2 : ℝ) • Y (a + 2) i p := fun a i => by
        have h1 : frameDeriv e a (Y (a + 1) i) p - frameDeriv e (a + 1) (Y a i) p =
            (2 : ℝ) • Y (a + 2) i p := frameDeriv_sphereModel_comm a (hX i) p
        rw [← h1, add_sub_cancel]
      have hsum : ∀ c, ∑ a, frameDeriv e c (Y a a) p = (-lam) • X c p := fun c => by
        have h1 : (fun q => ∑ a, Y a a q) =
            fun q => ((-lam) • ContinuousLinearMap.id ℝ PairSpace) (φ q) := funext hlap
        have h2 : frameDeriv e c (fun q => ∑ a, Y a a q) p =
            frameDeriv e c (fun q => ((-lam) • ContinuousLinearMap.id ℝ PairSpace) (φ q)) p :=
          congrArg (fun f => frameDeriv e c f p) h1
        rw [frameDeriv_finsetSum e c Finset.univ (fun a _ => hmd (hY a a) p),
          frameDeriv_clm_apply e c _ (hmd hφ p)] at h2
        exact h2
      have h3 := hsum b
      simp only [Fin.sum_univ_three] at h3 ⊢
      obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
      · have a1 : frameDeriv e 1 (Y 0 1) p = frameDeriv e 1 (Y 1 0) p + (2 : ℝ) • Y 1 2 p :=
          hYc 1 0
        have a2 : frameDeriv e 2 (Y 2 0) p = frameDeriv e 2 (Y 0 2) p + (2 : ℝ) • Y 2 1 p :=
          hYc 2 2
        have b1 : frameDeriv e 0 (Y 1 1) p = frameDeriv e 1 (Y 0 1) p + (2 : ℝ) • Y 2 1 p :=
          hZ 0 1
        have b2 : frameDeriv e 2 (Y 0 2) p = frameDeriv e 0 (Y 2 2) p + (2 : ℝ) • Y 1 2 p :=
          hZ 2 2
        linear_combination (norm := module) h3 - a1 + a2 - b1 + b2
      · have a1 : frameDeriv e 0 (Y 0 1) p = frameDeriv e 0 (Y 1 0) p + (2 : ℝ) • Y 0 2 p :=
          hYc 0 0
        have a2 : frameDeriv e 2 (Y 1 2) p = frameDeriv e 2 (Y 2 1) p + (2 : ℝ) • Y 2 0 p :=
          hYc 2 1
        have b1 : frameDeriv e 0 (Y 1 0) p = frameDeriv e 1 (Y 0 0) p + (2 : ℝ) • Y 2 0 p :=
          hZ 0 0
        have b2 : frameDeriv e 1 (Y 2 2) p = frameDeriv e 2 (Y 1 2) p + (2 : ℝ) • Y 0 2 p :=
          hZ 1 2
        linear_combination (norm := module) h3 + a1 - a2 + b1 - b2
      · have a1 : frameDeriv e 0 (Y 2 0) p = frameDeriv e 0 (Y 0 2) p + (2 : ℝ) • Y 0 1 p :=
          hYc 0 2
        have a2 : frameDeriv e 1 (Y 1 2) p = frameDeriv e 1 (Y 2 1) p + (2 : ℝ) • Y 1 0 p :=
          hYc 1 1
        have b1 : frameDeriv e 2 (Y 0 0) p = frameDeriv e 0 (Y 2 0) p + (2 : ℝ) • Y 1 0 p :=
          hZ 2 0
        have b2 : frameDeriv e 1 (Y 2 1) p = frameDeriv e 2 (Y 1 1) p + (2 : ℝ) • Y 0 1 p :=
          hZ 1 1
        linear_combination (norm := module) h3 - a1 + a2 - b1 + b2
    have h1 : ∀ b, ∑ a, ∫ p, ⟪Y a b p, Y a b p⟫ ∂ν = lam * ∫ p, ⟪X b p, X b p⟫ ∂ν := fun b => by
      have h2 : ∀ a, ∫ p, ⟪Y a b p, Y a b p⟫ ∂ν =
          -∫ p, ⟪X b p, frameDeriv e a (Y a b) p⟫ ∂ν := fun a =>
        integral_inner_frameDeriv_sphereModel a (hX b) (hY a b)
      have hi : ∀ a ∈ (Finset.univ : Finset (Fin 3)),
          Integrable (fun p => ⟪X b p, frameDeriv e a (Y a b) p⟫) ν := fun a _ =>
        hint (hX b).continuous (contMDiff_frameDeriv_sphereModel a (hY a b)).continuous
      simp only [h2, Finset.sum_neg_distrib]
      rw [← integral_finsetSum _ hi]
      simp only [← inner_sum, hswap, real_inner_smul_right, integral_const_mul]
      ring
    simp only [h1, ← Finset.mul_sum, hgrad, mul_assoc]
  -- the pointwise inequality
  have hpt : ∀ p, lam ^ 2 / 3 * ⟪φ p, φ p⟫ + 2 * ∑ b, ⟪X b p, X b p⟫ ≤
      ∑ b, ∑ a, ⟪Y a b p, Y a b p⟫ := fun p => by
    have hd : lam ^ 2 * ⟪φ p, φ p⟫ ≤ 3 * ∑ a, ⟪Y a a p, Y a a p⟫ := by
      rw [show lam ^ 2 * ⟪φ p, φ p⟫ = ⟪∑ a, Y a a p, ∑ a, Y a a p⟫ by
        rw [hlap, real_inner_smul_left, real_inner_smul_right]; ring]
      simp only [Fin.sum_univ_three, inner_add_left, inner_add_right]
      linarith [real_inner_comm (Y 0 0 p) (Y 1 1 p), real_inner_comm (Y 0 0 p) (Y 2 2 p),
        real_inner_comm (Y 1 1 p) (Y 2 2 p), real_inner_self_nonneg (x := Y 0 0 p - Y 1 1 p),
        real_inner_self_nonneg (x := Y 0 0 p - Y 2 2 p),
        real_inner_self_nonneg (x := Y 1 1 p - Y 2 2 p),
        real_inner_sub_sub_self (Y 0 0 p) (Y 1 1 p), real_inner_sub_sub_self (Y 0 0 p) (Y 2 2 p),
        real_inner_sub_sub_self (Y 1 1 p) (Y 2 2 p)]
    have ho : ∀ u v w : PairSpace, u - v = (2 : ℝ) • w → 2 * ⟪w, w⟫ ≤ ⟪u, u⟫ + ⟪v, v⟫ :=
      fun u v w h => by
        have h2 : 4 * ⟪w, w⟫ = ⟪u - v, u - v⟫ := by
          rw [h, real_inner_smul_left, real_inner_smul_right]; ring
        linarith [real_inner_self_nonneg (x := u + v), real_inner_add_add_self u v,
          real_inner_sub_sub_self u v]
    simp only [Fin.sum_univ_three] at hd ⊢
    linarith [ho (Y 0 1 p) (Y 1 0 p) (X 2 p) (hcomm 0 p),
      ho (Y 1 2 p) (Y 2 1 p) (X 0 p) (hcomm 1 p), ho (Y 2 0 p) (Y 0 2 p) (X 1 p) (hcomm 2 p)]
  have hXi : ∀ b, Integrable (fun p => ⟪X b p, X b p⟫) ν :=
    fun b => hint (hX b).continuous (hX b).continuous
  have hYi : ∀ a b, Integrable (fun p => ⟪Y a b p, Y a b p⟫) ν :=
    fun a b => hint (hY a b).continuous (hY a b).continuous
  have hφi : Integrable (fun p => ⟪φ p, φ p⟫) ν := hint hφ.continuous hφ.continuous
  have hle := integral_mono
    ((hφi.const_mul (lam ^ 2 / 3)).add ((integrable_finsetSum _ fun b _ => hXi b).const_mul 2))
    (integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ => hYi a b) hpt
  simp only [Pi.add_apply] at hle
  rw [integral_add (hφi.const_mul _) ((integrable_finsetSum _ fun b _ => hXi b).const_mul 2),
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun b _ => hXi b, hgrad,
    integral_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ => hYi a b] at hle
  simp only [integral_finsetSum _ fun a _ => hYi a _, hYsum] at hle
  have h3 : 3 ≤ lam := by
    by_contra h
    nlinarith [mul_pos (mul_pos hlam0 hne) (sub_pos.2 (not_le.1 h))]
  rcases le_or_gt 0 (μ - 1) with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_neg h]; nlinarith

end FarTopology.InstantonClosed
