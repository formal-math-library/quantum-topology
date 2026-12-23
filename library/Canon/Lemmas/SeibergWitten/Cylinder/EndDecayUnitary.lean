/-
Decay of monopoles along a flat neck in the unitary gauge.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndDecayGap

/-!
# Decay in the unitary gauge

Let the monopole `(2 √r + φ, b)` be in the unitary gauge: the part `α` of the spinor is real, that
is `φ.imI = 0`.  The imaginary part of the Laplacian of `α` then says `α div b + 2 b · ∇α = 0`, so
the slice term `div b` of the linearised equations is quadratic as well.  Hence a monopole which is
pointwise close to the constant solution on a neck has energy decaying geometrically from both
ends, with no gauge condition to solve for.

## Main results

* `SeibergWitten.Cylinder.slice_eq_of_unitary`: the identity for the slice term.
* `SeibergWitten.Cylinder.exists_neckEnergy_le_pow_mul_of_unitary`: decay from both ends.
* `SeibergWitten.Cylinder.exists_neckEnergy_le_of_unitary`: the same with an absolute bound.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Quaternion Manifold MeasureTheory Real

noncomputable section

namespace SeibergWitten.Cylinder

/-- A twice differentiable function along a coordinate line, with its derivatives. -/
private theorem hasDerivAt_coordLine {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : Fin 3 → ℝ) (l k : Fin 3) :
    HasDerivAt (fun s : ℝ => f (x + s • (Pi.single l 1 : Fin 3 → ℝ)))
        (fderiv ℝ f x (Pi.single l 1)) 0 ∧
      HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • (Pi.single l 1 : Fin 3 → ℝ)) (Pi.single k 1))
        (fderiv ℝ (fderiv ℝ f) x (Pi.single l 1) (Pi.single k 1)) 0 ∧
      fderiv ℝ (fderiv ℝ f) x (Pi.single l 1) (Pi.single k 1) =
        fderiv ℝ (fderiv ℝ f) x (Pi.single k 1) (Pi.single l 1) := by
  have hline := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single l 1 : Fin 3 → ℝ)).const_add x
  refine ⟨?_, ?_, (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _⟩
  · have := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (hf.differentiable two_ne_zero x).hasFDerivAt hline (by simp)
    simpa [Function.comp_def] using this
  · have := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt) hline
      (by simp)
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1 : Fin 3 → ℝ)).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) this)

/-- The identity of the slice term in terms of the components of a monopole near a point: `u`, `v`
are the two parts of `β`, `a` is the gauge field and `α` is real. -/
private theorem alpha_mul_divergence {α u v : (Fin 3 → ℝ) → ℝ}
    {a : Fin 3 → (Fin 3 → ℝ) → ℝ} (hα : ContDiff ℝ 2 α) (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (ha : ∀ k, ContDiff ℝ 2 (a k)) {x : Fin 3 → ℝ}
    (h : ∀ᶠ y in 𝓝 x,
      a 0 y / 2 * α y - (fderiv ℝ u y (Pi.single 1 1) - a 1 y / 2 * v y) -
          (fderiv ℝ v y (Pi.single 2 1) + a 2 y / 2 * u y) = 0 ∧
      fderiv ℝ α y (Pi.single 0 1) + (fderiv ℝ v y (Pi.single 1 1) + a 1 y / 2 * u y) -
          (fderiv ℝ u y (Pi.single 2 1) - a 2 y / 2 * v y) = 0 ∧
      -(fderiv ℝ v y (Pi.single 0 1) + a 0 y / 2 * u y) + fderiv ℝ α y (Pi.single 1 1) -
          a 2 y / 2 * α y = 0 ∧
      fderiv ℝ u y (Pi.single 0 1) - a 0 y / 2 * v y + a 1 y / 2 * α y +
          fderiv ℝ α y (Pi.single 2 1) = 0 ∧
      fderiv ℝ (a 2) y (Pi.single 0 1) - fderiv ℝ (a 0) y (Pi.single 2 1) =
          -(α y * v y) / 2 ∧
      fderiv ℝ (a 1) y (Pi.single 0 1) - fderiv ℝ (a 0) y (Pi.single 1 1) =
          -(α y * u y) / 2) :
    α x * ∑ k, fderiv ℝ (a k) x (Pi.single k 1) +
      2 * ∑ k, a k x * fderiv ℝ α x (Pi.single k 1) = 0 := by
  obtain ⟨-, e1, e2, e3, f1, f2⟩ := h.self_of_nhds
  have hl : ∀ l : Fin 3, Tendsto (fun s : ℝ => x + s • (Pi.single l 1 : Fin 3 → ℝ)) (𝓝 0) (𝓝 x) :=
    fun l => by
      have : Continuous fun s : ℝ => x + s • (Pi.single l 1 : Fin 3 → ℝ) := by fun_prop
      simpa using this.tendsto 0
  have hz : ∀ {g : ℝ → ℝ} {g' : ℝ}, HasDerivAt g g' 0 → (∀ᶠ s in 𝓝 0, g s = 0) → g' = 0 :=
    fun hg h0 => hg.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h0)
  have T0 := hz (((((hasDerivAt_coordLine (ha 0) x 0 0).1.div_const 2).mul
        (hasDerivAt_coordLine hα x 0 0).1).sub
      ((hasDerivAt_coordLine hu x 0 1).2.1.sub
        (((hasDerivAt_coordLine (ha 1) x 0 0).1.div_const 2).mul
          (hasDerivAt_coordLine hv x 0 0).1))).sub
      ((hasDerivAt_coordLine hv x 0 2).2.1.add
        (((hasDerivAt_coordLine (ha 2) x 0 0).1.div_const 2).mul
          (hasDerivAt_coordLine hu x 0 0).1)))
    ((hl 0).eventually h |>.mono fun s hs => hs.1)
  have T1 := hz ((((hasDerivAt_coordLine hu x 1 0).2.1.sub
        (((hasDerivAt_coordLine (ha 0) x 1 0).1.div_const 2).mul
          (hasDerivAt_coordLine hv x 1 0).1)).add
        (((hasDerivAt_coordLine (ha 1) x 1 0).1.div_const 2).mul
          (hasDerivAt_coordLine hα x 1 0).1)).add
      (hasDerivAt_coordLine hα x 1 2).2.1)
    ((hl 1).eventually h |>.mono fun s hs => hs.2.2.2.1)
  have T2 := hz ((((hasDerivAt_coordLine hv x 2 0).2.1.add
        (((hasDerivAt_coordLine (ha 0) x 2 0).1.div_const 2).mul
          (hasDerivAt_coordLine hu x 2 0).1)).neg.add (hasDerivAt_coordLine hα x 2 1).2.1).sub
      (((hasDerivAt_coordLine (ha 2) x 2 0).1.div_const 2).mul
        (hasDerivAt_coordLine hα x 2 0).1))
    ((hl 2).eventually h |>.mono fun s hs => hs.2.2.1)
  simp only [zero_smul, add_zero] at T0 T1 T2
  have s1 := (hasDerivAt_coordLine hu x 0 1).2.2
  have s2 := (hasDerivAt_coordLine hv x 0 2).2.2
  have s3 := (hasDerivAt_coordLine hα x 1 2).2.2
  simp only [Fin.sum_univ_three]
  linear_combination 2 * T0 + 2 * T1 - 2 * T2 + 2 * s1 + 2 * s2 - 2 * s3 +
    a 0 x * e1 + a 1 x * e2 + a 2 x * e3 + u x * f1 - v x * f2

/-- **The slice term in the unitary gauge.** -/
theorem slice_eq_of_unitary {r : ℝ}
    {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ x k, η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] =
      r * (Pi.single 0 1 : Fin 3 → ℝ) k)
    {w : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ)} (hw : ContDiff ℝ 2 w) {x : Fin 3 → ℝ}
    (h : ∀ᶠ y in 𝓝 x, (w y).1.imI = 0 ∧
      seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η y
        ((((2 * √r : ℝ) : ℍ[ℝ]) + (w y).1, (w y).2),
          fun i => ((fderiv ℝ w y (Pi.single i 1)).1, (fderiv ℝ w y (Pi.single i 1)).2)) = 0) :
    (2 * √r + (w x).1.re) *
        (linearised √r (w x) fun j => fderiv ℝ w x (Pi.single j 1)).2.re =
      -2 * ∑ k, (w x).2 k * (fderiv ℝ w x (Pi.single k 1)).1.re := by
  let c : (ℍ[ℝ] →ₗ[ℝ] ℝ) → (ℍ[ℝ] × (Fin 3 → ℝ)) →L[ℝ] ℝ := fun P =>
    (LinearMap.toContinuousLinearMap P).comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
  let pr : Fin 3 → (ℍ[ℝ] × (Fin 3 → ℝ)) →L[ℝ] ℝ := fun k =>
    (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  let α : (Fin 3 → ℝ) → ℝ := fun y => 2 * √r + c (QuaternionAlgebra.reₗ (-1) 0 (-1)) (w y)
  let u : (Fin 3 → ℝ) → ℝ := fun y => c (QuaternionAlgebra.imJₗ (-1) 0 (-1)) (w y)
  let v : (Fin 3 → ℝ) → ℝ := fun y => c (QuaternionAlgebra.imKₗ (-1) 0 (-1)) (w y)
  have hc0 : ∀ z, c (QuaternionAlgebra.reₗ (-1) 0 (-1)) z = z.1.re := fun _ => rfl
  have hc1 : ∀ z, c (QuaternionAlgebra.imIₗ (-1) 0 (-1)) z = z.1.imI := fun _ => rfl
  have hc2 : ∀ z, c (QuaternionAlgebra.imJₗ (-1) 0 (-1)) z = z.1.imJ := fun _ => rfl
  have hc3 : ∀ z, c (QuaternionAlgebra.imKₗ (-1) 0 (-1)) z = z.1.imK := fun _ => rfl
  have hd : ∀ (P : (ℍ[ℝ] × (Fin 3 → ℝ)) →L[ℝ] ℝ) y z,
      fderiv ℝ (fun y => P (w y)) y z = P (fderiv ℝ w y z) := fun P y z => by
    have h2 : HasFDerivAt (fun y => P (w y)) (P.comp (fderiv ℝ w y)) y :=
      P.hasFDerivAt.comp y (hw.differentiable two_ne_zero y).hasFDerivAt
    rw [h2.fderiv]
    rfl
  have hα : ∀ y z, fderiv ℝ α y z = (fderiv ℝ w y z).1.re := fun y z => by
    simp only [α, fderiv_const_add, hd]
    exact hc0 _
  have hI : ∀ᶠ y in 𝓝 x, ∀ z, (fderiv ℝ w y z).1.imI = 0 := by
    filter_upwards [h.eventually_nhds] with y hy z
    have e := (show (fun y => c (QuaternionAlgebra.imIₗ (-1) 0 (-1)) (w y)) =ᶠ[𝓝 y]
      fun _ => 0 from hy.mono fun y' hy' => by simpa [hc1] using hy'.1).fderiv_eq (𝕜 := ℝ)
    have := DFunLike.congr_fun e z
    rw [hd] at this
    simpa [hc1] using this
  have key := alpha_mul_divergence (α := α) (u := u) (v := v) (a := fun k y => pr k (w y))
    (contDiff_const.add ((c _).contDiff.comp hw)) ((c _).contDiff.comp hw)
    ((c _).contDiff.comp hw) (fun k => (pr k).contDiff.comp hw) (x := x) <| by
    filter_upwards [h, hI] with y hy hyI
    obtain ⟨⟨e0, e1, e2, e3⟩, -, f1, f2⟩ :=
      (seibergWittenAt_flat_eq_zero_iff y (hη y) _ _ _ _).1 hy.2
    simp only [covDeriv, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
      Quaternion.imK_coe, hy.1, hyI] at e0 e1 e2 e3 f1 f2
    simp only [hα]
    simp only [u, v, hd, α]
    simp only [hc0, hc2, hc3]
    simp [pr] at *
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  simp only [hα, hd] at key
  simp [linearised, h.self_of_nhds.1, Fin.sum_univ_three, α, hc0, pr] at key ⊢
  linarith

/-- Near the constant solution the square of the linearised equations of a monopole in the unitary
gauge is small against the square of the variation and of the derivatives of `α`. -/
theorem linearisedSq_le_of_unitary {r μ : ℝ} (hr : 0 < r)
    {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ x k, η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] =
      r * (Pi.single 0 1 : Fin 3 → ℝ) k)
    {w : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ)} (hw : ContDiff ℝ 2 w) {x : Fin 3 → ℝ}
    (h : ∀ᶠ y in 𝓝 x, (w y).1.imI = 0 ∧
      seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η y
        ((((2 * √r : ℝ) : ℍ[ℝ]) + (w y).1, (w y).2),
          fun i => ((fderiv ℝ w y (Pi.single i 1)).1, (fderiv ℝ w y (Pi.single i 1)).2)) = 0)
    (h1 : pairing (w x) (w x) ≤ r) (h2 : pairing (w x) (w x) ≤ μ / (1 + 4 / r)) :
    linearisedSq √r w x ≤
      μ * (pairing (w x) (w x) + ∑ k, (fderiv ℝ w x (Pi.single k 1)).1.re ^ 2) := by
  obtain ⟨hI, hsw⟩ := h.self_of_nhds
  have hS := slice_eq_of_unitary hη hw h
  set du : Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) := fun j => fderiv ℝ w x (Pi.single j 1)
  set σ := (linearised √r (w x) du).2.re
  set P := pairing (w x) (w x) with hP
  set G := ∑ k, (du k).1.re ^ 2
  have hP0 : 0 ≤ P := pairing_self_nonneg _
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hre : (w x).1.re ^ 2 ≤ P ∧ ∑ k, (w x).2 k ^ 2 ≤ P := by
    simp only [P, pairing, ← pow_two]
    have h0 : 0 ≤ ∑ k, (w x).2 k ^ 2 := by positivity
    constructor <;> nlinarith
  have hα : √r ≤ 2 * √r + (w x).1.re := by
    have := abs_le_sqrt (hre.1.trans h1)
    linarith [(abs_le.1 this).1]
  have hcs : (∑ k, (w x).2 k * (du k).1.re) ^ 2 ≤ P * G := by
    exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right hre.2 hG0)
  have hσ : r * σ ^ 2 ≤ 4 * (P * G) := by
    have e : ((2 * √r + (w x).1.re) * σ) ^ 2 = 4 * (∑ k, (w x).2 k * (du k).1.re) ^ 2 := by
      rw [hS]; ring
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg r) hα 2) (sq_nonneg σ)
    rw [Real.sq_sqrt hr.le, ← mul_pow] at this
    linarith
  have hq := pairingValue_linearised_le_sq_add hr.le x (hη x) (w x) du hsw
  simp only [linearisedSq]
  have hσ' : σ ^ 2 ≤ 4 / r * (P * G) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    linarith
  have h2' : P * (1 + 4 / r) ≤ μ := (le_div_iff₀ (by positivity)).1 h2
  have hr4 : 0 ≤ 4 / r := by positivity
  calc _ ≤ P ^ 2 + σ ^ 2 := hq
    _ ≤ P * (1 + 4 / r) * (P + G) := by
        nlinarith [mul_nonneg (mul_nonneg hP0 hP0) hr4, mul_nonneg hP0 hG0]
    _ ≤ _ := mul_le_mul_of_nonneg_right h2' (by linarith)


/-- **Decay in the unitary gauge**: a monopole in the unitary gauge which is pointwise close to the
constant solution on a neck has energy decaying geometrically from both ends, at a rate which does
not depend on the length. -/
theorem exists_neckEnergy_le_pow_mul_of_unitary {r : ℝ} (hr : 0 < r) :
    ∃ δ θ : ℝ, 0 < δ ∧ 0 ≤ θ ∧ θ < 1 ∧ ∀ A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ), (∀ y, A y 2 = y 2) →
      ∀ η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ x k, η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] =
        r * (Pi.single 0 1 : Fin 3 → ℝ) k) →
      ∀ w : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ), ContDiff ℝ 2 w →
      (∀ i : Fin 3, i ≠ 2 → ∀ x, w (x + A (Pi.single i 1)) = w x) →
      ∀ (c : ℝ) (N : ℕ),
      (∀ y : Fin 3 → ℝ, |y 2 - c| < N → (w (A y)).1.imI = 0 ∧
        pairing (w (A y)) (w (A y)) ≤ δ ∧
        seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η (A y)
          ((((2 * √r : ℝ) : ℍ[ℝ]) + (w (A y)).1, (w (A y)).2),
            fun i => ((fderiv ℝ w (A y) (Pi.single i 1)).1,
              (fderiv ℝ w (A y) (Pi.single i 1)).2)) = 0) →
      ∀ k : ℕ, 2 * k ≤ N → neckEnergy A w (c - (N - 2 * k)) (c + (N - 2 * k)) ≤
        θ ^ k * neckEnergy A w (c - N) (c + N) := by
  obtain ⟨μ, θ, hμ, hθ, hθ1, hdec⟩ :=
    exists_neckEnergy_le_pow_mul_of_linearised_le (Real.sqrt_ne_zero'.2 hr)
  refine ⟨min r (μ / (1 + 4 / r)), θ, lt_min hr (by positivity), hθ, hθ1,
    fun A hA η hη w hw hper c N hyp => hdec A hA w hw hper c N fun R hR => ?_⟩
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hec : Continuous fun y => energyDensity w (A y) :=
    (continuous_energyDensity hw1).comp A.continuous
  have hRN : (R : ℝ) + 1 ≤ N := by exact_mod_cast hR
  refine (setIntegral_mono_on (integrableOn_neckBox
    ((continuous_linearisedSq √r hw1).comp A.continuous) _ _)
    ((integrableOn_neckBox hec _ _).const_mul μ) measurableSet_Icc fun y hy => ?_).trans ?_
  · have hy' := (mem_neckBox.1 hy).2.2
    have hlt : |y 2 - c| < N := abs_lt.2 ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
    obtain ⟨hI, hδ, hsw⟩ := hyp y hlt
    have hev : ∀ᶠ z in 𝓝 (A y), (w z).1.imI = 0 ∧
        seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η z
          ((((2 * √r : ℝ) : ℍ[ℝ]) + (w z).1, (w z).2),
            fun i => ((fderiv ℝ w z (Pi.single i 1)).1,
              (fderiv ℝ w z (Pi.single i 1)).2)) = 0 := by
      have hopen : IsOpen {z : Fin 3 → ℝ | |A.symm z 2 - c| < N} :=
        isOpen_lt (by fun_prop) continuous_const
      filter_upwards [hopen.mem_nhds (by simpa using hlt)] with z hz
      have := hyp (A.symm z) hz
      simp only [ContinuousLinearEquiv.apply_symm_apply] at this
      exact ⟨this.1, this.2.2⟩
    refine (linearisedSq_le_of_unitary hr hη hw hev (hδ.trans (min_le_left _ _))
      (hδ.trans (min_le_right _ _))).trans (mul_le_mul_of_nonneg_left ?_ hμ.le)
    simp only [energyDensity]
    gcongr with i
    simp only [pairing, ← pow_two]
    nlinarith [show 0 ≤ ∑ l, (fderiv ℝ w (A y) (Pi.single i 1)).2 l ^ 2 by positivity]
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_neckBox_mono hec
      (fun y => energyDensity_nonneg _ _) (by linarith) (by linarith)) hμ.le

/-- **Absolute decay in the unitary gauge**: if moreover the derivatives of `α` are small, the
energy at distance at least `2 k ≥ 2` from the ends is at most `B θ ^ k` times the closeness,
whatever the length of the neck. -/
theorem exists_neckEnergy_le_of_unitary {r : ℝ} (hr : 0 < r) :
    ∃ δ θ B : ℝ, 0 < δ ∧ 0 < θ ∧ θ < 1 ∧ 0 ≤ B ∧
      ∀ A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ), (∀ y, A y 2 = y 2) →
      ∀ η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ x k, η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] =
        r * (Pi.single 0 1 : Fin 3 → ℝ) k) →
      ∀ w : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ), ContDiff ℝ 2 w →
      (∀ i : Fin 3, i ≠ 2 → ∀ x, w (x + A (Pi.single i 1)) = w x) →
      ∀ (c : ℝ) (N : ℕ), ∀ ε ≤ δ,
      (∀ y : Fin 3 → ℝ, |y 2 - c| < N → (w (A y)).1.imI = 0 ∧
        pairing (w (A y)) (w (A y)) ≤ ε ∧
        (∑ j, (fderiv ℝ w (A y) (Pi.single j 1)).1.re ^ 2) ≤ ε ∧
        seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η (A y)
          ((((2 * √r : ℝ) : ℍ[ℝ]) + (w (A y)).1, (w (A y)).2),
            fun i => ((fderiv ℝ w (A y) (Pi.single i 1)).1,
              (fderiv ℝ w (A y) (Pi.single i 1)).2)) = 0) →
      ∀ k : ℕ, 1 ≤ k → 2 * k ≤ N → neckEnergy A w (c - (N - 2 * k)) (c + (N - 2 * k)) ≤
        B * θ ^ k * ε := by
  obtain ⟨δ₀, θ₀, hδ₀, hθ₀, hθ₀1, hdec⟩ := exists_neckEnergy_le_pow_mul_of_unitary hr
  obtain ⟨m, K, hm, hK, hin⟩ := exists_neckEnergy_inner_le (Real.sqrt_ne_zero'.2 hr)
  set μ := m / 4 with hμ_def
  set θ := max θ₀ (1 / 2)
  have hθ : 0 < θ := lt_max_of_lt_right (by norm_num)
  refine ⟨min δ₀ (min r (μ / (1 + 4 / r))), θ, (2 * (2 * m + 2 * K) / m) / θ,
    lt_min hδ₀ (lt_min hr (by positivity)), hθ, max_lt hθ₀1 (by norm_num), by positivity,
    fun A hA η hη w hw hper c N ε hεδ hyp k hk hkN => ?_⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 2 ≤ N by omega)
  have hdR : (N : ℝ) = 2 + d := by exact_mod_cast hd
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hec : Continuous fun y => energyDensity w (A y) :=
    (continuous_energyDensity hw1).comp A.continuous
  have hpc : Continuous fun y => pairing (w (A y)) (w (A y)) :=
    continuous_pairing_self.comp (hw.continuous.comp A.continuous)
  have hsc : Continuous fun y => linearisedSq √r w (A y) :=
    (continuous_linearisedSq √r hw1).comp A.continuous
  have hε0 : 0 ≤ ε := (pairing_self_nonneg (w (A (Pi.single 2 c)))).trans
    (hyp _ (by simp; omega)).2.1
  -- the two inequalities at a point
  have hpt : ∀ y : Fin 3 → ℝ, |y 2 - c| < N → pairing (w (A y)) (w (A y)) ≤ ε ∧
      linearisedSq √r w (A y) ≤ μ * energyDensity w (A y) ∧
      linearisedSq √r w (A y) ≤ μ * (2 * ε) := fun y hy => by
    obtain ⟨-, hp, hD, -⟩ := hyp y hy
    have hev : ∀ᶠ z in 𝓝 (A y), (w z).1.imI = 0 ∧
        seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η z
          ((((2 * √r : ℝ) : ℍ[ℝ]) + (w z).1, (w z).2),
            fun i => ((fderiv ℝ w z (Pi.single i 1)).1,
              (fderiv ℝ w z (Pi.single i 1)).2)) = 0 := by
      have hopen : IsOpen {z : Fin 3 → ℝ | |A.symm z 2 - c| < N} :=
        isOpen_lt (by fun_prop) continuous_const
      filter_upwards [hopen.mem_nhds (by simpa using hy)] with z hz
      have := hyp (A.symm z) hz
      simp only [ContinuousLinearEquiv.apply_symm_apply] at this
      exact ⟨this.1, this.2.2.2⟩
    have hb := hεδ.trans (min_le_right _ _)
    have h' := linearisedSq_le_of_unitary hr hη hw hev
      (hp.trans (hb.trans (min_le_left _ _))) (hp.trans (hb.trans (min_le_right _ _)))
    refine ⟨hp, h'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)),
      h'.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))⟩
    simp only [energyDensity]
    gcongr with i
    simp only [pairing, ← pow_two]
    nlinarith [show 0 ≤ ∑ l, (fderiv ℝ w (A y) (Pi.single i 1)).2 l ^ 2 by positivity]
  -- the energy inside
  have hvol : ∀ (f : (Fin 3 → ℝ) → ℝ) (C : ℝ), Continuous f → ∀ t : ℝ, c - N < t → t + 1 < c + N →
      (∀ y : Fin 3 → ℝ, |y 2 - c| < N → f y ≤ C) → ∫ y in neckBox t (t + 1), f y ≤ C :=
    fun f C hf t ht ht' hle => by
    refine (setIntegral_mono_on (integrableOn_neckBox hf _ _)
      (integrableOn_neckBox continuous_const _ _) measurableSet_Icc fun y hy => hle y ?_).trans_eq
      ?_
    · have := (mem_neckBox.1 hy).2.2
      exact abs_lt.2 ⟨by linarith [this.1], by linarith [this.2]⟩
    · rw [setIntegral_const, measureReal_def]
      simp [neckBox, Real.volume_Icc_pi, Fin.prod_univ_three]
  have hend : neckEnergy A w (c - d) (c + d) ≤ 2 * (2 * m + 2 * K) / m * ε := by
    have h1 := hin A hA w hw hper c (d + 1) (by simp)
    rw [add_sub_cancel_right, setIntegral_neckBox_add hsc (b := c - d) (by linarith) (by linarith),
      setIntegral_neckBox_add hsc (a := c - d) (b := c + d) (by linarith) (by linarith)] at h1
    have hmid : ∫ y in neckBox (c - d) (c + d), linearisedSq √r w (A y) ≤
        μ * neckEnergy A w (c - d) (c + d) := by
      rw [neckEnergy, ← integral_const_mul]
      refine setIntegral_mono_on (integrableOn_neckBox hsc _ _)
        ((integrableOn_neckBox hec _ _).const_mul μ) measurableSet_Icc fun y hy => (hpt y ?_).2.1
      have := (mem_neckBox.1 hy).2.2
      exact abs_lt.2 ⟨by linarith [this.1], by linarith [this.2]⟩
    have hl : c - d = c - (d + 1) + 1 := by ring
    have hr' : c + (d + 1) = c + d + 1 := by ring
    have a1 := hvol _ _ hsc (c - (d + 1)) (by linarith) (by linarith) fun y hy => (hpt y hy).2.2
    have a2 := hvol _ _ hsc (c + d) (by linarith) (by linarith) fun y hy => (hpt y hy).2.2
    have b1 := hvol _ _ hpc (c - (d + 1)) (by linarith) (by linarith) fun y hy => (hpt y hy).1
    have b2 := hvol _ _ hpc (c + d) (by linarith) (by linarith) fun y hy => (hpt y hy).1
    rw [← hl] at a1 b1
    rw [← hr'] at a2 b2
    have h4 := mul_le_mul_of_nonneg_left (add_le_add b1 b2) hK
    rw [hμ_def] at hmid a1 a2
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith [mul_nonneg hm.le hε0]
  have h := hdec A hA η hη w hw hper c d (fun y hy => by
    obtain ⟨hI, hp, -, hs⟩ := hyp y (by linarith)
    exact ⟨hI, hp.trans (hεδ.trans (min_le_left _ _)), hs⟩) (k - 1) (by omega)
  rw [Nat.cast_sub hk, Nat.cast_one, show (d : ℝ) - 2 * ((k : ℝ) - 1) = N - 2 * k by linarith] at h
  refine h.trans ?_
  calc θ₀ ^ (k - 1) * neckEnergy A w (c - d) (c + d) ≤
        θ ^ (k - 1) * (2 * (2 * m + 2 * K) / m * ε) :=
        mul_le_mul (pow_le_pow_left₀ hθ₀ (le_max_left _ _) _) hend
          (setIntegral_nonneg measurableSet_Icc fun y _ => energyDensity_nonneg _ _) (by positivity)
    _ = _ := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk)
        simp only [Nat.succ_sub_one, pow_succ]
        field_simp

end SeibergWitten.Cylinder
