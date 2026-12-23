import Canon.Other.Proofs.Knot.Diagram.Projection
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A transversal crossing survives a small shear

Two plane curves that cross transversally keep exactly one crossing nearby when each of their
points is moved along a small vector by its height.
-/

noncomputable section

open scoped ContDiff Topology
open Filter Set Metric

namespace Canon

/-- Near a transversal crossing of two curves, which may be one, their shears by a small vector
have exactly one crossing, and it tends to the old one as the vector tends to zero. -/
theorem exists_radius_shear_crossing {γ γ' : ℝ → ℝ × ℝ} {h h' : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hγ' : ContDiff ℝ ∞ γ') (hh : ContDiff ℝ ∞ h) (hh' : ContDiff ℝ ∞ h') {a b : ℝ}
    (hab : γ a = γ' b) (hcross : Link.planeCross (deriv γ a) (deriv γ' b) ≠ 0) :
    ∃ r > 0,
      (∀ ε > 0, ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), ∃ x y,
        |x - a| < ε ∧ |y - b| < ε ∧ γ x + h x • v = γ' y + h' y • v) ∧
      ∀ v x y x' y', ‖v‖ < r → |x - a| < r → |y - b| < r → |x' - a| < r → |y' - b| < r →
        γ x + h x • v = γ' y + h' y • v → γ x' + h x' • v = γ' y' + h' y' • v → x = x' ∧
            y = y' := by
  let P := (ℝ × ℝ) × ℝ × ℝ
  set Φ : P → P := fun p =>
    (p.1, γ p.2.1 - γ' p.2.2 + (h p.2.1 - h' p.2.2) • p.1) with hΦ
  set z₀ : P := (0, a, b)
  have hz₀ : Φ z₀ = (0, 0) := by simp [hΦ, z₀, hab]
  let pv : P →L[ℝ] ℝ × ℝ := ContinuousLinearMap.fst ℝ _ _
  let px : P →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ _ _)
  let py : P →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ _ _)
  set A : P →L[ℝ] P :=
    pv.prod (px.smulRight (deriv γ a) - py.smulRight (deriv γ' b) + (h a - h' b) • pv) with hA
  have hd : HasStrictFDerivAt Φ A z₀ := by
    have hat : ∀ {f : ℝ → ℝ × ℝ} (t : ℝ), ContDiff ℝ ∞ f → HasStrictDerivAt f (deriv f t) t :=
      fun t hf => hf.contDiffAt.hasStrictDerivAt (by simp)
    have hht : ∀ {f : ℝ → ℝ} (t : ℝ), ContDiff ℝ ∞ f → HasStrictDerivAt f (deriv f t) t :=
      fun t hf => hf.contDiffAt.hasStrictDerivAt (by simp)
    have hx : HasStrictFDerivAt (fun p : P => γ p.2.1) (px.smulRight (deriv γ a)) z₀ :=
      ((hat a hγ).hasStrictFDerivAt.comp (f := fun p : P => p.2.1) z₀
        (px.hasStrictFDerivAt (x := z₀))).congr_fderiv
          (ContinuousLinearMap.ext fun q => by simp [px])
    have hy : HasStrictFDerivAt (fun p : P => γ' p.2.2) (py.smulRight (deriv γ' b)) z₀ :=
      ((hat b hγ').hasStrictFDerivAt.comp (f := fun p : P => p.2.2) z₀
        (py.hasStrictFDerivAt (x := z₀))).congr_fderiv
          (ContinuousLinearMap.ext fun q => by simp [py])
    have hs : HasStrictFDerivAt (fun p : P => h p.2.1 - h' p.2.2)
        (deriv h a • px - deriv h' b • py) z₀ :=
      ((hht a hh).comp_hasStrictFDerivAt (f := fun p : P => p.2.1) z₀
          (px.hasStrictFDerivAt (x := z₀))).sub
        ((hht b hh').comp_hasStrictFDerivAt (f := fun p : P => p.2.2) z₀
          (py.hasStrictFDerivAt (x := z₀)))
    refine ((pv.hasStrictFDerivAt (x := z₀)).prodMk
      ((hx.sub hy).add (hs.smul (pv.hasStrictFDerivAt (x := z₀))))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun q => ?_
    simp only [hA, pv, z₀]
    ext <;> simp <;> exact Or.inr rfl
  have hinj : Function.Injective A := by
    refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
    obtain ⟨v, x, y⟩ := q
    obtain rfl : v = 0 := congrArg Prod.fst hq
    have hq₂ : x • deriv γ a - y • deriv γ' b + (h a - h' b) • (0 : ℝ × ℝ) = 0 :=
      congrArg Prod.snd hq
    have hq' : x • deriv γ a = y • deriv γ' b := by simpa [sub_eq_zero] using hq₂
    have h₁ := congrArg Prod.fst hq'
    have h₂ := congrArg Prod.snd hq'
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
    have hx : x * Link.planeCross (deriv γ a) (deriv γ' b) = 0 := by
      simp only [Link.planeCross]
      linear_combination (deriv γ' b).2 * h₁ - (deriv γ' b).1 * h₂
    have hy : y * Link.planeCross (deriv γ a) (deriv γ' b) = 0 := by
      simp only [Link.planeCross]
      linear_combination (deriv γ a).2 * h₁ - (deriv γ a).1 * h₂
    rw [(mul_eq_zero.1 hx).resolve_right hcross, (mul_eq_zero.1 hy).resolve_right hcross]
    rfl
  let e : P ≃L[ℝ] P :=
    (LinearEquiv.ofInjectiveEndo (A : P →ₗ[ℝ] P) hinj).toContinuousLinearEquiv
  have hde : HasStrictFDerivAt Φ (e : P →L[ℝ] P) z₀ :=
      hd.congr_fderiv (ContinuousLinearMap.ext fun q => rfl)
  set Ψ := hde.toOpenPartialHomeomorph Φ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ψ.open_source z₀
    hde.mem_toOpenPartialHomeomorph_source
  refine ⟨r, hr, fun ε hε => ?_, fun v x y x' y' hv hx hy hx' hy' e₁ e₂ => ?_⟩
  · have hmem : Φ '' ball z₀ ε ∈ 𝓝 (Φ z₀) := by
      rw [← hde.map_nhds_eq_of_equiv]
      exact image_mem_map (ball_mem_nhds z₀ hε)
    rw [hz₀] at hmem
    have hcont : Tendsto (fun v : ℝ × ℝ => (v, (0 : ℝ × ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto 0
    filter_upwards [hcont.eventually hmem] with v hv
    obtain ⟨⟨v', x, y⟩, hq, hqv⟩ := hv
    obtain rfl : v' = v := congrArg Prod.fst hqv
    replace hqv : γ x - γ' y + (h x - h' y) • v' = 0 := congrArg Prod.snd hqv
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq] at hq
    have hq' := max_lt_iff.1 (max_lt_iff.1 hq).2
    refine ⟨x, y, hq'.1, hq'.2, ?_⟩
    rw [← sub_eq_zero, ← hqv, sub_smul]
    abel
  · have hball' : ∀ {x y}, |x - a| < r → |y - b| < r → (v, x, y) ∈ Ψ.source := fun hx hy => by
      refine hball ?_
      rw [mem_ball, Prod.dist_eq, dist_zero_right, Prod.dist_eq]
      exact max_lt hv (max_lt hx hy)
    have hzero : ∀ {x y}, γ x + h x • v = γ' y + h' y • v → Φ (v, x, y) = (v, 0) :=
        fun {x y} e => by
      refine Prod.ext rfl ?_
      simp only [hΦ, sub_smul]
      rw [← sub_eq_zero.2 e]
      abel
    exact Prod.ext_iff.1 (congrArg Prod.snd
      (Ψ.injOn (hball' hx hy) (hball' hx' hy') ((hzero e₁).trans (hzero e₂).symm)))

end Canon
