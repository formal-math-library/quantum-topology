import Canon.Other.Proofs.Lemmas.Knot.GaussIntegral
import Canon.Other.Proofs.Lemmas.Topology.WindingJump

/-!
# The vertical poles of the Gauss integral

The upward and the downward unit vector are usable as poles at a point unless the curve meets
its vertical line below or above it. Off the shadow of the curve the primitives seen from the two
poles differ by twice the angle that the shadow sweeps out.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace Canon.GaussIntegral

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The vertical unit vector. -/
private abbrev ez : E3 := EuclideanSpace.single 2 1

variable {γ δ : ℝ → E3} {t : ℝ}

/-- The upward pole is usable when what the curve has on the vertical line is below. -/
lemma isPole_ez (ht : ∀ s, γ s 0 = δ t 0 → γ s 1 = δ t 1 → γ s 2 < δ t 2) :
    IsPole γ δ ez t := fun s he => by
  set r := δ t - γ s with hr
  have hi : ⟪ez, r⟫ = r 2 := by simp [inner_fin_three, ez]
  rw [hi] at he
  have hn : ‖r‖ = -r 2 := by linarith
  have hsq := real_inner_self_eq_norm_sq r
  rw [inner_fin_three, hn] at hsq
  have h0 : r 0 = 0 := by nlinarith [sq_nonneg (r 0), sq_nonneg (r 1)]
  have h1 : r 1 = 0 := by nlinarith [sq_nonneg (r 0), sq_nonneg (r 1)]
  simp only [hr, PiLp.sub_apply] at h0 h1
  have h2 := ht s (by linarith) (by linarith)
  simp only [hr, PiLp.sub_apply] at hn
  linarith [norm_nonneg r]

/-- The downward pole is usable when what the curve has on the vertical line is above. -/
lemma isPole_neg_ez (ht : ∀ s, γ s 0 = δ t 0 → γ s 1 = δ t 1 → δ t 2 < γ s 2) :
    IsPole γ δ (-ez) t := fun s he => by
  set r := δ t - γ s with hr
  have hi : ⟪-ez, r⟫ = -r 2 := by simp [inner_fin_three, ez]
  rw [hi] at he
  have hn : ‖r‖ = r 2 := by linarith
  have hsq := real_inner_self_eq_norm_sq r
  rw [inner_fin_three, hn] at hsq
  have h0 : r 0 = 0 := by nlinarith [sq_nonneg (r 0), sq_nonneg (r 1)]
  have h1 : r 1 = 0 := by nlinarith [sq_nonneg (r 0), sq_nonneg (r 1)]
  simp only [hr, PiLp.sub_apply] at h0 h1
  have h2 := ht s (by linarith) (by linarith)
  simp only [hr, PiLp.sub_apply] at hn
  linarith [norm_nonneg r]

/-- Off the shadow the two vertical primitives differ by twice the swept angle. -/
lemma primitive_ez_sub (hγ : ContDiff ℝ 1 γ) (ht : ∀ s, ¬(γ s 0 = δ t 0 ∧ γ s 1 = δ t 1)) :
    primitive γ δ ez t - primitive γ δ (-ez) t =
      -2 * sweptAngle (fun s => (⟨γ s 0, γ s 1⟩ : ℂ)) ⟨δ t 0, δ t 1⟩ := by
  have hp := isPole_ez (γ := γ) (δ := δ) (t := t) fun s e e' => absurd ⟨e, e'⟩ (ht s)
  have hm := isPole_neg_ez (γ := γ) (δ := δ) (t := t) fun s e e' => absurd ⟨e, e'⟩ (ht s)
  have hne : ∀ s, δ t - γ s ≠ 0 := fun s => sub_ne_zero.2 fun e => ht s ⟨by rw [e], by rw [e]⟩
  have hγc := hγ.continuous
  have hγ' := hγ.continuous_deriv le_rfl
  have hd : ∀ s, HasDerivAt (fun u => (⟨γ u 0, γ u 1⟩ : ℂ)) ⟨deriv γ s 0, deriv γ s 1⟩ s := by
    intro s
    have hcoord : ∀ i, HasDerivAt (fun u => γ u i) (deriv γ s i) s := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s
        (hγ.differentiable one_ne_zero s).hasDerivAt)
    have h : ∀ a b : ℝ, (⟨a, b⟩ : ℂ) = (a : ℂ) + (b : ℂ) * Complex.I := fun a b => by
      simp [Complex.ext_iff]
    simp only [h]
    exact ((hcoord 0).ofReal_comp).add ((hcoord 1).ofReal_comp.mul_const _)
  have hca : ∀ a : E3, IsPole γ δ a t → IntervalIntegrable
      (fun s => polePotential a (δ t - γ s) (deriv γ s)) volume 0 1 := fun a ha => by
    refine Continuous.intervalIntegrable ?_ 0 1
    simp only [polePotential, triple_def]
    fun_prop (disch := intro s; exact mul_ne_zero (norm_ne_zero_iff.2 (hne _)) (ha s))
  rw [primitive, primitive, ← intervalIntegral.integral_sub (hca _ hp) (hca _ hm), sweptAngle,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have h1 := hp s
  have h2 := hm s
  have h3 : ‖δ t - γ s‖ ≠ 0 := norm_ne_zero_iff.2 (hne s)
  set r := δ t - γ s with hr
  have hsq := real_inner_self_eq_norm_sq r
  rw [inner_fin_three] at hsq
  have hi : ⟪ez, r⟫ = r 2 := by simp [inner_fin_three, ez]
  have hi' : ⟪-ez, r⟫ = -r 2 := by simp [inner_fin_three, ez]
  rw [hi] at h1
  rw [hi'] at h2
  have hw : (⟨γ s 0, γ s 1⟩ : ℂ) - ⟨δ t 0, δ t 1⟩ = ⟨-r 0, -r 1⟩ := by
    simp [hr, Complex.ext_iff]
  have hxy : r 0 ^ 2 + r 1 ^ 2 ≠ 0 := by
    have : r 0 ^ 2 + r 1 ^ 2 = (‖r‖ + r 2) * (‖r‖ + -r 2) := by linear_combination hsq
    rw [this]; exact mul_ne_zero h1 h2
  simp only [(hd s).deriv, hw, polePotential, hi, hi', triple_def, Complex.div_im,
    Complex.normSq_apply]
  simp
  field_simp
  linear_combination (2 * ‖r‖ * (r 0 * deriv γ s 1 - r 1 * deriv γ s 0)) * hsq

end Canon.GaussIntegral
