/-
Möbius transformations of the upper half-plane: derivatives, stabilisers of directions,
continuity of paths of matrices, lifts of curves and quotients by groups of transformations.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.SeparatedMap

/-!
# Möbius transformations and their derivatives

Auxiliary facts on the action of `SL(2, ℝ)` on the upper half-plane, used to follow the
direction of a curve: the derivative of a curve moved by a Möbius transformation, the matrices
that fix a point together with a direction at this point, and a criterion for the continuity of
a path of matrices.

The last part deals with hyperbolic surfaces presented by a projection from a region of the upper
half-plane: two lifts of a curve that agree at one time agree; the quotient map of a group
action that is injective near every point is a local homeomorphism; a Möbius transformation
that fixes every point near a given point is trivial; the exponential map on the upper
half-plane is a local homeomorphism onto the punctured plane whose fibres are not orbits of
Möbius transformations; a quotient map whose fibres are the orbits of a group of Möbius
transformations is a covering map as soon as it is a local homeomorphism.
-/

open UpperHalfPlane Topology
open scoped MatrixGroups

namespace Teichmuller

/-- The determinant of a matrix of `SL(2, ℝ)`, written with its four entries. -/
theorem sl2_det (g : SL(2, ℝ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rwa [Matrix.det_fin_two] at h

/-- The denominator `c z + d` of a Möbius transformation does not vanish on the upper
half-plane. -/
theorem sl2_denom_ne_zero (g : SL(2, ℝ)) (z : ℍ) :
    ((g 1 0 : ℝ) : ℂ) * (z : ℂ) + ((g 1 1 : ℝ) : ℂ) ≠ 0 := by
  have h := UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) z
  simpa [UpperHalfPlane.denom] using h

/-- The action of `SL(2, ℝ)` on the upper half-plane, in coordinates. -/
theorem sl2_smul_coe (g : SL(2, ℝ)) (z : ℍ) :
    ((g • z : ℍ) : ℂ) =
      (((g 0 0 : ℝ) : ℂ) * (z : ℂ) + ((g 0 1 : ℝ) : ℂ)) /
        (((g 1 0 : ℝ) : ℂ) * (z : ℂ) + ((g 1 1 : ℝ) : ℂ)) := by
  simpa using UpperHalfPlane.coe_specialLinearGroup_apply g z

/-- A curve of the upper half-plane moved by a Möbius transformation `g`: its velocity is
divided by the square of the denominator of `g`. -/
theorem hasDerivAt_sl2_smul (g : SL(2, ℝ)) (c : ℝ → ℍ) (v : ℂ) (s : ℝ)
    (h : HasDerivAt (fun u => (c u : ℂ)) v s) :
    HasDerivAt (fun u => ((g • c u : ℍ) : ℂ))
      (v / (((g 1 0 : ℝ) : ℂ) * (c s : ℂ) + ((g 1 1 : ℝ) : ℂ)) ^ 2) s := by
  have hd := sl2_denom_ne_zero g (c s)
  have h1 : HasDerivAt (fun u => ((g 0 0 : ℝ) : ℂ) * (c u : ℂ) + ((g 0 1 : ℝ) : ℂ))
      (((g 0 0 : ℝ) : ℂ) * v) s := (h.const_mul _).add_const _
  have h2 : HasDerivAt (fun u => ((g 1 0 : ℝ) : ℂ) * (c u : ℂ) + ((g 1 1 : ℝ) : ℂ))
      (((g 1 0 : ℝ) : ℂ) * v) s := (h.const_mul _).add_const _
  have h3 := h1.div h2 hd
  have hdet : ((g 0 0 : ℝ) : ℂ) * ((g 1 1 : ℝ) : ℂ) - ((g 0 1 : ℝ) : ℂ) * ((g 1 0 : ℝ) : ℂ) =
      1 := by
    have := sl2_det g
    exact_mod_cast this
  have heq : (fun u => ((g • c u : ℍ) : ℂ)) =
      (fun u => ((g 0 0 : ℝ) : ℂ) * (c u : ℂ) + ((g 0 1 : ℝ) : ℂ)) /
        (fun u => ((g 1 0 : ℝ) : ℂ) * (c u : ℂ) + ((g 1 1 : ℝ) : ℂ)) := by
    funext u
    simp [sl2_smul_coe]
  have key : v / (((g 1 0 : ℝ) : ℂ) * (c s : ℂ) + ((g 1 1 : ℝ) : ℂ)) ^ 2 =
      (((g 0 0 : ℝ) : ℂ) * v * (((g 1 0 : ℝ) : ℂ) * (c s : ℂ) + ((g 1 1 : ℝ) : ℂ)) -
        (((g 0 0 : ℝ) : ℂ) * (c s : ℂ) + ((g 0 1 : ℝ) : ℂ)) * (((g 1 0 : ℝ) : ℂ) * v)) /
        (((g 1 0 : ℝ) : ℂ) * (c s : ℂ) + ((g 1 1 : ℝ) : ℂ)) ^ 2 := by
    rw [div_left_inj' (pow_ne_zero 2 hd)]
    linear_combination (-v) * hdet
  rw [heq, key]
  exact h3

/-- A matrix of `SL(2, ℝ)` that fixes a point of the upper half-plane and whose derivative at
this point is a positive real number is `1` or `-1`. -/
theorem sl2_eq_one_or_neg_one_of_fix (g : SL(2, ℝ)) (z : ℍ) (hz : g • z = z) (μ : ℝ) (hμ : 0 < μ)
    (hd : (((g 1 0 : ℝ) : ℂ) * (z : ℂ) + ((g 1 1 : ℝ) : ℂ)) ^ 2 = (μ : ℂ)) :
    g = 1 ∨ g = -1 := by
  have him : 0 < z.im := z.im_pos
  -- the lower left entry vanishes
  have hc : g 1 0 = 0 := by
    have h1 := congrArg Complex.im hd
    simp [pow_two, Complex.mul_im, Complex.add_im, Complex.add_re, Complex.mul_re] at h1
    have h2 := congrArg Complex.re hd
    simp [pow_two, Complex.mul_im, Complex.add_im, Complex.add_re, Complex.mul_re] at h2
    by_contra hne
    have hpos : 0 < g 1 0 * z.im * (g 1 0 * z.im) :=
      mul_self_pos.mpr (mul_ne_zero hne (ne_of_gt him))
    have h3 : (g 1 0 * z.re + g 1 1) * (g 1 0 * z.im) = 0 := by linarith
    have h4 : g 1 0 * z.re + g 1 1 = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · exact h
      · exact absurd h (mul_ne_zero hne (ne_of_gt him))
    rw [h4] at h2
    nlinarith
  have hdet := sl2_det g
  rw [hc] at hdet
  simp at hdet
  have hfix := congrArg (fun w : ℍ => (w : ℂ)) hz
  simp only [sl2_smul_coe, hc] at hfix
  simp at hfix
  have hd11 : g 1 1 ≠ 0 := by
    intro h0
    rw [h0] at hdet
    simp at hdet
  have hd11' : ((g 1 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd11
  rw [div_eq_iff hd11'] at hfix
  have hre := congrArg Complex.re hfix
  have him' := congrArg Complex.im hfix
  simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] at hre him'
  have hab : g 0 0 = g 1 1 := by
    have : (g 0 0 - g 1 1) * z.im = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h (ne_of_gt him)
  have hb : g 0 1 = 0 := by
    rw [hab] at hre
    linarith
  have hsq : g 1 1 * g 1 1 = 1 := by rw [hab] at hdet; exact hdet
  have h11 : g 1 1 = 1 ∨ g 1 1 = -1 := by
    have : (g 1 1 - 1) * (g 1 1 + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases h11 with h | h
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hab, hb, hc, h]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hab, hb, hc, h]

/-- The denominators of Möbius transformations multiply along a composition. -/
theorem sl2_denom_mul (g h : SL(2, ℝ)) (z : ℍ) :
    (((g * h) 1 0 : ℝ) : ℂ) * (z : ℂ) + (((g * h) 1 1 : ℝ) : ℂ) =
      (((g 1 0 : ℝ) : ℂ) * ((h • z : ℍ) : ℂ) + ((g 1 1 : ℝ) : ℂ)) *
        (((h 1 0 : ℝ) : ℂ) * (z : ℂ) + ((h 1 1 : ℝ) : ℂ)) := by
  have hd := sl2_denom_ne_zero h z
  rw [sl2_smul_coe, Matrix.SpecialLinearGroup.coe_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  field_simp
  ring

/-- The denominator of the inverse of a Möbius transformation, at the image point. -/
theorem sl2_denom_inv (g : SL(2, ℝ)) (z : ℍ) :
    (((g⁻¹ 1 0 : ℝ) : ℂ) * ((g • z : ℍ) : ℂ) + ((g⁻¹ 1 1 : ℝ) : ℂ)) *
        (((g 1 0 : ℝ) : ℂ) * (z : ℂ) + ((g 1 1 : ℝ) : ℂ)) = 1 := by
  have h := sl2_denom_mul g⁻¹ g z
  rw [inv_mul_cancel] at h
  simpa using h.symm

/-- A continuous path of matrices of `SL(2, ℝ)` that takes only the values `1` and `-1` on the
unit interval and starts at `1` ends at `1`. -/
theorem sl2_eq_one_of_path (h : ℝ → SL(2, ℝ)) (hc : Continuous h) (h0 : h 0 = 1)
    (hpm : ∀ t ∈ Set.Icc (0 : ℝ) 1, h t = 1 ∨ h t = -1) : h 1 = 1 := by
  rcases hpm 1 (by simp) with h1 | h1
  · exact h1
  · exfalso
    have hcont : ContinuousOn (fun t => h t 0 0) (Set.Icc (0 : ℝ) 1) := by
      have h1 : Continuous fun t => (h t : Matrix (Fin 2) (Fin 2) ℝ) :=
        continuous_subtype_val.comp hc
      exact ((continuous_apply 0).comp ((continuous_apply 0).comp h1)).continuousOn
    have hmem : (0 : ℝ) ∈ Set.Icc ((h 1) 0 0) ((h 0) 0 0) := by
      rw [h1, h0]
      simp
    obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
    have hzero' : (h t) 0 0 = 0 := hzero
    rcases hpm t ht with h2 | h2
    · rw [h2] at hzero'
      simp at hzero'
    · rw [h2] at hzero'
      simp at hzero'

/-- A path of matrices of `SL(2, ℝ)` is continuous as soon as its four entries are. -/
theorem continuous_sl2 {X : Type*} [TopologicalSpace X] (g : X → SL(2, ℝ))
    (h : ∀ i j, Continuous fun x => g x i j) : Continuous g :=
  (continuous_matrix h).subtype_mk _

/-- A curve `t ↦ g t • z` swept by a one-parameter family of Möbius transformations with
`g (t + s) = g t * g s`: its velocity at time `t` is its velocity at time `0` divided by the
square of the denominator of `g t` at `z`. -/
theorem hasDerivAt_flow (g : ℝ → SL(2, ℝ)) (hg0 : g 0 = 1)
    (hadd : ∀ t s, g (t + s) = g t * g s) (z : ℍ) (v : ℂ)
    (h : HasDerivAt (fun u => ((g u • z : ℍ) : ℂ)) v 0) (t : ℝ) :
    HasDerivAt (fun u => ((g u • z : ℍ) : ℂ))
      (v / (((g t 1 0 : ℝ) : ℂ) * (z : ℂ) + ((g t 1 1 : ℝ) : ℂ)) ^ 2) t := by
  have h1 := hasDerivAt_sl2_smul (g t) (fun u => g u • z) v 0 h
  simp only [hg0, one_smul] at h1
  have h2 : (fun u => ((g t • g u • z : ℍ) : ℂ)) = fun u => ((g (t + u) • z : ℍ) : ℂ) := by
    funext u
    rw [hadd, mul_smul]
  rw [h2] at h1
  have h0 : (0 : ℝ) = t + -t := by ring
  rw [h0] at h1
  have h3 := h1.comp_add_const t (-t)
  have : (fun x => ((g (t + (x + -t)) • z : ℍ) : ℂ)) = fun x => ((g x • z : ℍ) : ℂ) := by
    funext x
    congr 3
    ring
  rw [this] at h3
  exact h3


/-- The rotation matrix of angle `φ`; it acts on the upper half-plane as the hyperbolic rotation
about the point `i` through the angle `-2 φ`. -/
noncomputable def rot (φ : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.cos φ, Real.sin φ; -Real.sin φ, Real.cos φ], by
    rw [Matrix.det_fin_two_of]
    have := Real.cos_sq_add_sin_sq φ
    nlinarith⟩

theorem rot_apply (φ : ℝ) :
    (rot φ : Matrix (Fin 2) (Fin 2) ℝ) = !![Real.cos φ, Real.sin φ; -Real.sin φ, Real.cos φ] := rfl

theorem rot_zero : rot 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot_apply]

theorem rot_pi : rot Real.pi = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot_apply]

theorem rot_add (φ ψ : ℝ) : rot (φ + ψ) = rot φ * rot ψ := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [rot_apply, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

theorem continuous_rot : Continuous rot := by
  refine continuous_sl2 _ fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [rot_apply] <;> fun_prop

/-- The diagonal matrix with entries `exp s` and `exp (-s)`; it acts on the upper half-plane as
the multiplication by `exp (2 s)`. -/
noncomputable def dil (s : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.exp s, 0; 0, Real.exp (-s)], by
    rw [Matrix.det_fin_two_of]
    simp [← Real.exp_add]⟩

theorem dil_apply (s : ℝ) :
    (dil s : Matrix (Fin 2) (Fin 2) ℝ) = !![Real.exp s, 0; 0, Real.exp (-s)] := rfl

theorem dil_zero : dil 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dil_apply]

theorem dil_add (s t : ℝ) : dil (s + t) = dil s * dil t := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [dil_apply, Matrix.mul_apply, Fin.sum_univ_two, Real.exp_add, mul_comm]

theorem continuous_dil : Continuous dil := by
  refine continuous_sl2 _ fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [dil_apply] <;> fun_prop

/-- The unipotent matrix with upper right entry `b`; it acts on the upper half-plane as the
translation by `b`. -/
def trans (b : ℝ) : SL(2, ℝ) :=
  ⟨!![1, b; 0, 1], by simp [Matrix.det_fin_two_of]⟩

theorem trans_apply (b : ℝ) : (trans b : Matrix (Fin 2) (Fin 2) ℝ) = !![1, b; 0, 1] := rfl

theorem trans_zero : trans 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [trans_apply]

theorem trans_add (s t : ℝ) : trans (s + t) = trans s * trans t := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [trans_apply, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem continuous_trans : Continuous trans := by
  refine continuous_sl2 _ fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [trans_apply] <;> fun_prop

theorem rot_smul_coe (φ : ℝ) (z : ℍ) :
    ((rot φ • z : ℍ) : ℂ) =
      ((Real.cos φ : ℂ) * z + (Real.sin φ : ℂ)) / (-(Real.sin φ : ℂ) * z + (Real.cos φ : ℂ)) := by
  rw [sl2_smul_coe]
  simp [rot_apply]

theorem dil_smul_coe (s : ℝ) (z : ℍ) :
    ((dil s • z : ℍ) : ℂ) = (Real.exp (2 * s) : ℂ) * z := by
  rw [sl2_smul_coe]
  simp only [dil_apply]
  have h : (Real.exp (-s) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos (-s)).ne'
  have h2 : (Real.exp (2 * s) : ℂ) * (Real.exp (-s) : ℂ) = (Real.exp s : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  have e00 : (!![Real.exp s, 0; 0, Real.exp (-s)] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = Real.exp s :=
    rfl
  have e01 : (!![Real.exp s, 0; 0, Real.exp (-s)] : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := rfl
  have e10 : (!![Real.exp s, 0; 0, Real.exp (-s)] : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := rfl
  have e11 : (!![Real.exp s, 0; 0, Real.exp (-s)] : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = Real.exp (-s) :=
    rfl
  rw [e00, e01, e10, e11]
  simp only [Complex.ofReal_zero, zero_mul, zero_add, add_zero]
  rw [div_eq_iff h, mul_right_comm, h2]

theorem trans_smul_coe (b : ℝ) (z : ℍ) : ((trans b • z : ℍ) : ℂ) = (z : ℂ) + (b : ℂ) := by
  rw [sl2_smul_coe]
  simp [trans_apply]


/-- Two continuous paths of `SL(2, ℝ)` starting at `1` that carry a point `z` along the same
curve `w` and a vector `v` at `z` to positive multiples of the same nonzero vectors `d t` end at
the same matrix. -/
theorem sl2_path_unique (z : ℍ) (w : ℝ → ℍ) (d : ℝ → ℂ) (v : ℂ) (g g' : ℝ → SL(2, ℝ))
    (hg : Continuous g) (hg' : Continuous g') (h0 : g 0 = 1) (h0' : g' 0 = 1)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, d t ≠ 0)
    (H : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t • z = w t ∧ ∃ μ : ℝ, 0 < μ ∧
      v = μ * ((g t 1 0 : ℝ) * (z : ℂ) + (g t 1 1 : ℝ)) ^ 2 * d t)
    (H' : ∀ t ∈ Set.Icc (0 : ℝ) 1, g' t • z = w t ∧ ∃ μ : ℝ, 0 < μ ∧
      v = μ * ((g' t 1 0 : ℝ) * (z : ℂ) + (g' t 1 1 : ℝ)) ^ 2 * d t) :
    g 1 = g' 1 := by
  have hcont : Continuous fun t => (g t)⁻¹ * g' t := hg.inv.mul hg'
  have hone : (g 1)⁻¹ * g' 1 = 1 := by
    refine sl2_eq_one_of_path (fun t => (g t)⁻¹ * g' t) hcont (by simp [h0, h0']) ?_
    intro t ht
    obtain ⟨hz, μ, hμ, hv⟩ := H t ht
    obtain ⟨hz', μ', hμ', hv'⟩ := H' t ht
    have hfix : ((g t)⁻¹ * g' t) • z = z := by
      rw [mul_smul, hz', ← hz, inv_smul_smul]
    have hden := sl2_denom_mul (g t)⁻¹ (g' t) z
    have hinv := sl2_denom_inv (g t) z
    rw [hz', ← hz] at hden
    have hgne := sl2_denom_ne_zero (g t) z
    have hdt := hd t ht
    have hμne : (μ' : ℂ) ≠ 0 := by exact_mod_cast hμ'.ne'
    refine sl2_eq_one_or_neg_one_of_fix _ z hfix (μ / μ') (div_pos hμ hμ') ?_
    rw [hden, mul_pow]
    have e1 : (((g t)⁻¹ 1 0 : ℝ) : ℂ) * ((g t • z : ℍ) : ℂ) + (((g t)⁻¹ 1 1 : ℝ) : ℂ) =
        (((g t 1 0 : ℝ) : ℂ) * (z : ℂ) + ((g t 1 1 : ℝ) : ℂ))⁻¹ :=
      eq_inv_of_mul_eq_one_left hinv
    rw [e1]
    have e2 : (μ : ℂ) * ((g t 1 0 : ℝ) * (z : ℂ) + (g t 1 1 : ℝ)) ^ 2 =
        μ' * ((g' t 1 0 : ℝ) * (z : ℂ) + (g' t 1 1 : ℝ)) ^ 2 := by
      have := hv.symm.trans hv'
      exact mul_right_cancel₀ hdt this
    push_cast
    field_simp
    linear_combination -e2
  have := congrArg (fun x => g 1 * x) hone
  simpa using this.symm

/-- The velocity at time `0` of the curve `t ↦ g t • z` swept by a path of matrices through
`g 0 = 1` whose entries have derivatives `a'`, `b'`, `c'`, `d'` at `0`. -/
theorem hasDerivAt_sl2_path_zero (g : ℝ → SL(2, ℝ)) (hg0 : g 0 = 1) (a' b' c' d' : ℝ)
    (h00 : HasDerivAt (fun t => g t 0 0) a' 0) (h01 : HasDerivAt (fun t => g t 0 1) b' 0)
    (h10 : HasDerivAt (fun t => g t 1 0) c' 0) (h11 : HasDerivAt (fun t => g t 1 1) d' 0)
    (z : ℍ) :
    HasDerivAt (fun u => ((g u • z : ℍ) : ℂ))
      ((b' : ℂ) + ((a' : ℂ) - (d' : ℂ)) * (z : ℂ) - (c' : ℂ) * (z : ℂ) ^ 2) 0 := by
  have k00 : HasDerivAt (fun t => ((g t 0 0 : ℝ) : ℂ)) (a' : ℂ) 0 := h00.ofReal_comp
  have k01 : HasDerivAt (fun t => ((g t 0 1 : ℝ) : ℂ)) (b' : ℂ) 0 := h01.ofReal_comp
  have k10 : HasDerivAt (fun t => ((g t 1 0 : ℝ) : ℂ)) (c' : ℂ) 0 := h10.ofReal_comp
  have k11 : HasDerivAt (fun t => ((g t 1 1 : ℝ) : ℂ)) (d' : ℂ) 0 := h11.ofReal_comp
  have hnum : HasDerivAt (fun t => ((g t 0 0 : ℝ) : ℂ) * (z : ℂ) + ((g t 0 1 : ℝ) : ℂ))
      ((a' : ℂ) * (z : ℂ) + (b' : ℂ)) 0 := (k00.mul_const _).add k01
  have hden : HasDerivAt (fun t => ((g t 1 0 : ℝ) : ℂ) * (z : ℂ) + ((g t 1 1 : ℝ) : ℂ))
      ((c' : ℂ) * (z : ℂ) + (d' : ℂ)) 0 := (k10.mul_const _).add k11
  have hne := sl2_denom_ne_zero (g 0) z
  have h3 := hnum.div hden hne
  have heq : (fun u => ((g u • z : ℍ) : ℂ)) =
      (fun t => ((g t 0 0 : ℝ) : ℂ) * (z : ℂ) + ((g t 0 1 : ℝ) : ℂ)) /
        (fun t => ((g t 1 0 : ℝ) : ℂ) * (z : ℂ) + ((g t 1 1 : ℝ) : ℂ)) := by
    funext u
    simp [sl2_smul_coe]
  have key : (b' : ℂ) + ((a' : ℂ) - (d' : ℂ)) * (z : ℂ) - (c' : ℂ) * (z : ℂ) ^ 2 =
      (((a' : ℂ) * (z : ℂ) + (b' : ℂ)) * (((g 0 1 0 : ℝ) : ℂ) * (z : ℂ) + ((g 0 1 1 : ℝ) : ℂ)) -
        (((g 0 0 0 : ℝ) : ℂ) * (z : ℂ) + ((g 0 0 1 : ℝ) : ℂ)) * ((c' : ℂ) * (z : ℂ) + (d' : ℂ))) /
        (((g 0 1 0 : ℝ) : ℂ) * (z : ℂ) + ((g 0 1 1 : ℝ) : ℂ)) ^ 2 := by
    rw [hg0]
    simp
    ring
  rw [heq, key]
  exact h3

/-- The curve `t ↦ g t • z` is as smooth as the entries of the path of matrices `g`. -/
theorem contDiff_sl2_smul {n : WithTop ℕ∞} (g : ℝ → SL(2, ℝ))
    (hg : ∀ i j, ContDiff ℝ n fun t => g t i j) (z : ℍ) :
    ContDiff ℝ n fun u => ((g u • z : ℍ) : ℂ) := by
  have k : ∀ i j, ContDiff ℝ n fun t => ((g t i j : ℝ) : ℂ) := fun i j =>
    (Complex.ofRealCLM.contDiff (𝕜 := ℝ)).comp (hg i j)
  have heq : (fun u => ((g u • z : ℍ) : ℂ)) =
      fun t => (((g t 0 0 : ℝ) : ℂ) * (z : ℂ) + ((g t 0 1 : ℝ) : ℂ)) /
        (((g t 1 0 : ℝ) : ℂ) * (z : ℂ) + ((g t 1 1 : ℝ) : ℂ)) := by
    funext u
    simp [sl2_smul_coe]
  rw [heq]
  simp only [div_eq_mul_inv]
  refine ContDiff.mul ?_ (ContDiff.inv ?_ fun t => sl2_denom_ne_zero (g t) z)
  · exact ((k 0 0).mul contDiff_const).add (k 0 1)
  · exact ((k 1 0).mul contDiff_const).add (k 1 1)

/-- The derivative of a curve of the upper half-plane moved by a Möbius transformation `A`, at
a time where the curve is differentiable. -/
theorem deriv_sl2_smul (A : SL(2, ℝ)) (c : ℝ → ℍ) (s : ℝ)
    (h : DifferentiableAt ℝ (fun u => (c u : ℂ)) s) :
    deriv (fun u => ((A • c u : ℍ) : ℂ)) s =
      deriv (fun u => (c u : ℂ)) s / (((A 1 0 : ℝ) : ℂ) * (c s : ℂ) + ((A 1 1 : ℝ) : ℂ)) ^ 2 :=
  (hasDerivAt_sl2_smul A c _ s h.hasDerivAt).deriv

/-- A Möbius transformation `g` sends the velocity at time `0` of a differentiable curve `c` to
the vector `μ * v` exactly when this velocity is `μ * v` times the square of the denominator of
`g` at the point `c 0`. -/
theorem deriv_sl2_smul_eq_iff (g : SL(2, ℝ)) (c : ℝ → ℍ)
    (hd : DifferentiableAt ℝ (fun s => (c s : ℂ)) 0) (μ : ℝ) (v : ℂ) :
    deriv (fun s => ((g • c s : ℍ) : ℂ)) 0 = μ * v ↔
      deriv (fun s => (c s : ℂ)) 0 = μ * ((g 1 0 : ℝ) * (c 0 : ℂ) + (g 1 1 : ℝ)) ^ 2 * v := by
  rw [deriv_sl2_smul g c 0 hd, div_eq_iff (pow_ne_zero 2 (sl2_denom_ne_zero g (c 0)))]
  constructor <;> intro h <;> rw [h] <;> ring

/-- Moving a curve by a Möbius transformation `A` conjugates by `A` a matrix that follows its
direction from time `0` to time `t`. -/
theorem tangent_conj (A g : SL(2, ℝ)) (c : ℝ → ℍ) (t : ℝ) (μ : ℝ)
    (hd0 : DifferentiableAt ℝ (fun s => (c s : ℂ)) 0)
    (hdt : DifferentiableAt ℝ (fun s => (c s : ℂ)) t) (hz : g • c 0 = c t)
    (hv : deriv (fun s => (c s : ℂ)) 0 =
      μ * ((g 1 0 : ℝ) * (c 0 : ℂ) + (g 1 1 : ℝ)) ^ 2 * deriv (fun s => (c s : ℂ)) t) :
    deriv (fun s => ((A • c s : ℍ) : ℂ)) 0 =
      μ * (((A * g * A⁻¹) 1 0 : ℝ) * ((A • c 0 : ℍ) : ℂ) + ((A * g * A⁻¹) 1 1 : ℝ)) ^ 2 *
        deriv (fun s => ((A • c s : ℍ) : ℂ)) t := by
  rw [deriv_sl2_smul A c 0 hd0, deriv_sl2_smul A c t hdt, hv]
  have h1 := sl2_denom_mul (A * g) A⁻¹ (A • c 0)
  have h2 := sl2_denom_mul A g (c 0)
  have h3 := sl2_denom_inv A (c 0)
  rw [inv_smul_smul] at h1
  rw [hz] at h2
  have hA0 := sl2_denom_ne_zero A (c 0)
  have hAt := sl2_denom_ne_zero A (c t)
  have e1 : (((A⁻¹ 1 0 : ℝ) : ℂ) * ((A • c 0 : ℍ) : ℂ) + ((A⁻¹ 1 1 : ℝ) : ℂ)) =
      (((A 1 0 : ℝ) : ℂ) * (c 0 : ℂ) + ((A 1 1 : ℝ) : ℂ))⁻¹ :=
    eq_inv_of_mul_eq_one_left h3
  rw [h1, h2, e1]
  field_simp

/-- Following a curve backwards: if the matrices `g s` follow the direction of `c` from time `0`
to the times `s = 1 - t` and `s = 1`, then `g (1 - t) * (g 1)⁻¹` follows the direction of the
reversed curve from time `0` to time `t`. -/
theorem tangent_reverse (c : ℝ → ℍ) (g1 gt : SL(2, ℝ)) (t μ1 μt : ℝ) (hμ1 : 0 < μ1)
    (hz1 : g1 • c 0 = c 1) (hzt : gt • c 0 = c (1 - t))
    (hv1 : deriv (fun s => (c s : ℂ)) 0 =
      μ1 * ((g1 1 0 : ℝ) * (c 0 : ℂ) + (g1 1 1 : ℝ)) ^ 2 * deriv (fun s => (c s : ℂ)) 1)
    (hvt : deriv (fun s => (c s : ℂ)) 0 =
      μt * ((gt 1 0 : ℝ) * (c 0 : ℂ) + (gt 1 1 : ℝ)) ^ 2 * deriv (fun s => (c s : ℂ)) (1 - t)) :
    (gt * g1⁻¹) • c (1 - 0) = c (1 - t) ∧
    deriv (fun s => (c (1 - s) : ℂ)) 0 =
      ((μt / μ1 : ℝ) : ℂ) * (((gt * g1⁻¹) 1 0 : ℝ) * (c (1 - 0) : ℂ) + ((gt * g1⁻¹) 1 1 : ℝ)) ^ 2 *
        deriv (fun s => (c (1 - s) : ℂ)) t := by
  have hz1' : g1⁻¹ • c 1 = c 0 := by rw [← hz1, inv_smul_smul]
  constructor
  · rw [sub_zero, mul_smul, hz1', hzt]
  · have hr : ∀ u : ℝ, deriv (fun s => (c (1 - s) : ℂ)) u = -deriv (fun s => (c s : ℂ)) (1 - u) :=
      fun u => deriv_comp_const_sub (fun s => (c s : ℂ)) 1 u
    rw [hr, hr, sub_zero]
    have h1 := sl2_denom_mul gt g1⁻¹ (c 1)
    rw [hz1'] at h1
    have h3 := sl2_denom_inv g1 (c 0)
    rw [hz1] at h3
    have hne := sl2_denom_ne_zero g1 (c 0)
    have e1 : (((g1⁻¹ 1 0 : ℝ) : ℂ) * (c 1 : ℂ) + ((g1⁻¹ 1 1 : ℝ) : ℂ)) =
        (((g1 1 0 : ℝ) : ℂ) * (c 0 : ℂ) + ((g1 1 1 : ℝ) : ℂ))⁻¹ :=
      eq_inv_of_mul_eq_one_left h3
    rw [h1, e1]
    have hμ : (μ1 : ℂ) ≠ 0 := by exact_mod_cast hμ1.ne'
    have key := hv1.symm.trans hvt
    generalize ((g1 1 0 : ℝ) : ℂ) * (c 0 : ℂ) + ((g1 1 1 : ℝ) : ℂ) = D1 at hne key ⊢
    generalize ((gt 1 0 : ℝ) : ℂ) * (c 0 : ℂ) + ((gt 1 1 : ℝ) : ℂ) = Dt at key ⊢
    generalize deriv (fun s => (c s : ℂ)) 1 = v1 at key ⊢
    generalize deriv (fun s => (c s : ℂ)) (1 - t) = vt at key ⊢
    push_cast
    field_simp
    linear_combination -key

/-- The velocity at time `0` of the rotation flow `u ↦ rot (a * u) • z`. -/
theorem hasDerivAt_rot_smul_zero (a : ℝ) (z : ℍ) :
    HasDerivAt (fun u => ((rot (a * u) • z : ℍ) : ℂ)) ((a : ℂ) * (1 + (z : ℂ) ^ 2)) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => a * t) a 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul a
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (a * t)) 0 0 := by
    simpa using hlin.cos
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (a * t)) a 0 := by
    simpa using hlin.sin
  have hnsin : HasDerivAt (fun t : ℝ => -Real.sin (a * t)) (-a) 0 := hsin.fun_neg
  have h := hasDerivAt_sl2_path_zero (fun u => rot (a * u)) (by simp [rot_zero]) 0 a (-a) 0
    (by simpa [rot_apply] using hcos) (by simpa [rot_apply] using hsin)
    (by simpa [rot_apply] using hnsin) (by simpa [rot_apply] using hcos) z
  convert h using 1
  push_cast
  ring

/-- The rotation flow `u ↦ rot (a * u) • z` is smooth. -/
theorem contDiff_rot_smul {n : WithTop ℕ∞} (a : ℝ) (z : ℍ) :
    ContDiff ℝ n fun u => ((rot (a * u) • z : ℍ) : ℂ) := by
  refine contDiff_sl2_smul _ (fun i j => ?_) z
  fin_cases i <;> fin_cases j <;> simp [rot_apply] <;> fun_prop

/-- The velocity at time `0` of the dilation flow `u ↦ dil (a * u) • z`. -/
theorem hasDerivAt_dil_smul_zero (a : ℝ) (z : ℍ) :
    HasDerivAt (fun u => ((dil (a * u) • z : ℍ) : ℂ)) (2 * (a : ℂ) * (z : ℂ)) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => a * t) a 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul a
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (a * t)) a 0 := by
    simpa using hlin.exp
  have hexp' : HasDerivAt (fun t : ℝ => Real.exp (-(a * t))) (-a) 0 := by
    simpa using hlin.fun_neg.exp
  have h := hasDerivAt_sl2_path_zero (fun u => dil (a * u)) (by simp [dil_zero]) a 0 0 (-a)
    (by simpa [dil_apply] using hexp) (by simpa [dil_apply] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
    (by simpa [dil_apply] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
    (by simpa [dil_apply] using hexp') z
  convert h using 1
  push_cast
  ring

/-- The dilation flow `u ↦ dil (a * u) • z` is smooth. -/
theorem contDiff_dil_smul {n : WithTop ℕ∞} (a : ℝ) (z : ℍ) :
    ContDiff ℝ n fun u => ((dil (a * u) • z : ℍ) : ℂ) := by
  refine contDiff_sl2_smul _ (fun i j => ?_) z
  fin_cases i <;> fin_cases j <;> simp [dil_apply] <;> fun_prop

/-- The velocity at time `0` of the translation flow `u ↦ trans (b * u) • z`. -/
theorem hasDerivAt_trans_smul_zero (b : ℝ) (z : ℍ) :
    HasDerivAt (fun u => ((trans (b * u) • z : ℍ) : ℂ)) (b : ℂ) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => b * t) b 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul b
  have h := hasDerivAt_sl2_path_zero (fun u => trans (b * u)) (by simp [trans_zero]) 0 b 0 0
    (by simpa [trans_apply] using hasDerivAt_const (0 : ℝ) (1 : ℝ))
    (by simpa [trans_apply] using hlin)
    (by simpa [trans_apply] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
    (by simpa [trans_apply] using hasDerivAt_const (0 : ℝ) (1 : ℝ)) z
  convert h using 1
  push_cast
  ring

/-- The translation flow `u ↦ trans (b * u) • z` is smooth. -/
theorem contDiff_trans_smul {n : WithTop ℕ∞} (b : ℝ) (z : ℍ) :
    ContDiff ℝ n fun u => ((trans (b * u) • z : ℍ) : ℂ) := by
  refine contDiff_sl2_smul _ (fun i j => ?_) z
  fin_cases i <;> fin_cases j <;> simp [trans_apply] <;> fun_prop

/-- The matrix `-1` acts trivially on the upper half-plane. -/
theorem neg_one_smul_eq (z : ℍ) : (-1 : SL(2, ℝ)) • z = z := by
  apply UpperHalfPlane.ext
  rw [sl2_smul_coe]
  simp

/-- Opposite matrices act in the same way on the upper half-plane. -/
theorem neg_smul_eq (g : SL(2, ℝ)) (z : ℍ) : (-g) • z = g • z := by
  have h : -g = g * (-1) := by simp
  rw [h, mul_smul, neg_one_smul_eq]

/-- Along a one-parameter group `g`, the matrix `g t` moves the orbit `s ↦ g s • z` to the same
orbit with the time shifted by `t`: the velocity at time `0` of the moved orbit is the velocity
of the orbit at time `t`. -/
theorem deriv_flow_smul (g : ℝ → SL(2, ℝ)) (hadd : ∀ t s, g (t + s) = g t * g s) (z : ℍ)
    (t : ℝ) :
    deriv (fun s => ((g t • (g s • z) : ℍ) : ℂ)) 0 = deriv (fun u => ((g u • z : ℍ) : ℂ)) t := by
  have h : (fun s => ((g t • (g s • z) : ℍ) : ℂ)) = fun s => ((g (t + s) • z : ℍ) : ℂ) := by
    funext s
    rw [hadd, mul_smul]
  rw [h]
  have h2 := deriv_comp_const_add (fun u => ((g u • z : ℍ) : ℂ)) t 0
  simpa using h2

/-- The velocity of an orbit of a one-parameter group vanishes nowhere if it does not vanish at
time `0`. -/
theorem deriv_flow_ne_zero (g : ℝ → SL(2, ℝ)) (hg0 : g 0 = 1)
    (hadd : ∀ t s, g (t + s) = g t * g s) (z : ℍ) (v : ℂ)
    (h : HasDerivAt (fun u => ((g u • z : ℍ) : ℂ)) v 0) (hv : v ≠ 0) (t : ℝ) :
    deriv (fun u => ((g u • z : ℍ) : ℂ)) t ≠ 0 := by
  rw [(hasDerivAt_flow g hg0 hadd z v h t).deriv]
  exact div_ne_zero hv (pow_ne_zero 2 (sl2_denom_ne_zero (g t) z))

/-- The rotations fix the point `i`. -/
theorem rot_smul_I (φ : ℝ) : rot φ • UpperHalfPlane.I = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  rw [rot_smul_coe, UpperHalfPlane.coe_I]
  have hne := sl2_denom_ne_zero (rot φ) UpperHalfPlane.I
  simp only [rot_apply, UpperHalfPlane.coe_I] at hne
  have hne' : -(Real.sin φ : ℂ) * Complex.I + (Real.cos φ : ℂ) ≠ 0 := by
    simpa using hne
  rw [div_eq_iff hne']
  linear_combination (Real.sin φ : ℂ) * Complex.I_mul_I

/-- A full turn of the rotation matrices is the identity. -/
theorem rot_two_pi : rot (2 * Real.pi) = 1 := by
  rw [two_mul, rot_add, rot_pi]
  simp

/-- The rotation flow `u ↦ rot (π * u) • z` has period `1`: the rotation matrix of angle `π` is
`-1`, which acts trivially. -/
theorem rot_pi_mul_add_one_smul (z : ℍ) (t : ℝ) :
    rot (Real.pi * (t + 1)) • z = rot (Real.pi * t) • z := by
  rw [mul_add, mul_one, rot_add, rot_pi, mul_neg_one, neg_smul_eq]

/-- The velocity of the rotation flow through a point other than `i` vanishes nowhere. -/
theorem deriv_rot_smul_ne_zero (a : ℝ) (ha : a ≠ 0) (z : ℍ) (hz : z ≠ UpperHalfPlane.I) (t : ℝ) :
    deriv (fun u => ((rot (a * u) • z : ℍ) : ℂ)) t ≠ 0 := by
  refine deriv_flow_ne_zero (fun u => rot (a * u)) (by simp [rot_zero])
    (fun t s => by rw [mul_add, rot_add]) z _ (hasDerivAt_rot_smul_zero a z) ?_ t
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have h1 : (z : ℂ) - Complex.I ≠ 0 := by
    intro h
    apply hz
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_I]
    linear_combination h
  have h2 : (z : ℂ) + Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    have := z.im_pos
    have him' : z.im + 1 = 0 := him
    linarith
  have h3 : (1 : ℂ) + (z : ℂ) ^ 2 = ((z : ℂ) - Complex.I) * ((z : ℂ) + Complex.I) := by
    linear_combination Complex.I_mul_I
  rw [h3]
  exact mul_ne_zero ha' (mul_ne_zero h1 h2)

/-! ### Lifts of curves and quotients of the upper half-plane -/

/-- Two continuous lifts of the same map, through a local homeomorphism `p` defined on a Hausdorff
space, agree on a connected space as soon as they agree at one point. -/
theorem lift_unique {S Y A : Type*} [TopologicalSpace S] [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace A] [PreconnectedSpace A] (p : Y → S) (hp : IsLocalHomeomorph p)
    (c c' : A → Y) (hc : Continuous c) (hc' : Continuous c') (hpc : ∀ t, p (c t) = p (c' t))
    (a : A) (h0 : c a = c' a) : c = c' :=
  (T2Space.isSeparatedMap p).eq_of_comp_eq hp.isLocallyInjective hc hc' (funext hpc) a h0

/-- A curve of the upper half-plane is continuous when it is continuous as a curve of complex
numbers. -/
theorem continuous_of_coe {X : Type*} [TopologicalSpace X] (c : X → ℍ)
    (h : Continuous fun t => (c t : ℂ)) : Continuous c :=
  UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr h

/-- The quotient map of a group action is a local homeomorphism when every point has a
neighbourhood on which no element of the group moves a point to another point. -/
theorem isLocalHomeomorph_quotient_mk {Γ T : Type*} [Group Γ] [TopologicalSpace T]
    [MulAction Γ T] [ContinuousConstSMul Γ T]
    (h : ∀ z : T, ∃ U ∈ 𝓝 z, ∀ g : Γ, ∀ u ∈ U, g • u ∈ U → g • u = u) :
    IsLocalHomeomorph (Quotient.mk (MulAction.orbitRel Γ T)) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro z
  obtain ⟨U, hU, hinj⟩ := h z
  refine ⟨interior U, interior_mem_nhds.mpr hU, ?_⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuous_quot_mk.comp continuous_subtype_val
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hxy' : Quotient.mk (MulAction.orbitRel Γ T) x = Quotient.mk (MulAction.orbitRel Γ T) y :=
      hxy
    rw [Quotient.eq] at hxy'
    obtain ⟨g, hg⟩ := hxy'
    have hg' : g • y = x := hg
    have := hinj g y (interior_subset hy) (by rw [hg']; exact interior_subset hx)
    exact Subtype.ext (hg'.symm.trans this)
  · exact isOpenMap_quotient_mk'_mul.comp isOpen_interior.isOpenMap_subtype_val

/-- A Möbius transformation that fixes every point near a point of the upper half-plane is
given by the matrix `1` or `-1`. -/
theorem sl2_eq_one_or_neg_one_of_eventually_fix (g : SL(2, ℝ)) (z : ℍ)
    (h : ∀ᶠ u in 𝓝 z, g • u = u) : g = 1 ∨ g = -1 := by
  have hz : g • z = z := h.self_of_nhds
  have hcont : Continuous fun u : ℝ => trans u • z := by
    refine continuous_of_coe _ ?_
    simp only [trans_smul_coe]
    fun_prop
  have h0 : trans 0 • z = z := by rw [trans_zero, one_smul]
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), g • (trans u • z) = trans u • z := by
    have : Filter.Tendsto (fun u : ℝ => trans u • z) (𝓝 0) (𝓝 z) := by
      have := hcont.tendsto 0
      rwa [h0] at this
    exact this.eventually h
  have hd : HasDerivAt (fun u : ℝ => ((trans u • z : ℍ) : ℂ)) 1 0 := by
    simp only [trans_smul_coe]
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_add (z : ℂ)
    simpa using this
  have hd1 := hasDerivAt_sl2_smul g (fun u => trans u • z) 1 0 hd
  have hd2 : HasDerivAt (fun u : ℝ => ((g • (trans u • z) : ℍ) : ℂ)) 1 0 := by
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hev] with u hu
    rw [hu]
  have huniq := hd1.unique hd2
  rw [h0] at huniq
  have hne := sl2_denom_ne_zero g z
  refine sl2_eq_one_or_neg_one_of_fix g z hz 1 one_pos ?_
  rw [div_eq_iff (pow_ne_zero 2 hne), one_mul] at huniq
  rw [← huniq]
  simp


/-- The imaginary part of the image of a point under a Möbius transformation. -/
theorem sl2_smul_im (g : SL(2, ℝ)) (z : ℍ) :
    (g • z).im = z.im / ((g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2) := by
  have h := UpperHalfPlane.im_smul_eq_div_normSq (g : GL (Fin 2) ℝ) z
  have h2 : ((g : GL (Fin 2) ℝ) • z) = g • z := rfl
  rw [h2] at h
  rw [h]
  have hd : Complex.normSq (UpperHalfPlane.denom (g : GL (Fin 2) ℝ) z) =
      (g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2 := by
    simp [UpperHalfPlane.denom, Complex.normSq_apply]
    ring
  rw [hd]
  simp

/-- A Möbius transformation that commutes with the exponential map on the upper half-plane
does not lower the imaginary part of a point of imaginary part at most `2 π`. -/
theorem im_le_smul_im_of_exp (h : SL(2, ℝ))
    (hh : ∀ u : ℍ, Complex.exp ((h • u : ℍ) : ℂ) = Complex.exp (u : ℂ)) (u : ℍ)
    (hu : u.im ≤ 2 * Real.pi) : u.im ≤ (h • u).im := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hh u)
  have him : (h • u).im = u.im + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have hpos := (h • u).im_pos
  have hpi := Real.pi_pos
  have hn0 : (0 : ℤ) ≤ n := by
    by_contra hneg
    have hle : n ≤ -1 := by omega
    have hle' : (n : ℝ) ≤ -1 := by exact_mod_cast hle
    nlinarith
  have hn0' : (0 : ℝ) ≤ n := by exact_mod_cast hn0
  rw [him]
  nlinarith

/-- A Möbius transformation that commutes with the exponential map on the upper half-plane has
a vanishing lower left entry, and a lower right entry of absolute value at most `1`. -/
theorem sl2_entries_of_exp (h : SL(2, ℝ))
    (hh : ∀ u : ℍ, Complex.exp ((h • u : ℍ) : ℂ) = Complex.exp (u : ℂ)) :
    h 1 0 = 0 ∧ (h 1 1) ^ 2 ≤ 1 := by
  have key : ∀ x : ℝ, (h 1 0 * x + h 1 1) ^ 2 + (h 1 0) ^ 2 ≤ 1 := by
    intro x
    let u : ℍ := ⟨⟨x, 1⟩, by simp⟩
    have hu : u.im ≤ 2 * Real.pi := by
      have : u.im = 1 := rfl
      rw [this]
      have := Real.two_le_pi
      linarith
    have h1 := im_le_smul_im_of_exp h hh u hu
    rw [sl2_smul_im] at h1
    have hre : u.re = x := rfl
    have him : u.im = 1 := rfl
    rw [hre, him] at h1
    have hden : 0 < (h 1 0 * x + h 1 1) ^ 2 + (h 1 0 * 1) ^ 2 := by
      have hne := sl2_denom_ne_zero h u
      by_contra hle
      have h0 : (h 1 0 * x + h 1 1) ^ 2 + (h 1 0 * 1) ^ 2 = 0 := by
        have : 0 ≤ (h 1 0 * x + h 1 1) ^ 2 + (h 1 0 * 1) ^ 2 := by positivity
        linarith
      have ha : h 1 0 * x + h 1 1 = 0 := by
        nlinarith [sq_nonneg (h 1 0 * x + h 1 1), sq_nonneg (h 1 0 * 1)]
      have hb : h 1 0 = 0 := by nlinarith [sq_nonneg (h 1 0 * x + h 1 1), sq_nonneg (h 1 0 * 1)]
      apply hne
      apply Complex.ext
      · simp
        have : u.re = x := rfl
        rw [this]
        exact ha
      · simp [hb]
    rw [le_div_iff₀ hden] at h1
    nlinarith
  have hc : h 1 0 = 0 := by
    by_contra hne
    have h2 := key ((1 - h 1 1) / h 1 0)
    have e : h 1 0 * ((1 - h 1 1) / h 1 0) + h 1 1 = 1 := by
      field_simp
      ring
    rw [e] at h2
    have : 0 < (h 1 0) ^ 2 := by positivity
    linarith
  refine ⟨hc, ?_⟩
  have h3 := key 0
  rw [hc] at h3
  simpa using h3

/-- A Möbius transformation that commutes with the exponential map on the upper half-plane is
given by the matrix `1` or `-1`: the translations `z ↦ z + 2 π i n` that preserve the
exponential are not Möbius transformations with real coefficients. -/
theorem sl2_eq_one_or_neg_one_of_exp (g : SL(2, ℝ))
    (hg : ∀ u : ℍ, Complex.exp ((g • u : ℍ) : ℂ) = Complex.exp (u : ℂ)) : g = 1 ∨ g = -1 := by
  have hg' : ∀ u : ℍ, Complex.exp ((g⁻¹ • u : ℍ) : ℂ) = Complex.exp (u : ℂ) := by
    intro u
    have := hg (g⁻¹ • u)
    rw [smul_inv_smul] at this
    exact this.symm
  obtain ⟨hc, hd⟩ := sl2_entries_of_exp g hg
  obtain ⟨-, ha⟩ := sl2_entries_of_exp g⁻¹ hg'
  have hinv : (g⁻¹ : SL(2, ℝ)) 1 1 = g 0 0 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp
  rw [hinv] at ha
  have hdet := sl2_det g
  rw [hc] at hdet
  simp at hdet
  have had : g 0 0 = g 1 1 := by nlinarith
  have hd1 : g 1 1 * g 1 1 = 1 := by rw [had] at hdet; exact hdet
  -- the upper right entry vanishes
  have hb : g 0 1 = 0 := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hg UpperHalfPlane.I)
    rw [sl2_smul_coe, hc, had] at hn
    have hd11 : ((g 1 1 : ℝ) : ℂ) ≠ 0 := by
      have : g 1 1 ≠ 0 := by
        intro h0
        rw [h0] at hd1
        simp at hd1
      exact_mod_cast this
    simp only [Complex.ofReal_zero, zero_mul, zero_add, UpperHalfPlane.coe_I] at hn
    rw [div_eq_iff hd11] at hn
    have hre := congrArg Complex.re hn
    simp at hre
    exact hre
  have h11 : g 1 1 = 1 ∨ g 1 1 = -1 := by
    have : (g 1 1 - 1) * (g 1 1 + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases h11 with h | h
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [had, hb, hc, h]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [had, hb, hc, h]

/-- Every neighbourhood of a point of the upper half-plane contains another point. -/
theorem exists_ne_mem_nhds (z : ℍ) (U : Set ℍ) (hU : U ∈ 𝓝 z) : ∃ u ∈ U, u ≠ z := by
  have hcont : Continuous fun u : ℝ => trans u • z := by
    refine continuous_of_coe _ ?_
    simp only [trans_smul_coe]
    fun_prop
  have h0 : trans 0 • z = z := by rw [trans_zero, one_smul]
  have hmem : (fun u : ℝ => trans u • z) ⁻¹' U ∈ 𝓝 (0 : ℝ) := by
    apply hcont.continuousAt
    change U ∈ 𝓝 (trans 0 • z)
    rw [h0]
    exact hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  have hin : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  refine ⟨trans (ε / 2) • z, hball hin, fun h => ?_⟩
  have h2 := congrArg (fun w : ℍ => (w : ℂ).re) h
  simp only [trans_smul_coe, Complex.add_re, Complex.ofReal_re] at h2
  linarith

/-- The inverse of a translation matrix. -/
theorem trans_neg (b : ℝ) : (trans b)⁻¹ = trans (-b) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← trans_add, add_neg_cancel, trans_zero]

/-- The integral powers of a translation matrix. -/
theorem trans_zpow (b : ℝ) (n : ℤ) : trans b ^ n = trans (n * b) := by
  induction n using Int.induction_on with
  | zero => simp [trans_zero]
  | succ k ih =>
    rw [zpow_add_one, ih, ← trans_add]
    congr 1
    push_cast
    ring
  | pred k ih =>
    rw [zpow_sub_one, ih, trans_neg, ← trans_add]
    congr 1
    push_cast
    ring

/-- The group generated by the translation `z ↦ z + 1` moves no point of the upper half-plane
to another point at horizontal distance less than `1 / 2` from it. -/
theorem trans_wandering (z : ℍ) :
    ∃ U ∈ 𝓝 z, ∀ g : Subgroup.zpowers (trans 1), ∀ u ∈ U, g • u ∈ U → g • u = u := by
  refine ⟨{u : ℍ | |u.re - z.re| < 1 / 2}, ?_, ?_⟩
  · have hopen : IsOpen {u : ℍ | |u.re - z.re| < 1 / 2} := by
      have hc : Continuous fun u : ℍ => |u.re - z.re| :=
        (UpperHalfPlane.continuous_re.sub continuous_const).abs
      exact isOpen_lt hc continuous_const
    exact hopen.mem_nhds (by simp)
  · rintro ⟨g, hg⟩ u hu hgu
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hsm : (⟨trans 1 ^ n, hg⟩ : Subgroup.zpowers (trans 1)) • u = trans (n * 1) • u := by
      rw [← trans_zpow]
      rfl
    rw [hsm] at hgu ⊢
    have hre : (trans (n * 1) • u).re = u.re + n := by
      have h := congrArg Complex.re (trans_smul_coe ((n : ℝ) * 1) u)
      simpa using h
    have hu' : |u.re - z.re| < 1 / 2 := hu
    have hgu' : |(trans (n * 1) • u).re - z.re| < 1 / 2 := hgu
    rw [hre] at hgu'
    have hn : |(n : ℝ)| < 1 := by
      have h1 := abs_lt.mp hu'
      have h2 := abs_lt.mp hgu'
      rw [abs_lt]
      constructor <;> linarith
    have hn0 : n = 0 := by
      have : |n| < 1 := by exact_mod_cast hn
      exact Int.abs_lt_one_iff.mp this
    rw [hn0]
    simp [trans_zero]

/-- A group of Möbius transformations that moves no point of the upper half-plane to another
point near it is a discrete subgroup of `SL(2, ℝ)`. -/
theorem discreteTopology_of_wandering (Γ : Subgroup SL(2, ℝ))
    (h : ∀ z : ℍ, ∃ U ∈ 𝓝 z, ∀ g : Γ, ∀ u ∈ U, g • u ∈ U → g • u = u) : DiscreteTopology Γ := by
  obtain ⟨U, hU, hw⟩ := h UpperHalfPlane.I
  have hcont : Filter.Tendsto (fun q : SL(2, ℝ) × ℍ => q.1 • q.2)
      (𝓝 (1 : SL(2, ℝ)) ×ˢ 𝓝 UpperHalfPlane.I) (𝓝 UpperHalfPlane.I) := by
    have h1 := (continuous_smul (M := SL(2, ℝ)) (X := ℍ)).tendsto ((1 : SL(2, ℝ)), UpperHalfPlane.I)
    rw [nhds_prod_eq] at h1
    simpa using h1
  have hev : ∀ᶠ g in 𝓝 (1 : SL(2, ℝ)), ∀ᶠ u in 𝓝 UpperHalfPlane.I, g • u ∈ U :=
    (hcont.eventually hU).curry
  have hne : (1 : SL(2, ℝ)) ≠ -1 := by
    intro h1
    have h2 := congrArg (fun g : SL(2, ℝ) => g 0 0) h1
    simp at h2
    linarith
  obtain ⟨O, hOV, hO, h1O⟩ := mem_nhds_iff.mp (Filter.inter_mem hev (isOpen_ne.mem_nhds hne))
  refine discreteTopology_of_isOpen_singleton_one ?_
  have hset : ({1} : Set Γ) = Subtype.val ⁻¹' O := by
    ext g
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    constructor
    · rintro rfl
      exact h1O
    · intro hg
      have hgV : ∀ᶠ u in 𝓝 UpperHalfPlane.I, (g : SL(2, ℝ)) • u ∈ U := (hOV hg).1
      have hgne : (g : SL(2, ℝ)) ≠ -1 := (hOV hg).2
      have hfix : ∀ᶠ u in 𝓝 UpperHalfPlane.I, (g : SL(2, ℝ)) • u = u := by
        filter_upwards [hgV, hU] with u hmem huU
        have hgu := hw g u huU (by rw [Subgroup.smul_def]; exact hmem)
        rwa [Subgroup.smul_def] at hgu
      rcases sl2_eq_one_or_neg_one_of_eventually_fix (g : SL(2, ℝ)) UpperHalfPlane.I hfix
        with h1 | h1
      · exact Subtype.ext h1
      · exact absurd h1 hgne
  rw [hset]
  exact hO.preimage continuous_subtype_val

/-! ### Covering maps and developments -/

/-- The identity map is a covering map. -/
theorem isCoveringMap_id {Y : Type*} [TopologicalSpace Y] : IsCoveringMap (id : Y → Y) := by
  refine IsCoveringMap.mk id (fun _ => PUnit.{1}) (fun _ =>
    { toOpenPartialHomeomorph := (Homeomorph.prodPUnit Y).symm.toOpenPartialHomeomorph
      baseSet := Set.univ
      open_baseSet := isOpen_univ
      source_eq := by simp
      target_eq := by simp
      proj_toFun := fun p _ => rfl }) fun x => Set.mem_univ x

/-- A Möbius transformation that preserves a local homeomorphism defined on the upper half-plane
and has a fixed point is given by the matrix `1` or `-1`. -/
theorem sl2_eq_one_or_neg_one_of_isLocalHomeomorph {S : Type*} [TopologicalSpace S] (p : ℍ → S)
    (hloc : IsLocalHomeomorph p) (g : SL(2, ℝ)) (hg : ∀ u, p (g • u) = p u) (z : ℍ)
    (hz : g • z = z) : g = 1 ∨ g = -1 := by
  obtain ⟨U, hU, hzU, hinj⟩ := hloc.isLocallyInjective z
  refine sl2_eq_one_or_neg_one_of_eventually_fix g z ?_
  have hcont : Filter.Tendsto (fun u : ℍ => g • u) (𝓝 z) (𝓝 z) := by
    have h := (continuous_const_smul g).tendsto z
    rwa [hz] at h
  filter_upwards [hU.mem_nhds hzU, hcont (hU.mem_nhds hzU)] with u hu hgu
  exact hinj hgu hu (hg u)


/-- A quotient map from the upper half-plane that is a local homeomorphism and whose fibres are
the orbits of a group of Möbius transformations is a covering map. -/
theorem isCoveringMap_of_orbits {S : Type*} [TopologicalSpace S] (Δ : Subgroup SL(2, ℝ))
    (p : ℍ → S) (hq : IsQuotientMap p) (hloc : IsLocalHomeomorph p)
    (hfib : ∀ z w : ℍ, p z = p w ↔ ∃ g ∈ Δ, g • z = w) : IsCoveringMap p := by
  -- the transformations of the upper half-plane given by the elements of the group
  let G : Subgroup (Equiv.Perm ℍ) := Δ.map (MulAction.toPermHom SL(2, ℝ) ℍ)
  have hG : ∀ σ : G, ∃ g ∈ Δ, ∀ z : ℍ, σ • z = g • z := by
    rintro ⟨σ, g, hg, rfl⟩
    exact ⟨g, hg, fun z => rfl⟩
  have hpres : ∀ g ∈ Δ, ∀ u : ℍ, p (g • u) = p u := fun g hg u =>
    ((hfib u (g • u)).mpr ⟨g, hg, rfl⟩).symm
  have htriv : ∀ g ∈ Δ, ∀ u : ℍ, g • u = u → ∀ z : ℍ, g • z = z := by
    intro g hg u hu z
    rcases sl2_eq_one_or_neg_one_of_isLocalHomeomorph p hloc g (hpres g hg) u hu with h | h
    · rw [h, one_smul]
    · rw [h, neg_one_smul_eq]
  have : ContinuousConstSMul G ℍ := ⟨fun σ => by
    obtain ⟨g, -, hgz⟩ := hG σ
    have : (fun z : ℍ => σ • z) = fun z => g • z := funext hgz
    rw [this]
    exact continuous_const_smul g⟩
  have hfG : ∀ {e₁ e₂ : ℍ}, p e₁ = p e₂ ↔ e₁ ∈ MulAction.orbit G e₂ := by
    intro e₁ e₂
    constructor
    · intro h
      obtain ⟨g, hg, hge⟩ := (hfib e₂ e₁).mp h.symm
      exact ⟨⟨MulAction.toPermHom SL(2, ℝ) ℍ g, g, hg, rfl⟩, hge⟩
    · rintro ⟨σ, rfl⟩
      obtain ⟨g, hg, hgz⟩ := hG σ
      show p (σ • e₂) = p e₂
      rw [hgz, hpres g hg]
  have hdisj : ∀ e : ℍ, ∃ U ∈ 𝓝 e, ∀ σ : G, ((σ • ·) '' U ∩ U).Nonempty → σ • e = e := by
    intro e
    obtain ⟨U, hU, heU, hinj⟩ := hloc.isLocallyInjective e
    refine ⟨U, hU.mem_nhds heU, fun σ => ?_⟩
    rintro ⟨_, ⟨u, hu, rfl⟩, hσu⟩
    obtain ⟨g, hg, hgz⟩ := hG σ
    have hfix : g • u = u := by
      rw [← hgz]
      refine hinj hσu hu ?_
      show p (σ • u) = p u
      rw [hgz, hpres g hg]
    rw [hgz]
    exact htriv g hg u hfix e
  have hcov := hq.isCoveringMapOn_of_smul_disjoint (G := G) hfG hdisj
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  convert hcov
  symm
  refine Set.eq_univ_of_forall fun s => ?_
  obtain ⟨e, rfl⟩ := hq.surjective s
  refine ⟨e, ?_, rfl⟩
  show MulAction.stabilizer G e = ⊥
  rw [Subgroup.eq_bot_iff_forall]
  intro σ hσ
  obtain ⟨g, hg, hgz⟩ := hG σ
  have hfix : g • e = e := by
    rw [← hgz]
    exact hσ
  apply Subtype.ext
  apply Equiv.ext
  intro z
  show σ • z = z
  rw [hgz]
  exact htriv g hg e hfix z


/-- The inverse of a dilation matrix. -/
theorem dil_neg (s : ℝ) : (dil s)⁻¹ = dil (-s) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← dil_add, add_neg_cancel, dil_zero]

/-- The integral powers of a dilation matrix. -/
theorem dil_zpow (s : ℝ) (n : ℤ) : dil s ^ n = dil (n * s) := by
  induction n using Int.induction_on with
  | zero => simp [dil_zero]
  | succ k ih =>
    rw [zpow_add_one, ih, ← dil_add]
    congr 1
    push_cast
    ring
  | pred k ih =>
    rw [zpow_sub_one, ih, dil_neg, ← dil_add]
    congr 1
    push_cast
    ring

/-- The group generated by the dilation `z ↦ exp (2 s) * z`, for `s ≠ 0`, moves no point of the
upper half-plane to another point near it. -/
theorem dil_wandering (s : ℝ) (hs : s ≠ 0) (z : ℍ) :
    ∃ U ∈ 𝓝 z, ∀ g : Subgroup.zpowers (dil s), ∀ u ∈ U, g • u ∈ U → g • u = u := by
  refine ⟨{u : ℍ | |Real.log u.im - Real.log z.im| < |s|}, ?_, ?_⟩
  · have hopen : IsOpen {u : ℍ | |Real.log u.im - Real.log z.im| < |s|} := by
      have hc : Continuous fun u : ℍ => |Real.log u.im - Real.log z.im| :=
        ((UpperHalfPlane.continuous_im.log fun u => u.im_pos.ne').sub continuous_const).abs
      exact isOpen_lt hc continuous_const
    exact hopen.mem_nhds (by simpa using abs_pos.mpr hs)
  · rintro ⟨g, hg⟩ u hu hgu
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hsm : (⟨dil s ^ n, hg⟩ : Subgroup.zpowers (dil s)) • u = dil (n * s) • u := by
      rw [← dil_zpow]
      rfl
    rw [hsm] at hgu ⊢
    have him : (dil (n * s) • u).im = Real.exp (2 * (n * s)) * u.im := by
      have h := congrArg Complex.im (dil_smul_coe ((n : ℝ) * s) u)
      rw [Complex.im_ofReal_mul] at h
      exact h
    have hu' : |Real.log u.im - Real.log z.im| < |s| := hu
    have hgu' : |Real.log (dil (n * s) • u).im - Real.log z.im| < |s| := hgu
    rw [him, Real.log_mul (Real.exp_pos _).ne' u.im_pos.ne', Real.log_exp] at hgu'
    have hn : |(n : ℝ)| < 1 := by
      have h1 := abs_lt.mp hu'
      have h2 := abs_lt.mp hgu'
      have h3 : |2 * ((n : ℝ) * s)| < 2 * |s| := by
        rw [abs_lt]
        constructor <;> linarith
      rw [abs_mul, abs_mul, abs_two] at h3
      by_contra hcon
      push Not at hcon
      have : |s| ≤ |(n : ℝ)| * |s| := le_mul_of_one_le_left (abs_nonneg s) hcon
      linarith
    have hn0 : n = 0 := by
      have : |n| < 1 := by exact_mod_cast hn
      exact Int.abs_lt_one_iff.mp this
    rw [hn0]
    simp [dil_zero]


/-- The image of a covering map is closed. -/
theorem mem_range_of_isCoveringMap {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X} (hf : IsCoveringMap f) {x : X} (hx : x ∈ closure (Set.range f)) :
    x ∈ Set.range f := by
  obtain ⟨-, U, hxU, hU, -, H, -⟩ := hf x
  obtain ⟨_, hyU, e, rfl⟩ := mem_closure_iff.mp hx U hU hxU
  obtain ⟨e', he'⟩ := (H ⟨e, hyU⟩).2
  exact ⟨e', he'⟩

end Teichmuller
