import Canon.Lemmas.Links5.Proofs.DiagramPath.Openness
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Interpolations of the stages of a family

The stages of a family of framed curves and squares are interpolated with one of them. Corrections
near the ends of the curves keep velocities and framings on moving lines.

## Main definitions

* `Links5.DiagramPath.cut`, `Links5.DiagramPath.ramp`: functions for the two ends of the unit
  interval.
* `Links5.DiagramPath.twist`: what keeps a vector on a moving line.
* `Links5.DiagramPath.Family.blend`: the interpolations with corrections.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace Links5.DiagramPath

/-! ### Cut-off functions at the ends of the unit interval -/

/-- A smooth function that is `1` at the end `b` of the unit interval and vanishes near the other
one. -/
def cut (b : Fin 2) (t : ℝ) : ℝ := Real.smoothTransition (if b = 1 then 3 * t - 1 else 2 - 3 * t)

/-- The cut-off functions are smooth. -/
theorem contDiff_cut (b : Fin 2) : ContDiff ℝ ∞ (cut b) := by
  unfold cut
  split_ifs <;> exact Real.smoothTransition.contDiff.comp (by fun_prop)

/-- At its end a cut-off function is `1`. -/
theorem cut_self (b : Fin 2) : cut b ((b : ℕ) : ℝ) = 1 :=
  Real.smoothTransition.one_of_one_le (by fin_cases b <;> norm_num)

/-- Near the other end a cut-off function vanishes. -/
theorem eventually_cut_eq_zero {b b' : Fin 2} (h : b ≠ b') :
    ∀ᶠ t in 𝓝 ((b' : ℕ) : ℝ), cut b t = 0 := by
  fin_cases b <;> fin_cases b' <;> first | exact absurd rfl h | skip
  · filter_upwards [lt_mem_nhds (show (2 / 3 : ℝ) < (((1 : Fin 2) : ℕ) : ℝ) by norm_num)] with t ht
    exact Real.smoothTransition.zero_of_nonpos (by simp; linarith)
  · filter_upwards [gt_mem_nhds (show (((0 : Fin 2) : ℕ) : ℝ) < (1 / 3 : ℝ) by norm_num)] with t ht
    exact Real.smoothTransition.zero_of_nonpos (by simp; linarith)

/-- The values of the cut-off functions at the ends. -/
theorem cut_end (b b' : Fin 2) : cut b ((b' : ℕ) : ℝ) = if b = b' then 1 else 0 := by
  split_ifs with h
  · rw [h, cut_self]
  · exact (eventually_cut_eq_zero h).self_of_nhds

/-- A smooth function that vanishes at both ends of the unit interval, with the derivative `1` at
the end `b`, and vanishes near the other one. -/
def ramp (b : Fin 2) (t : ℝ) : ℝ := (t - ((b : ℕ) : ℝ)) * cut b t

/-- The functions with given derivatives at the ends are smooth. -/
theorem contDiff_ramp (b : Fin 2) : ContDiff ℝ ∞ (ramp b) :=
  (contDiff_id.sub contDiff_const).mul (contDiff_cut b)

/-- The functions with given derivatives at the ends vanish there. -/
theorem ramp_end (b b' : Fin 2) : ramp b ((b' : ℕ) : ℝ) = 0 := by
  by_cases h : b = b'
  · rw [h, ramp, sub_self, zero_mul]
  · rw [ramp, (eventually_cut_eq_zero h).self_of_nhds, mul_zero]

/-- The derivatives at the ends. -/
theorem deriv_ramp_end (b b' : Fin 2) :
    deriv (ramp b) ((b' : ℕ) : ℝ) = if b = b' then 1 else 0 := by
  split_ifs with h
  · subst h
    have h1 := ((hasDerivAt_id' ((b : ℕ) : ℝ)).sub_const ((b : ℕ) : ℝ)).mul
      (((contDiff_cut b).differentiable (by simp)) ((b : ℕ) : ℝ)).hasDerivAt
    exact h1.deriv.trans (by simp [cut_self])
  · have h1 : ramp b =ᶠ[𝓝 ((b' : ℕ) : ℝ)] fun _ => 0 :=
      (eventually_cut_eq_zero h).mono fun t ht => by rw [ramp, ht, mul_zero]
    rw [h1.deriv_eq, deriv_const]

/-! ### Vectors on moving lines -/

section Twist

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The factor of the vector `v` in the direction of `w`. -/
def scale (w v : F) : ℝ := ⟪w, v⟫ / ⟪w, w⟫

/-- The factor of a multiple. -/
theorem scale_smul {w : F} (hw : w ≠ 0) (a : ℝ) : scale w (a • w) = a := by
  rw [scale, inner_smul_right, mul_div_cancel_right₀ _ (inner_self_ne_zero.2 hw)]

/-- What keeps a vector on a line when the line and the vector are interpolated. -/
def twist (w v w' v' : F) : F := (scale w v - scale w' v') • (w - w')

/-- Nothing is corrected when nothing moves. -/
theorem twist_self (w v : F) : twist w v w v = 0 := by rw [twist, sub_self, zero_smul]

/-- Corrected interpolations of multiples of two vectors are multiples of the interpolations of
these. -/
theorem sub_twist {w w' : F} (hw : w ≠ 0) (hw' : w' ≠ 0) (a a' l : ℝ) :
    (1 - l) • a • w + l • a' • w' - (l * (1 - l)) • twist w (a • w) w' (a' • w') =
      ((1 - l) * a + l * a') • ((1 - l) • w + l • w') := by
  rw [twist, scale_smul hw, scale_smul hw']
  module

/-- Corrections depend continuously on lines and vectors. -/
theorem continuous_twist {A : Type*} [TopologicalSpace A] {w v : F} {w' v' : A → F}
    (h : Continuous w') (h' : Continuous v') (hw : ∀ a, w' a ≠ 0) :
    Continuous fun a => twist w v (w' a) (v' a) :=
  (continuous_const.sub ((h.inner h').div (h.inner h) fun a => inner_self_ne_zero.2 (hw a))).smul
    (continuous_const.sub h)

end Twist

/-! ### Blends of a family -/

namespace Family

variable {ι κ F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Family ℝ ι κ F) (s₀ : ℝ)
  (D G : ι → Fin 2 → ℝ → F) (hD : ∀ i b, Continuous (D i b)) (hG : ∀ i b, Continuous (G i b))

/-- Interpolations of stages are continuous. -/
theorem continuous_mix {Z E : Type*} [TopologicalSpace Z] [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [Module ℝ E] [ContinuousSMul ℝ E] {g : ℝ → Z → E}
    (h : Continuous fun z : ℝ × Z => g z.1 z.2) (s₀ : ℝ) :
    Continuous fun z : (ℝ × ℝ) × Z => (1 - z.1.2) • g s₀ z.2 + z.1.2 • g z.1.1 z.2 :=
  ((continuous_const.sub continuous_fst.snd).smul (h.comp (f := fun z : (ℝ × ℝ) × Z => (s₀, z.2))
    (by fun_prop))).add (continuous_fst.snd.smul (h.comp
      (f := fun z : (ℝ × ℝ) × Z => (z.1.1, z.2)) (by fun_prop)))

/-- The corrections are continuous. -/
theorem continuous_correction {c : Fin 2 → ℝ → ℝ} (hc : ∀ b, Continuous (c b))
    {D : Fin 2 → ℝ → F} (hD : ∀ b, Continuous (D b)) : Continuous fun z : (ℝ × ℝ) × ℝ =>
      (z.1.2 * (1 - z.1.2)) • ∑ b, c b z.2 • D b z.1.1 :=
  (by fun_prop : Continuous fun z : (ℝ × ℝ) × ℝ => z.1.2 * (1 - z.1.2)).smul
    (continuous_finsetSum _ fun b _ => ((hc b).comp continuous_snd).smul
      ((hD b).comp continuous_fst.fst))

/-- The stages of a family interpolated with the stage `s₀`, with corrections of velocities and
framings at the ends. -/
def blend : Family (ℝ × ℝ) ι κ F where
  curve i a t := (1 - a.2) • S.curve i s₀ t + a.2 • S.curve i a.1 t -
    (a.2 * (1 - a.2)) • ∑ b, ramp b t • D i b a.1
  velocity i a t := (1 - a.2) • S.velocity i s₀ t + a.2 • S.velocity i a.1 t -
    (a.2 * (1 - a.2)) • ∑ b, deriv (ramp b) t • D i b a.1
  framing i a t := (1 - a.2) • S.framing i s₀ t + a.2 • S.framing i a.1 t -
    (a.2 * (1 - a.2)) • ∑ b, cut b t • G i b a.1
  square c a q := (1 - a.2) • S.square c s₀ q + a.2 • S.square c a.1 q
  squareDeriv c a q := (1 - a.2) • S.squareDeriv c s₀ q + a.2 • S.squareDeriv c a.1 q
  hasDerivAt_curve i a t := (((S.hasDerivAt_curve i s₀ t).const_smul _).add
    ((S.hasDerivAt_curve i a.1 t).const_smul _)).sub ((HasDerivAt.fun_sum fun b _ =>
      ((contDiff_ramp b).differentiable (by simp) t).hasDerivAt.smul_const _).const_smul _)
  hasFDerivAt_square c a q := ((S.hasFDerivAt_square c s₀ q).const_smul _).add
    ((S.hasFDerivAt_square c a.1 q).const_smul _)
  continuous_curve i := (continuous_mix (S.continuous_curve i) s₀).sub
    (continuous_correction (fun b => (contDiff_ramp b).continuous) (hD i))
  continuous_velocity i := (continuous_mix (S.continuous_velocity i) s₀).sub
    (continuous_correction (fun b => (contDiff_ramp b).continuous_deriv (by simp)) (hD i))
  continuous_framing i := (continuous_mix (S.continuous_framing i) s₀).sub
    (continuous_correction (fun b => (contDiff_cut b).continuous) (hG i))
  continuous_square c := continuous_mix (S.continuous_square c) s₀
  continuous_squareDeriv c := continuous_mix (S.continuous_squareDeriv c) s₀

end Family

end Links5.DiagramPath
