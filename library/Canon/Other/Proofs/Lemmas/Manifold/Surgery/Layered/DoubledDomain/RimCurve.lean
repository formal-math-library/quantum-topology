import Canon.Other.Proofs.Lemmas.Manifold.Regular.LevelSet
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Sides
import Canon.Other.Proofs.Skein.Curves
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Rims of discs on regular zero sets

A smooth map of the plane to space with a smooth left inverse which carries the unit circle into
the zero set of a regular function gives a simple closed curve on that zero set, bounding the disc.

## Main definitions

* `RegularFunction.curveOfSpace`: a curve in space as a curve on the zero set;
* `RegularFunction.rimCurve`: the rim as a curve.

## Main results

* `RegularFunction.mem_range_rimCurve`, `RegularFunction.boundsDiscIn_rimCurve`;
* `RegularFunction.span_velocity_eq_top`: independence of velocities is seen in space.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Canon.RegularFunction

variable {f : RegularFunction}

/-- The unit circle with period one. -/
def unitLoop (t : ℝ) : ℂ := Complex.exp ((2 * π * t : ℝ) * Complex.I)

/-- The loop is smooth. -/
theorem contDiff_unitLoop : ContDiff ℝ ∞ unitLoop :=
  ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)

/-- The loop is on the circle. -/
@[simp] theorem norm_unitLoop (t : ℝ) : ‖unitLoop t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- The velocity of the loop. -/
theorem hasDerivAt_unitLoop (t : ℝ) :
    HasDerivAt unitLoop (unitLoop t * ((2 * π : ℝ) * Complex.I)) t := by
  have h := ((((hasDerivAt_id t).const_mul (2 * π)).ofReal_comp).mul_const Complex.I).cexp
  simpa [show unitLoop = fun t : ℝ => Complex.exp ((2 * π * t : ℝ) * Complex.I) from rfl] using h

/-- The loop has period one. -/
theorem periodic_unitLoop : Periodic unitLoop 1 := fun t => by
  rw [unitLoop, unitLoop, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨1, by push_cast; ring⟩

/-- Parameters of one point differ by an integer. -/
theorem unitLoop_injective_mod {s t : ℝ} (h : unitLoop s = unitLoop t) : ∃ n : ℤ, t = s + n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h.symm
  refine ⟨n, mul_left_cancel₀ two_pi_pos.ne' ?_⟩
  have := congrArg Complex.im hn
  simp at this
  linear_combination this

/-- The loop runs over the circle. -/
theorem range_unitLoop : range unitLoop = Metric.sphere 0 1 := by
  refine Subset.antisymm (range_subset_iff.2 fun t => by simp) fun w hw => ?_
  rw [mem_sphere_zero_iff_norm] at hw
  refine ⟨Complex.arg w / (2 * π), ?_⟩
  rw [unitLoop, mul_div_cancel₀ _ two_pi_pos.ne']
  simpa [hw] using Complex.norm_mul_exp_arg_mul_I w

variable (f) in
/-- A closed curve in space lying on the zero set, as a curve on it. -/
def curveOfSpace (c : ℝ → EuclideanSpace ℝ (Fin 3)) (hc : ContDiff ℝ ∞ c) (hp : Periodic c 1)
    (hinj : ∀ s t, c s = c t → ∃ n : ℤ, t = s + n) (hd : ∀ t, deriv c t ≠ 0)
    (h0 : ∀ t, f.toFun (c t) = 0) : SimpleClosedCurve (𝓡 2) f.ZeroSet where
  toFun t := ⟨c t, h0 t⟩
  contMDiff_toFun := contMDiff_of_incl hc.contMDiff
  periodic t := Subtype.ext (hp t)
  injective_mod s t h := hinj s t (congrArg Subtype.val h)
  immersion t hv := by
    set γ : ℝ → f.ZeroSet := fun t => ⟨c t, h0 t⟩
    have hγ : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ γ := contMDiff_of_incl hc.contMDiff
    have h := mfderiv_comp t (contMDiff_incl.mdifferentiableAt (x := γ t) (by simp))
      (hγ.mdifferentiableAt (by simp))
    rw [show incl ∘ γ = c from rfl, mfderiv_eq_fderiv] at h
    refine hd t ?_
    rw [← fderiv_apply_one_eq_deriv, h]
    exact (congrArg (mfderiv (𝓡 2) (𝓡 3) (incl (f := f)) (γ t)) hv).trans (map_zero _)

variable (f) in
/-- The rim of the disc `d` with left inverse `G`, on the zero set. -/
def rimCurve (d : ℂ → EuclideanSpace ℝ (Fin 3)) (G : EuclideanSpace ℝ (Fin 3) → ℂ)
    (hd : ContDiff ℝ ∞ d) (hG : ContDiff ℝ ∞ G) (hl : LeftInverse G d)
    (h0 : ∀ w, ‖w‖ = 1 → f.toFun (d w) = 0) : SimpleClosedCurve (𝓡 2) f.ZeroSet :=
  f.curveOfSpace (d ∘ unitLoop) (hd.comp contDiff_unitLoop)
    (fun t => congrArg d (periodic_unitLoop t))
    (fun _ _ h => unitLoop_injective_mod (hl.injective h))
    (fun t h1 => by
      have h2 : deriv unitLoop t = fderiv ℝ G (d (unitLoop t)) (deriv (d ∘ unitLoop) t) := by
        conv_lhs => rw [show unitLoop = G ∘ d ∘ unitLoop from funext fun s => (hl _).symm]
        exact ((hG.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
          (((hd.comp contDiff_unitLoop).differentiable (by simp) t).hasDerivAt)).deriv
      rw [h1, map_zero, (hasDerivAt_unitLoop t).deriv] at h2
      simp [unitLoop, pi_ne_zero] at h2)
    fun t => h0 _ (norm_unitLoop t)

variable {d : ℂ → EuclideanSpace ℝ (Fin 3)} {G : EuclideanSpace ℝ (Fin 3) → ℂ}
  {hd : ContDiff ℝ ∞ d} {hG : ContDiff ℝ ∞ G} {hl : LeftInverse G d}
  {h0 : ∀ w, ‖w‖ = 1 → f.toFun (d w) = 0}

/-- The curve in space. -/
theorem incl_rimCurve (t : ℝ) : incl (f.rimCurve d G hd hG hl h0 t) = d (unitLoop t) := rfl

/-- The points of the curve in space. -/
theorem image_incl_range_rimCurve :
    incl '' (f.rimCurve d G hd hG hl h0).range = d '' Metric.sphere 0 1 := by
  rw [SimpleClosedCurve.range, ← range_unitLoop, ← range_comp, ← range_comp]
  rfl

/-- Membership of the curve. -/
theorem mem_range_rimCurve {x : f.ZeroSet} :
    x ∈ (f.rimCurve d G hd hG hl h0).range ↔ ∃ w, ‖w‖ = 1 ∧ d w = incl x := by
  rw [← isEmbedding_incl.injective.mem_set_image, image_incl_range_rimCurve]
  simp

/-- The curve bounds the disc. -/
theorem boundsDiscIn_rimCurve {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : ∀ w, ‖w‖ < 1 → d w ∈ U) :
    BoundsSmoothDiscIn U (incl '' (f.rimCurve d G hd hG hl h0).range) := by
  refine ⟨d, hd.contMDiff, fun z _ => ?_, hl.injective.injOn, image_incl_range_rimCurve.symm, ?_⟩
  · rw [show differential 𝓘(ℝ, ℂ) (𝓡 3) d z = fderiv ℝ d z from mfderiv_eq_fderiv]
    have h : fderiv ℝ (G ∘ d) z = (fderiv ℝ G (d z)).comp (fderiv ℝ d z) :=
      fderiv_comp z (hG.differentiable (by simp) _) (hd.differentiable (by simp) _)
    rw [hl.comp_eq_id, fderiv_id] at h
    exact fun v w hvw => by
      have := congrArg (fderiv ℝ G (d z)) hvw
      rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← h] at this
  · rintro _ ⟨w, hw, rfl⟩
    exact hU w (by simpa using hw)

/-- The velocity of a curve on the zero set, seen in space. -/
theorem differential_incl_velocity (γ : SimpleClosedCurve (𝓡 2) f.ZeroSet) (t : ℝ) :
    differential (𝓡 2) (𝓡 3) (incl (f := f)) (γ t) (γ.velocity t) =
      deriv (fun s => incl (γ s)) t := by
  have h := mfderiv_comp t (contMDiff_incl.mdifferentiableAt (x := γ t) (by simp))
    (γ.contMDiff_toFun.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  rw [← fderiv_apply_one_eq_deriv, show (fun s => incl (γ s)) = incl ∘ γ.toFun from rfl, h]
  rfl

/-- A curve on the zero set moves in space. -/
theorem deriv_incl_ne_zero (γ : SimpleClosedCurve (𝓡 2) f.ZeroSet) (t : ℝ) :
    deriv (fun s => incl (γ s)) t ≠ 0 := by
  rw [← differential_incl_velocity]
  exact fun h => γ.immersion t ((injective_differential_incl _) (h.trans (map_zero _).symm))

/-- Velocities with independent images in space span the plane. -/
theorem span_velocity_eq_top {γ δ : SimpleClosedCurve (𝓡 2) f.ZeroSet} {s t : ℝ}
    (hst : γ s = δ t)
    (h : LinearIndependent ℝ ![deriv (fun u => incl (γ u)) s, deriv (fun u => incl (δ u)) t]) :
    Submodule.span ℝ {γ.velocity s, δ.velocity t} = ⊤ := by
  rw [← differential_incl_velocity, ← differential_incl_velocity, ← hst] at h
  have hi : LinearIndependent ℝ ![γ.velocity s, δ.velocity t] :=
    LinearIndependent.of_comp (differential (𝓡 2) (𝓡 3) (incl (f := f)) (γ s)).toLinearMap (by
      rw [show (differential (𝓡 2) (𝓡 3) (incl (f := f)) (γ s)).toLinearMap ∘
          ![γ.velocity s, δ.velocity t] = _ from (FinVec.map_eq _ _).symm]
      exact h)
  have := hi.span_eq_top_of_card_eq_finrank (by simp)
  rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
    singleton_union] at this

end Canon.RegularFunction
