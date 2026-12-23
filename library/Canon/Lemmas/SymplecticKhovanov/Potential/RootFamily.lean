/-
Two colliding points as a family with a critical point.
-/
import Canon.Lemmas.FurtherNotions.RelativeVanishingCycle.Levels
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.Transport
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The roots of `z² = 1 - s` in an open set

The sets `F s` of the roots of `z² = 1 - s` that lie in an open set `O` form a smooth family before
the time `1`, at which the two roots collide in a critical point.  Each of them is a horizontal
line, for any potential.

* `KahlerPotential.isSmoothFamilyAt_root`, `KahlerPotential.isCriticalAt_root`.
* `KahlerPotential.isTransportLine_root`.
-/

open Set Filter EmbeddedKahler
open scoped ContDiff Topology

namespace KahlerPotential

variable {F : ℝ → Set ℂ} {O : Set ℂ} (hO : IsOpen O)
  (hF : ∀ s z, z ∈ F s ↔ z ^ 2 = ((1 - s : ℝ) : ℂ) ∧ z ∈ O) {I : Set ℝ} {s : ℝ} {z : ℂ}

/-- The derivative of the equation of the roots. -/
theorem hasFDerivAt_root (c z : ℂ) : HasFDerivAt (fun z (_ : Fin 1) => z ^ 2 - c)
    (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.toSpanSingleton ℂ (2 * z)) z :=
  hasFDerivAt_pi.2 fun _ => by simpa using ((hasDerivAt_pow 2 z).sub_const c).hasFDerivAt

include hO hF in
/-- The equation of the two roots. -/
theorem isEquationAt_root (hz : z ∈ O) :
    IsEquationAt F I s z fun p (_ : Fin 1) => p.2 ^ 2 - ((1 - p.1 : ℝ) : ℂ) := by
  have h1 : ∀ᶠ p : ℝ × ℂ in 𝓝 (s, z), p.2 ∈ O := continuous_snd.continuousAt.eventually
    (hO.mem_nhds hz)
  refine h1.mono fun p hp => ⟨contDiffAt_pi.2 fun _ => ContDiff.contDiffAt ?_,
    (hasFDerivAt_root ((1 - p.1 : ℝ) : ℂ) p.2).differentiableAt, fun _ => ?_⟩
  · exact (contDiff_snd.pow 2).sub
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst))
  · rw [hF, and_iff_left hp, ← sub_eq_zero]
    exact ⟨fun h => funext fun _ => h, fun h => congrFun h 0⟩

/-- The equation is regular away from the origin. -/
theorem surjective_fderiv_root_iff (c : ℂ) : Function.Surjective
    (fderiv ℂ (fun z (_ : Fin 1) => z ^ 2 - c) z) ↔ z ≠ 0 := by
  rw [(hasFDerivAt_root c z).fderiv]
  refine ⟨fun h1 h0 => ?_, fun h0 c => ⟨c 0 / (2 * z), funext fun i => ?_⟩⟩
  · obtain ⟨v, hv⟩ := h1 1
    simpa [h0] using congrFun hv 0
  · simp [h0, Subsingleton.elim i 0]

/-- Before the collision the roots are not zero. -/
theorem ne_zero_of_sq_eq (hs : s < 1) (hz : z ^ 2 = ((1 - s : ℝ) : ℂ)) : z ≠ 0 := by
  rintro rfl
  rw [zero_pow two_ne_zero, eq_comm, Complex.ofReal_eq_zero] at hz
  linarith

include hO hF in
/-- Before the collision the family is smooth. -/
theorem isSmoothFamilyAt_root (hs : s < 1) (hz : z ∈ F s) : IsSmoothFamilyAt F I s z :=
  ⟨1, _, isEquationAt_root hO hF ((hF s z).1 hz).2,
    (surjective_fderiv_root_iff ((1 - s : ℝ) : ℂ)).2 (ne_zero_of_sq_eq hs ((hF s z).1 hz).1)⟩

include hO hF in
/-- The roots collide in a critical point. -/
theorem isCriticalAt_root (h0 : 0 ∈ O) : IsCriticalAt F I 1 0 :=
  ⟨(hF 1 0).2 ⟨by simp, h0⟩, 1, _, isEquationAt_root hO hF h0,
    fun h => (surjective_fderiv_root_iff ((1 - 1 : ℝ) : ℂ)).1 h rfl,
    .of_forall fun p _ hp h => (surjective_fderiv_root_iff ((1 - p.1 : ℝ) : ℂ)).2
      (ne_zero_of_sq_eq hp ((hF _ _).1 h).1)⟩

include hF in
/-- Each root is a horizontal line, for any potential. -/
theorem isTransportLine_root (Φ : ℂ → ℝ) {ε : ℂ} (hε : ε ^ 2 = 1)
    (hI : ∀ s ∈ I, s < 1 ∧ ε * (√(1 - s) : ℝ) ∈ O) :
    IsTransportLine Φ F 0 (fun s => ε * (√(1 - s) : ℝ)) I := by
  intro s hs
  have h0 := sub_pos.2 (hI s hs).1
  have hm : ε * (√(1 - s) : ℝ) ∈ F s := (hF s _).2 ⟨by
    rw [mul_pow, hε, one_mul, ← Complex.ofReal_pow, Real.sq_sqrt h0.le], (hI s hs).2⟩
  refine ⟨hm, _, (((((hasDerivAt_id s).const_sub 1).sqrt h0.ne').ofReal_comp).const_mul
    ε).hasDerivWithinAt, fun w hw => ?_⟩
  have h1 := FurtherNotions.VanishingCycle.apply_eq_zero_of_mem_tangent
    ((hasFDerivAt_root ((1 - s : ℝ) : ℂ) (ε * (√(1 - s) : ℝ))).restrictScalars ℝ)
    (eventually_nhdsWithin_of_forall fun z hz => funext fun _ => by
      rw [((hF s z).1 hz).1, ((hF s _).1 hm).1]) hw
  have h2 : w = 0 := by
    simpa [ne_zero_of_sq_eq (hI s hs).1 ((hF s _).1 hm).1] using congrFun h1 0
  simp [h2, kahlerForm, liouvilleForm]

end KahlerPotential
