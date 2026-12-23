/-
Turned static limits of the linearised Seiberg-Witten equations.
-/
import Canon.Lemmas.MonopoleFloer.Push.PhaseTurns
import Canon.Lemmas.SeibergWitten.VortexSurface.AffineTerms

/-!
# Turned static limits

At an end of the line the linearised Seiberg-Witten equations at an exact solution have a limit. If
the gauge is turned, gauge transformations carry this limit along.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsStaticPath.exists_turns`: **turned static limits.**
-/

open Complex Manifold MeasureTheory MonopoleFloer Set UniformSpace
open FurtherProofs.InstantonKnot
open SeibergWitten SeibergWitten.VortexSurface
open scoped ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u u' : (y : D.Slice) → TangentSpace (𝓡 3) y} {g : D.Slice → ℂ}

/-- **Turned static limits** at exact solutions are carried along by gauge transformations. -/
theorem IsStaticPath.exists_turns (hg : g ∈ gaugeGroup D.Slice)
    (ho : AreOpposite e D.frame u D.field 0 0) (hu' : direction he u = direction he u')
    {f r : unitInterval → ℝ} {A φ : D.Slice → ℍ[ℝ]} {V : D.Slice → SpinorPair} {θ : D.Slice → ℝ}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) {p : unitInterval → D.ZeroTerm} {β : D.ZeroTerm}
    (hβ : (D.line (.const ℝ β)).IsInvertible)
    (h : IsStaticPath he u' (oppositeOperator (D.green β)) f r g A φ V θ p)
    {a x : MonopoleFloer.Field D.Slice} (ha : D.perturbation = fun _ => a)
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) {τ ρ : ℝ}
    (hx : IsNearbyEnd e τ ρ A φ V x) (hf : Continuous f) (hr : r 0 = 1) {s : D.Limit}
    (hs : p 0 = β - s.term) :
    ∃ v : unitInterval → D.turns, v 0 = 1 ∧
      Continuous (fun q : unitInterval × D.Slice => ((v q.1).1 q.2 : ℂ)) ∧
        ∀ z, r z = 1 → p z = β - Limit.term (v z • s) := by
  have hθ' (z : unitInterval) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (f z - f 0) * θ y :=
    contMDiff_const.mul hθ
  refine ⟨fun z => expTurn (hθ' z), ?_, ?_, fun z hz => ?_⟩
  · refine Subtype.ext (funext fun y => ?_)
    change Circle.exp ((f 0 - f 0) * θ y) = 1
    rw [sub_self, zero_mul, Circle.exp_zero]
  · have h1 : Continuous fun q : unitInterval × D.Slice => Circle.exp ((f q.1 - f 0) * θ q.2) := by
      have := hθ.continuous
      fun_prop
    exact continuous_subtype_val.comp h1
  · obtain ⟨h0, h1⟩ := h.exists_eq_sub_limitTerm hg ho hu' hθ hβ ha hA hφ hx hr
    obtain ⟨h2, h3⟩ := h.exists_eq_sub_limitTerm hg ho hu' hθ hβ ha hA hφ hx hz
    have h4 : s.term = D.limitTerm h0 := sub_right_injective (hs.symm.trans h1)
    have h5 : gaugeField D.isLocalFrameOn D.field (fun y => ((expTurn (hθ' z)).1 y : ℂ))
        (gaugeField D.isLocalFrameOn D.field (fun y => exp ((f 0 * θ y : ℝ) * I) * g y)
          (oppositeField x)) =
        gaugeField D.isLocalFrameOn D.field (fun y => exp ((f z * θ y : ℝ) * I) * g y)
          (oppositeField x) := by
      rw [gaugeField_gaugeField D.field_ne_zero (coe_mem_gaugeGroup _)
        (mul_mem_gaugeGroup (exp_mem_gaugeGroup hθ (f 0)) hg)]
      refine congrArg (fun g => gaugeField D.isLocalFrameOn D.field g _) (funext fun y => ?_)
      change exp _ * g y * (Circle.exp ((f z - f 0) * θ y) : ℂ) = _
      rw [Circle.coe_exp, mul_right_comm, ← exp_add]
      congr 2
      push_cast
      ring
    have h6 := carriesTerm_limitTerm (expTurn (hθ' z)) h0 (h5 ▸ h2)
    have h7 := (Limit.carriesTerm_smul (expTurn (hθ' z)) s).eq (h4 ▸ h6)
    have h8 {x x' : MonopoleFloer.Field D.Slice} (h : x = x') (hx : IsSmoothField x)
        (hx' : IsSmoothField x') : D.limitTerm hx = D.limitTerm hx' := by
      subst h
      rfl
    rw [h3, h7, h8 h5]

end FurtherProofs.MonopoleKnot.SliceDatum
