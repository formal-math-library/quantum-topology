/-
Sobolev completions of the tangent space of the quotient of the blow-up by gauge.
-/
import Canon.Lemmas.RefinedNotions.Monopole.TangentSpace
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# Sobolev completions of the tangent space

The tangent space of the quotient of the blow-up by gauge consists of the smooth variations modulo
the tangents of the gauge orbit.  Its completion for the Sobolev norm of order `k` is `T_k`.
Operators of first order on smooth variations extend to operators from `T_(k+1)` to `T_k`.

## Main definitions

* `RefinedNotions.Monopole.SobolevTangent he u hc k`: the completion `T_k`.
* `RefinedNotions.Monopole.toSobolev`: the point of `T_k` of a smooth variation.
* `RefinedNotions.Monopole.sobolevMap`: the extension of an operator.
* `RefinedNotions.Monopole.sobolevInclusion`: the inclusion of `T_(k+1)` in `T_k`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot UniformSpace

noncomputable section

namespace RefinedNotions.Monopole

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) {c : BlownUp Y} (hc : IsConfiguration e c)

/-- The smooth tangent space of the blow-up, with the Sobolev norm of order `k`. -/
def SmoothTangent (_k : ℕ) : Type _ := tangentSpace he hc

variable (k : ℕ)

instance : AddCommGroup (SmoothTangent he hc k) :=
  inferInstanceAs (AddCommGroup (tangentSpace he hc))

instance : Module ℝ (SmoothTangent he hc k) := inferInstanceAs (Module ℝ (tangentSpace he hc))

instance : Norm (SmoothTangent he hc k) := ⟨fun v => tangentNorm e k v.1⟩

/-- The Sobolev norms are norms. -/
theorem seminormedSpaceCore : SeminormedSpace.Core ℝ (SmoothTangent he hc k) where
  norm_nonneg v := add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  norm_smul r v := by
    change tangentNorm e k (r • v.1) = |r| * tangentNorm e k v.1
    rw [tangentNorm, tangentNorm, mul_add, ← fieldNorm_smul he k v.2.1, ← abs_mul]
    rfl
  norm_triangle v w := by
    refine (add_le_add (fieldNorm_add_le he k v.2.1 w.2.1) (abs_add_le v.1.2.1 w.1.2.1)).trans_eq ?_
    exact add_add_add_comm _ _ _ _

instance : SeminormedAddCommGroup (SmoothTangent he hc k) := .ofCore (seminormedSpaceCore he hc k)

instance : NormedSpace ℝ (SmoothTangent he hc k) where
  norm_smul_le r v := ((seminormedSpaceCore he hc k).norm_smul r v).le

/-- The smooth variations with the norm of order `k`. -/
def smoothEquiv : tangentSpace he hc ≃ₗ[ℝ] SmoothTangent he hc k := LinearEquiv.refl ℝ _

/-- The smooth variations which are tangent to the gauge orbit. -/
def orbitTangent : Submodule ℝ (SmoothTangent he hc k) :=
  (orbitSpace he u c).comap ((tangentSpace he hc).subtype ∘ₗ (smoothEquiv he hc k).symm.toLinearMap)

/-- **The Sobolev completion** `T_k` of the tangent space of the quotient by gauge: the completion
of the smooth variations modulo the tangents of the gauge orbit for the norm of order `k`. -/
abbrev SobolevTangent : Type _ := Completion (SmoothTangent he hc k ⧸ orbitTangent he u hc k)

/-- The point of the completion given by a smooth variation. -/
def toSobolev : tangentSpace he hc →ₗ[ℝ] SobolevTangent he u hc k :=
  (Completion.toComplL : _ →L[ℝ] SobolevTangent he u hc k).toLinearMap ∘ₗ
    (orbitTangent he u hc k).mkQ ∘ₗ (smoothEquiv he hc k).toLinearMap

variable {he u hc k}

/-- The smooth variations are dense. -/
theorem denseRange_toSobolev : DenseRange (toSobolev he u hc k) :=
  Completion.denseRange_coe.comp ((orbitTangent he u hc k).mkQ_surjective.comp
    (smoothEquiv he hc k).surjective).denseRange (Completion.continuous_coe _)

/-- The tangents of the gauge orbit are zero in the completion. -/
theorem toSobolev_eq_zero {v : tangentSpace he hc} (hv : IsOrbitTangent he u c v.1) :
    toSobolev he u hc k v = 0 :=
  (congrArg _ ((Submodule.Quotient.mk_eq_zero (orbitTangent he u hc k)).2 hv)).trans
    Completion.coe_zero

/-- The norm in the completion is at most that of a variation. -/
theorem norm_toSobolev_le (v : tangentSpace he hc) :
    ‖toSobolev he u hc k v‖ ≤ tangentNorm e k v.1 :=
  (Completion.norm_coe _).trans_le (Submodule.Quotient.norm_mk_le _ (smoothEquiv he hc k v))

/-- The norm in the completion is the least norm modulo the tangents of the gauge orbit. -/
theorem exists_tangentNorm_sub_lt (v : tangentSpace he hc) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, IsOrbitTangent he u c g ∧ tangentNorm e k (v.1 - g) < ‖toSobolev he u hc k v‖ + ε := by
  obtain ⟨w, hw, h⟩ := Submodule.Quotient.norm_mk_lt
    ((orbitTangent he u hc k).mkQ (smoothEquiv he hc k v)) hε
  have h1 := (orbitTangent he u hc k).neg_mem ((Submodule.Quotient.eq _).1 hw)
  rw [neg_sub] at h1
  refine ⟨v.1 - ((smoothEquiv he hc k).symm w).1, h1, ?_⟩
  rw [sub_sub_cancel]
  exact h.trans_eq (congrArg (· + ε) (Completion.norm_coe _).symm)

variable (L : tangentSpace he hc →ₗ[ℝ] tangentSpace he hc)
  (hL : ∀ v : tangentSpace he hc, IsOrbitTangent he u c v.1 → IsOrbitTangent he u c (L v).1)
  (hb : ∃ C : ℝ, ∀ v : tangentSpace he hc,
    tangentNorm e k (L v).1 ≤ C * tangentNorm e (k + 1) v.1)

/-- The extension to the completions of an operator of first order on smooth variations, which keeps
the tangents of the gauge orbit. -/
def sobolevMap : SobolevTangent he u hc (k + 1) →L[ℝ] SobolevTangent he u hc k :=
  ((orbitTangent he u hc (k + 1)).liftQL ((orbitTangent he u hc k).mkQL ∘L
    ((smoothEquiv he hc k).toLinearMap ∘ₗ L ∘ₗ
      (smoothEquiv he hc (k + 1)).symm.toLinearMap).mkContinuousOfExistsBound hb) fun _ hv =>
        (Submodule.Quotient.mk_eq_zero _).2 (hL _ hv)).completion

/-- The values of the extension on smooth variations. -/
theorem sobolevMap_toSobolev (v : tangentSpace he hc) :
    sobolevMap L hL hb (toSobolev he u hc (k + 1) v) = toSobolev he u hc k (L v) :=
  ContinuousLinearMap.completion_apply_coe _ _

variable (he u hc k) in
/-- The inclusion of `T_(k+1)` in `T_k`. -/
def sobolevInclusion : SobolevTangent he u hc (k + 1) →L[ℝ] SobolevTangent he u hc k :=
  sobolevMap LinearMap.id (fun _ h => h) ⟨1, fun _ => by
    rw [one_mul]
    exact add_le_add_left (fieldNorm_mono k.le_succ _) _⟩

/-- The inclusion on smooth variations. -/
theorem sobolevInclusion_toSobolev (v : tangentSpace he hc) :
    sobolevInclusion he u hc k (toSobolev he u hc (k + 1) v) = toSobolev he u hc k v :=
  sobolevMap_toSobolev _ _ _ v

end RefinedNotions.Monopole
