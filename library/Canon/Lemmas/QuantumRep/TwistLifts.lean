/-
Lifts of the twists by characters to the line bundle of the moduli space of flat SU(n)-connections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.ReducibleModuli
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.Unique
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Push
import Canon.Lemmas.FurtherProofs.LaszloCone.ConeCharts

/-!
# The torsion points of the Jacobian act on the line bundle

The tensor products by the characters with values in the centre of `SU(n)` are automorphisms of the
moduli space. Each of them lifts to the line bundle with its connection, and two lifts differ by a
rotation. So it is the same to ask operators on the sections to commute with all lifts or with one
lift of each twist.

## Main results

* `QuantumRep.SUn.QuantumModuli.nonempty_bundleLift_isTwist`: every twist has a lift.
* `QuantumRep.SUn.QuantumModuli.exists_twistLift_eq_smul`: two lifts differ by a rotation.
* `QuantumRep.SUn.QuantumModuli.commutesWithTwists_iff`: one lift of each twist is enough.
-/

open FurtherTheory.Faithful FlatConnection
open scoped MatrixGroups

noncomputable section

namespace QuantumRep.SUn.QuantumModuli

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {χ : Fin g × Fin 2 → ZMod n}

attribute [local instance] irrAction

variable (Q χ) in
/-- **Every twist lifts to the line bundle** with its connection. -/
theorem nonempty_bundleLift_isTwist : Nonempty (Q.BundleLift (IsTwist χ)) :=
  (LaszloCone.hasConeCharts Q.two_le_genus Q.rank_pos).hasPhaseFunctions.nonempty_bundleLift_isTwist
    χ

/-- **Two lifts of one twist differ by a rotation.** -/
theorem exists_twistLift_eq_smul (Ψ Ψ' : Q.BundleLift (IsTwist χ)) :
    ∃ c : Circle, ∀ p, c • Ψ.restrict p = Ψ'.restrict p := by
  have := (LaszloCone.hasConeCharts (d := d) Q.two_le_genus Q.rank_pos).preconnectedSpace_irrTotal Q
  refine exists_lift_eq_smul_of_proj_eq Ψ Ψ' fun p => ?_
  rw [Ψ.restrict_apply, Ψ'.restrict_apply]
  exact Marking.isTwist_unique (Ψ.rel_proj p.1) (Ψ'.rel_proj p.1)

/-- **Invariance under the torsion points of the Jacobian.** Differential operators on the sections
of the `k`-th power of the line bundle commute with all lifts of the twists exactly when, for every
twist, they commute with some lift of it. -/
theorem commutesWithTwists_iff {k : ℕ+} {u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}
    (hu : Q.IsOperatorForm k u) :
    Q.CommutesWithTwists k u ↔ ∀ χ, ∃ Ψ : Q.BundleLift (IsTwist χ), ∀ c, IsSmoothMarkingCurve c →
      ∀ t : ℝ, CommutesWithPullback (Q.smoothSections k)
        (fun s => u (c t) (markingVelocity c t) s) Ψ.restrict := by
  refine ⟨fun h χ => (nonempty_bundleLift_isTwist Q χ).elim fun Ψ =>
    ⟨Ψ, fun c hc t => h c hc t χ Ψ⟩, fun h c hc t χ Ψ' s hs => ?_⟩
  obtain ⟨Ψ, hΨ⟩ := h χ
  obtain ⟨a, ha⟩ := exists_twistLift_eq_smul Ψ Ψ'
  have key : ∀ f ∈ Q.smoothSections k, f ∘ Ψ'.restrict = ((a : ℂ) ^ (k : ℕ))⁻¹ • (f ∘ Ψ.restrict) :=
    fun f hf => funext fun p => by
      have h1 := hf.2 a (Ψ.restrict p) (Ψ'.restrict p) (congrArg Subtype.val (ha p))
      rw [Pi.smul_apply, smul_eq_mul, Function.comp_apply, Function.comp_apply, ← h1,
        mul_comm (f _), inv_mul_cancel_left₀ (pow_ne_zero _ (Circle.coe_ne_zero a))]
  exact (congrArg _ (key s hs)).trans <| (map_smul _ _ _).trans <|
    (congrArg _ (hΨ c hc t s hs)).trans (key _ (hu.mem_smoothSections c hc t s hs)).symm

end QuantumRep.SUn.QuantumModuli

end
