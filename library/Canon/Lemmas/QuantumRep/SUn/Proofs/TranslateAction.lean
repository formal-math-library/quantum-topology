/-
The mapping classes act on the flat sections of the projectivised Verlinde bundle.
-/
import Canon.QuantumRep.SUn.Representation.Proofs.FlatBundles

/-!
# The action of the mapping classes on the flat sections

A mapping class moves the sections of the projectivised Verlinde bundle: it moves the points of
Teichmüller space, and its lifts to the line bundle move the holomorphic sections.  This keeps the
covariantly constant sections of Hitchin's connection and does not depend on the lift, so the
mapping classes act on them as a group.

## Main results

* `QuantumRep.SUn.QuantumModuli.existsUnique_mulAction_translate`: the action.
-/

open FurtherTheory.Faithful FlatConnection
open scoped MatrixGroups

noncomputable section

namespace QuantumRep.SUn.QuantumModuli

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}

/-- **The mapping classes act on the covariantly constant sections of the projectivised Verlinde
bundle.**  For coprime rank and degree, or for `(g, n, d) = (2, 2, 0)`, exactly one action of their
group moves the section given by a family `T` to the one given by the translates of `T`, with every
lift of the mapping class to the line bundle; these translates are covariantly constant again. -/
theorem existsUnique_mulAction_translate
    (hd : Nat.Coprime d.val n ∨ (g = 2 ∧ n = 2 ∧ d = 0))
    (hu : Q.IsProjectiveHitchinConnection k u) :
    ∃! A : MulAction (SurfaceGroupExtension.centreAut g) (Q.FlatProjectiveSection k u hu),
      ∀ (φ : SurfaceGroupExtension.centreAut g) (Ψ : Q.BundleLift fun m m' => m' = φ • m)
        (T : {T // Q.IsCovariantConstant k u hu.toIsHitchinOperator T}),
        ∃ hT : Q.IsCovariantConstant k u hu.toIsHitchinOperator (Q.translate φ Ψ T.1),
          A.smul φ (Quotient.mk _ T) = Quotient.mk _ ⟨Q.translate φ Ψ T.1, hT⟩ := by
  have hQ := hasFlatVerlindeBundles hd Q
  have := hQ.preconnectedSpace
  have htr : ∀ α (Ψ : Q.BundleLift fun m m' => m' = α • m) T,
      Q.IsCovariantConstant k u hu.toIsHitchinOperator T →
        Q.IsCovariantConstant k u hu.toIsHitchinOperator (Q.translate α Ψ T) :=
    fun α Ψ T hT => hQ.isFlatSection_translate hu.hasHeatLaws Ψ hT
  have key {α : SurfaceGroupExtension.centreAut g} (Ψ Ψ' : Q.BundleLift fun m m' => m' = α • m) :
      translateFlat hu htr α Ψ = translateFlat hu htr α Ψ' := by
    funext y
    induction y using Quotient.inductionOn with
    | _ T =>
      exact Quotient.sound fun h hh => exists_translate_eq_smul (x := 1)
        (Subtype.ext (MulEquiv.ext fun y => by simp [Marking.innerCentreAut])) Ψ Ψ' T.2 hh
  have Ψ := fun φ => (hQ.nonempty_lift φ).some
  have hone : translateFlat hu htr 1 (Ψ 1) = id := by
    rw [key (Ψ 1) (idLift Q)]
    funext x
    induction x using Quotient.inductionOn with
    | _ T => exact congrArg (Quotient.mk _) (Subtype.ext (funext fun h => rfl))
  have hmul φ ψ : translateFlat hu htr (φ * ψ) (Ψ (φ * ψ)) =
      translateFlat hu htr φ (Ψ φ) ∘ translateFlat hu htr ψ (Ψ ψ) := by
    rw [key (Ψ (φ * ψ)) (transLift (fun a b c h h' => by rw [h', h, mul_smul]) (Ψ ψ) (Ψ φ))]
    funext x
    induction x using Quotient.inductionOn with
    | _ T =>
      exact congrArg (Quotient.mk _) (Subtype.ext (translate_translate (Ψ φ) (Ψ ψ) _ rfl T.1))
  refine ⟨{
    smul := fun φ => translateFlat hu htr φ (Ψ φ)
    one_smul := congrFun hone
    mul_smul := fun φ ψ => congrFun (hmul φ ψ) }, fun φ Ψ' T => ⟨htr φ Ψ' T.1 T.2,
      congrFun (key (Ψ φ) Ψ') _⟩, fun A hA => MulAction.ext (funext₂ fun φ x => ?_)⟩
  induction x using Quotient.inductionOn with
  | _ T => exact (hA φ (Ψ φ) T).2

end QuantumRep.SUn.QuantumModuli

end
