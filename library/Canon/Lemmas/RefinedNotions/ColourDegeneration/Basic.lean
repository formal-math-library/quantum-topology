/-
Degenerations of weight modules of the unrolled quantum group of `sl(2)`.
-/
import Canon.QuantumGroup.UnrolledWeight
import Mathlib.Analysis.Complex.Basic

/-!
# Degenerations of weight modules

A weight module `V` of the unrolled quantum group of `sl(2)` degenerates to a weight module `W` when
the action on `W` is a limit of actions isomorphic to `V`: there are linear isomorphisms `V → W`
that keep the weights, such that the actions of `E` and `F` on `V`, carried over to `W`, converge to
those on `W`.

## Main definitions

* `RefinedNotions.ColourDegeneration.ConvergesTo`: convergence of linear maps, entry by entry.
* `RefinedNotions.ColourDegeneration.Degeneration V W`: a degeneration of `V` to `W`.
-/

open QuantumGroup UnrolledSl2 Filter
open scoped Topology

namespace RefinedNotions.ColourDegeneration

/-- The linear maps `A n` converge to the linear map `B`: their matrix entries do. -/
def ConvergesTo {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : ℕ → V →ₗ[ℂ] W) (B : V →ₗ[ℂ] W) : Prop :=
  ∀ (v : V) (φ : Module.Dual ℂ W), Tendsto (fun n => φ (A n v)) atTop (𝓝 (φ (B v)))

/-- A degeneration of the weight module `V` to the weight module `W`: linear isomorphisms from `V`
to `W` that keep the weights, such that the actions of `E` and `F` carried over to `W` converge to
the actions on `W`. -/
structure Degeneration {r : ℕ} (V W : WeightModuleB r) where
  /-- The linear isomorphisms. -/
  equiv : ℕ → V.obj.V ≃ₗ[ℂ] W.obj.V
  conj_H : ∀ n, (equiv n).conj (V.obj.ρ H) = W.obj.ρ H
  tendsto_E : ConvergesTo (fun n => (equiv n).conj (V.obj.ρ E)) (W.obj.ρ E)
  tendsto_F : ConvergesTo (fun n => (equiv n).conj (V.obj.ρ F)) (W.obj.ρ F)

end RefinedNotions.ColourDegeneration
