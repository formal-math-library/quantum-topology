/-
Hitchin's connection of the Verlinde bundle and his explicit formula.
-/
import Canon.QuantumRep.SUn.Representation

/-!
# Hitchin's connection and Hitchin's formula

Operators `u(v)` give Hitchin's connection `∇̂ᵗ - u` of the Verlinde bundle exactly when they are
the form of a connection and, where the moduli space is a manifold, are those of Hitchin's formula.
The flat sections of the projectivised bundle for `∇̂ᵗ - u` are defined for all `u`.

## Main definitions

* `QuantumRep.SUn.QuantumModuli.IsFlatSection`: the flat sections of the projectivised bundle.

## Main results

* `QuantumRep.SUn.QuantumModuli.isHitchinOperator_iff`: Hitchin's connection is that of his formula.
-/

open FlatConnection
open scoped MatrixGroups

namespace QuantumRep.SUn.QuantumModuli

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u u' : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)}

variable (Q k u) in
/-- The family `S` of non-zero holomorphic sections is a flat section of the projectivised Verlinde
bundle for the connection `∇̂ᵗ - u`. -/
def IsFlatSection (S : (SurfaceGroupExtension g →* SL(2, ℝ)) → Q.CircleBundle → ℂ) : Prop :=
  IsFlatLineField IsTeichmullerPoint (fun h hh => Q.verlindeFibre k h hh) SameMarkedStructure
    IsSmoothMarkingCurve (fun c t => u (c t) (markingVelocity c t)) S

/-- The covariantly constant sections are the flat ones for Hitchin's connection. -/
theorem isCovariantConstant_iff_isFlatSection {hu : Q.IsHitchinOperator k u}
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → Q.CircleBundle → ℂ} :
    Q.IsCovariantConstant k u hu S ↔ Q.IsFlatSection k u S :=
  .rfl

/-- Hitchin's formula is about the values on smooth sections. -/
theorem HasExplicitFormula.congr (hu : Q.HasExplicitFormula k u)
    (h : ∀ c, IsSmoothMarkingCurve c → ∀ t : ℝ, ∀ s ∈ Q.smoothSections k,
      u' (c t) (markingVelocity c t) s = u (c t) (markingVelocity c t) s) :
    Q.HasExplicitFormula k u' := by
  obtain ⟨γ, F, κ, hκ, hF, hf⟩ := hu
  refine ⟨γ, F, κ, hκ, hF, fun c hc t => ?_⟩
  obtain ⟨R, X, f, hX, hG, hv, hs⟩ := hf c hc t
  exact ⟨R, X, f, hX, hG, hv, fun s hs' p => (congrFun (h c hc t s hs') p).trans (hs s hs' p)⟩

/-- Where the moduli space is a manifold, Hitchin's connection is given by his formula. -/
theorem IsHitchinOperator.formula (hu : Q.IsHitchinOperator k u) (hM : HasSmoothModuli g n d) :
    Q.HasExplicitFormula k u := by
  obtain ⟨uG, hG, h⟩ := hu.covDeriv_eq hM
  exact hG.congr fun c hc t s hs => funext fun p => sub_right_injective <|
    congrFun (congrFun (h c hc (fun _ => s) fun _ => hs) t) p

/-- **Hitchin's connection is that of his formula** where the moduli space is a manifold. -/
theorem isHitchinOperator_iff : Q.IsHitchinOperator k u ↔
    Q.IsConnectionForm k u ∧ (HasSmoothModuli g n d → Q.HasExplicitFormula k u) :=
  ⟨fun hu => ⟨hu.toIsConnectionForm, hu.formula⟩,
    fun hu => ⟨hu.1, fun hM => ⟨u, hu.2 hM, fun _ _ _ _ => rfl⟩⟩⟩

end QuantumRep.SUn.QuantumModuli
