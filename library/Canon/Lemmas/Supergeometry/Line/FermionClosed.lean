import Canon.Lemmas.Supergeometry.Line.CircleSpinors
import Canon.Lemmas.Supergeometry.Line.FermionVacuum
import Canon.Lemmas.Supergeometry.Line.PointTarget

/-!
# The fermionic twist on closed manifolds

Over the point the fermionic twist assigns to a closed bordism the dual of the top exterior power of
its harmonic spinors, which is a line of the parity of their dimension.

## Main results

* `Supermanifold.Fermion.isLine`: the value of a closed bordism is a line of this parity.
* `Supermanifold.Fermion.isLine_spinCircle`: it is odd for the circle with a global odd coordinate
  and even for the other one.
-/

open TopologicalSpace Set Module
open scoped Manifold

noncomputable section

universe u

namespace Supermanifold

open LineBordism.Over

variable {S : Supermanifold.{u}}

namespace Fermion

variable {T : LineTwist 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}} (F : Fermion T) (hS : S.IsPoint)
  {A₀ A₁ : LineObject.OverPoint S} [IsEmpty A₀.1.core.space] [IsEmpty A₁.1.core.space]
  (B : LineBordism.Over A₀ A₁) {k : ℕ} (hk : Module.rank ℝ B.closedSpinors = k)

include F hS hk in
/-- The fermionic twist assigns to a closed bordism a line, with the parity of the dimension of its
harmonic spinors. -/
theorem isLine : finrank ℝ ((T.obj B).sections ⊤) = 1 ∧
    ∀ x : (T.obj B).sections ⊤, (T.obj B).HasDegree x k := by
  have h := F.bijective_vacuum hS B ‹_› ‹_› k hk
  refine ⟨(LinearEquiv.ofBijective _ h).finrank_eq.symm.trans
    (finrank_alternatingMap (finrank_eq_of_rank_eq hk)), fun x => ?_⟩
  obtain ⟨d, rfl⟩ := h.surjective x
  exact F.hasDegree_vacuum hS B k hk d

/-- The fermionic twist assigns an odd line to a circle on which the odd coordinate can be chosen
globally, and an even line to one on which it changes its sign. -/
theorem isLine_spinCircle {T : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}} (F : Fermion T)
    {S : Supermanifold.{0}} (hS : S.IsPoint) {Y : LineFamily S} (c : Y.GlobalCoords) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (ε : ℤˣ) :
    let V := T.obj (c.spinCircleBordism hℓ ε).overPoint
    finrank ℝ (V.sections ⊤) = 1 ∧
      ∀ x : V.sections ⊤, V.HasDegree x (if ε = 1 then 1 else 0) := by
  obtain ⟨-, hS', ⟨_⟩⟩ := id hS
  have : IsEmpty (emptyObject S).overPoint.1.core.space :=
    inferInstanceAs (IsEmpty (emptyObject S).core.space)
  exact F.isLine hS _ (c.rank_closedSpinors_spinCircleBordism hS' hℓ ε)

end Fermion

end Supermanifold

end
