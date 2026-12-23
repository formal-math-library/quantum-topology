import Canon.MainEquivalence.BundleClass
import Canon.MainEquivalence.IrreducibleLocalSystem
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Derivation.Basic

/-!
# Irreducible local systems on a curve of parameters

Two local systems over `k` are joined by a curve if they are members of one family of irreducible
local systems over a smooth affine curve on which some function has derivative one.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace ClassicalLanglands.LocalSystemPoint

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]

/-- Two local systems over `k` are *joined by a curve* if they are members of one family of
irreducible local systems over a Dedekind domain of finite type with a function of derivative
one. -/
def JoinedByCurve
    (σ τ : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    Prop :=
  Function.Bijective (algebraMap k σ.toBunPoint.algebra) ∧
    Function.Bijective (algebraMap k τ.toBunPoint.algebra) ∧
    ∃ (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
      (t : A.toBunPoint.algebra) (δ : Derivation k A.toBunPoint.algebra A.toBunPoint.algebra),
      IsDedekindDomain A.toBunPoint.algebra ∧ Algebra.FiniteType k A.toBunPoint.algebra ∧
      δ t = 1 ∧ A.IsIrreducible ∧ Nonempty (A ⟶ σ) ∧ Nonempty (A ⟶ τ)

theorem JoinedByCurve.symm
    {σ τ : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
    (h : JoinedByCurve σ τ) : JoinedByCurve τ σ :=
  let ⟨hσ, hτ, A, t, δ, h₁, h₂, h₃, h₄, m, n⟩ := h
  ⟨hτ, hσ, A, t, δ, h₁, h₂, h₃, h₄, n, m⟩

end ClassicalLanglands.LocalSystemPoint
